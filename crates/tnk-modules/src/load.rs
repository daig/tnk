//! Import-aware program loading parses source text, builds module and view databases, flattens each
//! import closure, and compiles every module into a runnable [`LoadedModule`]. The returned [`Program`]
//! retains modules, commands, source declarations, views, and name indexes for batch or session use.

use std::collections::{HashMap, HashSet};
use tnk_core::effect::HostEffectCatalog;
use tnk_core::host::HostFunctionCatalog;
use tnk_frontend::lex::{Interner, tokenize};
use tnk_frontend::load::{
    LoadedModule, build_loaded_module_homed_with_host_catalogs,
};
use tnk_frontend::surface::ast::{Command, ModuleExpr, PreModule, Source, TopItem, ViewDecl};
use tnk_frontend::surface::parser::Parser;

use crate::db::ModuleDb;
use crate::flatten::flatten_with_homes;
use crate::view::{ViewDb, validate_view_with_host_catalogs};

/// Flatten an import closure and compile it. Imported statement bubbles that are ambiguous in the
/// flattened grammar are retried against their home module's grammar. `home_mod` resolves those already
/// built homes; if absent, the flattened-grammar result is retained. Batch loading and incremental
/// sessions share this entry point.
pub fn flatten_and_build<'m>(
    name: &str,
    db: &ModuleDb,
    views: &ViewDb,
    home_mod: &dyn Fn(&str) -> Option<&'m LoadedModule>,
    interner: &mut Interner,
) -> Result<LoadedModule, String> {
    flatten_and_build_with_host_functions(
        name,
        db,
        views,
        home_mod,
        interner,
        &HostFunctionCatalog::default(),
    )
}

/// Flatten an import closure and compile it against the supplied strict-reducer capability catalog.
pub fn flatten_and_build_with_host_functions<'m>(
    name: &str,
    db: &ModuleDb,
    views: &ViewDb,
    home_mod: &dyn Fn(&str) -> Option<&'m LoadedModule>,
    interner: &mut Interner,
    host_functions: &HostFunctionCatalog,
) -> Result<LoadedModule, String> {
    flatten_and_build_with_host_catalogs(
        name,
        db,
        views,
        home_mod,
        interner,
        host_functions,
        &HostEffectCatalog::default(),
    )
}

/// Flatten an import closure and compile it against both strict-reducer and host-effect catalogs.
pub fn flatten_and_build_with_host_catalogs<'m>(
    name: &str,
    db: &ModuleDb,
    views: &ViewDb,
    home_mod: &dyn Fn(&str) -> Option<&'m LoadedModule>,
    interner: &mut Interner,
    host_functions: &HostFunctionCatalog,
    host_effects: &HostEffectCatalog,
) -> Result<LoadedModule, String> {
    let (flat, homes) = flatten_with_homes(name, db, views, interner)?;
    build_loaded_module_homed_with_host_catalogs(
        &flat,
        &homes,
        home_mod,
        interner,
        host_functions,
        host_effects,
    )
}

/// A loaded program: the shared interner, parsed module database, one flattened [`LoadedModule`] per
/// parsed module or theory declaration in source order, a name-to-index map, validated views, and
/// commands tagged with the module index they run against.
pub struct Program {
    pub interner: Interner,
    pub db: ModuleDb,
    pub modules: Vec<LoadedModule>,
    pub module_index: HashMap<String, usize>,
    pub views: ViewDb,
    pub commands: Vec<(usize, Command)>,
}

/// Compiled result of extending an immutable base [`Program`] with overlay source text.
/// `interner` is a strict superset of the base program's [`Interner`] (all base `Sym` IDs retain
/// their exact indices), so `LoadedModule`s from both the base `Program` and this extension can
/// be used together with `interner`.
pub struct ProgramExtension {
    pub interner: Interner,
    pub db: ModuleDb,
    pub views: ViewDb,
    pub modules: Vec<LoadedModule>,
    pub module_index: HashMap<String, usize>,
    pub commands: Vec<(usize, Command)>,
}

/// A module or view that a definition depends on. Modules and views have separate namespaces
/// ([`ModuleDb`] and [`ViewDb`]), so a module and a view may share a name; their dependency records must
/// not merge.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DepRef {
    Module(String),
    View(String),
}

/// Collect every module and view a module expression references. Imports, summands `A + B`, renamed
/// modules `M * (…)`, and instantiation bases `M{…}` name modules; instantiation arguments name views (see
/// [`collect_arg_refs`]). This is the dependency-tracking support for redefinition invalidation: it
/// deliberately **over-approximates** — an instantiation argument that is really an enclosing parameter is
/// captured too (a formal parameter may share its name with a defined view, so [`module_dep_refs`] removes
/// the module's own formal parameters afterwards), and a view used as an instantiation argument is
/// captured (so redefining a view re-flattens its users). Over-approximation can only cause an extra
/// (semantically invisible) rebuild, never a missed one.
fn collect_expr_refs(e: &ModuleExpr, out: &mut HashSet<DepRef>) {
    match e {
        ModuleExpr::Named(n) => {
            out.insert(DepRef::Module(n.clone()));
        }
        ModuleExpr::Sum(a, b) => {
            collect_expr_refs(a, out);
            collect_expr_refs(b, out);
        }
        ModuleExpr::Rename(inner, _) => collect_expr_refs(inner, out),
        ModuleExpr::Instantiation(base, args) => {
            collect_expr_refs(base, out);
            for a in args {
                collect_arg_refs(a, out);
            }
        }
    }
}

/// Collect the views an instantiation argument references: a view, or a parameterized view together with
/// the arguments it is instantiated with (`V{W}`). Sums and renamings are not valid arguments; they are
/// collected as module expressions.
fn collect_arg_refs(arg: &ModuleExpr, out: &mut HashSet<DepRef>) {
    match arg {
        ModuleExpr::Named(n) => {
            out.insert(DepRef::View(n.clone()));
        }
        ModuleExpr::Instantiation(base, args) => {
            collect_arg_refs(base, out);
            for a in args {
                collect_arg_refs(a, out);
            }
        }
        ModuleExpr::Sum(..) | ModuleExpr::Rename(..) => collect_expr_refs(arg, out),
    }
}

/// The direct dependencies of a module: its parameter theories plus every module and view its imports
/// reference. Its formal parameters, which are bound locally where they appear as instantiation
/// arguments, and its own name as a module are excluded; a view with the module's name is kept. Used to
/// invalidate cached dependents when a module or view is redefined.
pub fn module_dep_refs(pm: &PreModule) -> HashSet<DepRef> {
    let mut out = HashSet::new();
    for p in &pm.params {
        out.insert(DepRef::Module(p.theory.clone()));
    }
    for imp in &pm.imports {
        collect_expr_refs(&imp.expr, &mut out);
    }
    for p in &pm.params {
        out.remove(&DepRef::View(p.name.clone()));
    }
    out.remove(&DepRef::Module(pm.name.clone()));
    out
}

/// The direct dependencies of a view: its `from` source theory, every module and view its `to` target
/// expression references, and its parameter theories. Its formal parameters and its own name as a view
/// are excluded; a module with the view's name, such as its target, is kept. Used to invalidate cached
/// dependents when a module or view is redefined.
pub fn view_dep_refs(v: &ViewDecl) -> HashSet<DepRef> {
    let mut out = HashSet::new();
    for p in &v.params {
        out.insert(DepRef::Module(p.theory.clone()));
    }
    collect_expr_refs(&v.from, &mut out);
    collect_expr_refs(&v.to, &mut out);
    for p in &v.params {
        out.remove(&DepRef::View(p.name.clone()));
    }
    out.remove(&DepRef::View(v.name.clone()));
    out
}

/// Parse `src`, flatten every module's import closure, and build each. A module with no imports flattens
/// to itself, so this loader handles import-free files too.
pub fn load_program(src: &str) -> Result<Program, String> {
    load_program_with_host_functions(src, &HostFunctionCatalog::default())
}

/// Parse, flatten, and build a program against the supplied strict-reducer capability catalog.
pub fn load_program_with_host_functions(
    src: &str,
    host_functions: &HostFunctionCatalog,
) -> Result<Program, String> {
    load_program_with_host_catalogs(src, host_functions, &HostEffectCatalog::default())
}

/// Parse, flatten, and build a program against both strict-reducer and host-effect catalogs.
pub fn load_program_with_host_catalogs(
    src: &str,
    host_functions: &HostFunctionCatalog,
    host_effects: &HostEffectCatalog,
) -> Result<Program, String> {
    let mut interner = Interner::new();
    let toks = tokenize(src, &mut interner);
    let Source {
        modules: pre,
        views: pre_views,
        commands,
    } = Parser::new(&toks, &interner).parse_source()?;

    // Names in file order (the command-index basis), and the database for import resolution.
    let names: Vec<String> = pre.iter().map(|m| m.name.clone()).collect();
    let mut db = ModuleDb::from_modules(pre);

    // Validate and store views first so module instantiations can resolve them during flattening.
    // Invalid views abort loading before any module is built.
    let mut views = ViewDb::new();
    for v in pre_views {
        validate_view_with_host_catalogs(
            &v,
            &db,
            &views,
            &mut interner,
            host_functions,
            host_effects,
        )?;
        views.insert(v);
    }

    // Flatten modules in source order. Before each flatten, inject any imported built-in module
    // (for example, an `omod`'s automatic `CONFIGURATION` import) that is not already defined.
    // This makes an imported module's built-in dependencies available before later importers are built.
    let mut modules: Vec<LoadedModule> = Vec::with_capacity(names.len());
    let mut module_index: HashMap<String, usize> = HashMap::new();
    for (idx, name) in names.iter().enumerate() {
        let imports = db
            .get(name)
            .map(|pm| pm.imports.clone())
            .unwrap_or_default();
        crate::prelude::ensure_builtins(&imports, &mut db, &mut interner);
        // Imported statement homes resolve to modules built earlier in source order; well-formed imports
        // precede their importers.
        let lm = {
            let built = &modules;
            let built_ix = &module_index;
            let home_mod = |n: &str| built_ix.get(n).map(|&ix| &built[ix]);
            flatten_and_build_with_host_catalogs(
                name,
                &db,
                &views,
                &home_mod,
                &mut interner,
                host_functions,
                host_effects,
            )?
        };
        module_index.insert(name.clone(), idx);
        modules.push(lm);
    }
    Ok(Program {
        interner,
        db,
        modules,
        module_index,
        views,
        commands,
    })
}

struct ParsedExtensionSource {
    modules: Vec<PreModule>,
    views: Vec<ViewDecl>,
    commands: Vec<(String, Command)>,
}

/// Parse an extension source fragment into its modules, views, and commands tagged with the
/// active module name at each command's position.
fn parse_extension_source(
    src: &str,
    default_module: Option<&str>,
    interner: &mut Interner,
) -> Result<ParsedExtensionSource, String> {
    let toks = tokenize(src, interner);
    let mut parser = Parser::new(&toks, interner);
    let mut modules = Vec::new();
    let mut views = Vec::new();
    let mut commands = Vec::new();
    let mut current_module = default_module.map(str::to_string);
    while let Some(item) = parser.parse_top_item()? {
        match item {
            TopItem::Module(m) => {
                current_module = Some(m.name.clone());
                modules.push(m);
            }
            TopItem::View(v) => views.push(v),
            TopItem::Command(c) => {
                let target = current_module
                    .clone()
                    .ok_or_else(|| "command before any module".to_string())?;
                commands.push((target, c));
            }
        }
    }
    Ok(ParsedExtensionSource {
        modules,
        views,
        commands,
    })
}

/// Compute every existing module name in `base_modules` that is in `seeds` or transitively depends
/// on any module/view in `seeds` through `db` and `views`.
fn compute_invalidated_modules(
    seeds: &HashSet<DepRef>,
    db: &ModuleDb,
    views: &ViewDb,
    base_modules: &HashMap<String, usize>,
) -> HashSet<String> {
    if seeds.is_empty() {
        return HashSet::new();
    }
    let mut reverse: HashMap<DepRef, Vec<DepRef>> = HashMap::new();
    for (name, pm) in db.iter() {
        let dependent = DepRef::Module(name.to_string());
        for dep in module_dep_refs(pm) {
            reverse.entry(dep).or_default().push(dependent.clone());
        }
    }
    for (name, v) in views.iter() {
        let dependent = DepRef::View(name.to_string());
        for dep in view_dep_refs(v) {
            reverse.entry(dep).or_default().push(dependent.clone());
        }
    }
    let mut reachable: HashSet<DepRef> = seeds.clone();
    let mut frontier: Vec<DepRef> = seeds.iter().cloned().collect();
    while let Some(cur) = frontier.pop() {
        if let Some(dependents) = reverse.get(&cur) {
            for dep in dependents {
                if reachable.insert(dep.clone()) {
                    frontier.push(dep.clone());
                }
            }
        }
    }
    reachable
        .into_iter()
        .filter_map(|dep| match dep {
            DepRef::Module(name) if base_modules.contains_key(&name) => Some(name),
            _ => None,
        })
        .collect()
}

/// Compute the transitive set of module names referenced by `target` through module imports,
/// parameter theories, and views.
fn compute_target_module_closure(
    target: &str,
    db: &ModuleDb,
    views: &ViewDb,
) -> HashSet<String> {
    let mut visited: HashSet<DepRef> = HashSet::new();
    let mut modules: HashSet<String> = HashSet::new();
    let start = DepRef::Module(target.to_string());
    visited.insert(start.clone());
    let mut frontier = vec![start];
    while let Some(cur) = frontier.pop() {
        match cur {
            DepRef::Module(name) => {
                if let Some(pm) = db.get(&name) {
                    for dep in module_dep_refs(pm) {
                        if visited.insert(dep.clone()) {
                            frontier.push(dep);
                        }
                    }
                }
                modules.insert(name);
            }
            DepRef::View(name) => {
                if let Some(v) = views.get(&name) {
                    for dep in view_dep_refs(v) {
                        if visited.insert(dep.clone()) {
                            frontier.push(dep);
                        }
                    }
                }
            }
        }
    }
    modules
}

/// Collect the module names directly referenced by `pm` (both directly and transitively through
/// views referenced in `pm`'s imports).
fn direct_module_deps(pm: &PreModule, views: &ViewDb) -> HashSet<String> {
    let mut mods = HashSet::new();
    let mut seen_views = HashSet::new();
    let mut frontier: Vec<DepRef> = module_dep_refs(pm).into_iter().collect();
    while let Some(dep) = frontier.pop() {
        match dep {
            DepRef::Module(name) => {
                mods.insert(name);
            }
            DepRef::View(vname) => {
                if seen_views.insert(vname.clone())
                    && let Some(v) = views.get(&vname)
                {
                    frontier.extend(view_dep_refs(v));
                }
            }
        }
    }
    mods.remove(&pm.name);
    mods
}

/// Order `candidates` so dependencies precede dependents, preserving the input order of
/// `candidates` as a deterministic tie-breaker and safely breaking any import cycles.
fn topological_module_order(
    candidates: &[String],
    db: &ModuleDb,
    views: &ViewDb,
) -> Vec<String> {
    struct TopoState<'a> {
        rank: HashMap<&'a str, usize>,
        candidates: &'a [String],
        db: &'a ModuleDb,
        views: &'a ViewDb,
        visiting: HashSet<&'a str>,
        visited: HashSet<&'a str>,
        order: Vec<String>,
    }

    impl<'a> TopoState<'a> {
        fn visit(&mut self, name: &'a str) {
            if self.visited.contains(name) || !self.visiting.insert(name) {
                return;
            }
            if let Some(pm) = self.db.get(name) {
                let mut deps: Vec<usize> = direct_module_deps(pm, self.views)
                    .into_iter()
                    .filter_map(|dep| self.rank.get(dep.as_str()).copied())
                    .collect();
                deps.sort_unstable();
                for dep_idx in deps {
                    self.visit(self.candidates[dep_idx].as_str());
                }
            }
            self.visiting.remove(name);
            self.visited.insert(name);
            self.order.push(name.to_string());
        }
    }

    let rank: HashMap<&str, usize> = candidates
        .iter()
        .enumerate()
        .map(|(idx, name)| (name.as_str(), idx))
        .collect();
    let mut state = TopoState {
        rank,
        candidates,
        db,
        views,
        visiting: HashSet::new(),
        visited: HashSet::new(),
        order: Vec::with_capacity(candidates.len()),
    };
    for name in candidates {
        state.visit(name.as_str());
    }
    state.order
}

impl Program {
    /// Incrementally parse and compile additional modules, views, and commands onto this program.
    ///
    /// Existing unaffected modules are reused without rebuilding; if `src` redefines an existing
    /// module or view, its transitive dependents are invalidated and rebuilt in dependency order.
    /// On any parse, view-validation, or build error, `self` is left unchanged.
    ///
    /// Returns the indices in [`Self::modules`] of the modules declared in `src`, in source order.
    pub fn extend(&mut self, src: &str) -> Result<Vec<usize>, String> {
        self.extend_with_host_functions(src, &HostFunctionCatalog::default())
    }

    /// Incrementally extend this program against the supplied strict-reducer capability catalog.
    pub fn extend_with_host_functions(
        &mut self,
        src: &str,
        host_functions: &HostFunctionCatalog,
    ) -> Result<Vec<usize>, String> {
        self.extend_with_host_catalogs(src, host_functions, &HostEffectCatalog::default())
    }

    /// Incrementally extend this program against both strict-reducer and host-effect catalogs.
    pub fn extend_with_host_catalogs(
        &mut self,
        src: &str,
        host_functions: &HostFunctionCatalog,
        host_effects: &HostEffectCatalog,
    ) -> Result<Vec<usize>, String> {
        let mut interner = self.interner.clone();
        let mut db = self.db.clone();
        let mut views = self.views.clone();

        let default_module = self.modules.last().map(|lm| lm.built.name.as_str());
        let ParsedExtensionSource {
            modules: pre,
            views: pre_views,
            commands: parsed_commands,
        } = parse_extension_source(src, default_module, &mut interner)?;

        let mut redefined_seeds: HashSet<DepRef> = HashSet::new();
        let mut src_names: Vec<String> = Vec::with_capacity(pre.len());
        let mut src_name_set: HashSet<String> = HashSet::with_capacity(pre.len());
        let mut unique_src_names: Vec<String> = Vec::with_capacity(pre.len());
        for pm in pre {
            if self.db.get(&pm.name).is_some() || self.module_index.contains_key(&pm.name) {
                redefined_seeds.insert(DepRef::Module(pm.name.clone()));
            }
            src_names.push(pm.name.clone());
            if src_name_set.insert(pm.name.clone()) {
                unique_src_names.push(pm.name.clone());
            }
            db.insert(pm);
        }

        for v in pre_views {
            if self.views.contains(&v.name) {
                redefined_seeds.insert(DepRef::View(v.name.clone()));
            }
            validate_view_with_host_catalogs(
                &v,
                &db,
                &views,
                &mut interner,
                host_functions,
                host_effects,
            )?;
            views.insert(v);
        }

        let invalidated =
            compute_invalidated_modules(&redefined_seeds, &db, &views, &self.module_index);

        // Candidates: existing invalidated modules in their existing index order, followed by new
        // (and redefined) modules in source order.
        let mut candidates: Vec<String> = Vec::new();
        let mut seen_candidate: HashSet<String> = HashSet::new();
        if !invalidated.is_empty() {
            let mut inv_existing: Vec<(usize, String)> = invalidated
                .iter()
                .filter(|name| !src_name_set.contains(*name))
                .filter_map(|name| {
                    self.module_index
                        .get(name)
                        .map(|&idx| (idx, name.clone()))
                })
                .collect();
            inv_existing.sort_unstable_by_key(|(idx, _)| *idx);
            for (_, name) in inv_existing {
                if seen_candidate.insert(name.clone()) {
                    candidates.push(name);
                }
            }
        }
        for name in &unique_src_names {
            if seen_candidate.insert(name.clone()) {
                candidates.push(name.clone());
            }
        }

        let build_order = topological_module_order(&candidates, &db, &views);
        let mut built_new: Vec<LoadedModule> = Vec::with_capacity(build_order.len());
        let mut built_new_index: HashMap<String, usize> = HashMap::with_capacity(build_order.len());
        for name in &build_order {
            let imports = db
                .get(name)
                .map(|pm| pm.imports.clone())
                .unwrap_or_default();
            crate::prelude::ensure_builtins(&imports, &mut db, &mut interner);
            let lm = {
                let fresh = &built_new;
                let fresh_ix = &built_new_index;
                let existing = &self.modules;
                let existing_ix = &self.module_index;
                let home_mod = |n: &str| {
                    if let Some(&ix) = fresh_ix.get(n) {
                        return Some(&fresh[ix]);
                    }
                    if !invalidated.contains(n) && !src_name_set.contains(n) {
                        return existing_ix.get(n).map(|&ix| &existing[ix]);
                    }
                    None
                };
                flatten_and_build_with_host_catalogs(
                    name,
                    &db,
                    &views,
                    &home_mod,
                    &mut interner,
                    host_functions,
                    host_effects,
                )?
            };
            let idx = built_new.len();
            built_new_index.insert(name.clone(), idx);
            built_new.push(lm);
        }

        // All builds succeeded: commit transactionally to `self`.
        let mut staged: HashMap<String, LoadedModule> = HashMap::with_capacity(built_new.len());
        for (name, lm) in build_order.into_iter().zip(built_new) {
            staged.insert(name, lm);
        }

        self.interner = interner;
        self.db = db;
        self.views = views;

        // Replace existing invalidated / redefined modules in place, keeping their indices.
        for (name, &existing_idx) in &self.module_index {
            if let Some(lm) = staged.remove(name) {
                self.modules[existing_idx] = lm;
            }
        }
        // Append brand-new modules in source declaration order.
        for name in &unique_src_names {
            if let Some(lm) = staged.remove(name) {
                let idx = self.modules.len();
                self.module_index.insert(name.clone(), idx);
                self.modules.push(lm);
            }
        }
        // Append commands mapped to their resolved indices.
        for (mod_name, cmd) in parsed_commands {
            if let Some(&idx) = self.module_index.get(&mod_name) {
                self.commands.push((idx, cmd));
            }
        }
        Ok(src_names
            .iter()
            .map(|name| self.module_index[name])
            .collect())
    }

    /// Compile an ephemeral overlay extending this immutable base program without mutating `self`
    /// or cloning base [`LoadedModule`]s.
    ///
    /// When `target_module` is `Some(target)`, only the transitive extension/invalidated dependency
    /// closure of `target` is compiled (ending with `target`), skipping unrelated sibling modules
    /// in `src`. When `None`, every module declared in `src` (plus any invalidated base dependents)
    /// is compiled.
    pub fn compile_extension(
        &self,
        src: &str,
        target_module: Option<&str>,
    ) -> Result<ProgramExtension, String> {
        self.compile_extension_with_host_functions(
            src,
            target_module,
            &HostFunctionCatalog::default(),
        )
    }

    /// Compile a forked overlay against the supplied strict-reducer capability catalog.
    pub fn compile_extension_with_host_functions(
        &self,
        src: &str,
        target_module: Option<&str>,
        host_functions: &HostFunctionCatalog,
    ) -> Result<ProgramExtension, String> {
        self.compile_extension_with_host_catalogs(
            src,
            target_module,
            host_functions,
            &HostEffectCatalog::default(),
        )
    }

    /// Compile a forked overlay against both strict-reducer and host-effect catalogs.
    pub fn compile_extension_with_host_catalogs(
        &self,
        src: &str,
        target_module: Option<&str>,
        host_functions: &HostFunctionCatalog,
        host_effects: &HostEffectCatalog,
    ) -> Result<ProgramExtension, String> {
        let mut interner = self.interner.clone();
        let mut db = self.db.clone();
        let mut views = self.views.clone();

        let default_module = self.modules.last().map(|lm| lm.built.name.as_str());
        let ParsedExtensionSource {
            modules: pre,
            views: pre_views,
            commands: parsed_commands,
        } = parse_extension_source(src, default_module, &mut interner)?;

        let mut redefined_seeds: HashSet<DepRef> = HashSet::new();
        let mut src_name_set: HashSet<String> = HashSet::with_capacity(pre.len());
        let mut unique_src_names: Vec<String> = Vec::with_capacity(pre.len());
        for pm in pre {
            if self.db.get(&pm.name).is_some() || self.module_index.contains_key(&pm.name) {
                redefined_seeds.insert(DepRef::Module(pm.name.clone()));
            }
            if src_name_set.insert(pm.name.clone()) {
                unique_src_names.push(pm.name.clone());
            }
            db.insert(pm);
        }

        {
            let mut validator =
                crate::view::ViewValidator::new(&db, &mut interner, host_functions, host_effects);
            let mut pending = pre_views.into_iter().peekable();
            while let Some(v) = pending.next() {
                if self.views.contains(&v.name) {
                    redefined_seeds.insert(DepRef::View(v.name.clone()));
                }
                crate::view::validate_view_in_pass(&mut validator, &v, &views, pending.peek())?;
                views.insert(v);
            }
        }

        let invalidated =
            compute_invalidated_modules(&redefined_seeds, &db, &views, &self.module_index);

        let build_order = match target_module {
            None => {
                let mut candidates: Vec<String> = Vec::new();
                let mut seen: HashSet<String> = HashSet::new();
                if !invalidated.is_empty() {
                    let mut inv_existing: Vec<(usize, String)> = invalidated
                        .iter()
                        .filter(|name| !src_name_set.contains(*name))
                        .filter_map(|name| {
                            self.module_index
                                .get(name)
                                .map(|&idx| (idx, name.clone()))
                        })
                        .collect();
                    inv_existing.sort_unstable_by_key(|(idx, _)| *idx);
                    for (_, name) in inv_existing {
                        if seen.insert(name.clone()) {
                            candidates.push(name);
                        }
                    }
                }
                for name in &unique_src_names {
                    if seen.insert(name.clone()) {
                        candidates.push(name.clone());
                    }
                }
                topological_module_order(&candidates, &db, &views)
            }
            Some(target) => {
                if db.get(target).is_none() {
                    return Err(format!("unknown module `{target}`"));
                }
                let closure = compute_target_module_closure(target, &db, &views);
                let mut candidates: Vec<String> = Vec::new();
                let mut seen: HashSet<String> = HashSet::new();
                // Invalidated existing modules in base index order (excluding target so target is last).
                if !invalidated.is_empty() {
                    let mut inv_existing: Vec<(usize, String)> = invalidated
                        .iter()
                        .filter(|name| {
                            name.as_str() != target
                                && closure.contains(*name)
                                && !src_name_set.contains(*name)
                        })
                        .filter_map(|name| {
                            self.module_index
                                .get(name)
                                .map(|&idx| (idx, name.clone()))
                        })
                        .collect();
                    inv_existing.sort_unstable_by_key(|(idx, _)| *idx);
                    for (_, name) in inv_existing {
                        if seen.insert(name.clone()) {
                            candidates.push(name);
                        }
                    }
                }
                // Modules declared in `src` that belong to `target`'s closure (excluding target).
                for name in &unique_src_names {
                    if name != target
                        && closure.contains(name)
                        && seen.insert(name.clone())
                    {
                        candidates.push(name.clone());
                    }
                }
                // Always include `target` last so `module_index.get(target)` is present in the
                // returned `ProgramExtension`.
                candidates.push(target.to_string());
                topological_module_order(&candidates, &db, &views)
            }
        };

        let mut ext_modules: Vec<LoadedModule> = Vec::with_capacity(build_order.len());
        let mut ext_module_index: HashMap<String, usize> = HashMap::with_capacity(build_order.len());
        for name in &build_order {
            let imports = db
                .get(name)
                .map(|pm| pm.imports.clone())
                .unwrap_or_default();
            crate::prelude::ensure_builtins(&imports, &mut db, &mut interner);
            let lm = {
                let ext_built = &ext_modules;
                let ext_ix = &ext_module_index;
                let base_built = &self.modules;
                let base_ix = &self.module_index;
                let home_mod = |n: &str| {
                    if let Some(&ix) = ext_ix.get(n) {
                        return Some(&ext_built[ix]);
                    }
                    if !invalidated.contains(n) && !src_name_set.contains(n) {
                        return base_ix.get(n).map(|&ix| &base_built[ix]);
                    }
                    None
                };
                flatten_and_build_with_host_catalogs(
                    name,
                    &db,
                    &views,
                    &home_mod,
                    &mut interner,
                    host_functions,
                    host_effects,
                )?
            };
            let idx = ext_modules.len();
            ext_module_index.insert(name.clone(), idx);
            ext_modules.push(lm);
        }

        let mut ext_commands = Vec::new();
        for (mod_name, cmd) in parsed_commands {
            if let Some(&idx) = ext_module_index.get(&mod_name) {
                ext_commands.push((idx, cmd));
            }
        }

        Ok(ProgramExtension {
            interner,
            db,
            views,
            modules: ext_modules,
            module_index: ext_module_index,
            commands: ext_commands,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tnk_frontend::lex::{Token, tokenize};
    use tnk_frontend::load::{parse_command_term, reduce_command};
    use tnk_frontend::pretty::print_raw;

    /// Expected reduction result: result sort, surface term, and rewrite count.
    struct Expect {
        sort: &'static str,
        term: &'static str,
        rewrites: u64,
    }
    const fn e(sort: &'static str, term: &'static str, rewrites: u64) -> Expect {
        Expect {
            sort,
            term,
            rewrites,
        }
    }

    /// Load a multi-module program, check each reduce result's sort/count/value, and require the
    /// printed result to round-trip through the flattened grammar.
    fn assert_program_results(src: &str, expected: &[Expect]) {
        let mut prog = load_program(src).expect("load program");
        let cmds: Vec<(usize, Vec<Token>)> = prog
            .commands
            .iter()
            .map(|(m, c)| match c {
                Command::Reduce { term, .. } => (*m, term.clone()),
                _ => panic!("program-result fixtures contain only `reduce` commands"),
            })
            .collect();
        assert_eq!(cmds.len(), expected.len(), "command count");

        for (idx, ((m, term), exp)) in cmds.iter().zip(expected).enumerate() {
            let parsed = parse_command_term(&prog.modules[*m], &prog.interner, term)
                .unwrap_or_else(|err| panic!("command {idx}: {err}"));
            let (got, rw) = reduce_command(&mut prog.modules[*m], &prog.interner, &parsed)
                .unwrap_or_else(|err| panic!("command {idx}: {err}"));
            {
                let eng = &prog.modules[*m].built.engine;
                assert_eq!(
                    eng.sorts().name(eng.sort_of(got)),
                    exp.sort,
                    "command {idx} sort"
                );
            }
            assert_eq!(rw, exp.rewrites, "command {idx} rewrite count");

            // Reduce the expected surface term in the same module before structural comparison.
            let exp_toks = tokenize(exp.term, &mut prog.interner);
            let expected_parsed = parse_command_term(&prog.modules[*m], &prog.interner, &exp_toks)
                .unwrap_or_else(|err| panic!("command {idx} expected `{}`: {err}", exp.term));
            let (want, _) = reduce_command(&mut prog.modules[*m], &prog.interner, &expected_parsed)
                .unwrap_or_else(|err| panic!("command {idx} expected `{}`: {err}", exp.term));
            {
                let eng = &prog.modules[*m].built.engine;
                assert!(
                    eng.deep_equal(got, want),
                    "command {idx} value: expected `{}`",
                    exp.term
                );
            }

            // Printed results must parse and reduce to the same term in the flattened grammar.
            let printed = print_raw(&prog.modules[*m].built, &prog.interner, got);
            let toks = tokenize(&printed, &mut prog.interner);
            let reparsed_term = parse_command_term(&prog.modules[*m], &prog.interner, &toks)
                .unwrap_or_else(|err| panic!("command {idx} reparse `{printed}`: {err}"));
            let (reparsed, _) =
                reduce_command(&mut prog.modules[*m], &prog.interner, &reparsed_term)
                    .unwrap_or_else(|err| panic!("command {idx} reparse `{printed}`: {err}"));
            let eng = &prog.modules[*m].built.engine;
            assert!(
                eng.deep_equal(got, reparsed),
                "command {idx}: `{printed}` did not round-trip"
            );
        }
    }

    macro_rules! module_fixture {
        ($name:expr) => {
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../conformance/",
                $name
            ))
        };
    }

    /// `protecting` a base module; commands use both the imported and the new signatures.
    #[test]
    fn import_protecting_uses_imported_and_local_signatures() {
        assert_program_results(
            module_fixture!("import-protecting.maude"),
            &[
                e("N", "s(s(s(s(0))))", 4),          // double(2) = 4
                e("N", "s(s(s(s(s(s(s(0)))))))", 7), // 1 + double(3) = 7
            ],
        );
    }

    /// `protecting`, `extending`, and `including` flatten identically: `d(2) = 4` in all three modules.
    #[test]
    fn import_modes_flatten_identically() {
        assert_program_results(
            module_fixture!("import-modes.maude"),
            &[
                e("N", "s(s(s(s(0))))", 4),
                e("N", "s(s(s(s(0))))", 4),
                e("N", "s(s(s(s(0))))", 4),
            ],
        );
    }

    /// Diamond import: `TOP` imports `LEFT` and `RIGHT`, both protecting `BASE` — `BASE` included once,
    /// so `combine(1) = 2·1 + 3·1 = 5` in 12 rewrites.
    #[test]
    fn import_diamond_merges_base_once() {
        assert_program_results(
            module_fixture!("import-diamond.maude"),
            &[e("N", "s(s(s(s(s(0)))))", 12)],
        );
    }

    /// Module summation `A + B`: the importer sees both signatures.
    #[test]
    fn import_summation_exposes_both_signatures() {
        assert_program_results(
            module_fixture!("import-summation.maude"),
            &[e("SA", "a2", 1), e("SB", "b2", 1)],
        );
    }

    /// Renaming `* (sort Elt to Item, op wrap to box)` — the renamed sort is the result sort and the
    /// renamed op fires inside the equation (`wrap(X)=X` became `box(X)=X`): `top(e) = box(e) = e`.
    #[test]
    fn import_renaming_rewrites_declarations_and_equations() {
        assert_program_results(
            module_fixture!("import-renaming.maude"),
            &[e("Item", "e", 2), e("Item", "e", 1)],
        );
    }

    /// A compound identity is a ground term in the copied signature, not a source symbol id. It survives
    /// plain import, whole-module renaming, and instantiation when the mapped operator changes syntax.
    #[test]
    fn compound_identity_survives_transforms() {
        assert_program_results(
            "fmod ID-BASE is\n\
               sort S .\n\
               ops a b : -> S [ctor] .\n\
               op g : S -> S [ctor iter] .\n\
               op pair : S S -> S [ctor] .\n\
               op join : S S -> S [assoc id: pair(g^1000000(a),b)] .\n\
             endfm\n\
             red in ID-BASE : join(pair(g^1000000(a),b),a) .\n\
             fmod ID-IMPORT is protecting ID-BASE . endfm\n\
             red in ID-IMPORT : join(pair(g^1000000(a),b),b) .\n\
             fmod ID-RENAME is\n\
               protecting ID-BASE * (sort S to T, op a to x, op b to y,\n\
                 op g to h, op pair to _+_, op join to merge) .\n\
             endfm\n\
             red in ID-RENAME : merge(h^1000000(x) + y,x) .\n\
             fth ID-TH is\n\
               sort Elt .\n\
               ops zero one : -> Elt [ctor] .\n\
               op step : Elt -> Elt [ctor iter] .\n\
               op mk : Elt Elt -> Elt [ctor] .\n\
             endfth\n\
             fmod COLOR is\n\
               sort Hue .\n\
               ops cx cy : -> Hue [ctor] .\n\
               op hop : Hue -> Hue [ctor iter] .\n\
               op _+_ : Hue Hue -> Hue [ctor] .\n\
             endfm\n\
             view V from ID-TH to COLOR is\n\
               sort Elt to Hue .\n\
               op zero to cx .\n\
               op one to cy .\n\
               op step to hop .\n\
               op mk to _+_ .\n\
             endv\n\
             fmod ID-BAG{X :: ID-TH} is\n\
               sort Bag{X} .\n\
               op box : X$Elt -> Bag{X} [ctor] .\n\
               op put : Bag{X} Bag{X} -> Bag{X}\n\
                 [assoc id: box(mk(step^1000000((zero).X$Elt),(one).X$Elt))] .\n\
             endfm\n\
             fmod ID-USE is protecting ID-BAG{V} . endfm\n\
             red in ID-USE : put(box(hop^1000000((cx).Hue) + (cy).Hue),box(cx)) .\n",
            &[
                e("S", "a", 0),
                e("S", "b", 0),
                e("T", "x", 0),
                e("Bag{V}", "box(cx)", 0),
            ],
        );
    }

    /// A whole-module rename rewrites structured sorts inside identity qualifiers without wrapping an
    /// already-qualified constant again.
    #[test]
    fn structured_sort_identity_rename_stays_qualified() {
        assert_program_results(
            "fmod STRUCT-ID is\n\
               sorts Int0 Vector{Int0} .\n\
               op empty : -> Vector{Int0} [ctor] .\n\
               op _;_ : Vector{Int0} Vector{Int0} -> Vector{Int0}\n\
                 [ctor assoc comm id: (empty).Vector{Int0}] .\n\
             endfm\n\
             fmod RENAMED-STRUCT-ID is\n\
               protecting STRUCT-ID *\n\
                 (sort Vector{Int0} to IntVector, op empty to zeroVector) .\n\
             endfm\n\
             reduce in RENAMED-STRUCT-ID : zeroVector ; zeroVector .\n",
            &[e("IntVector", "zeroVector", 0)],
        );
    }

    /// `op _,_ to _;_` renames only `_,_` applications. The argument commas of the imported `ins(E, S)`
    /// and `pair(E, E')` stay separators, so both equations keep their arity; the importer's unary `pair`
    /// must not acquire the binary equation.
    #[test]
    fn comma_rename_keeps_prefix_argument_separators() {
        assert_program_results(
            "fmod COMMA-ELTS is\n\
               sorts Elt Set .\n\
               subsort Elt < Set .\n\
               ops a b c : -> Elt [ctor] .\n\
               op empty : -> Set [ctor] .\n\
               op _,_ : Set Set -> Set [ctor assoc comm id: empty] .\n\
               op ins : Elt Set -> Set .\n\
               op pair : Elt Elt -> Set .\n\
               vars E E' : Elt .\n\
               var S : Set .\n\
               eq ins(E, S) = E, S .\n\
               eq pair(E, E') = E, E' .\n\
             endfm\n\
             fmod COMMA-RENAMED is\n\
               protecting COMMA-ELTS * (op _,_ to _;_) .\n\
               op pair : Set -> Set .\n\
             endfm\n\
             red ins(a, b ; c) .\n\
             red pair(a, b) .\n\
             red pair(a ; b) .\n",
            &[
                e("Set", "a ; b ; c", 1),
                e("Set", "a ; b", 1),
                e("Set", "pair(a ; b)", 0),
            ],
        );
    }

    /// Each operator map applies once, to the source term: swaps and chains of prefix and mixfix
    /// renames, and a profile-qualified rename that leaves another kind's same-arity overload alone.
    #[test]
    fn renaming_applies_each_operator_map_once() {
        assert_program_results(
            "fmod SWAP-SRC is\n\
               sorts S T .\n\
               ops a b : -> S [ctor] .\n\
               ops c d : -> T [ctor] .\n\
               ops f g : S -> S .\n\
               op f : T -> T .\n\
               ops _+_ _*_ : S S -> S .\n\
               eq f(a) = g(b) .\n\
               eq a + b = a * b .\n\
               eq f(c) = d .\n\
             endfm\n\
             fmod SWAP-OPS is\n\
               protecting SWAP-SRC * (op f to g, op g to f, op _+_ to _*_, op _*_ to _+_) .\n\
             endfm\n\
             red g(a) .\n\
             red a * b .\n\
             red g(c) .\n\
             fmod CHAIN-OPS is\n\
               protecting SWAP-SRC * (op f to g, op g to h) .\n\
             endfm\n\
             red g(a) .\n\
             fmod PROFILE-SWAP is\n\
               protecting SWAP-SRC * (op f : S -> S to g, op g : S -> S to f) .\n\
             endfm\n\
             red g(a) .\n\
             red f(c) .\n",
            &[
                e("S", "f(b)", 1),
                e("S", "a + b", 1),
                e("T", "d", 1),
                e("S", "h(b)", 1),
                e("S", "f(b)", 1),
                e("T", "d", 1),
            ],
        );
    }

    /// A juxtaposition source `__` has no literal fragment to anchor a token-level match. Renaming it, or
    /// mapping it in a view, rewrites only real juxtapositions and keeps every other statement intact,
    /// including the instance's conditional `sel` equation. The view path rewrites the condition `P = Q`
    /// term by term; when it took the whole condition to the token-level fallback, an all-hole `__`
    /// fallback made it `( ( P ) ; ( = ) ) Q` and dropped the `ceq`. The fallback itself is pinned on a
    /// non-term bubble by `juxtaposition_map_has_no_lexical_fallback` in `tnk-frontend`.
    #[test]
    fn juxtaposition_rename_and_view_map_preserve_statements() {
        assert_program_results(
            "fmod JX is\n\
               sort S .\n\
               ops a b c : -> S [ctor] .\n\
               op __ : S S -> S [ctor assoc] .\n\
               op f : S -> S .\n\
               op g : S S -> S .\n\
               eq f(a b) = c .\n\
               eq g(a, b) = c .\n\
             endfm\n\
             fmod JX-RENAMED is\n\
               including JX * (op __ to _;_) .\n\
             endfm\n\
             red f(a ; b) .\n\
             red g(a, b) .\n\
             fth JUXT is\n\
               sort Elt .\n\
               op __ : Elt Elt -> Elt .\n\
             endfth\n\
             fmod CAT is\n\
               sort Cat .\n\
               ops p q : -> Cat [ctor] .\n\
               op _;_ : Cat Cat -> Cat [ctor assoc] .\n\
             endfm\n\
             view JuxtCat from JUXT to CAT is\n\
               sort Elt to Cat .\n\
               op __ to _;_ .\n\
             endv\n\
             fmod TWICE{X :: JUXT} is\n\
               op twice : X$Elt -> X$Elt .\n\
               op swap : X$Elt X$Elt -> X$Elt .\n\
               op sel : X$Elt X$Elt -> X$Elt .\n\
               vars P Q : X$Elt .\n\
               eq twice(P) = P P .\n\
               eq swap(P, Q) = Q P .\n\
               ceq sel(P, Q) = P P if P = Q .\n\
               eq sel(P, Q) = Q [owise] .\n\
             endfm\n\
             fmod TWICE-CAT is\n\
               including TWICE{JuxtCat} .\n\
             endfm\n\
             red twice(p) .\n\
             red swap(p, q) .\n\
             red sel(p, p) .\n",
            &[
                e("S", "c", 1),
                e("S", "c", 1),
                e("Cat", "p ; p", 1),
                e("Cat", "q ; p", 1),
                e("Cat", "p ; p", 1),
            ],
        );
    }

    /// A renaming rewrites operator applications inside conditions structurally, term by term: in every
    /// fragment form (equality, matching, sort test, bare Boolean) and in a membership condition, for a
    /// mixfix map and a profile-qualified map. Each map applies once, so swapped mixfix operators inside a
    /// condition do not end up naming each other.
    #[test]
    fn renaming_rewrites_condition_terms_structurally() {
        assert_program_results(
            "fmod COND-SRC is\n\
               sorts Bool S T .\n\
               subsort S < T .\n\
               op true : -> Bool [ctor special (id-hook SystemTrue)] .\n\
               ops a b c : -> S [ctor] .\n\
               ops _+_ _*_ : S S -> S .\n\
               op ok : S -> Bool .\n\
               op dbl : S -> T .\n\
               ops eqf matchf sortf boolf memf : S -> S .\n\
               vars X Y : S .\n\
               eq a + a = b .\n\
               eq ok(b) = true .\n\
               ceq eqf(X) = c if X + X = b .\n\
               ceq matchf(X) = Y if Y := X + X .\n\
               ceq sortf(X) = c if X + X : S .\n\
               ceq boolf(X) = c if ok(X + X) .\n\
               cmb dbl(X) : S if X + X = b .\n\
               ceq memf(X) = c if dbl(X) : S .\n\
             endfm\n\
             fmod COND-MIXFIX is\n\
               protecting COND-SRC * (op _+_ to _#_) .\n\
             endfm\n\
             red eqf(a) .\n\
             red matchf(a) .\n\
             red sortf(a) .\n\
             red boolf(a) .\n\
             red memf(a) .\n\
             fmod COND-PROFILE is\n\
               protecting COND-SRC * (op _+_ : S S -> S to plus) .\n\
             endfm\n\
             red eqf(a) .\n\
             red memf(a) .\n\
             fmod COND-SWAP is\n\
               protecting COND-SRC * (op a to b, op b to a, op _+_ to _*_, op _*_ to _+_) .\n\
             endfm\n\
             red eqf(b) .\n\
             red memf(b) .\n",
            &[
                e("S", "c", 2),
                e("S", "b", 2),
                e("S", "c", 2),
                e("S", "c", 3),
                e("S", "c", 3),
                e("S", "c", 2),
                e("S", "c", 3),
                e("S", "c", 2),
                e("S", "c", 3),
            ],
        );
    }

    /// A view operator map that changes fixity (`op lt to _<<_`) applies inside the instance's equation
    /// and membership conditions, which are rewritten term by term.
    #[test]
    fn view_map_rewrites_condition_terms_structurally() {
        assert_program_results(
            "fth TORD is\n\
               sorts Elt Tv .\n\
               op tt : -> Tv .\n\
               op lt : Elt Elt -> Tv .\n\
             endfth\n\
             fmod TNUM is\n\
               sorts Num Tv .\n\
               ops n1 n2 : -> Num [ctor] .\n\
               op tt : -> Tv [ctor] .\n\
               op _<<_ : Num Num -> Tv .\n\
               eq n1 << n2 = tt .\n\
             endfm\n\
             view TV from TORD to TNUM is\n\
               sort Elt to Num .\n\
               sort Tv to Tv .\n\
               op lt to _<<_ .\n\
             endv\n\
             fmod TPICK{X :: TORD} is\n\
               sorts Pair{X} Sorted{X} .\n\
               subsort Sorted{X} < Pair{X} .\n\
               op pr : X$Elt X$Elt -> Pair{X} [ctor] .\n\
               ops pick first : X$Elt X$Elt -> X$Elt .\n\
               vars A B : X$Elt .\n\
               ceq pick(A, B) = A if lt(A, B) = tt .\n\
               eq pick(A, B) = B [owise] .\n\
               cmb pr(A, B) : Sorted{X} if lt(A, B) = tt .\n\
               ceq first(A, B) = A if pr(A, B) : Sorted{X} .\n\
             endfm\n\
             fmod TPICK-NUM is\n\
               protecting TPICK{TV} .\n\
             endfm\n\
             red pick(n1, n2) .\n\
             red pick(n2, n1) .\n\
             red first(n1, n2) .\n",
            &[e("Num", "n1", 2), e("Num", "n1", 1), e("Num", "n1", 3)],
        );
    }

    /// A profile-qualified operator renaming moves the whole overload family its profile names: the
    /// declarations, the statements over the family, and `op-hook` references written with another
    /// member's profile (`-_ : NzNat ~> Int` under `op -_ : Int -> Int to ~_`, so the renamed built-in
    /// arithmetic still computes). For the family it selects, a profile map takes precedence over a
    /// plain map of the same name, whatever the item order.
    #[test]
    fn profile_renaming_moves_the_overload_family() {
        assert_program_results(
            "fmod BASH is\n\
               sorts Foo Bar .\n\
               subsort Foo < Bar .\n\
               op f : Foo -> Foo .\n\
               op f : Bar -> Bar .\n\
               op x : -> Foo .\n\
               op y : -> Bar .\n\
               var B : Bar .\n\
               eq f(B) = y .\n\
             endfm\n\
             fmod BASH-G is\n\
               protecting BASH * (op f : Foo -> Foo to g) .\n\
             endfm\n\
             red g(x) .\n\
             red g(y) .\n\
             fmod TWO-KINDS is\n\
               sorts Foo Baz .\n\
               op f : Foo -> Foo .\n\
               op f : Baz -> Baz .\n\
               ops x x' : -> Foo .\n\
               ops z z' : -> Baz .\n\
               eq f(x) = x' .\n\
               eq f(z) = z' .\n\
             endfm\n\
             fmod PLAIN-FIRST is\n\
               protecting TWO-KINDS * (op f to h, op f : Foo -> Foo to g) .\n\
             endfm\n\
             red g(x) .\n\
             red h(z) .\n\
             fmod PROFILE-FIRST is\n\
               protecting TWO-KINDS * (op f : Foo -> Foo to g, op f to h) .\n\
             endfm\n\
             red g(x) .\n\
             red h(z) .\n\
             fmod MINI-INT is\n\
               sorts Zero NzNat Nat NzInt Int .\n\
               subsorts Zero NzNat < Nat .\n\
               subsort NzNat < NzInt .\n\
               subsorts Nat NzInt < Int .\n\
               op 0 : -> Zero [ctor] .\n\
               op s_ : Nat -> NzNat [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (0))] .\n\
               op -_ : NzNat -> NzInt [ctor special (id-hook MinusSymbol\n\
                 op-hook succSymbol (s_ : Nat ~> NzNat)\n\
                 op-hook minusSymbol (-_ : NzNat ~> Int))] .\n\
               op -_ : NzInt -> NzInt [ditto] .\n\
               op -_ : Int -> Int [ditto] .\n\
               op _+_ : Int Int -> Int [assoc comm prec 33 special (id-hook ACU_NumberOpSymbol (+)\n\
                 op-hook succSymbol (s_ : Nat ~> NzNat)\n\
                 op-hook minusSymbol (-_ : NzNat ~> Int))] .\n\
             endfm\n\
             fmod NEG-RENAMED is\n\
               protecting MINI-INT * (op -_ : Int -> Int to ~_) .\n\
             endfm\n\
             red ~ 2 + 5 .\n\
             red 2 + ~ 5 .\n\
             red ~ (~ 3) .\n",
            &[
                e("Bar", "y", 1),
                e("Bar", "y", 1),
                e("Foo", "x'", 1),
                e("Baz", "z'", 1),
                e("Foo", "x'", 1),
                e("Baz", "z'", 1),
                e("NzNat", "3", 1),
                e("NzInt", "~ 3", 1),
                e("NzNat", "3", 1),
            ],
        );
    }

    /// The renaming's source parse starts at the universal term symbol, where a right side that the home
    /// module parses in its left side's kind can be ambiguous (`f` has one overload per kind). Such a
    /// bubble is still a term: it is reconstructed from its readings, never rewritten token by token.
    #[test]
    fn ambiguous_source_bubbles_rename_structurally() {
        assert_program_results(
            "fmod AMB-COMMA is\n\
               sorts A B C .\n\
               op b : -> B .\n\
               op _,_ : B B -> B [assoc] .\n\
               op f : B B -> A .\n\
               op f : B B -> C .\n\
               op g : B B -> A .\n\
               vars X Y : B .\n\
               eq g(X, Y) = f(X, Y) .\n\
             endfm\n\
             fmod AMB-COMMA-RENAMED is\n\
               protecting AMB-COMMA * (op _,_ to _;_) .\n\
             endfm\n\
             red g(b, b) .\n\
             fmod AMB-PLUS is\n\
               sorts A B C .\n\
               op b : -> B .\n\
               op h : B -> B .\n\
               op _+_ : B B -> B .\n\
               op f : B -> A .\n\
               op f : B -> C .\n\
               ops g k : B -> A .\n\
               var X : B .\n\
               eq g(X) = f(X + X) .\n\
               eq k(X) = f(h(X) + X) .\n\
             endfm\n\
             fmod AMB-PLUS-RENAMED is\n\
               protecting AMB-PLUS * (op _+_ to _*_) .\n\
             endfm\n\
             red g(b) .\n\
             red k(b) .\n",
            &[
                e("A", "(f(b, b)).A", 1),
                e("A", "(f(b * b)).A", 1),
                e("A", "(f(h(b) * b)).A", 1),
            ],
        );
    }

    /// A theory builds its signature like a module, but a `[nonexec]` axiom remains a proof obligation
    /// and never fires; an ordinary theory equation remains executable.
    #[test]
    fn theory_nonexec_axiom_does_not_fire() {
        assert_program_results(
            module_fixture!("theory-nonexec.maude"),
            &[e("Bool", "e < e", 0), e("Elt", "e", 1)],
        );
    }

    /// A theory flattens its `protecting`/`including` imports exactly as a module does — `TINY`'s
    /// equation `neg(t) = f` fires inside the theory `ORD` that protects it.
    #[test]
    fn theory_import_equation_fires() {
        assert_program_results(
            module_fixture!("theory-import.maude"),
            &[e("B", "f", 1), e("B", "t", 2)],
        );
    }

    /// A file carrying a *valid* view loads end-to-end — the view is validated and stored, and the
    /// target module's reduces are unaffected (`p(s(z)) = z`).
    #[test]
    fn valid_view_loads() {
        assert_program_results(
            module_fixture!("view-good.maude"),
            &[e("N", "z", 1), e("N", "s(z)", 1)],
        );
    }

    /// A parameterized module `fmod CTR{X :: TRIV}` builds and reduces ground terms. The parameter
    /// copy turns the theory sort `Elt` into the parameter sort `X$Elt`; structured sorts `Ctr{X}` /
    /// `NzCtr{X}` and their subsort relation determine the least-sort results.
    #[test]
    fn parameterized_module_builds() {
        assert_program_results(
            module_fixture!("param-module.maude"),
            &[
                e("Ctr{X}", "zero", 1),
                e("NzCtr{X}", "inc(inc(zero))", 3),
                e("NzCtr{X}", "inc(zero)", 1),
            ],
        );
    }

    /// Parameterized-module instantiation substitutes parameter sorts, names structured sorts, imports
    /// view targets, and binds each parameter of a multi-parameter module independently.
    #[test]
    fn instantiation_substitutes_parameters() {
        assert_program_results(
            module_fixture!("instantiation.maude"),
            &[
                e("Hue", "red", 1),
                e("Box{ToColor}", "wrap(green)", 1),
                e("Hue", "green", 2),
                e("SA", "a", 1),
            ],
        );
    }

    /// A parameterized view instantiated by a module-view can itself serve as the argument of a nested
    /// instantiation. Colon-variable sorts are rewritten for each instantiated equation copy, keeping
    /// overloads over the resulting kinds distinct.
    #[test]
    fn nested_instantiation_keeps_kinds_distinct() {
        assert_program_results(
            module_fixture!("instantiation-nested.maude"),
            &[
                e("Box{ToColor}", "wrap(red)", 0),
                e("Box{BoxV{ToColor}}", "wrap(wrap(red))", 0),
                e("Hue", "red", 1),
                e("Box{ToColor}", "wrap(red)", 1),
                e("Hue", "red", 2),
            ],
        );
    }

    /// A **by-parameter** instantiation: `PAIR{X :: TRIV}` protects `LIST{X}` —
    /// instantiating `LIST` by the *enclosing parameter* `X`, not a view — and `USEP` grounds it with
    /// `PAIR{ToN}`, re-instantiating the bound `X ↦ ToN` (the import `LIST{X}` becomes `LIST{ToN}`).
    /// Reductions fire through both modules' instantiated equations.
    #[test]
    fn by_parameter_instantiation_rebinds_imports() {
        assert_program_results(
            module_fixture!("instantiation-byparam.maude"),
            &[
                e("List{ToN}", "cons(0, cons(s(0), nil))", 1),
                e(
                    "List{ToN}",
                    "cons(0, cons(0, cons(s(0), cons(s(0), nil))))",
                    5,
                ),
                e("List{ToN}", "cons(0, cons(0, nil))", 2),
            ],
        );
    }

    /// Nested ground instantiation `LIST{List{ToN}}` (the `LIST{List{Nat}}` shape) — the
    /// parameterized view `List` instantiated by `ToN` derives a view to `LIST{ToN}`, so the outer element
    /// sort is `List{ToN}` and `cons`/`nil`/`app` are ad-hoc overloaded across the `Nat` / `List{ToN}` /
    /// `List{List{ToN}}` kinds. Reductions fire (`app` over lists of lists) and the disambiguated constant
    /// `(nil).List{ToN}` round-trips through the flattened grammar.
    #[test]
    fn nested_list_instantiation_reduces() {
        assert_program_results(
            module_fixture!("instantiation-nested-list.maude"),
            &[
                e("List{List{ToN}}", "cons(cons(0, nil), nil)", 0),
                e("List{List{ToN}}", "cons(cons(0, nil), cons(nil, nil))", 2),
                e("List{List{ToN}}", "cons(nil, cons(cons(0, nil), nil))", 2),
            ],
        );
    }

    /// A **theory-view** argument: `ToT2`'s target `T2` is a theory, so `BOX{ToT2}` keeps a
    /// free parameter retyped to `T2`; the chain `BOX{ToT2}{C2}` grounds it with the module-view `C2`. The
    /// composition maps `X$Elt ↦ Hue` and names the structured sort `Box{X} ↦ Box{ToT2}{C2}` (the whole
    /// chain), and reductions preserve both element- and box-typed results.
    #[test]
    fn theory_view_chain_grounds_parameter() {
        assert_program_results(
            module_fixture!("instantiation-theory-view.maude"),
            &[
                e("Box{ToT2}{C2}", "wrap(red)", 0),
                e("Hue", "red", 1),
                e("Hue", "sentinel", 1),
            ],
        );
    }

    /// A theory-view chain ending in an **enclosing parameter**, `WALK{Retype}{P}` inside
    /// `PATH{P :: DST}`: the view's images take the names of `P`'s copy of `DST`. The sort image
    /// `Item ↦ Node` becomes `P$Node` while the module-donated `Weight` stays shared, and `DST`'s
    /// parameter constants named by a plain, profile-qualified, constant-to-term, or template map become
    /// `P$c`. In `TRIPLE{Recode}{C}` the identity-mapped constants follow `CODES`: `K$top ↦ C$top`,
    /// `K$low ↦ low`, and the plain `mid ↦ C$mid`.
    #[test]
    fn theory_view_chain_to_enclosing_parameter_renames_images() {
        assert_program_results(
            module_fixture!("instantiation-theory-view-param.maude"),
            &[
                e("P$Node", "link(P$root, P$root)", 3),
                e("Weight", "heavy", 3),
                e("C$Code", "low", 1),
                e("C$Code", "C$mid", 1),
            ],
        );
    }

    /// Bracketed comments `***( … )` / `---( … )` — balanced parens across newlines, with a backquoted paren
    /// not counting and code-looking text inside ignored — plus inline ones and plain line comments with a
    /// stray `(`. The module ignores every comment form and reduces normally.
    #[test]
    fn bracketed_comments_are_ignored() {
        assert_program_results(
            module_fixture!("correctness-bracketed-comment.maude"),
            &[e("S", "a", 1), e("S", "a", 2)],
        );
    }

    /// A **user-typed** colon variable over a structured sort (`L:List{Nat}`, written inline in an equation):
    /// the lexer keeps the braces in one token, so it resolves to a variable of sort `List{Nat}` and the
    /// equation fires.
    #[test]
    fn structured_colon_variable_parses() {
        assert_program_results(
            module_fixture!("correctness-colon-var-structured.maude"),
            &[e("List{Nat}", "c(0, nil)", 1), e("List{Nat}", "hd(nil)", 0)],
        );
    }

    /// A membership over a **structured** sort in a parameterized module (`mb cons(H, T) : NeList{E}`):
    /// both the inline-typed lhs and the structured target sort instantiate (`E ↦ ToN`), so `cons(0, nil)`
    /// has least sort `NeList{ToN}`, exercising structured membership and multi-token sort resolution.
    #[test]
    fn instantiated_membership_rewrites_sort() {
        assert_program_results(
            module_fixture!("instantiation-membership.maude"),
            &[
                e("NeList{ToN}", "cons(0, nil)", 1),
                e("NeList{ToN}", "cons(0, cons(s(0), nil))", 2),
                e("Nat", "s(0)", 2),
            ],
        );
    }

    /// A parameterized `SET{X}` with an associative-commutative union (`id: empty`) instantiated by `ToN`:
    /// a theory operator and AC matching inside a parameterized module, with duplicate singletons collapsing
    /// via the idempotence equation.
    #[test]
    fn instantiated_set_supports_ac_matching() {
        assert_program_results(
            module_fixture!("instantiation-set-ac.maude"),
            &[
                e("NeSet{ToN}", "sing(0), sing(s(0))", 1),
                e("NeSet{ToN}", "sing(0)", 2),
            ],
        );
    }

    /// A two-parameter `MAP{K, V}` instantiated by two distinct views (`ToN`, `ToS`): each parameter binds
    /// independently and the structured sorts use both arguments (`Map{ToN,ToS}`).
    #[test]
    fn multiparameter_instantiation_binds_independently() {
        assert_program_results(
            module_fixture!("instantiation-map.maude"),
            &[
                e("Nat", "0", 1),
                e("Map{ToN,ToS}", "put(0 |-> a, put(s(0) |-> b, mt))", 0),
            ],
        );
    }

    /// A parameterized module `protecting`s the same module its instantiating view targets — the
    /// shared module is merged exactly once (the flatten visited-set), so a membership it carries is not
    /// double-counted: each command completes in three rewrites.
    #[test]
    fn shared_import_is_merged_once() {
        assert_program_results(
            module_fixture!("param-shared-import.maude"),
            &[e("NzN", "s(s(z))", 3), e("NzN", "s(s(s(z)))", 3)],
        );
    }

    /// View operator maps: `ToFL` maps `op zero to term f0` (op→term) and `op wrap to box`
    /// (op→op); at instantiation both are substituted into `ARR`'s statements, so `d0(mk) = zero = f0` and
    /// `d1(mk) = wrap(zero) = box(f0)`.
    #[test]
    fn view_operator_maps_rewrite_statements() {
        assert_program_results(
            module_fixture!("param-view-opmap.maude"),
            &[e("F", "f0", 1), e("F", "box(f0)", 1)],
        );
    }

    /// A parameter theory `ORD` that `protecting`s a module `B` (sort `Bool`) and `including`s
    /// `TRIV` (sort `Elt`). The parameter copy qualifies only the theory-declared `Elt` (→ `X$Elt`) and
    /// keeps the module-declared `Bool`, so `USE-ORD`'s `-> Bool` resolves; instantiation `USE-ORD{ToNN}`
    /// maps `Elt ↦ N`, `cmp ↦ le`, so `check(w(n0),w(n0)) = tt`.
    #[test]
    fn parameter_theory_qualifies_only_own_sorts() {
        assert_program_results(
            module_fixture!("param-theory-module-sorts.maude"),
            &[e("Bool", "tt", 2)],
        );
    }

    #[test]
    fn signature_disambiguated_view_maps_select_overload() {
        assert_program_results(
            module_fixture!("audit/A4g-view-specific-map.maude"),
            &[e("X", "x1", 2), e("Y", "y1", 2)],
        );
    }

    #[test]
    fn transformed_imports_in_parameter_theories_flatten() {
        assert_program_results(
            module_fixture!("audit/A4h-theory-transformed-imports.maude"),
            &[
                e("Truth", "yes", 2),
                e("BoxI{A4H-ToN-I}", "boxi(zi)", 2),
                e("TruthM", "answerM", 2),
            ],
        );
    }

    /// Cross-kind ad-hoc overloads with the same name and arity are distinct symbols. Argument kind
    /// selects the declaration, so `f : A -> B`, `f : B -> C` gives `f(f(a)) : C`.
    #[test]
    fn cross_kind_overload_selects_argument_kind() {
        assert_program_results(
            "fmod CK is\n\
               sorts A B C .\n\
               op a : -> A [ctor] .\n\
               op f : A -> B [ctor] .\n\
               op f : B -> C [ctor] .\n\
               op g : C -> A .\n\
               eq g(f(f(a))) = a .\n\
             endfm\n\
             red f(a) .\n\
             red f(f(a)) .\n\
             red g(f(f(a))) .\n",
            &[e("B", "f(a)", 0), e("C", "f(f(a))", 0), e("A", "a", 1)],
        );
    }

    /// An imported statement is built in its home grammar first. When that build ends in a statement
    /// boundary rejection (bare-variable lhs, unbound rhs variable), the verdict is final: a retry in the
    /// importer's flattened grammar would read the importer's constant `X` into the home variable `X` and
    /// silently install `eq X = c`, `mb X : T`, and `eq f(a) = X` on that constant.
    #[test]
    fn imported_statement_rejections_ignore_importer_shadowing() {
        let src = "fmod SHADOW-HOME is\n\
                     sorts S T .\n\
                     subsort T < S .\n\
                     ops a c : -> S .\n\
                     op f : S -> S .\n\
                     var X : S .\n\
                     eq X = c .\n\
                     mb X : T .\n\
                     eq f(a) = X .\n\
                   endfm\n\
                   fmod SHADOW-USE is\n\
                     protecting SHADOW-HOME .\n\
                     op X : -> S .\n\
                   endfm\n\
                   red X .\n\
                   red f(a) .\n";
        assert_program_results(src, &[e("S", "X", 0), e("S", "f(a)", 0)]);

        let program = load_program(src).expect("load shadowing importer");
        let home = &program.modules[program.module_index["SHADOW-HOME"]];
        let importer = &program.modules[program.module_index["SHADOW-USE"]];
        let messages: Vec<_> = home
            .diagnostics
            .iter()
            .map(|diagnostic| diagnostic.message.as_str())
            .collect();
        assert_eq!(
            messages,
            [
                "dropped equation: equation left-hand side is a variable",
                "dropped membership: membership left-hand side is a variable",
                "dropped equation: unbound variable in equation right-hand side or condition",
            ]
        );
        // The importer repeats the home verdicts verbatim, so a Session reports each statement once.
        assert_eq!(importer.diagnostics, home.diagnostics);
        assert!(importer.built.eq_traces.is_empty() && importer.built.mb_traces.is_empty());
    }

    /// A plain-imported equation is reparsed in its home grammar, where its right side `none` is a
    /// constant overloaded across two kinds. The right side is parsed in the left side's home kind, so the
    /// statement keeps its home variable `X : B` when the importer declares `X` at an unrelated sort, at a
    /// subsort of `B`, or after merging the two kinds.
    #[test]
    fn imported_overloaded_constant_rhs_keeps_home_variables() {
        assert_program_results(
            "fmod OVL-HOME is\n\
               sorts A B .\n\
               op none : -> A .\n\
               op none : -> B .\n\
               op b : -> B .\n\
               op get : B -> A .\n\
               var X : B .\n\
               eq get(X) = none .\n\
             endfm\n\
             fmod OVL-UNRELATED is\n\
               protecting OVL-HOME .\n\
               sort C .\n\
               var X : C .\n\
             endfm\n\
             red get(b) .\n\
             fmod OVL-SUBSORT is\n\
               protecting OVL-HOME .\n\
               sort C .\n\
               subsort C < B .\n\
               var X : C .\n\
             endfm\n\
             red get(b) .\n\
             fmod OVL-MERGED is\n\
               protecting OVL-HOME .\n\
               subsort A < B .\n\
               sort C .\n\
               var X : C .\n\
             endfm\n\
             red get(b) .\n",
            &[
                e("A", "(none).A", 1),
                e("A", "(none).A", 1),
                e("A", "(none).A", 1),
            ],
        );
    }

    /// A view sort map targeting a nonexistent sort fails to load with a precise source/target diagnostic.
    #[test]
    fn bad_view_rejected_by_load() {
        let src = "fth TRIV is sort Elt . endfth\n\
                   fmod NUM is sort N . endfm\n\
                   view Bad from TRIV to NUM is sort Elt to NoSuch . endv\n";
        let err = match load_program(src) {
            Err(e) => e,
            Ok(_) => panic!("expected the bad view to be rejected"),
        };
        assert!(
            err.contains("failed to find sort NoSuch in NUM"),
            "got: {err}"
        );
    }

    #[test]
    fn strategy_home_grammar_actions_use_destination_identities() {
        use tnk_frontend::grammar::Action;

        let program = load_program(
            "fmod STRAT-HOME-SHIFT is
               sort Q .
               ops q0 q1 q2 : -> Q .
             endfm
             smod STRAT-HOME-DONOR is
               sort S .
               op a : -> S .
               op h : S -> S .
               var X : S .
               strat home : S @ S .
               sd home(X) := match h(X) .
             endsm
             smod STRAT-HOME-USE is
               protecting STRAT-HOME-SHIFT .
               protecting STRAT-HOME-DONOR .
             endsm",
        )
        .expect("load homed strategy modules");
        let donor = &program.modules[program.module_index["STRAT-HOME-DONOR"]];
        let importer = &program.modules[program.module_index["STRAT-HOME-USE"]];
        let mapped = importer
            .strategy_grammars
            .get("STRAT-HOME-DONOR")
            .expect("remapped donor grammar");

        let donor_h = donor
            .grammar
            .prods
            .iter()
            .find_map(|production| match production.action {
                Action::MakeTerm(symbol) if donor.built.engine.symbol(symbol).name() == "h" => {
                    Some(symbol)
                }
                _ => None,
            })
            .expect("donor h action");
        let imported_h = mapped
            .prods
            .iter()
            .find_map(|production| match production.action {
                Action::MakeTerm(symbol) if importer.built.engine.symbol(symbol).name() == "h" => {
                    Some(symbol)
                }
                _ => None,
            })
            .expect("destination h action");
        assert_ne!(
            donor_h, imported_h,
            "the preceding import shifts destination symbol identities"
        );
        assert_eq!(importer.built.engine.symbol(imported_h).name(), "h");

        let donor_variable_sort = donor
            .grammar
            .prods
            .iter()
            .find_map(|production| match production.action {
                Action::MakeVariable(sort) if donor.built.engine.sorts().name(sort) == "S" => {
                    Some(sort)
                }
                _ => None,
            })
            .expect("donor S variable action");
        let imported_variable_sort = mapped
            .prods
            .iter()
            .find_map(|production| match production.action {
                Action::MakeVariable(sort) if importer.built.engine.sorts().name(sort) == "S" => {
                    Some(sort)
                }
                _ => None,
            })
            .expect("destination S variable action");
        assert_ne!(
            donor_variable_sort, imported_variable_sort,
            "home variable actions are re-pointed to the destination sort table"
        );
        assert_eq!(
            importer.built.engine.sorts().name(imported_variable_sort),
            "S"
        );
    }

    /// `vars W, X : S .` declares only `W` and `X` (§5.2). A declared `,` was inlined as a variable into
    /// every argument separator of composed statements: the instantiated membership and conditional
    /// equation (`PM{VN}`) and the importer equation whose `,` collided with an imported one at another
    /// sort (`UPPER` over `LOWER`) were dropped.
    #[test]
    fn comma_separated_var_list_keeps_composed_statements() {
        assert_program_results(
            "fth TRIV2 is sort Item . endfth\n\
             fmod PM{P :: TRIV2} is\n\
               sorts Same{P} Pair{P} . subsort Same{P} < Pair{P} .\n\
               op pair : P$Item P$Item -> Pair{P} .\n\
               op pick : P$Item P$Item -> P$Item .\n\
               vars W, X : P$Item .\n\
               mb pair(W, W) : Same{P} .\n\
               ceq pick(W, X) = X if pair(W, X) : Same{P} .\n\
             endfm\n\
             fmod NUMS is sort Num . ops n1 n2 : -> Num . endfm\n\
             view VN from TRIV2 to NUMS is sort Item to Num . endv\n\
             fmod USE is inc PM{VN} . endfm\n\
             red pair(n1, n1) .\n\
             red pick(n2, n2) .\n\
             fmod LOWER is sort S . ops s1 s2 : -> S . op f : S S -> S . vars A, B : S .\n\
               eq f(A, B) = A .\n\
             endfm\n\
             fmod UPPER is inc LOWER . sort T . ops t1 t2 : -> T . op g : T T -> T . vars C, D : T .\n\
               eq g(C, D) = D .\n\
             endfm\n\
             red g(t1, t2) .\n",
            &[
                e("Same{VN}", "pair(n1, n1)", 1),
                e("Num", "n2", 2),
                e("T", "t2", 1),
            ],
        );
    }

    /// A view with a comma-separated `vars` list reads the mixfix source `{ L , R }` as the theory
    /// operator `{_,_}` applied to `L` and `R`. A declared `,` made it the undefined source `{___}`.
    #[test]
    fn view_comma_var_list_maps_mixfix_comma_source() {
        assert_program_results(
            "fth CPL is sort E . op {_,_} : E E -> E . endfth\n\
             fmod TGT is sort D . ops d1 d2 : -> D . op tw : D D -> D . endfm\n\
             view VW from CPL to TGT is\n\
               sort E to D .\n\
               vars L, R : E .\n\
               op { L , R } to term tw(R, L) .\n\
             endv\n\
             fmod BOTH{P :: CPL} is op both : P$E P$E -> P$E . vars M N : P$E .\n\
               eq both(M, N) = {M, N} .\n\
             endfm\n\
             fmod USE is inc BOTH{VW} . endfm\n\
             red both(d1, d2) .\n",
            &[e("D", "tw(d2, d1)", 1)],
        );
    }

    /// A parameter constant that the view leaves unmapped maps by identity (`P$e` to `e`), also after a
    /// mixfix map has reconstructed the statement. A quoted constant `(e)` is the parameter constant
    /// `Q$e` in the parameter copy and in the instance. These equations used to be dropped (`no parse at
    /// token … (P$e)`). An explicit map of a quoted ordinary theory operator `(c)` still applies.
    #[test]
    fn unmapped_parameter_constant_maps_by_identity() {
        assert_program_results(
            "fth PT is sort S . op e : -> S [pconst] . op _+_ : S S -> S . endfth\n\
             fmod USEP{P :: PT} is\n\
               op w : P$S -> P$S .\n\
               eq w(P$e) = P$e + P$e .\n\
             endfm\n\
             fmod TGT is sort T . ops e k : -> T . op _*_ : T T -> T . endfm\n\
             view VI from PT to TGT is sort S to T . op _+_ to _*_ . endv\n\
             fmod INST-I is inc USEP{VI} . endfm\n\
             red w(e) .\n\
             red w(k) .\n\
             fth QT is sort S . op (e) : -> S [pconst] . endfth\n\
             fmod USEQ{Q :: QT} is op v : Q$S -> Q$S . eq v(Q$e) = Q$e . endfm\n\
             red v(Q$e) .\n\
             view VQ from QT to TGT is sort S to T . endv\n\
             fmod INST-Q is inc USEQ{VQ} . endfm\n\
             red v(e) .\n\
             fth QC is sort Elt . op (c) : -> Elt . op k : Elt -> Elt . endfth\n\
             fmod MQC{X :: QC} is op f : X$Elt -> X$Elt . eq f(c) = k(c) . endfm\n\
             fmod TQC is sort N . ops d e : -> N . op g : N -> N . endfm\n\
             view VQC from QC to TQC is sort Elt to N . op c to d . op k to g . endv\n\
             fmod USEQC is inc MQC{VQC} . endfm\n\
             red f(d) .\n",
            &[
                e("T", "e * e", 1),
                e("T", "w(k)", 0),
                e("Q$S", "Q$e", 1),
                e("T", "e", 1),
                e("N", "g(d)", 1),
            ],
        );
    }

    /// Passing an enclosing parameter re-qualifies the parameter constants like the parameter sorts
    /// (`X$a` to `Y$a`): for an enclosing theory that includes the bound theory, for crosswise parameters,
    /// in an identity attribute, and in the target instance `M{W}` of a parameterized view. A constant the
    /// module declares itself (`X$d`) keeps its name. The statements used to be dropped (`no parse at
    /// token … (X$a)`) and the identity rejected the module. Grounding the enclosing module still maps the
    /// constant through the view.
    #[test]
    fn by_parameter_instantiation_requalifies_parameter_constants() {
        assert_program_results(
            "fth T is sort Foo . op a : -> Foo [pconst] . endfth\n\
             fmod BAR{X :: T} is\n\
               op X$d : -> X$Foo .\n\
               op f : X$Foo -> X$Foo .\n\
               eq f(X$a) = X$d .\n\
             endfm\n\
             fmod BAR2{Y :: T} is\n\
               inc BAR{Y} .\n\
               op g : Y$Foo -> Y$Foo .\n\
               eq g(Y$a) = f(Y$a) .\n\
             endfm\n\
             red g(Y$a) .\n\
             fmod BAZ is sort Baz . op z : -> Baz . endfm\n\
             view VB from T to BAZ is sort Foo to Baz . op a to z . endv\n\
             fmod GROUND is inc BAR2{VB} . endfm\n\
             red g(z) .\n\
             fth T3 is inc T . op extra : -> Foo . endfth\n\
             fmod BAR3{Z :: T3} is inc BAR{Z} . endfm\n\
             red f(Z$a) .\n\
             fmod PAIR{X1 :: T, X2 :: T} is\n\
               op p : X1$Foo X2$Foo -> X1$Foo .\n\
               eq p(X1$a, X2$a) = X1$a .\n\
             endfm\n\
             fmod CROSS{A :: T, B :: T} is inc PAIR{B, A} . endfm\n\
             red p(B$a, A$a) .\n\
             fmod MON{X :: T} is\n\
               op _+_ : X$Foo X$Foo -> X$Foo [assoc id: X$a] .\n\
               op q : X$Foo -> X$Foo .\n\
               var E : X$Foo .\n\
               eq q(E) = E + X$a .\n\
             endfm\n\
             fmod MON2{W :: T} is inc MON{W} . op w : -> W$Foo . endfm\n\
             red q(w) .\n\
             fth T2 is sort Bar . endfth\n\
             fmod M{X :: T} is\n\
               sort Baz{X} .\n\
               op h : X$Foo -> X$Foo .\n\
               op k : X$Foo -> X$Foo .\n\
               eq h(X$a) = k(X$a) .\n\
             endfm\n\
             view V{Y :: T} from T2 to M{Y} is sort Bar to Baz{Y} . endv\n\
             fmod M2{Z :: T2} is op n : Z$Bar -> Z$Bar . endfm\n\
             fmod TEST{W :: T} is inc M2{V{W}} . endfm\n\
             red h(W$a) .\n",
            &[
                e("Y$Foo", "X$d", 2),
                e("Baz", "X$d", 2),
                e("Z$Foo", "X$d", 1),
                e("B$Foo", "B$a", 1),
                e("W$Foo", "w", 1),
                e("W$Foo", "k(W$a)", 1),
            ],
        );
    }

    /// A structured operator name that the parameter theory declares (`c{X}`) names that theory operator,
    /// so instantiation keeps it, by parameter and under a view's identity map, while a structured
    /// constant the module declares itself is still instantiated (`d{X}` to `d{Y}`, `d{VI}`, `d{VA}`, also
    /// when a view's image is spelled `d{X}`). The statements used to respell the theory operator (`c{Y}`,
    /// `c{VI}`) and were dropped.
    #[test]
    fn theory_structured_operator_keeps_its_name() {
        assert_program_results(
            "fth T is sort Elt . op c{X} : -> Elt . endfth\n\
             fmod FOO{X :: T} is\n\
               sort Box{X} .\n\
               op d{X} : -> Box{X} .\n\
               op f : X$Elt -> X$Elt .\n\
               op g : X$Elt -> X$Elt .\n\
               op m : Box{X} -> X$Elt .\n\
               eq f(c{X}) = g(c{X}) .\n\
               eq m(d{X}) = c{X} .\n\
             endfm\n\
             fmod BAR{Y :: T} is inc FOO{Y} . endfm\n\
             red f(c{X}) .\n\
             red m(d{Y}) .\n\
             fmod TGT is sort N . op c{X} : -> N . endfm\n\
             view VI from T to TGT is sort Elt to N . endv\n\
             fmod USEI is inc FOO{VI} . endfm\n\
             red f(c{X}) .\n\
             red m(d{VI}) .\n\
             fth TA is sort Elt . op a : -> Elt . endfth\n\
             fmod OWN{X :: TA} is\n\
               sort Box{X} .\n\
               op d{X} : -> Box{X} .\n\
               op m : Box{X} -> X$Elt .\n\
               eq m(d{X}) = a .\n\
             endfm\n\
             fmod TD is sort N2 . op d{X} : -> N2 . endfm\n\
             view VA from TA to TD is sort Elt to N2 . op a to d{X} . endv\n\
             fmod USEA is inc OWN{VA} . endfm\n\
             red m(d{VA}) .\n",
            &[
                e("Y$Elt", "g(c{X})", 1),
                e("Y$Elt", "c{X}", 1),
                e("N", "g(c{X})", 1),
                e("N", "c{X}", 1),
                e("N2", "d{X}", 1),
            ],
        );
    }
}
