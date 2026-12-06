//! Transition-level host effects (`HostEffectSymbol`), unfrozen spine ticket stamping,
//! ticket resolution, and cooperative execution step budgets.

use crate::dag::DagId;
use crate::engine::Engine;
use crate::host::{ReducerFault, is_valid_host_key};
use crate::sort::KindId;
use crate::symbol::SymbolId;
use std::collections::HashMap;
use std::error::Error;
use std::fmt;
use std::hash::Hash;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// A validated, canonical host-effect registry key.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HostEffectKey(Arc<str>);

impl HostEffectKey {
    /// Parse a canonical dot-separated key using the same segment grammar as [`HostFunctionKey`](crate::host::HostFunctionKey).
    pub fn parse(value: impl AsRef<str>) -> Result<Self, HostEffectRegistrationError> {
        let value = value.as_ref();
        if !is_valid_host_key(value) {
            return Err(HostEffectRegistrationError::InvalidKey(value.to_string()));
        }
        Ok(Self(Arc::from(value)))
    }

    /// Return the canonical key text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for HostEffectKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("HostEffectKey")
            .field(&self.as_str())
            .finish()
    }
}

impl fmt::Display for HostEffectKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Dense zero-based identity of an effect within one [`HostEffectCatalog`], suitable for bitset indexing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HostEffectId(u32);

impl HostEffectId {
    /// Zero-based dense index within the owning catalog.
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }

    /// Raw `u32` identifier.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// Dense identity of a resolved host-effect binding within one built `Signature`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HostEffectBindingId(u32);

impl HostEffectBindingId {
    pub(crate) fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("host effect binding table exceeded u32"))
    }

    #[inline]
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// Catalog construction failure for host effects.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HostEffectRegistrationError {
    InvalidKey(String),
    DuplicateKey(HostEffectKey),
}

impl fmt::Display for HostEffectRegistrationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidKey(key) => write!(f, "invalid host-effect key `{key}`"),
            Self::DuplicateKey(key) => write!(f, "duplicate host-effect key `{key}`"),
        }
    }
}

impl Error for HostEffectRegistrationError {}

/// Immutable registration metadata for a transition-level host effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostEffectDescriptor {
    arity: usize,
}

impl HostEffectDescriptor {
    /// Create a descriptor expecting exact declaration arity `arity`.
    pub fn new(arity: usize) -> Self {
        Self { arity }
    }

    pub fn arity(&self) -> usize {
        self.arity
    }
}

struct HostEffectEntry {
    key: HostEffectKey,
    descriptor: HostEffectDescriptor,
}

#[derive(Default)]
struct HostEffectCatalogInner {
    entries: Vec<HostEffectEntry>,
    by_key: HashMap<HostEffectKey, HostEffectId>,
}

/// Immutable, domain-agnostic catalog of transition-level host effects.
#[derive(Clone, Default)]
pub struct HostEffectCatalog(Arc<HostEffectCatalogInner>);

impl fmt::Debug for HostEffectCatalog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostEffectCatalog")
            .field("keys", &self.0.by_key.keys().collect::<Vec<_>>())
            .finish()
    }
}

impl HostEffectCatalog {
    /// Begin assembling an immutable host-effect catalog.
    pub fn builder() -> HostEffectCatalogBuilder {
        HostEffectCatalogBuilder::default()
    }

    pub fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.entries.len()
    }

    pub fn contains(&self, key: &str) -> bool {
        HostEffectKey::parse(key)
            .ok()
            .is_some_and(|key| self.0.by_key.contains_key(&key))
    }

    pub fn id_for(&self, key: &str) -> Option<HostEffectId> {
        let key = HostEffectKey::parse(key).ok()?;
        self.resolve(&key)
    }

    pub fn descriptor_for(&self, key: &HostEffectKey) -> Option<&HostEffectDescriptor> {
        self.resolve(key).map(|id| self.descriptor(id))
    }

    pub fn resolve(&self, key: &HostEffectKey) -> Option<HostEffectId> {
        self.0.by_key.get(key).copied()
    }

    pub fn key(&self, id: HostEffectId) -> &HostEffectKey {
        &self.0.entries[id.index()].key
    }

    pub fn descriptor(&self, id: HostEffectId) -> &HostEffectDescriptor {
        &self.0.entries[id.index()].descriptor
    }
}

/// One-shot builder for [`HostEffectCatalog`].
#[derive(Default)]
pub struct HostEffectCatalogBuilder {
    entries: Vec<HostEffectEntry>,
    by_key: HashMap<HostEffectKey, HostEffectId>,
}

impl HostEffectCatalogBuilder {
    /// Register one transition-level effect key and descriptor.
    pub fn register(
        mut self,
        key: &str,
        descriptor: HostEffectDescriptor,
    ) -> Result<Self, HostEffectRegistrationError> {
        let _ = self.insert(key, descriptor)?;
        Ok(self)
    }

    /// Register an effect and also return its assigned dense [`HostEffectId`].
    pub fn insert(
        &mut self,
        key: &str,
        descriptor: HostEffectDescriptor,
    ) -> Result<HostEffectId, HostEffectRegistrationError> {
        let key = HostEffectKey::parse(key)?;
        if self.by_key.contains_key(&key) {
            return Err(HostEffectRegistrationError::DuplicateKey(key));
        }
        let id = HostEffectId(
            u32::try_from(self.entries.len()).expect("host effect catalog exceeded u32"),
        );
        self.by_key.insert(key.clone(), id);
        self.entries.push(HostEffectEntry { key, descriptor });
        Ok(id)
    }

    /// Seal registrations into an immutable catalog.
    pub fn build(self) -> HostEffectCatalog {
        HostEffectCatalog(Arc::new(HostEffectCatalogInner {
            entries: self.entries,
            by_key: self.by_key,
        }))
    }
}

/// Host-effect attachment error while binding a signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HostEffectBindingError {
    InvalidKey(String),
    MissingCapability(HostEffectKey),
    SignatureSealed,
    DuplicateBinding,
    InvalidOperator(String),
}

impl fmt::Display for HostEffectBindingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidKey(message) | Self::InvalidOperator(message) => f.write_str(message),
            Self::MissingCapability(key) => write!(f, "missing host-effect capability `{key}`"),
            Self::SignatureSealed => {
                f.write_str("host bindings are sealed after semantic execution begins")
            }
            Self::DuplicateBinding => f.write_str("operator already has a host-effect binding"),
        }
    }
}

impl Error for HostEffectBindingError {}

#[derive(Debug, Clone)]
pub(crate) struct ResolvedHostEffectBinding {
    pub effect_id: HostEffectId,
}

/// How ticket IDs (child 0 of `<ticket #id, originalCall>`) are encoded as `tnk` DAG nodes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TicketIdCodec {
    /// Compact Peano/iter `Nat`: `zero` for 0, `s^id(zero)` (`NodeTerm::S`) for `id > 0`.
    Nat { zero: SymbolId, succ: SymbolId },
    /// Atomic `NaValue::Str` decimal digits (for signatures without `NAT`).
    String(SymbolId),
}

/// Identifies the `<ticket #id, originalCall>` wrapper operator(s) and ID encoding for a signature.
#[derive(Debug, Clone)]
pub struct TicketSchema {
    ticket_by_kind: HashMap<KindId, SymbolId>,
    default_ticket: Option<SymbolId>,
    id_codec: TicketIdCodec,
}

impl TicketSchema {
    /// Construct a schema using a single `<ticket #id, originalCall>` symbol of arity 2.
    pub fn new(ticket_symbol: SymbolId, id_codec: TicketIdCodec) -> Self {
        Self {
            ticket_by_kind: HashMap::new(),
            default_ticket: Some(ticket_symbol),
            id_codec,
        }
    }

    /// Construct a schema mapping per-kind ticket wrapper symbols (e.g. from `[poly (2 0)]`).
    pub fn per_kind(
        ticket_by_kind: HashMap<KindId, SymbolId>,
        default_ticket: Option<SymbolId>,
        id_codec: TicketIdCodec,
    ) -> Self {
        Self {
            ticket_by_kind,
            default_ticket,
            id_codec,
        }
    }

    #[inline]
    pub fn is_ticket_symbol(&self, symbol: SymbolId) -> bool {
        self.default_ticket == Some(symbol)
            || self.ticket_by_kind.values().any(|&sym| sym == symbol)
    }

    #[inline]
    pub fn ticket_symbol_for_kind(&self, kind: KindId) -> Option<SymbolId> {
        self.ticket_by_kind
            .get(&kind)
            .copied()
            .or(self.default_ticket)
    }

    #[inline]
    pub fn id_codec(&self) -> TicketIdCodec {
        self.id_codec
    }
}

/// Action returned by [`HostEffectVisitor::visit_effect`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EffectDecision {
    /// Stamp the call as `<ticket #id, originalCall>` once its unfrozen arguments are ticket-free.
    Stamp,
    /// Leave this effect call unstamped and inert in the DAG.
    Skip,
    /// Rewrite this call directly to a caller-built fault DAG (e.g. `OutOfScope`).
    Replace(DagId),
}

/// Caller scope-tracking and permission-checking callback for [`Engine::stamp_host_effects`].
pub trait HostEffectVisitor {
    /// Copyable, hashable scope token (e.g., an allowed-tools bitset plus `atomic` flag).
    type Scope: Copy + Eq + Hash;

    /// Compute the scope for `node`'s unfrozen children before traversing them.
    fn enter_scope(
        &mut self,
        _engine: &Engine,
        _node: DagId,
        _symbol: SymbolId,
        current: Self::Scope,
    ) -> Self::Scope {
        current
    }

    /// Optionally refine the scope for a specific unfrozen argument `arg_index` of `parent`.
    fn child_scope(
        &mut self,
        _engine: &Engine,
        _parent: DagId,
        _parent_symbol: SymbolId,
        _arg_index: usize,
        node_scope: Self::Scope,
    ) -> Self::Scope {
        node_scope
    }

    /// Decide whether an exposed `HostEffectSymbol` call in `scope` should be stamped, skipped, or
    /// replaced with a fault DAG.
    fn visit_effect(
        &mut self,
        engine: &mut Engine,
        call: DagId,
        symbol: SymbolId,
        effect_id: HostEffectId,
        key: &HostEffectKey,
        scope: Self::Scope,
    ) -> EffectDecision;
}

/// Metadata for a newly stamped `<ticket #id, originalCall>` occurrence.
#[derive(Debug, Clone)]
pub struct MintedTicket {
    pub id: u64,
    pub effect_id: HostEffectId,
    pub key: HostEffectKey,
    pub symbol: SymbolId,
    pub call: DagId,
    pub ticket: DagId,
}

/// Result of one [`Engine::stamp_host_effects`] pass.
#[derive(Debug, Clone)]
pub struct StampReport {
    pub root: DagId,
    pub minted: Vec<MintedTicket>,
}

/// Cooperative step, state-space, and cancellation budget checked at amortized safe points in `tnk-core`.
#[derive(Debug, Clone)]
pub struct StepBudget {
    limit: Option<u64>,
    used: u64,
    max_states: Option<usize>,
    cancel: Option<Arc<AtomicBool>>,
}

impl StepBudget {
    /// Create a budget with an optional maximum step count.
    pub fn new(limit: Option<u64>) -> Self {
        Self {
            limit,
            used: 0,
            max_states: None,
            cancel: None,
        }
    }

    /// Cap the number of reachable system states materialized during LTL model checking.
    pub fn with_max_states(mut self, max_states: usize) -> Self {
        self.max_states = Some(max_states);
        self
    }

    /// Attach a cooperative cancellation flag checked alongside step counts.
    pub fn with_cancel(mut self, cancel: Arc<AtomicBool>) -> Self {
        self.cancel = Some(cancel);
        self
    }

    pub fn limit(&self) -> Option<u64> {
        self.limit
    }

    pub fn max_states(&self) -> Option<usize> {
        self.max_states
    }

    pub fn used(&self) -> u64 {
        self.used
    }

    pub fn remaining(&self) -> Option<u64> {
        self.limit.map(|limit| limit.saturating_sub(self.used))
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancel
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
    }

    pub fn reset(&mut self) {
        self.used = 0;
    }

    /// Charge `steps` against this budget, failing cleanly on exhaustion or cancellation.
    #[inline]
    pub(crate) fn charge(&mut self, steps: u64) -> Result<(), ReducerFault> {
        if self.is_cancelled() {
            return Err(ReducerFault::cancelled());
        }
        self.used = self.used.saturating_add(steps);
        if let Some(limit) = self.limit
            && self.used > limit
        {
            return Err(ReducerFault::step_budget_exceeded(self.used, Some(limit)));
        }
        Ok(())
    }

    /// Determine the next amortized countdown stride for tight reduction loops.
    #[inline]
    pub(crate) fn next_stride(&self, default_stride: u32) -> u32 {
        match self.limit {
            Some(limit) => {
                let rem = limit.saturating_sub(self.used);
                // Always allow at least 1 step so the next boundary check trips deterministically.
                (rem.min(u64::from(default_stride)) as u32).max(1)
            }
            None => default_stride,
        }
    }
}
