/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header

/-!
# TS 29.244 PFCP node-related procedures

Computable state machines and invariants for PFCP node-related procedures:
association setup/update/release gating, heartbeat and recovery timestamps
(clause 6.2.2), load control (clause 6.2.3), overload control with validity
timers, Loss throttling and message prioritization (clause 6.2.4), and PFD
management (clause 6.2.5). Reuses `Header` framing types from
`FiveGLean.TS29244.Header`.
-/

namespace FiveGLean.TS29244

open FiveGLean.Spec

/-! ## Association-list helpers -/

/-- Lookup the first entry matching `k` in an association list. -/
def assocLookup {K V : Type} [BEq K] (m : List (K × V)) (k : K) : Option V :=
  match m with
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocLookup rest k

/-- Insert or replace the entry for `k` in an association list. -/
def assocSet {K V : Type} [BEq K] (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest => if k == k' then (k, v) :: rest else (k', v') :: assocSet rest k v

/-- Remove the first entry matching `k` in an association list. -/
def assocErase {K V : Type} [BEq K] (m : List (K × V)) (k : K) : List (K × V) :=
  match m with
  | [] => []
  | (k', v') :: rest => if k == k' then rest else (k', v') :: assocErase rest k

theorem assocLookup_set_self {K V : Type} [BEq K] [LawfulBEq K]
    (m : List (K × V)) (k : K) (v : V) :
    assocLookup (assocSet m k v) k = some v := by
  induction m with
  | nil => simp [assocSet, assocLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k = k'
    · subst h; simp [assocSet, assocLookup]
    · have hne : (k == k') = false := beq_eq_false_iff_ne.mpr h
      simp [assocSet, assocLookup, hne, ih]

theorem assocLookup_set_ne {K V : Type} [BEq K] [LawfulBEq K]
    (m : List (K × V)) {k1 k2 : K} (v : V) (hne : k1 ≠ k2) :
    assocLookup (assocSet m k2 v) k1 = assocLookup m k1 := by
  induction m with
  | nil =>
    have hf : (k1 == k2) = false := beq_eq_false_iff_ne.mpr hne
    simp [assocSet, assocLookup, hf]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h2 : k2 = k'
    · subst h2
      have hf : (k1 == k2) = false := beq_eq_false_iff_ne.mpr hne
      simp [assocSet, assocLookup, hf]
    · have h2f : (k2 == k') = false := beq_eq_false_iff_ne.mpr h2
      by_cases h1 : k1 = k'
      · subst h1; simp [assocSet, assocLookup, h2f]
      · have h1f : (k1 == k') = false := beq_eq_false_iff_ne.mpr h1
        simp [assocSet, assocLookup, h2f, h1f, ih]

theorem assocLookup_erase_self_nodup {K V : Type} [BEq K] [LawfulBEq K]
    (m : List (K × V)) (k : K) (hnd : (m.map Prod.fst).Nodup) :
    assocLookup (assocErase m k) k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : k = k'
    · subst h
      simp only [assocErase, beq_self_eq_true, ↓reduceIte]
      clear ih
      induction tl with
      | nil => rfl
      | cons hd2 tl2 ih2 =>
        rcases hd2 with ⟨k2, v2⟩
        have hnd' := hnd
        simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists] at hnd'
        have hne : k ≠ k2 := fun heq => by
          subst heq
          exact hnd'.1 v2 (List.mem_cons_self ..)
        have hne_b : (k == k2) = false := beq_eq_false_iff_ne.mpr hne
        simp only [assocLookup, hne_b, Bool.false_eq_true, ↓reduceIte]
        apply ih2
        refine ⟨?_, (List.nodup_cons.mp hnd.2).2⟩
        intro hm
        exact hnd.1 (List.mem_cons_of_mem _ hm)
    · have hne : (k == k') = false := beq_eq_false_iff_ne.mpr h
      simp only [assocErase, assocLookup, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

/-! ## Common node identifiers, features, and configuration -/

/-- Node identifier (FQDN or IP address used for PFCP node-level signalling). -/
abbrev NodeId := String

/-- PFCP entity address (e.g. IP address of a specific PFCP entity within a node). -/
abbrev EntityAddr := String

/-- Application identifier used by PFD management. -/
abbrev AppId := String

/-- PFD identifier inside an Application ID's PFD set. -/
abbrev PfdId := String

/-- 32-bit style recovery timestamp counter (seconds since epoch). -/
abbrev RecoveryTimestamp := Nat

/-- Unsigned sequence number counter for PFCP, LCI, or OCI messages. -/
abbrev SeqNum := Nat

/-- Feature flags advertised by a UP function (including PFDM and PAPFD). -/
structure UpFeatures where
  /-- PFD Management feature flag (`PFDM`, clause 8.2.25). -/
  pfdm : Bool := false
  /-- Partial Acceptance of PFD Management feature flag (`PAPFD`). -/
  papfd : Bool := false
  /-- Load Control support flag. -/
  loadControl : Bool := false
  /-- Overload Control support flag. -/
  overloadControl : Bool := false
  deriving DecidableEq, Repr

/-- Feature flags advertised by a CP function (including PAPFD). -/
structure CpFeatures where
  /-- Partial Acceptance of PFD Management feature flag (`PAPFD`, clause 8.2.58). -/
  papfd : Bool := false
  /-- Load Control support flag. -/
  loadControl : Bool := false
  /-- Overload Control support flag. -/
  overloadControl : Bool := false
  deriving DecidableEq, Repr

/-- Independent activation configuration for load control, overload control,
and header message priority (operator policy). -/
structure NodeConfig where
  /-- Whether load control is supported and activated. -/
  loadControlEnabled : Bool := false
  /-- Whether overload control is supported and activated. -/
  overloadControlEnabled : Bool := false
  /-- Whether PFCP message priority in the header is set and used. -/
  useMessagePriority : Bool := false
  /-- Default message priority applied when an incoming Request lacks MP. -/
  defaultPriority : Nat := 8
  /-- Minimum metric change considered significant for advertising updates. -/
  metricChangeThreshold : Nat := 5
  deriving DecidableEq, Repr

/-- Peer support knowledge for future critical optional parameters in LCI/OCI,
learned via signalling or local configuration. -/
inductive PeerSupportSource where
  | signalling
  | configuration
  deriving DecidableEq, Repr

/-- Known peer capability tags for optional LCI/OCI extension parameters. -/
structure PeerSupport where
  /-- Extension parameter identifiers known to be supported by the peer. -/
  supportedCriticalParams : List Nat := []
  /-- How the support knowledge was obtained. -/
  source : PeerSupportSource := .configuration
  deriving DecidableEq, Repr

/-- Future extension parameter carried inside an LCI or OCI IE. -/
structure ExtParam where
  /-- Parameter identifier. -/
  paramId : Nat
  /-- Whether receiver support is critical to interpret the enclosing IE. -/
  critical : Bool
  /-- Opaque encoded parameter bytes. -/
  value : List UInt8 := []
  deriving DecidableEq, Repr

/-- Check whether the sender is permitted to include an optional extension
parameter towards a peer: non-critical parameters may always be sent;
critical parameters require confirmed peer support. -/
@[req "REQ-29244-6.2.3.3.1-008" "REQ-29244-6.2.4.3.1-007"]
def canSendExtParam (support : PeerSupport) (p : ExtParam) : Bool :=
  !p.critical || support.supportedCriticalParams.contains p.paramId

/-- Check whether all extension parameters in a list may be sent to a peer. -/
@[req "REQ-29244-6.2.3.3.1-008" "REQ-29244-6.2.4.3.1-007"]
def canSendExtParams (support : PeerSupport) (ps : List ExtParam) : Bool :=
  ps.all (canSendExtParam support)

/-- The extension parameters of an instance sent to a peer: a critical one only if the peer is
known to support it. -/
@[req "REQ-29244-6.2.3.3.1-009" "REQ-29244-6.2.4.3.1-008"]
def supportedExt (support : PeerSupport) (ps : List ExtParam) : List ExtParam :=
  ps.filter (canSendExtParam support)

theorem supportedExt_allowed (support : PeerSupport) (ps : List ExtParam) :
    canSendExtParams support (supportedExt support ps) = true :=
  List.all_eq_true.2 fun _ hp => (List.mem_filter.1 hp).2

theorem canSendExtParams_critical_requires_support (support : PeerSupport) (p : ExtParam)
    (hc : p.critical = true) (hok : canSendExtParam support p = true) :
    support.supportedCriticalParams.contains p.paramId = true := by
  simpa [canSendExtParam, hc] using hok

theorem canSendExtParam_noncritical_always (support : PeerSupport) (p : ExtParam)
    (hnc : p.critical = false) :
    canSendExtParam support p = true := by
  simp [canSendExtParam, hnc]

/-! ## PFCP inclusion policies (clauses 6.2.3.3.3 and 6.2.4.3.3) -/

/-- Sender policy governing when LCI or OCI IEs are piggybacked in PFCP messages. -/
inductive InclusionPolicy where
  /-- Include only when the current value has not yet been sent to the peer. -/
  | onChange
  /-- Include in every eligible PFCP message towards the peer. -/
  | everyMessage
  /-- Include during active ticks of a repeating `(onTicks, offTicks)` window. -/
  | periodic (onTicks offTicks : Nat)
  /-- Include only in messages whose PFCP message type is in `allowedTypes`. -/
  | messageSubset (allowedTypes : List Nat)
  /-- Combine two policies (both must permit inclusion). -/
  | combined (p1 p2 : InclusionPolicy)
  deriving DecidableEq, Repr

/-- Whether the value with sequence number `seq` has not already been provided to `peer`. -/
@[req "REQ-29244-6.2.3.3.3-003" "REQ-29244-6.2.4.3.3-003"]
def changedForPeer (provided : List (NodeId × SeqNum)) (peer : NodeId) (seq : SeqNum) : Bool :=
  assocLookup provided peer != some seq

/-- Evaluate whether an LCI or OCI IE should be piggybacked in an outgoing message. -/
@[req "REQ-29244-6.2.3.3.3-004" "REQ-29244-6.2.3.3.3-005" "REQ-29244-6.2.3.3.3-006"
  "REQ-29244-6.2.3.3.3-007"]
def shouldIncludeInfo (policy : InclusionPolicy) (changedForPeer : Bool)
    (tick msgType : Nat) : Bool :=
  match policy with
  | .onChange => changedForPeer
  | .everyMessage => true
  | .periodic onTicks offTicks =>
    let period := onTicks + offTicks
    if period == 0 then false else (tick % period) < onTicks
  | .messageSubset allowedTypes => allowedTypes.contains msgType
  | .combined p1 p2 =>
    shouldIncludeInfo p1 changedForPeer tick msgType &&
      shouldIncludeInfo p2 changedForPeer tick msgType

/-- The OCI IE may be sent in a subset of the applicable messages only. -/
@[req "REQ-29244-6.2.4.3.3-004" "REQ-29244-6.2.4.3.3-007"]
def includeOverloadInfoIn (msgTypes : List Nat) (msgType : Nat) : Bool :=
  shouldIncludeInfo (.messageSubset msgTypes) false 0 msgType

/-- On-change policy includes LCI/OCI iff the value has not yet been sent to the peer. -/
theorem shouldIncludeInfo_onChange (changed : Bool) (tick msgType : Nat) :
    shouldIncludeInfo .onChange changed tick msgType = changed := rfl

/-- Every-message policy includes LCI in every eligible message. -/
theorem shouldIncludeInfo_everyMessage (changed : Bool) (tick msgType : Nat) :
    shouldIncludeInfo .everyMessage changed tick msgType = true := rfl

/-- Periodic policy includes LCI/OCI during the first `onTicks` of each cycle. -/
theorem shouldIncludeInfo_periodic (onT offT tick msgType : Nat) (changed : Bool) :
    shouldIncludeInfo (.periodic onT offT) changed tick msgType =
      if onT + offT == 0 then false else decide (tick % (onT + offT) < onT) := rfl

/-- Combined policy applies the conjunction of two inclusion policies. -/
theorem shouldIncludeInfo_combined (p1 p2 : InclusionPolicy) (changed : Bool)
    (tick msgType : Nat) :
    shouldIncludeInfo (.combined p1 p2) changed tick msgType =
      (shouldIncludeInfo p1 changed tick msgType && shouldIncludeInfo p2 changed tick msgType) :=
  rfl

/-- Message-subset policy includes LCI/OCI only in listed PFCP message types. -/
theorem shouldIncludeInfo_messageSubset (allowed : List Nat) (changed : Bool)
    (tick msgType : Nat) :
    shouldIncludeInfo (.messageSubset allowed) changed tick msgType =
      allowed.contains msgType := rfl

/-- Check whether a metric change magnitude meets the sender's significance threshold
to avoid advertising tiny fluctuations. -/
def shouldAdvertiseMetricChange (threshold oldMetric newMetric : Nat) : Bool :=
  let diff := if oldMetric ≤ newMetric then newMetric - oldMetric else oldMetric - newMetric
  diff ≥ threshold

/-! ## Load Control Information (clause 6.2.3) -/

/-- Node-level Load Control Information (LCI) IE payload. -/
structure LoadControlInfo where
  /-- Load Control Sequence Number (always present in LCI). -/
  seqNum : SeqNum
  /-- Load Metric as a percentage in `[0, 100]` (always present in LCI). -/
  metric : Nat
  /-- Optional future extension parameters. -/
  extParams : List ExtParam := []
  deriving DecidableEq, Repr

/-- Well-formedness of a Load Metric (percentage in `[0, 100]`). -/
def LoadControlInfo.metricWf (lci : LoadControlInfo) : Prop :=
  lci.metric ≤ 100

/-- Decidable check for Load Metric range `[0, 100]`. -/
def LoadControlInfo.metricValid (lci : LoadControlInfo) : Bool :=
  lci.metric ≤ 100

/-- Compare the payload fields of two LCI instances, ignoring sequence number. -/
def LoadControlInfo.samePayload (a b : LoadControlInfo) : Bool :=
  a.metric == b.metric && a.extParams == b.extParams

/-- Compute the next LCSN, optionally deriving it from generation time. -/
@[req "REQ-29244-6.2.3.3.2.1-005"]
def nextLciSeq (prevSeq : SeqNum) (genTime : Option Nat) : SeqNum :=
  match genTime with
  | some t => if t > prevSeq then t else prevSeq + 1
  | none => prevSeq + 1

/-- Update the UP function's full node-level LCI state. Increments the Load
Control Sequence Number if and only if the LCI content changed. -/
@[req "REQ-29244-6.2.3.3.1-003" "REQ-29244-6.2.3.3.2.1-001" "REQ-29244-6.2.3.3.2.1-002"]
def publishLci (current : Option LoadControlInfo) (newMetric : Nat)
    (newExt : List ExtParam := []) (genTime : Option Nat := none) : LoadControlInfo :=
  let clamped := min newMetric 100
  match current with
  | none =>
    { seqNum := genTime.getD 1, metric := clamped, extParams := newExt }
  | some prev =>
    if prev.metric == clamped && prev.extParams == newExt then
      prev
    else
      { seqNum := nextLciSeq prev.seqNum genTime, metric := clamped, extParams := newExt }

/-- The sender refrains from advertising a change of the Load Metric below the threshold, 5
units by default: the information that it provides stays the previous one. -/
@[req "REQ-29244-6.2.3.3.2.2-005" "REQ-29244-6.2.3.3.2.2-006"]
def advertiseLci (prev : LoadControlInfo) (newMetric : Nat) (newExt : List ExtParam := [])
    (genTime : Option Nat := none) (threshold : Nat := 5) : LoadControlInfo :=
  if prev.extParams == newExt &&
      !shouldAdvertiseMetricChange threshold prev.metric (min newMetric 100) then prev
  else publishLci (some prev) newMetric newExt genTime

/-- Determine whether a received LCI differs from the stored LCI according to LCSN. -/
def lciChanged (stored : Option LoadControlInfo) (incoming : LoadControlInfo) : Bool :=
  match stored with
  | none => true
  | some prev => prev.seqNum != incoming.seqNum

/-- Receiver update rule for node-level LCI keyed by UP Node ID.
Overwrites the stored LCI if none exists, if the incoming LCSN is strictly
higher, or if `allowReset` signals a rollover or peer restart. Information with the stored
LCSN has not changed and is not taken. -/
@[req "REQ-29244-6.2.3.3.1-004" "REQ-29244-6.2.3.3.1-005" "REQ-29244-6.2.3.3.2.1-007"]
def recvLci (table : List (NodeId × LoadControlInfo)) (peer : NodeId)
    (incoming : LoadControlInfo) (allowReset : Bool := false) :
    List (NodeId × LoadControlInfo) :=
  match assocLookup table peer with
  | none => assocSet table peer incoming
  | some prev =>
    if allowReset || lciChanged (some prev) incoming && incoming.seqNum > prev.seqNum then
      assocSet table peer incoming
    else
      table

/-- UPF selection helper that inspects every parameter of the stored LCI IE
instance for each candidate node in conjunction. -/
def selectUpf (table : List (NodeId × LoadControlInfo))
    (scoreFn : LoadControlInfo → Nat) (candidates : List NodeId) : Option NodeId :=
  let scored := candidates.filterMap fun nid =>
    match assocLookup table nid with
    | none => some (nid, 0)
    | some lci => some (nid, scoreFn lci)
  match scored with
  | [] => none
  | first :: rest =>
    some (rest.foldl (fun best cand => if cand.2 < best.2 then cand else best) first).1

/-! ## Overload Control Information (clause 6.2.4) -/

/-- Scope to which an Overload Control Information IE applies.
Default is the PFCP entity IP address from UP F-SEID; Node ID scope requires
an explicit indication. -/
inductive OciScope where
  /-- Default scope: PFCP entity IP address carried in UP F-SEID. -/
  | pfcpEntity (entityIp : EntityAddr)
  /-- Explicit Node ID scope (FQDN or IP used during UPF selection). -/
  | nodeId (id : NodeId)
  deriving DecidableEq, Repr

/-- Key under which stored OCI is indexed. -/
inductive OciTargetKey where
  | byEntity (entityIp : EntityAddr)
  | byNode (id : NodeId)
  deriving DecidableEq, Repr

/-- Map an OCI scope indication (defaulting to the session's UP F-SEID entity IP
unless explicit Node ID scope is signalled) to its table key. -/
@[req "REQ-29244-6.2.4.3.1-010" "REQ-29244-6.2.4.3.1-011"]
def ociTargetKey (sessionUpEntityIp : EntityAddr) (explicitNodeId : Option NodeId) :
    OciTargetKey :=
  match explicitNodeId with
  | none => .byEntity sessionUpEntityIp
  | some nid => .byNode nid

/-- Node-level Overload Control Information (OCI) IE payload. -/
structure OverloadControlInfo where
  /-- Overload Control Sequence Number (always present in OCI). -/
  seqNum : SeqNum
  /-- Period of validity in time units. -/
  validityPeriod : Nat
  /-- Requested percentage traffic reduction in `[0, 100]` (`0` = no overload). -/
  reductionMetric : Nat
  /-- Scope indication (entity IP by default, or explicit Node ID). -/
  explicitNodeIdScope : Option NodeId := none
  /-- Optional future extension parameters. -/
  extParams : List ExtParam := []
  deriving DecidableEq, Repr

/-- Well-formedness of an Overload Reduction Metric (percentage in `[0, 100]`). -/
def OverloadControlInfo.metricWf (oci : OverloadControlInfo) : Prop :=
  oci.reductionMetric ≤ 100

/-- Decidable check for Overload Reduction Metric range `[0, 100]`. -/
def OverloadControlInfo.metricValid (oci : OverloadControlInfo) : Bool :=
  oci.reductionMetric ≤ 100

/-- Compute the next OCSN, optionally deriving it from generation time. -/
@[req "REQ-29244-6.2.4.3.2.1-006"]
def nextOciSeq (prevSeq : SeqNum) (genTime : Option Nat) : SeqNum :=
  match genTime with
  | some t => if t > prevSeq then t else prevSeq + 1
  | none => prevSeq + 1

/-- Update the UP function's full node-level OCI state. Increments the Overload
Control Sequence Number if and only if the OCI content changed. -/
@[req "REQ-29244-6.2.4.3.1-003" "REQ-29244-6.2.4.3.2.1-003"]
def publishOci (current : Option OverloadControlInfo) (validityPeriod reductionMetric : Nat)
    (explicitNodeIdScope : Option NodeId := none) (newExt : List ExtParam := [])
    (genTime : Option Nat := none) : OverloadControlInfo :=
  let clamped := min reductionMetric 100
  match current with
  | none =>
    { seqNum := genTime.getD 1, validityPeriod, reductionMetric := clamped,
      explicitNodeIdScope, extParams := newExt }
  | some prev =>
    if prev.validityPeriod == validityPeriod &&
       prev.reductionMetric == clamped &&
       prev.explicitNodeIdScope == explicitNodeIdScope &&
       prev.extParams == newExt then
      prev
    else
      { seqNum := nextOciSeq prev.seqNum genTime, validityPeriod,
        reductionMetric := clamped, explicitNodeIdScope, extParams := newExt }

/-- Periodically adjust the requested traffic reduction metric based on the
current reduction factor, current utilization, and target utilization. -/
def adjustReductionMetric (currentReduction currentUtil targetUtil step : Nat) : Nat :=
  if currentUtil > targetUtil then
    min 100 (currentReduction + step)
  else if currentUtil < targetUtil then
    currentReduction - step
  else
    currentReduction

/-- Stored OCI entry paired with the expiration timestamp of its validity timer. -/
structure StoredOci where
  /-- Most recent accepted OCI payload. -/
  info : OverloadControlInfo
  /-- Absolute clock time at which the validity period expires. -/
  expiresAt : Nat
  deriving DecidableEq, Repr

/-- Determine whether an incoming OCI carries a different OCSN than the stored one. -/
def ociChanged (stored : Option StoredOci) (incoming : OverloadControlInfo) : Bool :=
  match stored with
  | none => true
  | some prev => prev.info.seqNum != incoming.seqNum

/-- A new sequence number differs from the previous one: two instances generated at two
instants are told apart. -/
@[req "REQ-29244-6.2.4.3.2.1-002"]
theorem nextOciSeq_ne (prev : SeqNum) (genTime : Option Nat) : nextOciSeq prev genTime ≠ prev := by
  unfold nextOciSeq
  cases genTime with
  | none => exact Nat.succ_ne_self prev
  | some t =>
    dsimp only
    split
    · exact Nat.ne_of_gt ‹_›
    · exact Nat.succ_ne_self prev

/-- The sender refrains from advertising a change of the Overload Reduction Metric below the
threshold, 5 units by default, unless the overload ends (metric 0). -/
@[req "REQ-29244-6.2.4.3.2.3-002" "REQ-29244-6.2.4.3.2.3-003"]
def advertiseOci (prev : OverloadControlInfo) (validityPeriod reductionMetric : Nat)
    (scope : Option NodeId := none) (newExt : List ExtParam := [])
    (genTime : Option Nat := none) (threshold : Nat := 5) : OverloadControlInfo :=
  if prev.validityPeriod == validityPeriod && prev.explicitNodeIdScope == scope &&
      prev.extParams == newExt && reductionMetric != 0 &&
      !shouldAdvertiseMetricChange threshold prev.reductionMetric (min reductionMetric 100) then
    prev
  else publishOci (some prev) validityPeriod reductionMetric scope newExt genTime

/-- Return the active OCI for `key` at time `now`, or `none` if absent or expired. -/
@[req "REQ-29244-6.2.4.3.2.2-001" "REQ-29244-6.2.4.3.2.2-003"]
def activeOci (table : List (OciTargetKey × StoredOci)) (key : OciTargetKey) (now : Nat) :
    Option OverloadControlInfo :=
  match assocLookup table key with
  | none => none
  | some s => if now < s.expiresAt then some s.info else none

/-- Receiver update rule for OCI keyed by entity IP or explicit Node ID.
Ignores stale/duplicate OCSNs (without restarting the validity timer) unless
`allowReset` signals a rollover or peer restart, or the stored entry has expired. -/
@[req "REQ-29244-6.2.4.3.1-004" "REQ-29244-6.2.4.3.2.1-007" "REQ-29244-6.2.4.3.2.1-008"
  "REQ-29244-6.2.4.3.2.2-001"]
def recvOci (table : List (OciTargetKey × StoredOci)) (key : OciTargetKey)
    (incoming : OverloadControlInfo) (now : Nat) (allowReset : Bool := false) :
    List (OciTargetKey × StoredOci) :=
  match assocLookup table key with
  | none =>
    assocSet table key { info := incoming, expiresAt := now + incoming.validityPeriod }
  | some prev =>
    let expired := now ≥ prev.expiresAt
    if allowReset || expired ||
        ociChanged (some prev) incoming && incoming.seqNum > prev.info.seqNum then
      assocSet table key { info := incoming, expiresAt := now + incoming.validityPeriod }
    else
      table

/-- Purge all expired OCI entries at clock time `now`. -/
@[req "REQ-29244-6.2.4.3.2.2-003"]
def expireOci (table : List (OciTargetKey × StoredOci)) (now : Nat) :
    List (OciTargetKey × StoredOci) :=
  table.filter (fun entry => now < entry.2.expiresAt)

/-! ## Piggybacked LCI/OCI container (clauses 6.2.3.3.1 and 6.2.4.3.1) -/

/-- Optional node-level LCI and OCI piggybacked in a single PFCP message
(at most one instance of each). -/
structure PiggybackInfo where
  /-- Optional Load Control Information IE instance. -/
  lci : Option LoadControlInfo := none
  /-- Optional Overload Control Information IE instance. -/
  oci : Option OverloadControlInfo := none
  deriving DecidableEq, Repr

/-! ## Message throttling ("Loss" algorithm) and prioritization (clauses 6.2.4.4–6.2.4.5) -/

/-- Source from which a PFCP request's relative priority may be derived. -/
inductive PrioritySource where
  | procedure
  | apn
  | qci
  | arp (level : Nat)
  | lapi
  deriving DecidableEq, Repr

/-- Select the highest priority (numerically smallest) ARP value across multiple bearers. -/
@[req "REQ-29244-6.2.4.5.2-005"]
def highestArpPriority (arps : List Nat) (defaultArp : Nat) : Nat :=
  match arps with
  | [] => defaultArp
  | a :: rest => rest.foldl min a

/-- Derive the relative message priority (0..15, smaller = higher priority)
from session/procedure attributes. -/
@[req "REQ-29244-6.2.4.5.1-003" "REQ-29244-6.2.4.5.2-004"]
def deriveMessagePriority (isEmergencyOrEmps : Bool) (arps : List Nat)
    (defaultPriority : Nat) : Nat :=
  if isEmergencyOrEmps then 0 else min 15 (highestArpPriority arps defaultPriority)

/-- The message priority that is set or used in PFCP signalling: none unless operator policy
enables message priority. -/
@[req "REQ-29244-6.2.4.5.2-002"]
def signalledPriority (cfg : NodeConfig) (priority : Option Nat) : Option Nat :=
  if cfg.useMessagePriority then priority else none

/-- Set header priority on an outgoing message according to operator policy. -/
def applyOutgoingPriority (cfg : NodeConfig) (derivedPriority : Nat) (h : Header) : Header :=
  { h with priority := signalledPriority cfg (some (min 15 derivedPriority)) }

/-- Mirror the Request's header priority onto the matching Response message. -/
def responsePriority (reqHeader : Header) (respHeader : Header) : Header :=
  { respHeader with priority := reqHeader.priority }

/-- Determine the effective priority of an incoming PFCP message using the
PFCP header priority field (clause 7.2.2.3), when operator policy uses message priority.
Requests without header priority get `cfg.defaultPriority`; Responses without
header priority inherit `originalReqPriority`. -/
@[req "REQ-29244-6.2.4.5.2-007" "REQ-29244-6.2.4.5.2-008"]
def effectivePriority (cfg : NodeConfig) (isRequest : Bool) (h : Header)
    (originalReqPriority : Option Nat := none) : Nat :=
  match signalledPriority cfg h.priority with
  | some p => p
  | none =>
    if isRequest then cfg.defaultPriority
    else originalReqPriority.getD cfg.defaultPriority

/-- Action taken on an outgoing PFCP message under overload control. -/
inductive ThrottleAction where
  /-- Forward the message to the target UP function. -/
  | send
  /-- Redirect the request to an alternate UP function. -/
  | redirect
  /-- Fail the request locally as if rejected by the UP function. -/
  | failLocal
  deriving DecidableEq, Repr

/-- Number of requests to throttle out of `total` requests for a given
Overload Reduction Metric percentage `metric` (Loss algorithm). -/
@[req "REQ-29244-6.2.4.4.1-002" "REQ-29244-6.2.4.4.1-005" "REQ-29244-6.2.4.4.2.1-003"]
def lossDropCount (total metric : Nat) : Nat :=
  (total * min metric 100) / 100

/-- Candidate PFCP message evaluated for throttling. -/
structure CandidateMessage where
  /-- PFCP header (carrying optional priority field). -/
  header : Header
  /-- True for Request messages, false for Response messages. -/
  isRequest : Bool
  /-- True for priority traffic (eMPS or emergency services). -/
  isPriorityTraffic : Bool := false
  /-- True if an alternate UP function is available for redirection. -/
  canRedirect : Bool := false
  deriving DecidableEq, Repr

/-- Single-message throttling decision. Response messages are never throttled. -/
@[req "REQ-29244-6.2.4.4.1-003" "REQ-29244-6.2.4.4.1-004"]
def throttleDecision (msg : CandidateMessage) (shouldDrop : Bool) : ThrottleAction :=
  if !msg.isRequest then .send
  else if !shouldDrop then .send
  else if msg.canRedirect then .redirect
  else .failLocal

/-- Insert a candidate message into a list sorted by descending numeric priority
value (lowest-priority messages first, so they are throttled before higher-priority
messages). -/
@[req "REQ-29244-6.2.4.5.1-002"]
def insertByDropOrder (cfg : NodeConfig) (m : CandidateMessage) :
    List CandidateMessage → List CandidateMessage
  | [] => [m]
  | x :: xs =>
    let pm := m.header.priority.getD cfg.defaultPriority
    let px := x.header.priority.getD cfg.defaultPriority
    if pm ≥ px then m :: x :: xs else x :: insertByDropOrder cfg m xs

/-- Sort a list of messages in throttling drop order (lowest priority first). -/
@[req "REQ-29244-6.2.4.5.1-002"]
def sortByDropOrder (cfg : NodeConfig) : List CandidateMessage → List CandidateMessage
  | [] => []
  | m :: ms => insertByDropOrder cfg m (sortByDropOrder cfg ms)

/-- Apply the Loss throttling algorithm to a batch of candidate messages.
Responses are never throttled. Non-priority requests are ordered from lowest
priority to highest priority and throttled before priority (eMPS/emergency)
requests; priority requests are exempted unless the requested reduction cannot
be satisfied without throttling them. -/
@[req "REQ-29244-6.2.4.2-004" "REQ-29244-6.2.4.4.1-002" "REQ-29244-6.2.4.4.1-005"
  "REQ-29244-6.2.4.5.1-001"]
def throttleBatch (cfg : NodeConfig) (reductionMetric : Nat)
    (msgs : List CandidateMessage) : List (CandidateMessage × ThrottleAction) :=
  let reqs := msgs.filter (·.isRequest)
  let resps := msgs.filter (fun m => !m.isRequest)
  let dropTarget := lossDropCount reqs.length reductionMetric
  let normalReqs := sortByDropOrder cfg (reqs.filter (fun m => !m.isPriorityTraffic))
  let prioReqs := sortByDropOrder cfg (reqs.filter (·.isPriorityTraffic))
  let normalDropCount := min dropTarget normalReqs.length
  let prioDropCount := dropTarget - normalDropCount
  let decideList (xs : List CandidateMessage) (nDrop : Nat) :
      List (CandidateMessage × ThrottleAction) :=
    let dropped := (xs.take nDrop).map fun m => (m, throttleDecision m true)
    let kept := (xs.drop nDrop).map fun m => (m, throttleDecision m false)
    dropped ++ kept
  resps.map (fun m => (m, .send)) ++
    decideList normalReqs normalDropCount ++
    decideList prioReqs prioDropCount

/-- Throttling of the messages towards the peer of `key`, by the Overload Reduction Metric of the
Overload Control Information that it sent and that is still valid; without any, all are sent. -/
@[req "REQ-29244-6.2.4.4.1-001"]
def throttleTowards (cfg : NodeConfig) (table : List (OciTargetKey × StoredOci))
    (key : OciTargetKey) (now : Nat) (msgs : List CandidateMessage) :
    List (CandidateMessage × ThrottleAction) :=
  match activeOci table key now with
  | none => msgs.map fun m => (m, .send)
  | some oci => throttleBatch cfg oci.reductionMetric msgs

/-- Priority (eMPS/emergency) requests are never throttled while the requested
drop target can be satisfied by non-priority requests alone. -/
theorem throttleBatch_priority_exempt_when_room (cfg : NodeConfig) (reductionMetric : Nat)
    (msgs : List CandidateMessage) (m : CandidateMessage) (act : ThrottleAction)
    (hprio : m.isPriorityTraffic = true)
    (hroom : lossDropCount (msgs.filter (·.isRequest)).length reductionMetric ≤
      ((msgs.filter (·.isRequest)).filter (fun x => !x.isPriorityTraffic)).length)
    (hmem : (m, act) ∈ throttleBatch cfg reductionMetric msgs) :
    act = .send := by
  have hlen_sort : ∀ xs : List CandidateMessage,
      (sortByDropOrder cfg xs).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hins : ∀ (a : CandidateMessage) (ys : List CandidateMessage),
          (insertByDropOrder cfg a ys).length = ys.length + 1 := by
        intro a ys
        induction ys with
        | nil => rfl
        | cons y yt ihy =>
          unfold insertByDropOrder
          dsimp only
          split <;> simp [ihy]
      simp [sortByDropOrder, hins, ih]
  have hmem_sort : ∀ (xs : List CandidateMessage) (a : CandidateMessage),
      a ∈ sortByDropOrder cfg xs → a ∈ xs := by
    intro xs a
    induction xs with
    | nil => simp [sortByDropOrder]
    | cons x rest ih =>
      have hins_mem : ∀ (b : CandidateMessage) (ys : List CandidateMessage),
          a ∈ insertByDropOrder cfg b ys → a = b ∨ a ∈ ys := by
        intro b ys
        induction ys with
        | nil => simp [insertByDropOrder]
        | cons y yt ihy =>
          unfold insertByDropOrder
          dsimp only
          split
          · intro h; simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (by simp [h])
          · intro h; simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihy h with rfl | hyt
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hyt)
      intro h
      rcases hins_mem x _ h with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hr)
  unfold throttleBatch at hmem
  dsimp only at hmem
  have hzero : lossDropCount (msgs.filter (·.isRequest)).length reductionMetric -
      min (lossDropCount (msgs.filter (·.isRequest)).length reductionMetric)
        (sortByDropOrder cfg ((msgs.filter (·.isRequest)).filter (fun x => !x.isPriorityTraffic))).length = 0 := by
    rw [hlen_sort]; omega
  rw [hzero] at hmem
  simp only [List.take_zero, List.map_nil, List.nil_append, List.drop_zero,
    List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
  rcases hmem with (h1 | (h2 | h3)) | h4
  · obtain ⟨_, _, _, hx2⟩ := h1
    exact hx2.symm
  · obtain ⟨x, hx, hx1, _⟩ := h2
    subst hx1
    have hnorm := hmem_sort _ _ (List.mem_of_mem_take hx)
    simp only [List.mem_filter, Bool.not_eq_true'] at hnorm
    rw [hprio] at hnorm
    simp at hnorm
  · obtain ⟨x, hx, hx1, _⟩ := h3
    subst hx1
    have hnorm := hmem_sort _ _ (List.mem_of_mem_drop hx)
    simp only [List.mem_filter, Bool.not_eq_true'] at hnorm
    rw [hprio] at hnorm
    simp at hnorm
  · obtain ⟨x, _, _, hx2⟩ := h4
    rw [← hx2]
    unfold throttleDecision
    cases x.isRequest <;> simp

/-- Prioritize incoming initial Request messages at an overloaded node
(highest priority, i.e. smallest numeric priority value, first). -/
def insertByAcceptOrder (cfg : NodeConfig) (m : CandidateMessage) :
    List CandidateMessage → List CandidateMessage
  | [] => [m]
  | x :: xs =>
    let pm := effectivePriority cfg true m.header
    let px := effectivePriority cfg true x.header
    if pm ≤ px then m :: x :: xs else x :: insertByAcceptOrder cfg m xs

/-- Order incoming messages for self-protection processing during overload. -/
@[req "REQ-29244-6.2.4.5.1-004"]
def prioritizeIncoming (cfg : NodeConfig) : List CandidateMessage → List CandidateMessage
  | [] => []
  | m :: ms => insertByAcceptOrder cfg m (prioritizeIncoming cfg ms)

/-! ## PFD Management (clause 6.2.5) -/

/-- A Packet Flow Description (PFD) entry identified by PFD ID and opaque content. -/
structure PfdEntry where
  /-- PFD identifier unique within an Application ID. -/
  pfdId : PfdId
  /-- Encoded PFD contents. -/
  content : List UInt8 := []
  deriving DecidableEq, Repr

/-- Full set of PFD entries provisioned for one Application Identifier. -/
structure AppPfds where
  /-- Application Identifier. -/
  appId : AppId
  /-- Complete set of PFDs for this Application Identifier. -/
  pfds : List PfdEntry
  deriving DecidableEq, Repr

/-- Cause values for PFCP PFD Management Response messages. -/
inductive PfdCause where
  | requestAccepted
  | requestPartiallyAccepted
  | errorInvalid (offendingAppId : AppId)
  deriving DecidableEq, Repr

/-- PFCP PFD Management Request message. -/
structure PfdMgmtRequest where
  /-- Full set of PFD IDs and contents per Application Identifier; empty deletes all. -/
  appPfds : List AppPfds
  deriving DecidableEq, Repr

/-- PFCP PFD Management Response message. -/
structure PfdMgmtResponse where
  /-- Outcome cause. -/
  cause : PfdCause
  /-- Application IDs that failed to be stored/applied (used with PAPFD). -/
  failedAppIds : List AppId := []
  /-- Application IDs whose PFDs were accepted and stored. -/
  acceptedAppIds : List AppId := []
  deriving DecidableEq, Repr

/-- A UP function sets the `PFDM` feature flag when it supports the PFD Management
procedure. -/
@[req "REQ-29244-6.2.5.1-002"]
def setPfdmFeature (supportsPfdm : Bool) (feats : UpFeatures) : UpFeatures :=
  { feats with pfdm := supportsPfdm }

/-- Whether the PFD table holds at least one PFD for an application. -/
def hasPfds (table : List (AppId × List PfdEntry)) (aid : AppId) : Bool :=
  match assocLookup table aid with
  | none => false
  | some pfds => !pfds.isEmpty

/-- The reported applications whose last PFD a PFD table update removed: the UP function can
no longer detect them and reports their stop. An application that never had a PFD (one that is
predefined in the UP function) is not concerned. -/
def detectAppStops (reportedActiveApps : List AppId)
    (oldTable newTable : List (AppId × List PfdEntry)) : List AppId :=
  reportedActiveApps.filter fun aid => hasPfds oldTable aid && !hasPfds newTable aid

/-- Partition a list of `AppPfds` into valid and invalid entries using `validate`. -/
def partitionAppPfds (validate : AppPfds → Bool) (xs : List AppPfds) :
    List AppPfds × List AppPfds :=
  (xs.filter validate, xs.filter (fun a => !validate a))

/-- Apply a list of `AppPfds` replacements to a PFD table. -/
@[req "REQ-29244-6.2.5.3-006" "REQ-29244-6.2.5.3-007"]
def applyAppPfds (table : List (AppId × List PfdEntry)) :
    List AppPfds → List (AppId × List PfdEntry)
  | [] => table
  | a :: rest => applyAppPfds (assocSet table a.appId a.pfds) rest

/-- UP function handling of a PFCP PFD Management Request.
- Empty request clears all provisioned PFDs.
- If all entries are valid, replaces PFDs for the indicated App IDs and returns success.
- If at least one entry fails and both CP and UP support PAPFD, applies the valid
  entries and returns partial acceptance.
- Otherwise leaves the PFD table completely unchanged and returns an error cause
  identifying the offending Application ID.
Also returns the list of reported active Application IDs requiring an application
stop report. -/
@[req "REQ-29244-6.2.5.1-001" "REQ-29244-6.2.5.1-003"]
def handlePfdRequest (table : List (AppId × List PfdEntry))
    (reportedActiveApps : List AppId)
    (upSupportsPapfd cpSupportsPapfd : Bool)
    (validate : AppPfds → Bool)
    (req : PfdMgmtRequest) :
    List (AppId × List PfdEntry) × PfdMgmtResponse × List AppId :=
  match req.appPfds with
  | [] =>
    let stops := detectAppStops reportedActiveApps table []
    ([], { cause := .requestAccepted }, stops)
  | entries =>
    let (valid, invalid) := partitionAppPfds validate entries
    match invalid with
    | [] =>
      let table' := applyAppPfds table entries
      let stops := detectAppStops reportedActiveApps table table'
      (table', { cause := .requestAccepted, acceptedAppIds := entries.map (·.appId) }, stops)
    | firstBad :: _ =>
      if upSupportsPapfd && cpSupportsPapfd && !valid.isEmpty then
        let table' := applyAppPfds table valid
        let stops := detectAppStops reportedActiveApps table table'
        (table',
          { cause := .requestPartiallyAccepted,
            acceptedAppIds := valid.map (·.appId),
            failedAppIds := invalid.map (·.appId) },
          stops)
      else
        (table,
          { cause := .errorInvalid firstBad.appId,
            failedAppIds := invalid.map (·.appId) },
          [])

/-- CP function tracking of requested vs confirmed provisioned PFDs. -/
def handlePfdResponse (provisioned : List (AppId × List PfdEntry))
    (req : PfdMgmtRequest) (resp : PfdMgmtResponse) : List (AppId × List PfdEntry) :=
  match resp.cause with
  | .requestAccepted =>
    match req.appPfds with
    | [] => []
    | entries => applyAppPfds provisioned entries
  | .requestPartiallyAccepted =>
    let accepted := req.appPfds.filter (fun a => resp.acceptedAppIds.contains a.appId)
    applyAppPfds provisioned accepted
  | .errorInvalid _ => provisioned

/-- What a CP function records about the PFDs it provisions. -/
structure CpPfdState where
  /-- PFDs known to be installed, per Application Identifier. -/
  provisioned : List (AppId × List PfdEntry) := []
  /-- Applications whose PFDs a UP function could not install. -/
  failed : List AppId := []
  /-- Applications reported in the error log. -/
  errorLog : List AppId := []
  deriving DecidableEq, Repr

/-- CP function handling of a PFD Management Response, keeping and logging the applications
that a partial acceptance reports as failed. -/
def handlePfdResponseAtCp (s : CpPfdState) (req : PfdMgmtRequest) (resp : PfdMgmtResponse) :
    CpPfdState :=
  let failedNow :=
    if resp.cause = .requestPartiallyAccepted then resp.failedAppIds else []
  { provisioned := handlePfdResponse s.provisioned req resp
    failed := s.failed ++ failedNow
    errorLog := s.errorLog ++ failedNow }

/-- The applications whose PFDs the CP function provisions to a UP function: the ones that
failed elsewhere are left out for a UP function without the PAPFD feature. -/
def pfdsForUpFunction (failed : List AppId) (upPapfd : Bool) (apps : List AppPfds) :
    List AppPfds :=
  apps.filter fun a => upPapfd || !failed.contains a.appId

/-! ## Association table, heartbeat, and node state machines -/

/-- Entry in a node's PFCP association table. -/
structure Association where
  /-- Peer Node ID. -/
  peer : NodeId
  /-- Peer PFCP entities associated with this node. -/
  peerEntities : List EntityAddr := []
  /-- Recovery Time Stamp of the peer, from its heartbeats; none until one is received. The one
  of the association setup messages is ignored (TS 23.007 clause 19A). -/
  recoveryTimestamp : Option RecoveryTimestamp := none
  /-- Peer PAPFD support negotiated during association setup or update. -/
  peerPapfd : Bool := false
  /-- True if a heartbeat response indicated the peer restarted. -/
  peerRestarted : Bool := false
  deriving DecidableEq, Repr

/-- Heartbeat Request message (clause 6.2.2.2). -/
structure HeartbeatRequest where
  /-- PFCP header (node-related, `seid = none`). -/
  header : Header
  /-- Sender's recovery timestamp. -/
  recoveryTimestamp : RecoveryTimestamp
  deriving DecidableEq, Repr

/-- Heartbeat Response message (clause 6.2.2.3). -/
structure HeartbeatResponse where
  /-- PFCP header (node-related, `seid = none`, matching Request sequence). -/
  header : Header
  /-- Responder's recovery timestamp. -/
  recoveryTimestamp : RecoveryTimestamp
  deriving DecidableEq, Repr

/-- PFCP node-related message type numbers (TS 29.244 clause 7.4.1). -/
def msgTypeHeartbeatReq : Nat := 1
def msgTypeHeartbeatResp : Nat := 2
def msgTypePfdMgmtReq : Nat := 3
def msgTypePfdMgmtResp : Nat := 4
def msgTypeAssocSetupReq : Nat := 5
def msgTypeAssocSetupResp : Nat := 6
def msgTypeAssocUpdateReq : Nat := 7
def msgTypeAssocUpdateResp : Nat := 8
def msgTypeAssocReleaseReq : Nat := 9
def msgTypeAssocReleaseResp : Nat := 10

/-- State of a PFCP CP or UP node participating in node-related procedures. -/
structure PfcpNodeState where
  /-- Local Node ID. -/
  nodeId : NodeId
  /-- Local recovery timestamp. -/
  recoveryTimestamp : RecoveryTimestamp
  /-- Next outgoing PFCP sequence number (24-bit counter). -/
  nextSeq : Nat := 1
  /-- Active PFCP associations keyed by peer Node ID. -/
  associations : List (NodeId × Association) := []
  /-- Operator policy configuration. -/
  config : NodeConfig := {}
  /-- Local UP features (used when acting as a UP function). -/
  upFeatures : UpFeatures := {}
  /-- Local CP features (used when acting as a CP function). -/
  cpFeatures : CpFeatures := {}
  /-- Stored node-level LCI per peer UP Node ID (CP side). -/
  lciTable : List (NodeId × LoadControlInfo) := []
  /-- Local node-level LCI (UP side). -/
  localLci : Option LoadControlInfo := none
  /-- Stored OCI entries keyed by entity IP or explicit Node ID (CP side). -/
  ociTable : List (OciTargetKey × StoredOci) := []
  /-- Local node-level OCI (UP side). -/
  localOci : Option OverloadControlInfo := none
  /-- Provisioned PFDs keyed solely by AppId (shared across all CP sessions). -/
  pfdTable : List (AppId × List PfdEntry) := []
  /-- Reported active Application IDs with active PDR detection (UP side). -/
  reportedActiveApps : List AppId := []
  /-- Known peer support for future critical extension parameters. -/
  peerSupport : List (NodeId × PeerSupport) := []
  deriving DecidableEq, Repr

/-- Advance the 24-bit PFCP sequence number counter. -/
def PfcpNodeState.allocSeq (s : PfcpNodeState) : Nat × PfcpNodeState :=
  (s.nextSeq, { s with nextSeq := (s.nextSeq + 1) % (2 ^ 24) })

/-- Check whether `peer` has an active PFCP association. -/
def PfcpNodeState.isAssociated (s : PfcpNodeState) (peer : NodeId) : Bool :=
  (assocLookup s.associations peer).isSome

/-- Gate for session-related messages: a node must hold an active PFCP
association with the peer before accepting any message with `seid.isSome`. -/
def PfcpNodeState.acceptsMessage (s : PfcpNodeState) (peer : NodeId) (h : Header) : Bool :=
  if h.seid.isSome then s.isAssociated peer else true

/-- List of peer PFCP entity addresses towards which Heartbeat Requests may be
sent for established associations. -/
@[req "REQ-29244-6.2.2.2-002"]
def heartbeatTargets (s : PfcpNodeState) : List (NodeId × EntityAddr) :=
  s.associations.flatMap fun (nid, a) => a.peerEntities.map (fun e => (nid, e))

/-- A Heartbeat Request towards the PFCP entity `target` of a peer node, to find out whether it
is alive. -/
@[req "REQ-29244-6.2.2.2-001"]
def sendHeartbeatRequest (s : PfcpNodeState) (target : NodeId × EntityAddr) :
    (NodeId × EntityAddr) × HeartbeatRequest × PfcpNodeState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeHeartbeatReq, seid := none, sequence := seq }
  (target, { header := hdr, recoveryTimestamp := s.recoveryTimestamp }, s')

/-- Handle an incoming Heartbeat Request from any peer (even unknown or
unassociated). Always produces a Heartbeat Response with matching sequence
number and the local recovery timestamp. -/
@[req "REQ-29244-6.2.2.2-003" "REQ-29244-6.2.2.3-001"]
def handleHeartbeatRequest (s : PfcpNodeState) (req : HeartbeatRequest) :
    PfcpNodeState × HeartbeatResponse :=
  let hdr : Header :=
    { messageType := msgTypeHeartbeatResp, seid := none, sequence := req.header.sequence }
  (s, { header := hdr, recoveryTimestamp := s.recoveryTimestamp })

/-- Forget the load and overload control information received from `peer`, so that the
sequence numbers it uses after a restart are not compared with those from before. -/
def PfcpNodeState.forgetControlInfo (s : PfcpNodeState) (peer : NodeId)
    (entities : List EntityAddr) : PfcpNodeState :=
  { s with
    lciTable := s.lciTable.filter (·.1 != peer)
    ociTable := s.ociTable.filter fun p =>
      p.1 != .byNode peer && !entities.any (fun e => p.1 == .byEntity e) }

/-- Handle an incoming Heartbeat Response from `peer` (TS 23.007 clause 19A). The first Recovery
Time Stamp is stored; a larger one means the peer restarted (`peerRestarted := true`); a smaller
one is an older message overtaken by a newer one and is discarded. -/
def handleHeartbeatResponse (s : PfcpNodeState) (peer : NodeId)
    (resp : HeartbeatResponse) : PfcpNodeState × Bool :=
  match assocLookup s.associations peer with
  | none => (s, false)
  | some assoc =>
    match assoc.recoveryTimestamp with
    | none =>
      let updated := { assoc with recoveryTimestamp := some resp.recoveryTimestamp }
      ({ s with associations := assocSet s.associations peer updated }, false)
    | some old =>
      if old < resp.recoveryTimestamp then
        let updated := { assoc with
          recoveryTimestamp := some resp.recoveryTimestamp,
          peerRestarted := true }
        ({ s.forgetControlInfo peer assoc.peerEntities with
            associations := assocSet s.associations peer updated }, true)
      else
        (s, false)

/-- Establish a PFCP association with `peer`. -/
def assocSetup (s : PfcpNodeState) (peer : NodeId) (peerEntities : List EntityAddr)
    (peerPapfd : Bool := false) : PfcpNodeState :=
  let a : Association := {
    peer := peer,
    peerEntities := peerEntities,
    recoveryTimestamp := (assocLookup s.associations peer).bind (·.recoveryTimestamp),
    peerPapfd := peerPapfd,
    peerRestarted := false
  }
  { s with associations := assocSet s.associations peer a }

/-- Update an existing PFCP association (preserving membership and recovery
timestamp while updating negotiated features or entities). -/
def assocUpdate (s : PfcpNodeState) (peer : NodeId)
    (newEntities : Option (List EntityAddr) := none)
    (newPeerPapfd : Option Bool := none) : PfcpNodeState :=
  match assocLookup s.associations peer with
  | none => s
  | some a =>
    let a' : Association := { a with
      peerEntities := newEntities.getD a.peerEntities,
      peerPapfd := newPeerPapfd.getD a.peerPapfd }
    { s with associations := assocSet s.associations peer a' }

/-- Release a PFCP association with `peer`. -/
def assocRelease (s : PfcpNodeState) (peer : NodeId) : PfcpNodeState :=
  { s with associations := assocErase s.associations peer }

/-- The UP function puts its load control information in a message to a peer when the inclusion
policy says so: the whole instance that it holds, even if only part of it changed, without the
critical parameters that the peer is not known to support. It remembers the sequence number
that the peer received. -/
@[req "REQ-29244-6.2.3.3.1-002"]
def provideLci (s : PfcpNodeState) (support : PeerSupport) (policy : InclusionPolicy)
    (provided : List (NodeId × SeqNum)) (peer : NodeId) (tick msgType : Nat)
    (msg : PiggybackInfo) : PiggybackInfo × List (NodeId × SeqNum) :=
  match s.localLci with
  | none => (msg, provided)
  | some lci =>
    if shouldIncludeInfo policy (changedForPeer provided peer lci.seqNum) tick msgType then
      ({ msg with lci := some { lci with extParams := supportedExt support lci.extParams } },
        assocSet provided peer lci.seqNum)
    else (msg, provided)

/-- The same for the overload control information. The inclusion policy of the sender may be
periodic or a combination of approaches. -/
@[req "REQ-29244-6.2.4.3.1-002" "REQ-29244-6.2.4.3.3-005" "REQ-29244-6.2.4.3.3-006"
  "REQ-29244-6.2.4.4.2.1-001"]
def provideOci (s : PfcpNodeState) (support : PeerSupport) (policy : InclusionPolicy)
    (provided : List (NodeId × SeqNum)) (peer : NodeId) (tick msgType : Nat)
    (msg : PiggybackInfo) : PiggybackInfo × List (NodeId × SeqNum) :=
  match s.localOci with
  | none => (msg, provided)
  | some oci =>
    if shouldIncludeInfo policy (changedForPeer provided peer oci.seqNum) tick msgType then
      ({ msg with oci := some { oci with extParams := supportedExt support oci.extParams } },
        assocSet provided peer oci.seqNum)
    else (msg, provided)

/-- A sequence number lower than the stored one by more than half of its 32-bit range
(clause 8.2.33) has rolled over. -/
def seqRolledOver (stored incoming : SeqNum) : Bool := decide (stored - incoming > 2 ^ 31)

/-- Process piggybacked Load Control Information received in any extended PFCP message. -/
@[req "REQ-29244-6.2.3.3.3-008"]
def handlePiggybackLci (s : PfcpNodeState) (peer : NodeId) (pb : PiggybackInfo) :
    PfcpNodeState :=
  match pb.lci with
  | none => s
  | some lci =>
    let reset := (assocLookup s.lciTable peer).any fun prev =>
      seqRolledOver prev.seqNum lci.seqNum
    { s with lciTable := recvLci s.lciTable peer lci reset }

/-- Process piggybacked Overload Control Information received in any extended PFCP message. -/
@[req "REQ-29244-6.2.4.3.3-008"]
def handlePiggybackOci (s : PfcpNodeState) (sessionUpEntityIp : EntityAddr)
    (pb : PiggybackInfo) (now : Nat) : PfcpNodeState :=
  match pb.oci with
  | none => s
  | some oci =>
    let key := ociTargetKey sessionUpEntityIp oci.explicitNodeIdScope
    let reset := (assocLookup s.ociTable key).any fun prev =>
      seqRolledOver prev.info.seqNum oci.seqNum
    { s with ociTable := recvOci s.ociTable key oci now reset }

/-- Look up provisioned PFDs for `appId` regardless of which CP function
established a given PFCP session (global UP-wide scope). -/
@[req "REQ-29244-6.2.5.1-004"]
def PfcpNodeState.lookupPfd (s : PfcpNodeState) (_cpNodeId : NodeId) (appId : AppId) :
    Option (List PfdEntry) :=
  assocLookup s.pfdTable appId

/-- Build a PFD Management Request carrying the full set of PFD IDs and
contents per Application Identifier. -/
def sendPfdRequest (s : PfcpNodeState) (appPfds : List AppPfds) :
    PfdMgmtRequest × PfcpNodeState :=
  let (_, s') := s.allocSeq
  ({ appPfds := appPfds }, s')

/-- Handle a PFD Management Request on a UP node, reading the CP peer's PAPFD
capability from the association table. -/
def handleNodePfdRequest (s : PfcpNodeState) (cpPeer : NodeId)
    (validate : AppPfds → Bool) (req : PfdMgmtRequest) :
    PfcpNodeState × PfdMgmtResponse × List AppId :=
  let cpPapfd := match assocLookup s.associations cpPeer with
    | some a => a.peerPapfd
    | none => false
  let (table', resp, stops) :=
    handlePfdRequest s.pfdTable s.reportedActiveApps s.upFeatures.papfd cpPapfd validate req
  ({ s with
      pfdTable := table'
      reportedActiveApps := s.reportedActiveApps.filter (fun a => !stops.contains a) },
    resp, stops)

/-! ## Proved properties -/

theorem assocLookup_applyAppPfds_of_not_mem (table : List (AppId × List PfdEntry))
    (xs : List AppPfds) (aid : AppId) (h : aid ∉ xs.map (·.appId)) :
    assocLookup (applyAppPfds table xs) aid = assocLookup table aid := by
  induction xs generalizing table with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [applyAppPfds, ih _ h.2, assocLookup_set_ne _ _ h.1]

/-- A request with PFDs replaces those of the indicated applications and leaves the PFDs of
the other applications as they were. -/
theorem handlePfdRequest_keeps_other_apps (table : List (AppId × List PfdEntry))
    (active : List AppId) (upP cpP : Bool) (val : AppPfds → Bool) (req : PfdMgmtRequest)
    (aid : AppId) (hne : req.appPfds ≠ []) (h : aid ∉ req.appPfds.map (·.appId)) :
    assocLookup (handlePfdRequest table active upP cpP val req).1 aid = assocLookup table aid := by
  have hvalid : aid ∉ (partitionAppPfds val req.appPfds).1.map (·.appId) := fun hm => by
    obtain ⟨x, hx, hxa⟩ := List.mem_map.mp hm
    exact h (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxa⟩)
  unfold handlePfdRequest
  cases he : req.appPfds with
  | nil => exact absurd he hne
  | cons x xs =>
    rw [he] at h hvalid
    dsimp only
    split
    · exact assocLookup_applyAppPfds_of_not_mem _ _ _ h
    · split
      · exact assocLookup_applyAppPfds_of_not_mem _ _ _ hvalid
      · rfl

/-- A request whose PFDs are all valid is performed (an empty one deletes all PFDs) and
reports success. -/
@[req "REQ-29244-6.2.5.3-008"]
theorem handlePfdRequest_valid_accepted (table : List (AppId × List PfdEntry))
    (active : List AppId) (upP cpP : Bool) (val : AppPfds → Bool) (req : PfdMgmtRequest)
    (hval : ∀ a ∈ req.appPfds, val a = true) :
    (handlePfdRequest table active upP cpP val req).1 =
        (if req.appPfds.isEmpty then [] else applyAppPfds table req.appPfds) ∧
      (handlePfdRequest table active upP cpP val req).2.1.cause = .requestAccepted := by
  have hinv : (partitionAppPfds val req.appPfds).2 = [] := by
    simp only [partitionAppPfds, List.filter_eq_nil_iff]
    intro a ha
    simp [hval a ha]
  unfold handlePfdRequest
  cases he : req.appPfds with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs =>
    have hb : (partitionAppPfds val (x :: xs)).2 = [] := by simpa [he] using hinv
    simp [hb]

/-- No session-related PFCP message is accepted from a peer without an active association. -/
theorem no_session_msg_without_assoc (s : PfcpNodeState) (peer : NodeId) (h : Header)
    (hseid : h.seid.isSome = true) (hno : s.isAssociated peer = false) :
    s.acceptsMessage peer h = false := by
  simp [PfcpNodeState.acceptsMessage, hseid, hno]

/-- After `assocSetup`, the peer is associated. -/
theorem assocSetup_establishes (s : PfcpNodeState) (peer : NodeId)
    (ents : List EntityAddr) (papfd : Bool) :
    (assocSetup s peer ents papfd).isAssociated peer = true := by
  simp [assocSetup, PfcpNodeState.isAssociated, assocLookup_set_self]

/-- After `assocRelease`, a peer with no duplicate table entries is no longer associated. -/
theorem assocRelease_removes (s : PfcpNodeState) (peer : NodeId)
    (hnd : (s.associations.map Prod.fst).Nodup) :
    (assocRelease s peer).isAssociated peer = false := by
  simp [assocRelease, PfcpNodeState.isAssociated, assocLookup_erase_self_nodup _ _ hnd]

/-- `assocUpdate` preserves association membership. -/
theorem assocUpdate_preserves_assoc (s : PfcpNodeState) (peer : NodeId)
    (newEnts : Option (List EntityAddr)) (newPapfd : Option Bool) :
    (assocUpdate s peer newEnts newPapfd).isAssociated peer = s.isAssociated peer := by
  unfold assocUpdate PfcpNodeState.isAssociated
  cases h : assocLookup s.associations peer with
  | none => simp [h]
  | some a => simp [assocLookup_set_self]

/-- A Heartbeat Request from any peer (even unknown/unassociated) always yields
a Heartbeat Response echoing the request sequence number and local timestamp. -/
@[req "REQ-29244-6.2.2.2-003" "REQ-29244-6.2.2.3-001"]
theorem heartbeat_always_replies (s : PfcpNodeState) (req : HeartbeatRequest) :
    let (s', resp) := handleHeartbeatRequest s req
    s' = s ∧
    resp.header.messageType = msgTypeHeartbeatResp ∧
    resp.header.sequence = req.header.sequence ∧
    resp.header.seid = none ∧
    resp.recoveryTimestamp = s.recoveryTimestamp := by
  simp [handleHeartbeatRequest]

/-- A change of a stored Recovery Time Stamp by a Heartbeat Response means that it grew and that
the peer is flagged as restarted. -/
theorem recovery_timestamp_change_implies_restart (s : PfcpNodeState) (peer : NodeId)
    (resp : HeartbeatResponse) (oldAssoc newAssoc : Association) (old : RecoveryTimestamp)
    (hold : assocLookup s.associations peer = some oldAssoc)
    (hrt : oldAssoc.recoveryTimestamp = some old)
    (hnew : assocLookup (handleHeartbeatResponse s peer resp).1.associations peer = some newAssoc)
    (hchg : newAssoc.recoveryTimestamp ≠ oldAssoc.recoveryTimestamp) :
    old < resp.recoveryTimestamp ∧ newAssoc.peerRestarted = true ∧
      (handleHeartbeatResponse s peer resp).2 = true := by
  unfold handleHeartbeatResponse at hnew ⊢
  simp only [hold, hrt] at hnew ⊢
  by_cases hlt : old < resp.recoveryTimestamp
  · simp only [hlt, ↓reduceIte, assocLookup_set_self, Option.some.injEq] at hnew ⊢
    subst hnew
    exact ⟨trivial, rfl, trivial⟩
  · simp only [hlt, ↓reduceIte, hold, Option.some.injEq] at hnew
    subst hnew
    exact absurd rfl hchg

/-- A Recovery Time Stamp smaller than the stored one is discarded (TS 23.007 clause 19A). -/
theorem older_recovery_timestamp_discarded (s : PfcpNodeState) (peer : NodeId)
    (resp : HeartbeatResponse) (assoc : Association) (old : RecoveryTimestamp)
    (hold : assocLookup s.associations peer = some assoc)
    (hrt : assoc.recoveryTimestamp = some old) (hlt : resp.recoveryTimestamp < old) :
    handleHeartbeatResponse s peer resp = (s, false) := by
  have h : ¬ old < resp.recoveryTimestamp := Nat.lt_asymm hlt
  simp [handleHeartbeatResponse, hold, hrt, h]

/-- `publishLci` increments the LCSN iff the LCI payload changed (when already initialized). -/
@[req "REQ-29244-6.2.3.3.1-003" "REQ-29244-6.2.3.3.2.1-003" "REQ-29244-6.2.3.3.2.1-004"]
theorem publishLci_inc_seq_iff_changed (prev : LoadControlInfo) (newMetric : Nat)
    (newExt : List ExtParam) (genTime : Option Nat) :
    let next := publishLci (some prev) newMetric newExt genTime
    next.seqNum > prev.seqNum ↔ ¬(prev.metric == min newMetric 100 && prev.extParams == newExt) := by
  unfold publishLci
  by_cases hsame : (prev.metric == min newMetric 100 && prev.extParams == newExt) = true
  · simp [hsame]
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, iff_true]
    unfold nextLciSeq
    cases genTime with
    | none => simp
    | some t =>
      by_cases hgt : t > prev.seqNum
      · simp [hgt]
      · simp [hgt]

/-- `recvLci` overwrites the stored LCI when the incoming LCSN is strictly higher. -/
@[req "REQ-29244-6.2.3.3.1-005"]
theorem recvLci_updates_on_newer (table : List (NodeId × LoadControlInfo)) (peer : NodeId)
    (prev inc : LoadControlInfo) (hprev : assocLookup table peer = some prev)
    (hgt : inc.seqNum > prev.seqNum) :
    assocLookup (recvLci table peer inc false) peer = some inc := by
  have hc : lciChanged (some prev) inc = true := by simp [lciChanged, Nat.ne_of_lt hgt]
  simp [recvLci, hprev, hgt, hc, assocLookup_set_self]

/-- `recvLci` ignores stale or duplicate LCSNs when reset is not allowed. -/
@[req "REQ-29244-6.2.3.3.2.1-006" "REQ-29244-6.2.3.3.2.1-008"]
theorem recvLci_ignores_stale (table : List (NodeId × LoadControlInfo)) (peer : NodeId)
    (prev inc : LoadControlInfo) (hprev : assocLookup table peer = some prev)
    (hle : inc.seqNum ≤ prev.seqNum) :
    recvLci table peer inc false = table := by
  have hnot : ¬(inc.seqNum > prev.seqNum) := Nat.not_lt_of_ge hle
  simp [recvLci, hprev, hnot]

/-- `recvLci` accepts a lower LCSN when rollover or restart reset is signalled. -/
theorem recvLci_accepts_reset (table : List (NodeId × LoadControlInfo)) (peer : NodeId)
    (inc : LoadControlInfo) :
    assocLookup (recvLci table peer inc true) peer = some inc := by
  unfold recvLci
  cases assocLookup table peer with
  | none => exact assocLookup_set_self table peer inc
  | some prev => simp [assocLookup_set_self]

/-- After a Heartbeat Response reveals that `peer` restarted, its next Load Control
Information is stored whatever its sequence number. -/
theorem recvLci_after_restart (s : PfcpNodeState) (peer : NodeId) (resp : HeartbeatResponse)
    (inc : LoadControlInfo) (h : (handleHeartbeatResponse s peer resp).2 = true) :
    assocLookup (recvLci (handleHeartbeatResponse s peer resp).1.lciTable peer inc) peer =
      some inc := by
  have hclear : ∀ l : List (NodeId × LoadControlInfo),
      assocLookup (l.filter (·.1 != peer)) peer = none := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨k, v⟩ := x
      by_cases e : k = peer
      · rw [List.filter_cons_of_neg (by simp [e])]
        exact ih
      · rw [List.filter_cons_of_pos (by simp [e])]
        have e' : (peer == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm e)
        simp only [assocLookup, e', Bool.false_eq_true, ite_false]
        exact ih
  have htable : (handleHeartbeatResponse s peer resp).1.lciTable =
      s.lciTable.filter (·.1 != peer) := by
    unfold handleHeartbeatResponse at h ⊢
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · simp_all [PfcpNodeState.forgetControlInfo]
        · cases h
  rw [htable]
  unfold recvLci
  rw [hclear]
  exact assocLookup_set_self _ peer inc

/-- `publishOci` increments the OCSN iff the OCI payload changed (when already initialized). -/
@[req "REQ-29244-6.2.4.3.1-003" "REQ-29244-6.2.4.3.2.1-004" "REQ-29244-6.2.4.3.2.1-005"]
theorem publishOci_inc_seq_iff_changed (prev : OverloadControlInfo)
    (vp rm : Nat) (scope : Option NodeId) (ext : List ExtParam) (genTime : Option Nat) :
    let next := publishOci (some prev) vp rm scope ext genTime
    next.seqNum > prev.seqNum ↔
      ¬(prev.validityPeriod == vp &&
        prev.reductionMetric == min rm 100 &&
        prev.explicitNodeIdScope == scope &&
        prev.extParams == ext) := by
  unfold publishOci
  by_cases hsame :
      (prev.validityPeriod == vp &&
        prev.reductionMetric == min rm 100 &&
        prev.explicitNodeIdScope == scope &&
        prev.extParams == ext) = true
  · simp [hsame]
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, iff_true]
    unfold nextOciSeq
    cases genTime with
    | none => simp
    | some t =>
      by_cases hgt : t > prev.seqNum
      · simp [hgt]
      · simp [hgt]

/-- Without explicit Node ID scope, OCI defaults to the session's UP F-SEID entity IP. -/
theorem ociTargetKey_default_entity (entityIp : EntityAddr) :
    ociTargetKey entityIp none = .byEntity entityIp := rfl

/-- `recvOci` ignores stale or duplicate OCSNs while the stored OCI is still valid,
and therefore does not restart the validity timer. -/
@[req "REQ-29244-6.2.4.3.2.1-009" "REQ-29244-6.2.4.3.2.1-010"]
theorem recvOci_same_or_stale_keeps_timer (table : List (OciTargetKey × StoredOci))
    (key : OciTargetKey) (prev : StoredOci) (inc : OverloadControlInfo) (now : Nat)
    (hprev : assocLookup table key = some prev)
    (hvalid : now < prev.expiresAt)
    (hle : inc.seqNum ≤ prev.info.seqNum) :
    recvOci table key inc now false = table := by
  have hnot_gt : ¬(inc.seqNum > prev.info.seqNum) := Nat.not_lt_of_ge hle
  have hnot_exp : ¬(now ≥ prev.expiresAt) := Nat.not_le_of_gt hvalid
  simp [recvOci, hprev, hnot_gt, hnot_exp]

/-- Accepting a newer OCI restarts the validity timer to `now + inc.validityPeriod`. -/
@[req "REQ-29244-6.2.4.3.1-004" "REQ-29244-6.2.4.3.2.2-002"]
theorem recvOci_restarts_timer (table : List (OciTargetKey × StoredOci))
    (key : OciTargetKey) (prev : StoredOci) (inc : OverloadControlInfo) (now : Nat)
    (hprev : assocLookup table key = some prev)
    (hgt : inc.seqNum > prev.info.seqNum) :
    assocLookup (recvOci table key inc now false) key =
      some { info := inc, expiresAt := now + inc.validityPeriod } := by
  have hc : ociChanged (some prev) inc = true := by simp [ociChanged, Nat.ne_of_lt hgt]
  simp [recvOci, hprev, hgt, hc, assocLookup_set_self]

/-- `recvOci` accepts a lower OCSN on rollover or restart reset. -/
theorem recvOci_accepts_reset (table : List (OciTargetKey × StoredOci))
    (key : OciTargetKey) (inc : OverloadControlInfo) (now : Nat) :
    assocLookup (recvOci table key inc now true) key =
      some { info := inc, expiresAt := now + inc.validityPeriod } := by
  unfold recvOci
  cases assocLookup table key with
  | none => exact assocLookup_set_self table key _
  | some prev => simp [assocLookup_set_self]

/-- At or after `expiresAt`, the active overload condition is cleared. -/
@[req "REQ-29244-6.2.4.3.2.2-003"]
theorem activeOci_expired_is_none (table : List (OciTargetKey × StoredOci))
    (key : OciTargetKey) (s : StoredOci) (now : Nat)
    (hs : assocLookup table key = some s) (hexp : now ≥ s.expiresAt) :
    activeOci table key now = none := by
  have hnot : ¬(now < s.expiresAt) := Nat.not_lt_of_ge hexp
  simp [activeOci, hs, hnot]

/-- Response messages are never throttled. -/
@[req "REQ-29244-6.2.4.4.1-003" "REQ-29244-6.2.4.4.1-004"]
theorem throttle_never_drops_response (msg : CandidateMessage) (drop : Bool)
    (hresp : msg.isRequest = false) :
    throttleDecision msg drop = .send := by
  simp [throttleDecision, hresp]

/-- A 10% Overload Reduction Metric throttles 10 requests out of 100. -/
theorem lossDropCount_ten_percent : lossDropCount 100 10 = 10 := by
  decide

/-- Incoming Request without header priority receives `cfg.defaultPriority`. -/
@[req "REQ-29244-6.2.4.5.2-007"]
theorem effectivePriority_request_default (cfg : NodeConfig) (h : Header)
    (hp : h.priority = none) :
    effectivePriority cfg true h = cfg.defaultPriority := by
  simp [effectivePriority, signalledPriority, hp]

/-- Incoming Response without header priority inherits the Request's priority. -/
@[req "REQ-29244-6.2.4.5.2-008"]
theorem effectivePriority_response_inherits (cfg : NodeConfig) (h : Header)
    (reqPrio : Nat) (hp : h.priority = none) :
    effectivePriority cfg false h (some reqPrio) = reqPrio := by
  simp [effectivePriority, signalledPriority, hp]

/-- PFDs are shared across all CP functions because lookup ignores `cpNodeId`. -/
@[req "REQ-29244-6.2.5.1-004"]
theorem pfd_scope_shared_across_cps (s : PfcpNodeState) (cp1 cp2 : NodeId) (aid : AppId) :
    s.lookupPfd cp1 aid = s.lookupPfd cp2 aid := rfl

/-- An empty PFD Management Request clears all previously provisioned PFDs. -/
theorem handlePfdRequest_empty_clears_all (table : List (AppId × List PfdEntry))
    (active : List AppId) (upP cpP : Bool) (val : AppPfds → Bool) :
    (handlePfdRequest table active upP cpP val { appPfds := [] }).1 = [] := rfl

/-- Without mutual PAPFD support, a failing PFD Management Request leaves the
UP function's PFD table completely unchanged and returns an error cause. -/
@[req "REQ-29244-6.2.5.3-003"]
theorem handlePfdRequest_no_papfd_atomic (table : List (AppId × List PfdEntry))
    (active : List AppId) (upP cpP : Bool) (val : AppPfds → Bool)
    (req : PfdMgmtRequest) (bad : AppPfds) (restBad : List AppPfds)
    (hne : req.appPfds ≠ [])
    (hbad : (partitionAppPfds val req.appPfds).2 = bad :: restBad)
    (hnopapfd : (upP && cpP) = false) :
    let (table', resp, stops) := handlePfdRequest table active upP cpP val req
    table' = table ∧ resp.cause = .errorInvalid bad.appId ∧ stops = [] := by
  unfold handlePfdRequest
  cases he : req.appPfds with
  | nil => exact absurd he hne
  | cons x xs =>
    have hb : (partitionAppPfds val (x :: xs)).2 = bad :: restBad := by simpa [he] using hbad
    simp [hb, hnopapfd]

/-- With mutual PAPFD support, a partially failing PFD Management Request stores the valid
entries and returns `requestPartiallyAccepted` with the invalid App IDs reported as failed. -/
@[req "REQ-29244-6.2.5.3-004"]
theorem handlePfdRequest_papfd_partial (table : List (AppId × List PfdEntry))
    (active : List AppId) (val : AppPfds → Bool)
    (req : PfdMgmtRequest) (good bad : AppPfds) (restGood restBad : List AppPfds)
    (hne : req.appPfds ≠ [])
    (hgood : (partitionAppPfds val req.appPfds).1 = good :: restGood)
    (hbad : (partitionAppPfds val req.appPfds).2 = bad :: restBad) :
    let (table', resp, _) := handlePfdRequest table active true true val req
    table' = applyAppPfds table (good :: restGood) ∧
      resp.cause = .requestPartiallyAccepted ∧
      resp.failedAppIds = (bad :: restBad).map (·.appId) := by
  unfold handlePfdRequest
  cases he : req.appPfds with
  | nil => exact absurd he hne
  | cons x xs =>
    have hg : (partitionAppPfds val (x :: xs)).1 = good :: restGood := by simpa [he] using hgood
    have hb : (partitionAppPfds val (x :: xs)).2 = bad :: restBad := by simpa [he] using hbad
    simp [hg, hb]

/-- Load control and overload control activation flags are independent. -/
theorem nodeConfig_lc_oc_independent (lc oc : Bool) :
    let cfg : NodeConfig := { loadControlEnabled := lc, overloadControlEnabled := oc }
    cfg.loadControlEnabled = lc ∧ cfg.overloadControlEnabled = oc := ⟨rfl, rfl⟩

/-- `publishLci` clamps the Load Metric into `[0, 100]`. -/
theorem publishLci_metric_le_100 (cur : Option LoadControlInfo) (m : Nat)
    (ext : List ExtParam) (gt : Option Nat) (hcur : ∀ p, cur = some p → p.metric ≤ 100) :
    (publishLci cur m ext gt).metric ≤ 100 := by
  cases cur with
  | none => exact Nat.min_le_right _ _
  | some p =>
    unfold publishLci
    dsimp only
    split
    · exact hcur p rfl
    · exact Nat.min_le_right _ _

/-- `publishOci` clamps the Overload Reduction Metric into `[0, 100]`. -/
@[req "REQ-29244-6.2.4.3.2.3-001"]
theorem publishOci_metric_le_100 (cur : Option OverloadControlInfo) (vp rm : Nat)
    (sc : Option NodeId) (ext : List ExtParam) (gt : Option Nat)
    (hcur : ∀ p, cur = some p → p.reductionMetric ≤ 100) :
    (publishOci cur vp rm sc ext gt).reductionMetric ≤ 100 := by
  cases cur with
  | none => exact Nat.min_le_right _ _
  | some p =>
    unfold publishOci
    dsimp only
    split
    · exact hcur p rfl
    · exact Nat.min_le_right _ _

/-- On "Request accepted" the CP function holds as provisioned the PFDs that the UP function
installed, also after the empty request that deletes them all. -/
@[req "REQ-29244-6.2.5.2-002"]
theorem handlePfdResponse_accepted_matches_up (table : List (AppId × List PfdEntry))
    (apps : List AppId) (upP cpP : Bool) (validate : AppPfds → Bool) (req : PfdMgmtRequest)
    (h : (handlePfdRequest table apps upP cpP validate req).2.1.cause = .requestAccepted) :
    handlePfdResponse table req (handlePfdRequest table apps upP cpP validate req).2.1 =
      (handlePfdRequest table apps upP cpP validate req).1 := by
  cases he : req.appPfds with
  | nil => simp [handlePfdRequest, handlePfdResponse, he]
  | cons x xs =>
    cases hinv : (partitionAppPfds validate (x :: xs)).2 with
    | nil => simp [handlePfdRequest, handlePfdResponse, he, hinv]
    | cons b bs =>
      simp only [handlePfdRequest, he, hinv] at h
      split at h <;> cases h

/-- When the UP rejects a PFD Management Request without PAPFD, the CP keeps
its previously recorded PFD table unchanged. -/
theorem handlePfdResponse_error_keeps_table (prov : List (AppId × List PfdEntry))
    (req : PfdMgmtRequest) (bad : AppId) (resp : PfdMgmtResponse)
    (hc : resp.cause = .errorInvalid bad) :
    handlePfdResponse prov req resp = prov := by
  simp [handlePfdResponse, hc]

/-- On a partial acceptance the CP function records only the accepted PFDs as installed,
stores and logs the failed applications, and does not provision them to a UP function
without the PAPFD feature. -/
@[req "REQ-29244-6.2.5.2-003" "REQ-29244-5.42-004"]
theorem handlePfdResponseAtCp_partial (s : CpPfdState) (req : PfdMgmtRequest)
    (resp : PfdMgmtResponse) (hc : resp.cause = .requestPartiallyAccepted) :
    let s' := handlePfdResponseAtCp s req resp
    s'.provisioned = applyAppPfds s.provisioned
        (req.appPfds.filter fun a => resp.acceptedAppIds.contains a.appId) ∧
      s'.failed = s.failed ++ resp.failedAppIds ∧
      s'.errorLog = s.errorLog ++ resp.failedAppIds ∧
      ∀ apps a, a ∈ pfdsForUpFunction s'.failed false apps → a.appId ∉ resp.failedAppIds := by
  refine ⟨by simp [handlePfdResponseAtCp, handlePfdResponse, hc],
    by simp [handlePfdResponseAtCp, hc], by simp [handlePfdResponseAtCp, hc], ?_⟩
  intro apps a ha hf
  simp only [pfdsForUpFunction, List.mem_filter, Bool.false_or] at ha
  simp [handlePfdResponseAtCp, hc, hf] at ha

/-- A table filtered of every entry of key `k` no longer holds `k`. -/
theorem assocLookup_filter_dropped {K V : Type} [BEq K] [LawfulBEq K]
    (m : List (K × V)) (p : K × V → Bool) (k : K) (h : ∀ v, p (k, v) = false) :
    assocLookup (m.filter p) k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk; simp [h v', ih]
    · rw [List.filter_cons]; split <;> simp [assocLookup, hk, ih]

/-- A lower LCSN is received and taken after a roll-over of the peer's counter, and after a
restart of the peer has made the receiver forget what it stored. -/
@[req "REQ-29244-6.2.3.3.2.1-009"]
theorem handlePiggybackLci_accepts_reset (s : PfcpNodeState) (peer : NodeId)
    (prev inc : LoadControlInfo) (entities : List EntityAddr) :
    (assocLookup s.lciTable peer = some prev → prev.seqNum - inc.seqNum > 2 ^ 31 →
      assocLookup (handlePiggybackLci s peer { lci := some inc }).lciTable peer = some inc) ∧
    assocLookup (handlePiggybackLci (s.forgetControlInfo peer entities) peer
      { lci := some inc }).lciTable peer = some inc := by
  constructor
  · intro hprev hroll
    have hr : seqRolledOver prev.seqNum inc.seqNum = true := decide_eq_true hroll
    simp [handlePiggybackLci, recvLci, hprev, hr, assocLookup_set_self]
  · have hnone : assocLookup (s.forgetControlInfo peer entities).lciTable peer = none :=
      assocLookup_filter_dropped _ _ _ (fun _ => by simp)
    simp [handlePiggybackLci, recvLci, hnone, assocLookup_set_self]

/-- A lower OCSN is received and taken after a roll-over of the peer's counter, and after a
restart of the peer has made the receiver forget what it stored. -/
@[req "REQ-29244-6.2.4.3.2.1-011"]
theorem handlePiggybackOci_accepts_reset (s : PfcpNodeState) (ip : EntityAddr)
    (prev : StoredOci) (inc : OverloadControlInfo) (now : Nat) (peer : NodeId)
    (entities : List EntityAddr) (key : OciTargetKey)
    (hkey : key = ociTargetKey ip inc.explicitNodeIdScope) :
    (assocLookup s.ociTable key = some prev → prev.info.seqNum - inc.seqNum > 2 ^ 31 →
      assocLookup (handlePiggybackOci s ip { oci := some inc } now).ociTable key =
        some { info := inc, expiresAt := now + inc.validityPeriod }) ∧
    (key = .byNode peer ∨ (∃ e ∈ entities, key = .byEntity e) →
      assocLookup (handlePiggybackOci (s.forgetControlInfo peer entities) ip
        { oci := some inc } now).ociTable key =
        some { info := inc, expiresAt := now + inc.validityPeriod }) := by
  subst hkey
  constructor
  · intro hprev hroll
    have hr : seqRolledOver prev.info.seqNum inc.seqNum = true := decide_eq_true hroll
    simp [handlePiggybackOci, recvOci, hprev, hr, assocLookup_set_self]
  · intro hdrop
    have hnone : assocLookup (s.forgetControlInfo peer entities).ociTable
        (ociTargetKey ip inc.explicitNodeIdScope) = none := by
      apply assocLookup_filter_dropped
      intro _
      rcases hdrop with h | ⟨e, he, h⟩
      · simp [h]
      · simp only [h, Bool.and_eq_false_imp, Bool.not_eq_false', List.any_eq_true]
        intro _
        exact ⟨e, he, by simp⟩
    simp [handlePiggybackOci, recvOci, hnone, assocLookup_set_self]

end FiveGLean.TS29244
