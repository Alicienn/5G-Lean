/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.10.5, 5.10.6 and 5.10.13.3: sidelink discovery resources

Which pool the UE monitors or transmits discovery announcements on, how it picks
a pool from a list and which cell it takes as reference. A pool is a number.
-/

namespace FiveGLean.TS36331.Procs.SidelinkDiscovery

/-! ## Monitoring (clause 5.10.5) -/

/-- Non-PS monitoring: the inter-frequency pool indicated by the PCell or camped
cell, otherwise `discRxPool` of the cell used for monitoring. -/
@[req "REQ-36331-5.10.5-001" "REQ-36331-5.10.5-002" "REQ-36331-5.10.5-003"]
def nonPsRxPool (interFreqNonPs cellRxPool : Option Nat) : Option Nat :=
  interFreqNonPs.orElse fun _ => cellRxPool

/-- PS monitoring. -/
@[req "REQ-36331-5.10.5-006" "REQ-36331-5.10.5-007" "REQ-36331-5.10.5-008"
  "REQ-36331-5.10.5-009"]
def psRxPool (outOfCoverage nonRelayConfigured : Bool) (preconfigured : Nat)
    (interFreqPs cellRxPoolPs : Option Nat) : Option Nat :=
  if outOfCoverage then some preconfigured
  else match nonRelayConfigured, interFreqPs with
    | true, some p => some p
    | _, _ => cellRxPoolPs

/-- Whether monitoring or transmitting uses gaps or must leave normal operation
untouched. -/
inductive GapUse
  | gaps (config : Nat)
  | withoutAffecting
  deriving Repr, DecidableEq

/-- Discovery gaps serve a concerned frequency only when they are configured and
the UE requires them; monitoring (`discRxGapConfig`) and transmission
(`discTxGapConfig`) follow the same rule. -/
def gapUse (config : Option Nat) (needsGaps : Bool) : GapUse :=
  match config, needsGaps with
  | some c, true => .gaps c
  | _, _ => .withoutAffecting

@[req "REQ-36331-5.10.5-004" "REQ-36331-5.10.5-010" "REQ-36331-5.10.6-012"
  "REQ-36331-5.10.6-030"]
theorem gaps_iff_configured_and_needed (config : Option Nat) (needs : Bool) (c : Nat) :
    gapUse config needs = .gaps c ↔ config = some c ∧ needs = true := by
  cases config <;> cases needs <;> simp [gapUse]

@[req "REQ-36331-5.10.5-005" "REQ-36331-5.10.5-011" "REQ-36331-5.10.6-013"
  "REQ-36331-5.10.6-031"]
theorem otherwise_without_affecting (config : Option Nat) (needs : Bool)
    (h : config = none ∨ needs = false) : gapUse config needs = .withoutAffecting := by
  rcases h with h | h
  · subst h; rfl
  · subst h; cases config <;> rfl

/-! ## Transmission (clause 5.10.6) -/

/-- Where the announcement goes. -/
inductive Resource
  | assigned
  /-- One entry selected from a pool list (clause 5.10.6a). -/
  | select (pools : List Nat)
  deriving Repr, DecidableEq

/-- Dedicated configuration for a frequency. -/
inductive Dedicated
  | scheduled
  | ueSelected (pools : List Nat)
  deriving Repr, DecidableEq

def Dedicated.resource : Dedicated → Resource
  | .scheduled => .assigned
  | .ueSelected p => .select p

/-- Non-PS announcements on one frequency. -/
structure NonPs where
  /-- The frequency is the serving or primary one. -/
  onPrimary : Bool
  cellSuitable : Bool
  connected : Bool
  t300Running : Bool
  dedicated : Option Dedicated
  /-- `discTxPoolCommon` of the serving cell. -/
  servingCommon : Option (List Nat)
  /-- The conditions of clause 5.10.1c. -/
  allowed : Bool
  /-- `discTxPoolCommon` of `discInterFreqList` or of the cell selected on the
  frequency. -/
  otherCommon : Option (List Nat)

@[req "REQ-36331-5.10.6-001" "REQ-36331-5.10.6-024" "REQ-36331-5.10.6-025"
  "REQ-36331-5.10.6-026"]
def nonPsResource (c : NonPs) : Option Resource :=
  if c.onPrimary then
    if !c.cellSuitable then none
    else if c.connected then c.dedicated.map Dedicated.resource
    else if !c.t300Running then c.servingCommon.map .select
    else none
  else if !c.allowed then none
  else match c.dedicated with
    | some d => some d.resource
    | none => c.otherCommon.map .select

/-- On other frequencies dedicated resources come first, then common pools, and
only under the conditions for non-PS discovery. -/
@[req "REQ-36331-5.10.6-027" "REQ-36331-5.10.6-028" "REQ-36331-5.10.6-029"]
theorem nonPs_other_frequency (c : NonPs) (h : c.onPrimary = false) :
    nonPsResource c = if c.allowed then
      (c.dedicated.map Dedicated.resource).orElse (fun _ => c.otherCommon.map .select)
      else none := by
  cases hd : c.dedicated <;> cases ha : c.allowed <;> simp [nonPsResource, h, hd, ha]

/-- PS announcements. -/
structure Ps where
  outOfCoverage : Bool
  onPrimary : Bool
  connected : Bool
  /-- The conditions of clause 5.10.1b. -/
  allowed : Bool
  nonRelay : Bool
  actingAsRelay : Bool
  relayThresholdMet : Bool
  /-- Selecting or having a relay UE. -/
  remote : Bool
  remoteThresholdMet : Bool
  poolDedicated : Option (List Nat)
  /-- `discTxPoolPS-Common` of the serving cell. -/
  servingCommon : Option (List Nat)
  dedicated : Option Dedicated
  interFreqCommon : Option (List Nat)
  cellCommon : Option (List Nat)

def Ps.relayOk (c : Ps) : Bool :=
  c.actingAsRelay && (c.connected || c.relayThresholdMet)

/-- Who may announce on the primary frequency. -/
def Ps.primaryRole (c : Ps) : Bool :=
  c.nonRelay || c.relayOk || (c.remote && c.remoteThresholdMet)

/-- On the serving or primary frequency: a dedicated or, in idle, the common
pool before scheduled resources. -/
@[req "REQ-36331-5.10.6-002" "REQ-36331-5.10.6-006" "REQ-36331-5.10.6-007"]
def psPrimary (c : Ps) : Option Resource :=
  if !c.onPrimary || c.outOfCoverage || !c.allowed || !c.primaryRole then none
  else match c.poolDedicated, c.connected, c.servingCommon with
    | some p, _, _ => some (.select p)
    | none, false, some p => some (.select p)
    | _, _, _ => if c.dedicated == some .scheduled then some .assigned else none

/-- On other frequencies only non relay announcements are made. -/
@[req "REQ-36331-5.10.6-008" "REQ-36331-5.10.6-009" "REQ-36331-5.10.6-010"
  "REQ-36331-5.10.6-011"]
def psOther (c : Ps) : Option Resource :=
  if c.onPrimary || c.outOfCoverage || !c.allowed || !c.nonRelay then none
  else match c.dedicated, c.interFreqCommon with
    | some d, _ => some d.resource
    | none, some p => some (.select p)
    | none, none => c.cellCommon.map .select

theorem psOther_needs_non_relay (c : Ps) (r : Resource) (h : psOther c = some r) :
    c.nonRelay = true := by
  unfold psOther at h
  split at h <;> simp_all

/-- Out of coverage a preconfigured pool is drawn at random and timed by the
SyncRef UE, or by the UE itself without one. -/
@[req "REQ-36331-5.10.6-003" "REQ-36331-5.10.6-004" "REQ-36331-5.10.6-005"]
def psPreconfigured (c : Ps) (preconfigDisc : List Nat) (draw : Nat) (syncRef : Option Nat)
    (ownTiming : Nat) : Option (Nat × Nat) :=
  if c.outOfCoverage && c.allowed && (c.nonRelay || c.remote) then
    preconfigDisc[draw % preconfigDisc.length]?.map (·, syncRef.getD ownTiming)
  else none

theorem preconfigured_pool_listed (c : Ps) (l : List Nat) (d : Nat) (s : Option Nat)
    (o p t : Nat) (h : psPreconfigured c l d s o = some (p, t)) :
    p ∈ l ∧ t = s.getD o := by
  unfold psPreconfigured at h
  split at h
  · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨List.mem_of_getElem? hq, rfl⟩
  · cases h

/-- Without the conditions of clause 5.10.1b nothing is announced, whichever
branch would apply. -/
theorem ps_needs_conditions (c : Ps) (h : c.allowed = false) (pre : List Nat) (draw : Nat)
    (ref : Option Nat) (own : Nat) :
    psPrimary c = none ∧ psOther c = none ∧ psPreconfigured c pre draw ref own = none := by
  simp [psPrimary, psOther, psPreconfigured, h]

/-! ## Pool selection (clause 5.10.6a) -/

structure RsrpPool where
  id : Nat
  threshLow : Int
  threshHigh : Int
  deriving Repr, DecidableEq

def RsrpPool.covers (p : RsrpPool) (rsrp : Int) : Bool :=
  decide (p.threshLow ≤ rsrp) && decide (rsrp ≤ p.threshHigh)

/-- With `rsrpBased` the pool whose window holds the filtered RSRP of the
reference cell, otherwise a uniform random draw. -/
@[req "REQ-36331-5.10.6-014" "REQ-36331-5.10.6-015" "REQ-36331-5.10.6-016"
  "REQ-36331-5.10.6-017"]
def selectPool (rsrpBased : Bool) (rsrp : Int) (draw : Nat) (pools : List RsrpPool) :
    Option RsrpPool :=
  if rsrpBased then pools.find? (·.covers rsrp) else pools[draw % pools.length]?

theorem selected_is_configured (b : Bool) (r : Int) (d : Nat) (l : List RsrpPool)
    (p : RsrpPool) (h : selectPool b r d l = some p) : p ∈ l := by
  unfold selectPool at h
  split at h
  · exact List.mem_of_find?_eq_some h
  · exact List.mem_of_getElem? h

theorem rsrp_selection_covers (r : Int) (d : Nat) (l : List RsrpPool) (p : RsrpPool)
    (h : selectPool true r d l = some p) : p.threshLow ≤ r ∧ r ≤ p.threshHigh := by
  have hc : l.find? (·.covers r) = some p := by simpa [selectPool] using h
  have := List.find?_some hc
  simpa [RsrpPool.covers] using this

/-! ## Reference cells (clauses 5.10.6b and 5.10.13.3) -/

/-- What gives synchronisation and downlink measurements. -/
inductive Reference
  | pcell
  | scell
  /-- The cell named by `discTxRefCarrierDedicated`. -/
  | dedicatedCell (cell : Nat)
  | servingCell
  /-- The downlink frequency paired with the transmission frequency. -/
  | pairedDl
  deriving Repr, DecidableEq

inductive Carrier
  | primary
  | secondary
  | other
  deriving Repr, DecidableEq

@[req "REQ-36331-5.10.6-018" "REQ-36331-5.10.6-019" "REQ-36331-5.10.6-020"
  "REQ-36331-5.10.6-021"]
def discoveryReference (carrier : Carrier) (dedicatedRef : Option Nat)
    (commonRef : Bool) : Reference :=
  match carrier with
  | .primary => .pcell
  | .secondary => .scell
  | .other => match dedicatedRef with
    | some c => .dedicatedCell c
    | none => if commonRef then .servingCell else .pairedDl

@[req "REQ-36331-5.10.6-022" "REQ-36331-5.10.6-023"]
theorem discovery_reference_without_dedicated (common : Bool) :
    discoveryReference .other none common = if common then .servingCell else .pairedDl := rfl

@[req "REQ-36331-5.10.13.3-001" "REQ-36331-5.10.13.3-002" "REQ-36331-5.10.13.3-003"
  "REQ-36331-5.10.13.3-004"]
def v2xReference (carrier : Carrier) (inCoverage connected : Bool) : Reference :=
  let serving := if connected then Reference.pcell else Reference.servingCell
  match carrier with
  | .primary => serving
  | .secondary => .scell
  | .other => if inCoverage then .pairedDl else serving

@[req "REQ-36331-5.10.13.3-005"]
theorem v2x_reference_out_of_coverage (connected : Bool) :
    v2xReference .other false connected = if connected then .pcell else .servingCell := rfl

end FiveGLean.TS36331.Procs.SidelinkDiscovery
