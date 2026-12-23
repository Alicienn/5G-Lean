/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Sidelink

/-!
# TS 36.331 clauses 5.10.1, 5.10.3, 5.10.4 and 5.10.12: when and where to listen

The conditions under which a UE may operate on the sidelink, the pools it
monitors, and theorems about the transmission pools of `Sidelink.txResources`.
A pool is a number; suitability and coverage are inputs.
-/

namespace FiveGLean.TS36331.Procs.SidelinkConditions

open FiveGLean.TS36331.Sidelink (Ctx Choice txResources pick)

/-- PLMN of the cell selected on the sidelink frequency. -/
inductive Plmn
  | registered
  | equivalent
  | other
  | none
  deriving Repr, DecidableEq

def Plmn.home (p : Plmn) : Bool := p == .registered || p == .equivalent

/-- What the UE knows of its camping or serving situation. -/
structure View where
  hasServingCell : Bool
  idle : Bool
  servingSuitable : Bool
  selectedPlmn : Plmn
  /-- Out of coverage on the frequency of the operation. -/
  outOfCoverage : Bool
  /-- The serving cell is on that frequency. -/
  servingOnFreq : Bool
  /-- The conditions of the limited service state are fulfilled. -/
  limitedService : Bool

/-- Sidelink communication (clause 5.10.1a). -/
@[req "REQ-36331-5.10.1-001"]
def communicationAllowed (v : View) : Bool :=
  !v.hasServingCell ||
    (v.servingSuitable && (v.selectedPlmn.home || v.outOfCoverage)) ||
    (v.idle && v.limitedService && (v.servingOnFreq || v.outOfCoverage))

/-- PS related discovery (clause 5.10.1b): any PLMN will do. -/
@[req "REQ-36331-5.10.1-002"]
def psDiscoveryAllowed (v : View) : Bool :=
  !v.hasServingCell ||
    (v.servingSuitable && (v.selectedPlmn != .none || v.outOfCoverage)) ||
    (v.idle && v.limitedService && (v.servingOnFreq || v.outOfCoverage))

/-- Non-PS discovery (clause 5.10.1c) always needs a suitable serving cell and a
selected cell. -/
@[req "REQ-36331-5.10.1-003"]
def nonPsDiscoveryAllowed (v : View) : Bool :=
  v.hasServingCell && v.servingSuitable && v.selectedPlmn != .none

/-- V2X sidelink communication (clause 5.10.1d). -/
@[req "REQ-36331-5.10.1-004"]
def v2xAllowed (v : View) : Bool :=
  !v.hasServingCell ||
    (v.servingSuitable && (v.selectedPlmn.home || v.outOfCoverage)) ||
    (v.limitedService && (v.servingOnFreq || v.outOfCoverage))

theorem nonPs_needs_serving_cell (v : View) (h : v.hasServingCell = false) :
    nonPsDiscoveryAllowed v = false ∧ communicationAllowed v = true := by
  simp [nonPsDiscoveryAllowed, communicationAllowed, h]

/-! ## Monitoring for sidelink communication (clause 5.10.3) -/

/-- The pools monitored: `commRxPool` of the chosen cell in coverage, the
preconfigured ones otherwise. -/
@[req "REQ-36331-5.10.3-001" "REQ-36331-5.10.3-002"]
def communicationRxPools (allowed inCoverage : Bool) (commRxPool preconfigured : List Nat) :
    List Nat :=
  if !allowed then [] else if inCoverage then commRxPool else preconfigured

@[req "REQ-36331-5.10.3-003"]
theorem rx_out_of_coverage (rx pre : List Nat) :
    communicationRxPools true false rx pre = pre := rfl

/-! ## Transmission pools (clause 5.10.4) -/

/-- Who transmits: a non relay UE with data, or a relay or remote UE that meets
the relay conditions. -/
@[req "REQ-36331-5.10.4-001"]
def mustTransmit (configured hasData relay relayConditions : Bool) : Bool :=
  configured && (if relay then relayConditions else hasData)

@[req "REQ-36331-5.10.4-006"]
theorem common_all_entries (c : Ctx) (p : Nat) (rest : List Nat) (hc : c.inCoverage = true)
    (hp : c.onPCell = false) (hl : c.common = p :: rest) (hr : c.priority = true) :
    txResources c = .pools (p :: rest) := by
  simp [txResources, pick, hc, hp, hl, hr]

@[req "REQ-36331-5.10.4-007"]
theorem common_first_entry (c : Ctx) (p : Nat) (rest : List Nat) (hc : c.inCoverage = true)
    (hp : c.onPCell = false) (hl : c.common = p :: rest) (hr : c.priority = false) :
    txResources c = .pools [p] := by
  simp [txResources, pick, hc, hp, hl, hr]

/-- Without normal common pools the exceptional pool serves while the connection
is being established. -/
@[req "REQ-36331-5.10.4-008" "REQ-36331-5.10.4-009"]
theorem exceptional_while_establishing (c : Ctx) (p : Nat) (hc : c.inCoverage = true)
    (hp : c.onPCell = false) (hl : c.common = []) (he : c.establishing = true)
    (hx : c.exceptional = some p) : txResources c = .pools [p] := by
  simp [txResources, hc, hp, hl, he, hx]

/-- What the UE transmits with and the timing it follows: that of the selected
SyncRef UE, or its own without one. -/
def timedTx {α : Type} (c : Ctx) (syncRefTiming : Option α) (ownTiming : α) : Choice × α :=
  (txResources c, syncRefTiming.getD ownTiming)

@[req "REQ-36331-5.10.4-010"]
theorem preconfigured_all_entries {α : Type} (c : Ctx) (p : Nat) (rest : List Nat)
    (syncRefTiming : Option α) (ownTiming : α)
    (hc : c.inCoverage = false) (hl : c.preconfigured = p :: rest) (hr : c.priority = true) :
    timedTx c syncRefTiming ownTiming =
      (.pools (p :: rest), syncRefTiming.getD ownTiming) := by
  simp [timedTx, txResources, pick, hc, hl, hr]

@[req "REQ-36331-5.10.4-011"]
theorem preconfigured_first_entry {α : Type} (c : Ctx) (p : Nat) (rest : List Nat)
    (syncRefTiming : Option α) (ownTiming : α)
    (hc : c.inCoverage = false) (hl : c.preconfigured = p :: rest) (hr : c.priority = false) :
    timedTx c syncRefTiming ownTiming = (.pools [p], syncRefTiming.getD ownTiming) := by
  simp [timedTx, txResources, pick, hc, hl, hr]

/-! ## Monitoring for V2X sidelink communication (clause 5.10.12) -/

/-- Where the pools for V2X reception can come from. -/
structure V2xRx where
  /-- `v2x-CommRxPool` of the frequency in `v2x-InterFreqInfoList`. -/
  interFreq : Option (List Nat)
  /-- `v2x-CommRxPool` broadcast in `sl-V2X-ConfigCommon`. -/
  broadcast : List Nat
  /-- `v2x-CommRxPool` of `mobilityControlInfoV2X`. -/
  handover : List Nat
  preconfigured : List Nat

@[req "REQ-36331-5.10.12-001" "REQ-36331-5.10.12-002" "REQ-36331-5.10.12-003"
  "REQ-36331-5.10.12-004"]
def v2xRxPools (allowed inCoverage : Bool) (c : V2xRx) : List Nat :=
  if !allowed then []
  else match c.interFreq with
    | some p => p
    | none => if inCoverage then c.broadcast ++ c.handover else c.preconfigured

@[req "REQ-36331-5.10.12-005"]
theorem v2x_rx_preconfigured (c : V2xRx) (h : c.interFreq = none) :
    v2xRxPools true false c = c.preconfigured := by
  simp [v2xRxPools, h]

end FiveGLean.TS36331.Procs.SidelinkConditions
