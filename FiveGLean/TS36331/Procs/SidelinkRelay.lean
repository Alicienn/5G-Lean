/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.10.10 and 5.10.11: sidelink relay and remote UE

The radio conditions under which a UE acts as relay or remote UE, what it tells
upper layers about usable resources, and the selection of a relay.
-/

namespace FiveGLean.TS36331.Procs.SidelinkRelay

/-! ## Thresholds (clauses 5.10.10.4 and 5.10.11.5) -/

/-- `relayUE-Config`: optional thresholds on the RSRP of the PCell or camped
cell, with their hysteresis. -/
structure RelayThresholds where
  high : Option Int
  low : Option Int
  hystMax : Nat
  hystMin : Nat

/-- The relay UE condition: entered inside the window narrowed by the hysteresis,
left outside the window. -/
@[req "REQ-36331-5.10.10.4-001" "REQ-36331-5.10.10.4-002" "REQ-36331-5.10.10.4-003"
  "REQ-36331-5.10.10.4-004"]
def relayCondition (c : RelayThresholds) (met : Bool) (rsrp : Int) : Bool :=
  if !met then
    (match c.high with | some h => decide (rsrp < h - c.hystMax) | none => true) &&
      (match c.low with | some l => decide (l + c.hystMin < rsrp) | none => true)
  else
    !((match c.high with | some h => decide (h < rsrp) | none => false) ||
      (match c.low with | some l => decide (rsrp < l) | none => false))

/-- A measurement that enters the condition does not leave it: the hysteresis
prevents oscillation. -/
theorem relay_entry_is_stable (c : RelayThresholds) (rsrp : Int)
    (h : relayCondition c false rsrp = true) : relayCondition c true rsrp = true := by
  obtain ⟨high, low, mx, mn⟩ := c
  cases high <;> cases low <;> simp [relayCondition] at h ⊢ <;> omega

structure RemoteThresholds where
  high : Option Int
  hystMax : Nat

@[req "REQ-36331-5.10.11.5-001" "REQ-36331-5.10.11.5-002" "REQ-36331-5.10.11.5-003"]
def remoteCondition (c : RemoteThresholds) (met : Bool) (rsrp : Int) : Bool :=
  match c.high with
  | none => true
  | some h => if met then decide (rsrp ≤ h) else decide (rsrp < h - c.hystMax)

theorem remote_entry_is_stable (c : RemoteThresholds) (rsrp : Int)
    (h : remoteCondition c false rsrp = true) : remoteCondition c true rsrp = true := by
  obtain ⟨high, mx⟩ := c
  cases high <;> simp [remoteCondition] at h ⊢
  omega

/-! ## Telling upper layers about resources (clauses 5.10.10 and 5.10.11) -/

structure Resources where
  outOfCoverage : Bool
  idle : Bool
  connected : Bool
  cellSuitable : Bool
  /-- `commTxResources` configured with `commTxAllowRelayDedicated` true. -/
  dedicatedRelayComm : Bool
  /-- SIB18 has `commTxPoolNormalCommon` and `commTxAllowRelayCommon`. -/
  commonRelayComm : Bool
  /-- SIB19 has `discConfigRelay`. -/
  discConfigRelay : Bool
  /-- SIB19 has `discConfigPS` with `discTxPoolPS-Common`. -/
  psCommonPool : Bool
  dedicatedPs : Bool
  /-- Preconfigured with `discTxPoolList` and `preconfigRelay`. -/
  preconfiguredRelay : Bool

@[req "REQ-36331-5.10.10.2-001"]
def relayCommResources (r : Resources) : Bool := r.connected && r.dedicatedRelayComm

@[req "REQ-36331-5.10.10.3-001"]
def relayDiscoveryResources (r : Resources) (threshold : Bool) : Bool :=
  (r.idle && r.cellSuitable && r.psCommonPool && r.discConfigRelay && threshold) ||
    (r.connected && r.dedicatedPs)

@[req "REQ-36331-5.10.11.2-001"]
def remoteCommResources (r : Resources) (threshold : Bool) : Bool :=
  (r.outOfCoverage && r.preconfiguredRelay) ||
    (r.idle && r.cellSuitable && r.commonRelayComm && r.discConfigRelay && threshold) ||
    (r.connected && r.dedicatedRelayComm)

@[req "REQ-36331-5.10.11.3-001"]
def remoteDiscoveryResources (r : Resources) (threshold : Bool) : Bool :=
  (r.outOfCoverage && r.preconfiguredRelay) ||
    (r.idle && r.cellSuitable && r.psCommonPool && r.discConfigRelay && threshold) ||
    (r.connected && r.dedicatedPs)

/-! ## Relay selection (clause 5.10.11.4) -/

/-- A remote UE searches out of coverage, or when the serving cell used for
sidelink is weak. -/
@[req "REQ-36331-5.10.11.4-001" "REQ-36331-5.10.11.4-002"]
def searchesRelay (outOfCoverage servingUsed : Bool) (rsrp threshHigh : Int) : Bool :=
  outOfCoverage || (servingUsed && decide (rsrp < threshHigh))

/-- The relay selected after a search. `bad` says that the current one is too
weak or rejected by upper layers; candidates carry their SD-RSRP. -/
@[req "REQ-36331-5.10.11.4-003" "REQ-36331-5.10.11.4-004" "REQ-36331-5.10.11.4-005"]
def selectRelay (current : Option Nat) (bad : Bool) (detected : List (Nat × Int))
    (qRxLevMin minHyst : Int) : Option Nat :=
  let good := detected.filter fun (_, rsrp) => decide (qRxLevMin + minHyst < rsrp)
  match current with
  | none => good.head?.map (·.1)
  | some c =>
    if bad then good.head?.map (·.1) else if good.isEmpty then none else some c

/-- A newly selected relay is above the minimum by the hysteresis. -/
theorem new_relay_exceeds (d : List (Nat × Int)) (q h : Int) (i : Nat) (b : Bool)
    (hs : selectRelay none b d q h = some i) : ∃ rsrp, (i, rsrp) ∈ d ∧ q + h < rsrp := by
  simp only [selectRelay] at hs
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
  have := List.mem_filter.mp (List.mem_of_head? hx)
  exact ⟨x.2, this.1, by simpa using this.2⟩

end FiveGLean.TS36331.Procs.SidelinkRelay
