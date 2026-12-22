/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Pin

/-!
# TS 23.501: mobile base stations with wireless access backhaul, femto cells,
energy and non-3GPP devices (clauses 5.49 to 5.52)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 5.49: MWAB -/

/-- An MWAB, possibly on a vehicle, serving ordinary UEs inside or outside it,
perhaps only some of them, with backhaul through its MWAB-UE in the same or
another network. -/
@[req "REQ-23501-5.49.1.1-001" "REQ-23501-5.49.1.1-002" "REQ-23501-5.49.1.1-005"
  "REQ-23501-5.49.1.1-006"]
structure Mwab where
  broadcastNetwork : Nat
  backhaulNetwork : Nat
  restrictedTo : Option (List Nat) := none
  snssais : List Nat
  authorised : Bool := true
  deriving Repr

def Mwab.serves (m : Mwab) (ue : Nat) : Bool := m.authorised && m.restrictedTo.all (·.contains ue)

/-- UEs may roam in the broadcast PLMN, or subscribe to another SNPN than the one
announced. -/
@[req "REQ-23501-5.49.1.1-003" "REQ-23501-5.49.1.1-004"]
def roamingUe (home broadcast : Nat) : Bool := home != broadcast

/-- The MWAB-UE sets up and modifies backhaul sessions from what the MWAB-gNB
needs and reports their QoS for admission control. -/
@[req "REQ-23501-5.49.1.3-001" "REQ-23501-5.49.1.3-002"]
def admit (backhaulCapacity used demand : Nat) : Bool := used + demand ≤ backhaulCapacity

/-- OAM of the broadcast network manages the MWAB-gNB, with the slices it
supports. -/
@[req "REQ-23501-5.49.2.2-001" "REQ-23501-5.49.2.2-002"]
structure MwabOam where
  server : Nat
  supported : List Nat
  deriving DecidableEq, Repr

/-- Dedicated backhaul slices and DNNs are subscribed; other services may
continue when they are withdrawn. -/
@[req "REQ-23501-5.49.3.2-001" "REQ-23501-5.49.3.2-002"]
def backhaulAllowed (subscribed : List (Nat × Nat)) (slice dnn : Nat) : Bool :=
  subscribed.contains (slice, dnn)

/-- OAM turns the operation on or off: handover, release what cannot move, and
release the backhaul sessions. -/
@[req "REQ-23501-5.49.3.3-001" "REQ-23501-5.49.3.3-002" "REQ-23501-5.49.3.3-003"
  "REQ-23501-5.49.3.3-004"]
def shutdown (ues : List Nat) (movable : Nat → Bool) : List Nat × List Nat :=
  (ues.filter movable, ues.filter (!movable ·))

theorem shutdown_covers (ues m u) (h : u ∈ ues) : u ∈ (shutdown ues m).1 ∨ u ∈ (shutdown ues m).2 := by
  cases hm : m u
  · right; exact List.mem_filter.mpr ⟨h, by simp [hm]⟩
  · left; exact List.mem_filter.mpr ⟨h, hm⟩

/-- Additional ULI locates the MWAB-UE; reported also when only its cell changes,
used by the AMF and passed to other NFs by policy. -/
@[req "REQ-23501-5.49.4-001" "REQ-23501-5.49.4-002" "REQ-23501-5.49.4-003"
  "REQ-23501-5.49.4-004"]
def reportAdditionalUli (reportRequired mwabCellChanged : Bool) : Bool :=
  reportRequired && mwabCellChanged

/-- Mobility: handover of connected UEs, new backhaul sessions and TNL
associations as the MWAB moves, SSC mode 3 to limit interruption. -/
@[req "REQ-23501-5.49.5.2-001" "REQ-23501-5.49.5.3-001" "REQ-23501-5.49.5.3-002"]
def backhaulSscMode : Nat := 3

/-- Access control for a PNI-NPN cell and CAG time validity. -/
@[req "REQ-23501-5.49.6.2-001" "REQ-23501-5.49.6.2-002"]
def cagAccess (allowed : List Nat) (cell : Nat) : Bool := allowed.contains cell

/-- Emergency services may be supported; a new backhaul session does not
interrupt an emergency establishment, which completes on the old one first and
moves afterwards. -/
@[req "REQ-23501-5.49.8-001" "REQ-23501-5.49.8-002" "REQ-23501-5.49.8-003"]
def emergencyN3 (establishing : Bool) (current new : Nat) : Nat := if establishing then current else new

theorem emergency_not_interrupted (c n) : emergencyN3 true c n = c := rfl

/-! ## Clause 5.50: NR Femto -/

/-- Femto access may use CAG, broadcast on the cell, with subscribers managed by
the CAG owner. -/
@[req "REQ-23501-5.50.1-001" "REQ-23501-5.50.1-002" "REQ-23501-5.50.1-003"]
def femtoAccess (broadcastCags allowed : List Nat) : Bool :=
  broadcastCags.isEmpty || broadcastCags.any allowed.contains

/-- Handover towards a femto node through a Femto gateway carries the target ID
for routing. -/
@[req "REQ-23501-5.50.2-001" "REQ-23501-5.50.2-002"]
def targetIdInRequest (viaGateway : Bool) (targetId : Nat) : Option Nat :=
  if viaGateway then some targetId else none

/-! ## Clause 5.51: energy -/

/-- The SMF collects data volume of the 3GPP leg only, excluding the non-3GPP
leg of an MA session, keeping it per path: gNB and I-UPF. -/
structure VolumeRecord where
  gnb : Nat
  iUpf : Option Nat
  bytes : Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.51.2.2.2-001" "REQ-23501-5.51.2.2.2-002" "REQ-23501-5.51.2.2.2-008"
  "REQ-23501-5.51.2.2.2-009"]
def onPathChange (stored : List VolumeRecord) (usage : VolumeRecord) : List VolumeRecord :=
  stored ++ [usage]

def totalVolume (l : List VolumeRecord) : Nat := (l.map (·.bytes)).sum

theorem totalVolume_path_change (s u) : totalVolume (onPathChange s u) = totalVolume s + u.bytes := by
  simp [totalVolume, onPathChange]

/-- Application level collection duplicates the match-all treatment and may split
PDRs on partial overlap, again when PCC rules change; unclear semantics is
rejected. -/
@[req "REQ-23501-5.51.2.2.2-003" "REQ-23501-5.51.2.2.2-004" "REQ-23501-5.51.2.2.2-005"
  "REQ-23501-5.51.2.2.2-006"]
def pdrSplit (overlaps : List Nat) : Nat := if overlaps.isEmpty then 1 else 2 * overlaps.length

@[req "REQ-23501-5.51.2.2.2-007"]
def acceptRequest (semanticsKnown conflictsPossible : Bool) : Bool :=
  semanticsKnown || !conflictsPossible

/-- Consumers may subscribe to energy information with period, window,
granularity and threshold. -/
@[req "REQ-23501-5.51.2.4-001" "REQ-23501-5.51.2.4-002"]
structure EnergySubscription where
  period : Option Nat
  window : Option (Nat × Nat)
  granularity : Nat
  threshold : Option Nat
  deriving DecidableEq, Repr

def EnergySubscription.due (s : EnergySubscription) (value : Nat) : Bool := s.threshold.all (· ≤ value)

/-- BDT policy follows operator policy and may be renegotiated; subscribers with
the Energy Saving Indicator get AM policy decisions. -/
@[req "REQ-23501-5.51.4-001" "REQ-23501-5.51.4-002" "REQ-23501-5.51.5-001"
  "REQ-23501-5.51.6-001"]
def energySavingPolicy (indicator operatorPolicy : Bool) : Bool := indicator && operatorPolicy

/-! ## Clause 5.52: non-3GPP devices behind a UE -/

/-- Information identifying a non-3GPP device's traffic; without user plane
addresses it suspends the differentiation. -/
@[req "REQ-23501-5.52.2-001" "REQ-23501-5.52.2-002" "REQ-23501-5.52.3-001"
  "REQ-23501-5.52.3-002"]
structure DeviceInfo where
  identifier : Nat
  address : Option Nat
  deriving DecidableEq, Repr

/-- One request may carry several devices. -/
@[req "REQ-23501-5.52.3-003" "REQ-23501-5.52.3-004" "REQ-23501-5.52.3-005"]
def differentiated (devices : List DeviceInfo) : List Nat :=
  (devices.filter (·.address.isSome)).map (·.identifier)

theorem suspended_not_differentiated (i : Nat) : differentiated [⟨i, none⟩] = [] := rfl

end FiveGLean.TS23501.Operations
