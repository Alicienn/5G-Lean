/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Services

/-!
# TS 38.300 clauses 15.3 and 15.4: self-configuration and energy saving
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## NG and Xn setup, ANR (15.3) -/

/-- Application level data exchanged by `NG Setup`. -/
structure NgSetup where
  supportedTas : List Nat
  plmnIds : List Nat
  keepExistingContexts : Bool := false
  deriving DecidableEq, Repr

/-- After SCTP is up, both sides exchange configuration: TAs from the node, PLMNs from the AMF,
possibly agreeing to keep existing UE contexts. -/
@[req "REQ-38300-15.3.1.3-001" "REQ-38300-15.3.1.3-002" "REQ-38300-15.3.1.3-003"
  "REQ-38300-15.3.1.3-005"]
def ngSetup (nodeTas amfPlmns : List Nat) (nodeKeeps amfKeeps : Bool) : NgSetup :=
  ⟨nodeTas, amfPlmns, nodeKeeps && amfKeeps⟩

/-- After setup the AMF may add, update or remove NG-C SCTP endpoints. -/
inductive EndpointOp where
  | add (ep : Nat)
  | remove (ep : Nat)
  deriving DecidableEq, Repr

@[req "REQ-38300-15.3.1.3-004"]
def applyEndpoint (eps : List Nat) : EndpointOp → List Nat
  | .add e => e :: eps.filter (· != e)
  | .remove e => eps.filter (· != e)

/-- Either side may reset the UE contexts it cannot keep. -/
@[req "REQ-38300-15.3.1.3-006"]
def ngReset (contexts : List Nat) (keep : Nat → Bool) : List Nat × List Nat :=
  (contexts.filter keep, contexts.filter (!keep ·))

theorem reset_partition (c : List Nat) (k : Nat → Bool) (u : Nat) (h : u ∈ c) :
    u ∈ (ngReset c k).1 ∨ u ∈ (ngReset c k).2 := by
  cases hk : k u <;> simp [ngReset, h, hk]

/-- While Xn is up, a node keeps its neighbours updated with the complete served cell list, or a
limited list when they ask. -/
@[req "REQ-38300-15.3.2.3-001"]
def servedCellsUpdate (served : List Nat) (limited : Option (List Nat)) : List Nat :=
  match limited with
  | some l => served.filter l.contains
  | none => served

theorem complete_list_by_default (s : List Nat) : servedCellsUpdate s none = s := rfl

/-- A UE report of a neighbour: PCI, and whether it broadcasts SIB1. -/
structure NeighbourReport where
  pci : Nat
  ncgi : Option Nat
  noSib1 : Bool := false
  deriving DecidableEq, Repr

/-- Reading the NCGI of a detected cell: idle periods may be scheduled; a cell without SIB1 is
reported as such. -/
@[req "REQ-38300-15.3.3.2-002" "REQ-38300-15.3.3.2-003" "REQ-38300-15.3.3.2-004"]
def anrReport (pci : Nat) (broadcastsSib1 : Bool) (ncgi : Nat) : NeighbourReport :=
  if broadcastsSib1 then ⟨pci, some ncgi, false⟩ else ⟨pci, none, true⟩

theorem noSib1_without_ncgi (p n : Nat) : (anrReport p false n).ncgi = none := rfl

/-- Measurement and reporting policy of a node for ANR. -/
@[req "REQ-38300-15.3.3.2-001"]
structure AnrPolicy where
  measurePeriod : Nat
  reportThreshold : Int
  deriving DecidableEq, Repr

/-- Inter-frequency and inter-system ANR: the frequencies of the list are all searched, with idle
periods scheduled to scan and to read the neighbour broadcast. -/
@[req "REQ-38300-15.3.3.5-001" "REQ-38300-15.3.3.5-002" "REQ-38300-15.3.3.5-003"
  "REQ-38300-15.3.3.5-004"]
def anrSearch (frequencies : List Nat) (detected : Nat → List Nat) : List (Nat × Nat) :=
  frequencies.flatMap fun f => (detected f).map (f, ·)

theorem every_frequency_searched (fs : List Nat) (d : Nat → List Nat) (f c : Nat)
    (hf : f ∈ fs) (hc : c ∈ d f) : (f, c) ∈ anrSearch fs d := by
  simp only [anrSearch, List.mem_flatMap, List.mem_map]
  exact ⟨f, hf, c, hc, rfl⟩

/-- The gNB ID of a candidate: from its NCI length when known (OAM or UE report), otherwise the NR
cell identifier goes to the AMF, which may match it with a connected gNB. -/
@[req "REQ-38300-15.3.4-001" "REQ-38300-15.3.4-002" "REQ-38300-15.3.4-003"]
def gnbIdOf (nci : Nat) (idLength : Option Nat) (amfKnown : List (Nat × Nat)) : Option Nat :=
  match idLength with
  | some l => some (nci / 2 ^ (36 - l))
  | none => (amfKnown.find? fun p => nci / 2 ^ (36 - p.2) == p.1).map (·.1)

/-! ## Energy saving (15.4) -/

/-- Operation and maintenance configuration of the energy saving function. -/
structure EnergyConfig where
  autonomousSwitchOff : Bool
  mayRequestReactivation : List Nat
  switchOffPolicy : Nat := 0
  reactivationPolicy : Nat := 0
  /-- Minimum time a cell stays on after a re-activation request from an eNB. -/
  minActivation : Nat := 0
  deriving DecidableEq, Repr

/-- Operators configure the function with the node's abilities and, optionally, the policies and
the minimum activation time. -/
@[req "REQ-38300-15.4.3-001" "REQ-38300-15.4.3-002" "REQ-38300-15.4.3-003"
  "REQ-38300-15.4.3-004"]
def configureEnergy (autonomous : Bool) (cells : List Nat) : EnergyConfig :=
  { autonomousSwitchOff := autonomous, mayRequestReactivation := cells }

@[req "REQ-38300-15.4.3-005" "REQ-38300-15.4.3-006" "REQ-38300-15.4.3-007"
  "REQ-38300-15.4.3-008"]
def withPolicies (c : EnergyConfig) (off on_ minTime : Nat) : EnergyConfig :=
  { c with switchOffPolicy := off, reactivationPolicy := on_, minActivation := minTime }

/-- State of a capacity booster cell. -/
structure BoosterCell where
  on_ : Bool
  onSince : Nat := 0
  deriving DecidableEq, Repr

/-- A switch decision may come from the node or O&M; switching off hands UEs over with a cause
and keeps idle UEs and incoming handovers away. -/
@[req "REQ-38300-15.4.2.1-001" "REQ-38300-15.4.2.1-002" "REQ-38300-15.4.2.1-004"]
def switchOff (c : BoosterCell) (ues : List Nat) : BoosterCell × List (Nat × String) :=
  ({ c with on_ := false }, ues.map (·, "reduce load in serving cell"))

theorem switched_off (c : BoosterCell) (u : List Nat) : (switchOff c u).1.on_ = false := rfl

def admitsUes (c : BoosterCell) : Bool := c.on_

theorem no_ues_when_off (c : BoosterCell) (u : List Nat) : admitsUes (switchOff c u).1 = false := rfl

/-- Re-activation can be requested by a coverage node over Xn, or decided by O&M; the receiving
node should act on it. -/
@[req "REQ-38300-15.4.2.1-003" "REQ-38300-15.4.2.1-005" "REQ-38300-15.4.2.1-006"
  "REQ-38300-15.4.2.1-007"]
def reactivate (c : BoosterCell) (now : Nat) : BoosterCell :=
  if c.on_ then c else ⟨true, now⟩

theorem reactivate_on (c : BoosterCell) (n : Nat) : (reactivate c n).on_ = true := by
  unfold reactivate; split <;> simp_all

/-- Inter-system: the eNB may request re-activation and O&M may decide switch on or off. -/
@[req "REQ-38300-15.4.2.2-001" "REQ-38300-15.4.2.2-002"]
def interSystemSwitch (c : BoosterCell) (turnOn : Bool) (now : Nat) : BoosterCell :=
  if turnOn then reactivate c now else (switchOff c []).1

/-- After a re-activation request the cell stays on at least for the minimum activation time, set
by O&M or by implementation. -/
@[req "REQ-38300-15.4.2.2-003" "REQ-38300-15.4.2.2-004"]
def maySwitchOff (cfg : EnergyConfig) (c : BoosterCell) (now : Nat) : Bool :=
  c.onSince + cfg.minActivation ≤ now

theorem stays_on_until_minimum (cfg : EnergyConfig) (c : BoosterCell) (now : Nat)
    (h : now < c.onSince + cfg.minActivation) : maySwitchOff cfg c now = false := by
  simp [maySwitchOff]; omega

/-- Cell DTX: the UE may skip PDCCH in some cases and does not monitor SPS occasions in the
non-active time. -/
@[req "REQ-38300-15.4.2.3-001"]
def ueMonitors (cellDtxActive nonActiveTime : Bool) (spsOccasion emergency : Bool) : Bool :=
  !(cellDtxActive && nonActiveTime && spsOccasion && !emergency)

/-- With an emergency or public safety service the network should not impact it (it may
deactivate cell DTX/DRX); UE and cell cycles should overlap by being multiples. -/
@[req "REQ-38300-15.4.2.3-002" "REQ-38300-15.4.2.3-003"]
def cellDtxValid (emergencyOngoing active : Bool) (ueCycle cellCycle : Nat) : Bool :=
  !(emergencyOngoing && active) && (ueCycle % cellCycle == 0 || cellCycle % ueCycle == 0)

example : cellDtxValid false true 160 40 = true ∧ cellDtxValid false true 160 60 = false := by
  decide

/-- Additional NES conditions for conditional handover, enabled by a DCI. -/
@[req "REQ-38300-15.4.2.4-001" "REQ-38300-15.4.2.4-002"]
def nesChoTriggered (configured dciEnabled conditionMet : Bool) : Bool :=
  configured && dciEnabled && conditionMet

theorem nes_cho_needs_dci (c m : Bool) : nesChoTriggered c false m = false := by
  simp [nesChoTriggered]

/-- An SCell without SSB or SMTC configuration may take timing and AGC from another serving
cell. -/
@[req "REQ-38300-15.4.2.6-001"]
def timingSource (scellHasSsb : Bool) (scell other : Nat) : Nat :=
  if scellHasSsb then scell else other

/-- On-demand SIB1: the UE requests it to judge suitability; a gNB may ask a neighbour to start
or stop sending the request configuration. -/
@[req "REQ-38300-15.4.2.9-001" "REQ-38300-15.4.2.9-002"]
def odSib1Request (configInSib26 sib1Broadcast : Bool) (neighbourAsks : Option Bool) :
    Bool × Option Bool :=
  (configInSib26 && !sib1Broadcast, neighbourAsks)

end FiveGLean.TS38300
