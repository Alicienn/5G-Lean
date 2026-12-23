/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.TciSwitching

/-!
# TS 38.133 clauses 8.16 and 8.21 to 8.25: uplink and dual TCI state switching

Times are in ms, slots count with numerology `µ`. `NM` says whether the target path loss
reference signal has to be measured first (the UE does not maintain it).
-/

namespace FiveGLean.TS38133.UplinkTci

open TciSwitching

/-- One target uplink TCI state. -/
structure UlTarget where
  /-- `T_L1-RSRP`, zero for a known state. -/
  l1RsrpMs : Nat
  /-- `T_first_target-PL-RS`. -/
  firstPlRsMs : Nat
  /-- `T_target_PL-RS`. -/
  plRsPeriodMs : Nat
  /-- The UE maintains the path loss RS. -/
  maintained : Bool

/-- `T_L1-RSRP + NM (T_first + 4 K_p T_PL-RS + 2 ms)`, with `NM = 0` when maintained. -/
def ulWaitMs (t : UlTarget) (kp : Nat) : Nat :=
  t.l1RsrpMs + if t.maintained then 0 else t.firstPlRsMs + 4 * kp * t.plRsPeriodMs + 2

/-- Slot `n + T_HARQ + 3 N_slot^subframe + wait / slot`. -/
def ulSwitchSlot (n tHarq mu waitMs : Nat) : Nat := oldStateUntil n tHarq mu + slots mu waitMs

theorem ul_after_old (n t mu w : Nat) : oldStateUntil n t mu ≤ ulSwitchSlot n t mu w := by
  unfold ulSwitchSlot; omega

/-- `PL-RS` requirements apply when it equals the source RS or is QCL type D with it. -/
def plRsRelation (identical qclD : Bool) : Bool := identical || qclD

/-! ## Single uplink TCI state (clauses 8.16, 8.23, 8.24) -/

@[req "REQ-38133-8.16.1-001" "REQ-38133-8.16D.1-001" "REQ-38133-8.23.1-001"
  "REQ-38133-8.24.1-001"]
def ulSwitchInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

@[req "REQ-38133-8.16.1-002" "REQ-38133-8.16D.1-002" "REQ-38133-8.23.1-002"
  "REQ-38133-8.24.1-002"]
def plRsInState (plRs : Option Nat) : Option Nat := plRs

@[req "REQ-38133-8.16.1-003" "REQ-38133-8.16.1-004" "REQ-38133-8.16.1-005"
  "REQ-38133-8.16D.1-003"]
def ulApplies (identical qclD : Bool) : Bool := plRsRelation identical qclD

@[req "REQ-38133-8.16D.1-004" "REQ-38133-8.16D.1-005" "REQ-38133-8.23.1-003"
  "REQ-38133-8.23.1-004"]
def ulAppliesDual (identical qclD : Bool) : Bool := plRsRelation identical qclD

@[req "REQ-38133-8.23.1-005" "REQ-38133-8.24.1-003" "REQ-38133-8.24.1-004"
  "REQ-38133-8.24.1-005"]
def ulAppliesEvenLater (identical qclD : Bool) : Bool := plRsRelation identical qclD

@[req "REQ-38133-8.16.3-001" "REQ-38133-8.16D.3-001" "REQ-38133-8.24.3-001"]
def unifiedUlApplies (separate joint : Bool) : Bool := separate || joint

@[req "REQ-38133-8.16.3-002" "REQ-38133-8.16.3-003" "REQ-38133-8.24.3-002"
  "REQ-38133-8.24.3-003"]
def otherPciCoveredUl (otherPci cellKnown : Bool) : Bool := !otherPci || cellKnown

/-- Known target: `NM (T_first + 4 K_p T + 2)`, `K_p = 1` without low band switching. -/
@[req "REQ-38133-8.16.3-004" "REQ-38133-8.24.3-004"]
def knownUlSlot (n tHarq mu kp : Nat) (t : UlTarget) : Nat :=
  ulSwitchSlot n tHarq mu (ulWaitMs { t with l1RsrpMs := 0 } kp)

@[req "REQ-38133-8.16.3-005" "REQ-38133-8.24.3-005"]
def unknownUlSlot (n tHarq mu : Nat) (t : UlTarget) : Nat :=
  ulSwitchSlot n tHarq mu (ulWaitMs { t with maintained := false } 1)

@[req "REQ-38133-8.16.3-006" "REQ-38133-8.24.3-006"]
def oldUlTciUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.16.3-007" "REQ-38133-8.23.3-005" "REQ-38133-8.24.3-007"]
def fr2SsbPlRsMustBeMaintained (maintained : Bool) : Bool := maintained

@[req "REQ-38133-8.16.4-001" "REQ-38133-8.16D.4-001"]
def dciUlSlot (ackLastSymbol beamAppSymbols symbolsPerSlot : Nat) : Nat :=
  beamAppSlot ackLastSymbol beamAppSymbols symbolsPerSlot

/-- The uplink TCI state and the path loss RS switch together. -/
@[req "REQ-38133-8.16.4-002" "REQ-38133-8.16D.4-002"]
def jointDone (tciSlot plRsSlot : Nat) : Nat := max tciSlot plRsSlot

@[req "REQ-38133-8.16.5-001" "REQ-38133-8.24.5-001"]
def ulListKnownSlot (n tHarq mu waitMs : Nat) : Nat := ulSwitchSlot n tHarq mu waitMs

@[req "REQ-38133-8.16.5-002" "REQ-38133-8.24.5-002"]
def ulListMixedSlot (n tHarq mu l1ListMs waitMs : Nat) : Nat :=
  ulSwitchSlot n tHarq mu (l1ListMs + waitMs)

@[req "REQ-38133-8.16D.3-002"]
def atgKnownUlSlot (n tHarq mu : Nat) (t : UlTarget) : Nat := knownUlSlot n tHarq mu 1 t

@[req "REQ-38133-8.16D.5-001"]
def atgUlListSlot (n tHarq mu waitMs : Nat) : Nat := ulSwitchSlot n tHarq mu waitMs

/-! ## Two indicated TCI states, downlink (clauses 8.21 and 8.22) -/

/-- One of the two target downlink states: whether it needs an SSB, its first SSB and
periodicity. -/
structure DlTarget where
  needsSsb : Bool
  firstSsbMs : Nat
  extraPeriods : Nat
  ssbPeriodMs : Nat
  l1RsrpMs : Nat

/-- `TO_k (T_first-SSB + AD T_SSB + T_SSB-proc)`. -/
def dlWaitMs (t : DlTarget) : Nat :=
  if t.needsSsb then t.firstSsbMs + t.extraPeriods * t.ssbPeriodMs + ssbProcMs else 0

@[req "REQ-38133-8.21.1-001" "REQ-38133-8.22.1-001"]
def dualSwitchInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

@[req "REQ-38133-8.21.3-001" "REQ-38133-8.22.3-001"]
def dualFrameworkApplies (separate joint : Bool) : Bool := separate || joint

@[req "REQ-38133-8.22.3-002" "REQ-38133-8.22.3-003"]
def otherPciCoveredDl (otherPci cellKnown : Bool) : Bool := !otherPci || cellKnown

/-- Both known: the longer of the two waits. -/
@[req "REQ-38133-8.21.3-002"]
def dualKnownSlot (n tHarq mu : Nat) (a b : DlTarget) : Nat :=
  oldStateUntil n tHarq mu + slots mu (max (dlWaitMs a) (dlWaitMs b))

/-- One unknown: its beam refinement time is added before the longer wait. -/
@[req "REQ-38133-8.21.3-003"]
def dualOneUnknownSlot (n tHarq mu : Nat) (unknown other : DlTarget) : Nat :=
  oldStateUntil n tHarq mu + slots mu (unknown.l1RsrpMs + max (dlWaitMs unknown) (dlWaitMs other))

/-- Both unknown: each target takes its own refinement time. -/
@[req "REQ-38133-8.21.3-004"]
def dualBothUnknownSlot (n tHarq mu : Nat) (a b : DlTarget) : Nat :=
  oldStateUntil n tHarq mu + slots mu (max (a.l1RsrpMs + dlWaitMs a) (b.l1RsrpMs + dlWaitMs b))

@[req "REQ-38133-8.21.3-005" "REQ-38133-8.22.3-006"]
def oldDlTciUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.21.3-006" "REQ-38133-8.21.3-007" "REQ-38133-8.22.3-007"
  "REQ-38133-8.22.3-008"]
def dualSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

@[req "REQ-38133-8.22.3-004"]
def multiPciKnownSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.22.3-005"]
def multiPciUnknownSlot (n tHarq mu l1RsrpMs firstSsbMs : Nat) (toUk : Bool) : Nat :=
  unknownSwitchSlot n tHarq mu l1RsrpMs firstSsbMs toUk

@[req "REQ-38133-8.21.5-001" "REQ-38133-8.22.5-001"]
def dualListKnownSlot (n tHarq mu waitMs : Nat) : Nat := oldStateUntil n tHarq mu + slots mu waitMs

@[req "REQ-38133-8.21.5-002" "REQ-38133-8.22.5-002"]
def dualListMixedSlot (n tHarq mu l1Ms waitMs : Nat) : Nat :=
  oldStateUntil n tHarq mu + slots mu (l1Ms + waitMs)

/-! ## Two indicated uplink states (clause 8.23) -/

@[req "REQ-38133-8.23.3-001"]
def dualUlApplies (indicatedStates : Nat) : Bool := indicatedStates == 2

/-- The longer of the two target waits. -/
def dualUlSlot (n tHarq mu : Nat) (a b : UlTarget) : Nat :=
  ulSwitchSlot n tHarq mu (max (ulWaitMs a 1) (ulWaitMs b 1))

@[req "REQ-38133-8.23.3-002" "REQ-38133-8.23.3-003" "REQ-38133-8.23.3-004"]
def dualUlSwitchSlot (n tHarq mu : Nat) (a b : UlTarget) : Nat := dualUlSlot n tHarq mu a b

@[req "REQ-38133-8.23.5-001"]
def dualUlListKnownSlot (n tHarq mu waitMs : Nat) : Nat := ulSwitchSlot n tHarq mu waitMs

@[req "REQ-38133-8.23.5-002"]
def dualUlListMixedSlot (n tHarq mu l1Ms waitMs : Nat) : Nat :=
  ulSwitchSlot n tHarq mu (l1Ms + waitMs)

/-! ## LTM candidate cell TCI state activation (clause 8.25) -/

@[req "REQ-38133-8.25.1-001"]
def ltmActivationInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

/-- In FR1, and in FR2 with known states: the downlink MAC CE formula. -/
@[req "REQ-38133-8.25.3-001" "REQ-38133-8.25.3-002"]
def ltmActivationSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

end FiveGLean.TS38133.UplinkTci
