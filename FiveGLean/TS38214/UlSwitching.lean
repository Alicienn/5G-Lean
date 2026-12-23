/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 6.1.6: uplink Tx switching

The switching gap, when it applies, the constraints on how often the UE switches
and which carriers it drops or mutes in the EN-DC, carrier aggregation and
supplementary uplink cases.
-/

namespace FiveGLean.TS38214

/-! ### The switching gap -/

/-- The band combination configurations where uplink switching can apply. -/
inductive UlSwitchCase where
  | endc
  | carrierAggregation
  | supplementaryUplink
  | none
  deriving DecidableEq, Repr

/-- Switching applies to a capable UE configured for it in one of the three cases. -/
@[req "REQ-38214-6.1.6-001" "REQ-38214-6.1.6-003" "REQ-38214-6.1.6-004" "REQ-38214-6.1.6-005"]
def ulSwitchingApplies (capable configured : Bool) (c : UlSwitchCase) : Bool :=
  capable && configured && c != .none

/-- The supplementary uplink case and the conditions of each of the three cases. -/
@[req "REQ-38214-6.1.6-006" "REQ-38214-6.1.6-007"]
theorem ulSwitchingApplies_case (a b : Bool) (c : UlSwitchCase)
    (h : ulSwitchingApplies a b c = true) : c ≠ .none := by
  cases c <;> simp [ulSwitchingApplies] at h ⊢

/-- The gap `N_Tx1-Tx2` comes from the capability matching the configured mode. -/
@[req "REQ-38214-6.1.6-002"]
def ulSwitchingGap (mode2T2T mode3Tx : Bool) (period2T2T period3Tx period : Nat) : Nat :=
  if mode2T2T then period2T2T else if mode3Tx then period3Tx else period

/-! ### Frequency of switching -/

/-- Once switching is triggered for `T0`, after `T0 − T_offset` it is not cancelled nor
a new one triggered before `T0`. -/
@[req "REQ-38214-6.1.6-008"]
def ulSwitchChangeAllowed (now t0 tOffset : Nat) : Bool := decide (now + tOffset ≤ t0)

/-- With `dualUL`, a second uplink starting within the gap after `T1` is not
scheduled. -/
@[req "REQ-38214-6.1.6-009"]
def ulSwitchSecondStartOk (t1 t2 gap : Nat) : Bool := decide (t2 = t1 ∨ t1 + gap ≤ t2)

/-- At most one switching per reference slot (the maximum subcarrier spacing). -/
@[req "REQ-38214-6.1.6-010" "REQ-38214-6.1.6-012" "REQ-38214-6.1.6-013"]
def switchesPerSlotOk (switchSlots : List Nat) : Bool := decide switchSlots.Nodup

/-- With 3 or 4 bands and a 500 µs minimum separation, two switches involving three
bands keep 500 µs between the starts after each; otherwise no restriction. -/
@[req "REQ-38214-6.1.6-011" "REQ-38214-6.1.6-014" "REQ-38214-6.1.6-015" "REQ-38214-6.1.6-016"]
def switchSeparationOk (minSep500 threeBands : Bool) (startAfter1Us startAfter2Us : Nat) :
    Bool :=
  !(minSep500 && threeBands) || decide (startAfter1Us + 500 ≤ startAfter2Us)

@[req "REQ-38214-6.1.6-017" "REQ-38214-6.1.6-018"]
theorem switchSeparationOk_other (t : Bool) (a b : Nat) : switchSeparationOk false t a b = true :=
  rfl

/-- A gap between uplinks smaller than `N_Tx1-Tx2` leaves the gap on the bands either
switched from or switched to: the lower priority side. -/
@[req "REQ-38214-6.1.6-019" "REQ-38214-6.1.6-020" "REQ-38214-6.1.6-021" "REQ-38214-6.1.6-022"]
def gapOnSwitchFrom (highestPriorityIsSwitchTo : Bool) : Bool := highestPriorityIsSwitchTo

/-! ### Interaction with SRS carrier switching -/

/-- The SRS switching gap after an SRS on the switch-from carrier: the maximum or sum
of the switching times and the uplink switching gap. -/
@[req "REQ-38214-6.1.6-027" "REQ-38214-6.1.6-028"]
def srsUlSwitchGap (sum : Bool) (swUl swDl gap : Nat) : Nat :=
  if sum then max swUl swDl + gap else max swUl (max swDl gap)

theorem gap_le_srsUlSwitchGap (s : Bool) (u d g : Nat) : g ≤ srsUlSwitchGap s u d g := by
  unfold srsUlSwitchGap
  split <;> omega

/-- With the switch-from carrier also switching: a triggering DCI either ends `N2`
before the SRS ends, or not in the window `[T − N2, T + gap − N2]`. -/
@[req "REQ-38214-6.1.6-023" "REQ-38214-6.1.6-024" "REQ-38214-6.1.6-025" "REQ-38214-6.1.6-026"]
def srsSwitchDciOk (dciEnd : Option Nat) (t n2 gap : Nat) : Bool :=
  match dciEnd with
  | none => true
  | some d => decide (d + n2 < t ∨ t + gap < d + n2)

/-- The window excluded for the DCI; the gap is that of one uplink on the switch-from
carrier. -/
@[req "REQ-38214-6.1.6-029" "REQ-38214-6.1.6-030"]
theorem srsSwitchDciOk_outside (d t n2 g : Nat) (h : srsSwitchDciOk (some d) t n2 g = true) :
    ¬ (t ≤ d + n2 ∧ d + n2 ≤ t + g) := by
  simp [srsSwitchDciOk] at h
  omega

/-- Not both uplink switching and SRS switching in a reference slot; an uplink on the
switch-from band after an SRS triggers no switching. -/
@[req "REQ-38214-6.1.6-031" "REQ-38214-6.1.6-032"]
def switchingKindsOk (ulSwitch srsSwitch onSwitchFromBandAfterSrs : Bool) : Bool :=
  !(ulSwitch && srsSwitch) && !(onSwitchFromBandAfterSrs && ulSwitch)

/-! ### EN-DC (clause 6.1.6.1) -/

/-- Transmissions on the two radio access technologies. -/
inductive Rat where
  | nr
  | eutra
  deriving DecidableEq, Repr

/-- Under `switchedUL` a gap applies when the RAT changes; under `dualUL` only when the
NR transmission has two ports. -/
@[req "REQ-38214-6.1.6.1-001" "REQ-38214-6.1.6.1-002" "REQ-38214-6.1.6.1-003"
  "REQ-38214-6.1.6.1-004"]
def endcGapNeeded (dualUl : Bool) (prev next : Rat) (nrPorts : Nat) : Bool :=
  prev != next && (!dualUl || decide (nrPorts = 2))

@[req "REQ-38214-6.1.6.1-007" "REQ-38214-6.1.6.1-008" "REQ-38214-6.1.6.1-009"]
theorem endcGapNeeded_dualUl_onePort (a b : Rat) : endcGapNeeded true a b 1 = false := by
  cases a <;> cases b <;> rfl

/-- NR and E-UTRA uplinks are not simultaneous under `switchedUL`, nor a two-port NR
under `dualUL`; the overlapping NR transmission is dropped. -/
@[req "REQ-38214-6.1.6.1-005" "REQ-38214-6.1.6.1-006" "REQ-38214-6.1.6.1-010"
  "REQ-38214-6.1.6.1-011"]
def endcNrDropped (dualUl overlapsEutra : Bool) (nrPorts : Nat) : Bool :=
  overlapsEutra && (!dualUl || decide (nrPorts = 2))

/-- With a TDM pattern, E-UTRA uplink subframes are the one-port E-UTRA state, the
others the two-port NR state. -/
@[req "REQ-38214-6.1.6.1-012" "REQ-38214-6.1.6.1-013" "REQ-38214-6.1.6.1-014"]
def endcStateOfSubframe (uplinkByPattern : Bool) : Rat := if uplinkByPattern then .eutra else .nr

/-! ### Carrier aggregation (clause 6.1.6.2) -/

/-- The operation state: the number of ports supported on each of two bands. -/
structure TxState where
  portsA : Nat
  portsB : Nat
  deriving DecidableEq, Repr

/-- The state needed to send `pa` ports on band A and `pb` on band B is supported. -/
def TxState.covers (s : TxState) (pa pb : Nat) : Bool := decide (pa ≤ s.portsA ∧ pb ≤ s.portsB)

/-- A gap is needed when the current state cannot support the new transmission. -/
@[req "REQ-38214-6.1.6.2.0-001" "REQ-38214-6.1.6.2.0-002" "REQ-38214-6.1.6.2.0-003"
  "REQ-38214-6.1.6.2.0-004"]
def caGapNeeded (s : TxState) (pa pb : Nat) : Bool := !s.covers pa pb

/-- Under `switchedUL` a one-port transmission on the other band needs a gap. -/
@[req "REQ-38214-6.1.6.2.0-005"]
theorem caGapNeeded_switched : caGapNeeded ⟨2, 0⟩ 0 1 = true := rfl

/-- Under `dualUL` and 3Tx a two-port transmission after a one-port one needs a gap,
a one-port transmission on the other band of a `(1,1)` state does not. -/
@[req "REQ-38214-6.1.6.2.0-006" "REQ-38214-6.1.6.2.0-007" "REQ-38214-6.1.6.2.0-009"
  "REQ-38214-6.1.6.2.0-010"]
theorem caGapNeeded_dual : caGapNeeded ⟨1, 1⟩ 2 0 = true ∧ caGapNeeded ⟨1, 1⟩ 0 1 = false ∧
    caGapNeeded ⟨0, 2⟩ 2 0 = true := ⟨rfl, rfl, rfl⟩

/-- With `oneT` the state after a one-port transmission supports one port on each
band. -/
@[req "REQ-38214-6.1.6.2.0-008"]
def dualUlOneTState : TxState := ⟨1, 1⟩

/-- Without 3Tx a two-port transmission on one band excludes any other; otherwise
everything else is sent normally. -/
@[req "REQ-38214-6.1.6.2.0-011" "REQ-38214-6.1.6.2.0-012"]
def caSimultaneousOk (threeTx : Bool) (pa pb : Nat) : Bool :=
  threeTx || !(decide (pa = 2 ∧ 0 < pb) || decide (pb = 2 ∧ 0 < pa))

/-- With more than two bands, `dualUL` on any pair and a single Tx switching when two
transmissions on two switch-to bands overlap. -/
@[req "REQ-38214-6.1.6.2.2-001" "REQ-38214-6.1.6.2.2-002" "REQ-38214-6.1.6.2.2-003"
  "REQ-38214-6.1.6.2.2-008"]
def activeBandsOk (bandsAtOnce : Nat) : Bool := decide (bandsAtOnce ≤ 2)

/-- Gap needed between a state and a transmission given as ports per band. -/
@[req "REQ-38214-6.1.6.2.2-004" "REQ-38214-6.1.6.2.2-005" "REQ-38214-6.1.6.2.2-006"
  "REQ-38214-6.1.6.2.2-007"]
def bandsGapNeeded (state tx : List Nat) : Bool :=
  (tx.zip state).any fun p => decide (p.2 < p.1)

theorem bandsGapNeeded_self (s : List Nat) : bandsGapNeeded s s = false := by
  induction s with
  | nil => rfl
  | cons a s ih => simpa [bandsGapNeeded] using ih

/-- The options a band pair can be configured with follow the reported capability; a
`oneT` state applies; a deactivated band keeps its associated band role. -/
@[req "REQ-38214-6.1.6.2.2-009" "REQ-38214-6.1.6.2.2-010" "REQ-38214-6.1.6.2.2-011"
  "REQ-38214-6.1.6.2.2-012"]
def bandPairOptionOk (configuredDual capDual capSwitched : Bool) : Bool :=
  if configuredDual then capDual else capSwitched

/-- With `oneT`, a band not `dualUL` with any pair needs a gap for a one-port
transmission on it. -/
@[req "REQ-38214-6.1.6.2.2-013"]
def oneTGapNeeded (dualUlSomewhere onBandAlready : Bool) : Bool :=
  !dualUlSomewhere && !onBandAlready

/-! ### Supplementary uplink (clause 6.1.6.3) -/

/-- A change to an uplink on another band opens a gap with no transmission on either;
otherwise the transmissions are normal. -/
@[req "REQ-38214-6.1.6.3-001" "REQ-38214-6.1.6.3-002" "REQ-38214-6.1.6.3-003"
  "REQ-38214-6.1.6.3-004"]
def sulGapNeeded (prevBand nextBand : Nat) : Bool := prevBand != nextBand

@[req "REQ-38214-6.1.6.3-005"]
theorem sulGapNeeded_same (b : Nat) : sulGapNeeded b b = false := by simp [sulGapNeeded]

end FiveGLean.TS38214
