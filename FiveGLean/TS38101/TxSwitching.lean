/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.TimeMask

/-!
# TS 38.101-1 clauses 6.3A.3.3 and 6.3C.3: uplink Tx switching

A UE with fewer transmit chains than uplink carriers switches them between
carriers (or bands). This module models which transmission modes exist on each
side of a switch, where the switching period is placed, and what the UE may
skip while it switches. Times are integers in nanoseconds.
-/

namespace FiveGLean.TS38101

/-! ## Transmit configurations -/

/-- An uplink transmission mode: `layers` on `ports` antenna ports. -/
structure TxMode where
  layers : Nat
  ports : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The single layer mode on one antenna port. -/
def TxMode.onePort : TxMode := ⟨1, 1⟩

/-- Every transmission mode a carrier with `n` transmit antenna connectors can
use: single layer on one port, and with two connectors also one or two layers on
two ports. -/
def carrierModes (connectors : Nat) : List TxMode :=
  if connectors = 2 then [TxMode.onePort, ⟨1, 2⟩, ⟨2, 2⟩] else [TxMode.onePort]

/-- The switching cases between two carriers or bands. -/
inductive SwitchCase
  | oneOne
  | oneTwo
  | twoTwo
  deriving DecidableEq, Repr, Inhabited

/-- Connectors of the two sides of a switching case (the second side has the
larger number). -/
def SwitchCase.connectors : SwitchCase → Nat × Nat
  | .oneOne => (1, 1)
  | .oneTwo => (1, 2)
  | .twoTwo => (2, 2)

/-- 1Tx-2Tx switching supports single and two layer transmission on two ports
and single layer on one port on carrier 2; 1Tx-1Tx supports one port on both
carriers. -/
@[req "REQ-38101-1-6.3A.3.3.2-002" "REQ-38101-1-6.3A.3.3.2-003" "REQ-38101-1-6.3C.3.1-001"
  "REQ-38101-1-6.3C.3.1-002"]
def carrierSwitchModes (c : SwitchCase) : List TxMode × List TxMode :=
  (carrierModes c.connectors.1, carrierModes c.connectors.2)

/-- 2Tx-2Tx switching between two carriers: both sides use every mode. -/
@[req "REQ-38101-1-6.3A.3.3.3-001" "REQ-38101-1-6.3C.3.2-001"]
def twoTwoCarrierModes : List TxMode × List TxMode := carrierSwitchModes .twoTwo

/-- Switching between two uplink bands: the same modes as between two carriers
(1Tx-2Tx and 2Tx-2Tx). -/
@[req "REQ-38101-1-6.3A.3.3.4-001" "REQ-38101-1-6.3C.3.3-001" "REQ-38101-1-6.3A.3.3.5-001"
  "REQ-38101-1-6.3C.3.4-001"]
def bandSwitchModes (c : SwitchCase) : List TxMode × List TxMode := carrierSwitchModes c

theorem onePort_always (c : SwitchCase) :
    TxMode.onePort ∈ (bandSwitchModes c).1 ∧ TxMode.onePort ∈ (bandSwitchModes c).2 := by
  cases c <;> decide

theorem twoLayer_needs_two_connectors (c : SwitchCase) :
    (⟨2, 2⟩ : TxMode) ∈ (bandSwitchModes c).2 ↔ c ≠ .oneOne := by
  cases c <;> decide

/-- Three transmit antenna connectors over bands A and B: the two
configurations, as `(ports on A, ports on B)`. -/
@[req "REQ-38101-1-6.3A.3.3.8-001" "REQ-38101-1-6.3A.3.3.8-002"
  "REQ-38101-1-6.3A.3.3.8-003" "REQ-38101-1-6.3A.3.3.8-004"]
def threeTxConfigurations : List (Nat × Nat) := [(2, 1), (1, 2)]

/-- Both configurations use exactly three connectors, at most two per band. -/
theorem threeTx_connectors :
    ∀ c ∈ threeTxConfigurations, c.1 + c.2 = 3 ∧ c.1 ≤ 2 ∧ c.2 ≤ 2 := by
  decide

/-! ## Position of the switching period -/

/-- One switch from carrier 1 to carrier 2: the end of the last transmission on
the switch-from carrier, the start of the first one on the switch-to carrier,
the length `periodNs` of the switching period and the carrier that RRC names. -/
structure Switch where
  endFrom : Int
  startTo : Int
  periodNs : Nat
  rrcCarrier : Nat
  deriving Repr, Inhabited

/-- Where the switching period is placed. -/
inductive PeriodPlace
  | inGap
  | onCarrier (carrier : Nat)
  deriving DecidableEq, Repr

/-- When nothing is scheduled on the switch-from carrier for at least the
switching period before the new transmission, the period lies in the gap and
the RRC location is ignored; otherwise it is on the carrier that RRC names. -/
def Switch.place (s : Switch) : PeriodPlace :=
  if s.endFrom + s.periodNs ≤ s.startTo then .inGap else .onCarrier s.rrcCarrier

theorem Switch.place_ignores_rrc (s : Switch) (c : Nat) (h : s.endFrom + s.periodNs ≤ s.startTo) :
    ({ s with rrcCarrier := c }).place = s.place := by
  simp [Switch.place, h]

/-- A period placed in the gap fits between the two transmissions. -/
theorem Switch.fits_of_inGap (s : Switch) (h : s.place = .inGap) :
    s.endFrom + s.periodNs ≤ s.startTo := by
  unfold Switch.place at h
  split at h
  · assumption
  · cases h

/-- The UE can transmit until the beginning of the switching period and after
its end, except during the transient periods: a time is unavailable only inside
the period or one of the transient periods. -/
@[req "REQ-38101-1-6.3A.3.3.6-001" "REQ-38101-1-6.3C.3.5-001"]
def canTransmitAt (periodFrom periodTo : Int) (transients : List (Int × Int)) (t : Int) : Bool :=
  !(decide (periodFrom ≤ t) && decide (t < periodTo)) &&
    transients.all fun w => !(decide (w.1 ≤ t) && decide (t < w.2))

theorem canTransmit_outside (a b t : Int) (h : t < a ∨ b ≤ t) : canTransmitAt a b [] t = true := by
  simp [canTransmitAt]
  omega

/-- An uplink transmission on symbols `[from, to)` may be omitted when it
overlaps the configured switching period, for any timing advance difference. -/
@[req "REQ-38101-1-6.3A.3.3.1-002" "REQ-38101-1-6.3A.3.3.1-003" "REQ-38101-1-6.3C.3.0-001"]
def mayOmitSymbols (symbolFrom symbolTo periodFrom periodTo timingAdvance : Int) : Bool :=
  decide (symbolFrom < periodTo + timingAdvance) && decide (periodFrom + timingAdvance < symbolTo)

theorem mayOmit_false_of_before (sf st pf pt ta : Int) (h : st ≤ pf + ta) :
    mayOmitSymbols sf st pf pt ta = false := by
  simp [mayOmitSymbols]
  omega

/-! ## Three bands with one transmitter switching (clause 6.3A.3.3.6) -/

/-- The three bands of a switch from X to Y, with Z unaffected. -/
inductive SwitchBand
  | x
  | y
  | z
  deriving DecidableEq, Repr

/-- Whether the UE has to be able to transmit on a band during the switching
period `T1`. Only with `bandIndexUnaffected = Z`, `maintainedUL-Trans` and the
period located on X does the UE keep transmitting on Z. -/
@[req "REQ-38101-1-6.3A.3.3.6-002" "REQ-38101-1-6.3C.3.5-002"]
def mustTransmitDuringSwitch (maintained periodOnX : Bool) (b : SwitchBand) : Bool :=
  maintained && periodOnX && decide (b = .z)

/-- The bands being switched are never required to transmit. -/
theorem mustTransmit_not_switched (m p : Bool) (b : SwitchBand)
    (h : mustTransmitDuringSwitch m p b = true) : b = .z := by
  simp_all [mustTransmitDuringSwitch]

/-- The baseline behaviour, without the capability, leaves all three bands
silent. -/
theorem baseline_silent (p : Bool) (b : SwitchBand) :
    mustTransmitDuringSwitch false p b = false := by
  simp [mustTransmitDuringSwitch]

/-! ## Switching through a gap for low band carrier aggregation (6.3A.3.3.7) -/

/-- Direction of a switch between the downlink-only and the FDD carrier. -/
inductive LowBandSwitch
  | sdlToFdd
  | fddToSdl
  deriving DecidableEq, Repr

/-- The switching period lies inside the configured gap and clear of the uplink
transient period: for SDL to FDD it only must not overlap it, for FDD to SDL it
comes after it. It need not be adjacent to the transient period. -/
@[req "REQ-38101-1-6.3A.3.3.7-001"]
def lowBandPeriodValid (d : LowBandSwitch) (gapFrom gapTo periodFrom periodTo trFrom trTo : Int) :
    Bool :=
  decide (gapFrom ≤ periodFrom) && decide (periodFrom ≤ periodTo) && decide (periodTo ≤ gapTo) &&
    match d with
    | .sdlToFdd => decide (periodTo ≤ trFrom) || decide (trTo ≤ periodFrom)
    | .fddToSdl => decide (trTo ≤ periodFrom)

/-- A period that ends long before the transient period is allowed: no adjacency
is required. -/
theorem lowBand_not_adjacent : lowBandPeriodValid .sdlToFdd 0 100 0 10 50 60 = true := by decide

/-! ## Power boosting (clause 6.3A.3.3.2) -/

/-- The extra maximum output power (tenths of dB) that uplink Tx switching may
use on NR uplink carrier 2: 3 dB for CA power class 3 when the UE reports
`uplinkTxSwitching-PowerBoosting-r16` and the network enables
`uplinkTxSwitchingPowerBoosting-r16`, otherwise nothing. -/
@[req "REQ-38101-1-6.3A.3.3.2-001"]
def switchingBoost (caPc3 capability enabled : Bool) (carrier : Nat) : Nat :=
  if caPc3 && capability && enabled && carrier == 2 then 30 else 0

theorem switchingBoost_needs_both (p c e : Bool) (k : Nat) (h : switchingBoost p c e k ≠ 0) :
    c = true ∧ e = true := by
  unfold switchingBoost at h
  split at h <;> simp_all

end FiveGLean.TS38101
