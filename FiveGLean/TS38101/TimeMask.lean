/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.MinOffPower

/-!
# TS 38.101-1 clause 6.3.3: output power ON/OFF time masks

Times are integers in nanoseconds, measured from an arbitrary origin. A mask
says which samples are OFF (power at most `-50 dBm`), transient (no
requirement on the level) or ON.
-/

namespace FiveGLean.TS38101

/-! ## Transient period -/

/-- The transient period of a UE: the default 10 µs, or the signalled
capability 2, 4 or 7 µs. -/
inductive TransientCap
  | default10
  | tp2
  | tp4
  | tp7
  deriving DecidableEq, Repr, Inhabited

/-- Length of the transient period (ns). -/
def TransientCap.length : TransientCap → Nat
  | .default10 => 10000
  | .tp2 => 2000
  | .tp4 => 4000
  | .tp7 => 7000

/-- Start of the transient period relative to the symbol boundary (ns), Table
6.3.3.1-1; the default 10 µs period is shared symmetrically. -/
def TransientCap.start : TransientCap → Int
  | .default10 => -5000
  | .tp2 => -500
  | .tp4 => -1000
  | .tp7 => -2700

/-- The transient period around a symbol boundary. -/
def transientWindow (c : TransientCap) (boundary : Int) : Int × Int :=
  (boundary + c.start, boundary + c.start + c.length)

/-- The transient period always starts before the boundary and ends after it. -/
theorem transientWindow_contains (c : TransientCap) (b : Int) :
    (transientWindow c b).1 < b ∧ b < (transientWindow c b).2 := by
  cases c <;> simp [transientWindow, TransientCap.start, TransientCap.length] <;> omega

/-- Between consecutive short subslot transmissions the transient period is
equally shared: as much of it lies before the boundary as after. -/
@[req "REQ-38101-1-6.3.3.9-001"]
def shortSubslotTransient (boundary : Int) : Int × Int := transientWindow .default10 boundary

theorem shortSubslotTransient_shared (b : Int) :
    b - (shortSubslotTransient b).1 = (shortSubslotTransient b).2 - b := by
  simp [shortSubslotTransient, transientWindow, TransientCap.start, TransientCap.length]
  omega

/-! ## The OFF period with several carriers -/

/-- With several component carriers the OFF period only applies when all of
them are OFF. -/
@[req "REQ-38101-1-6.3A.3.1-001" "REQ-38101-1-6.3A.3.2-001" "REQ-38101-1-6.3A.3.3.1-001"
  "REQ-38101-1-6.3E.3.1A-001"]
def offPeriodApplies (carrierOn : List Bool) : Bool := carrierOn.all (!·)

/-- The OFF power requirement of a set of carriers `(transmitting, power)`. -/
def caOffMet (carriers : List (Bool × Db)) : Bool :=
  !offPeriodApplies (carriers.map (·.1)) || carriers.all fun c => offPowerMet c.2

theorem caOffMet_of_any_on (carriers : List (Bool × Db)) (c : Bool × Db) (hc : c ∈ carriers)
    (hon : c.1 = true) : caOffMet carriers = true := by
  have hb : offPeriodApplies (carriers.map (·.1)) = false := by
    simp only [offPeriodApplies, List.all_eq_false]
    exact ⟨c.1, List.mem_map_of_mem hc, by simp [hon]⟩
  simp [caOffMet, hb]

theorem caOffMet_all_off (carriers : List (Bool × Db)) (h : ∀ c ∈ carriers, c.1 = false) :
    caOffMet carriers = carriers.all fun c => offPowerMet c.2 := by
  have hb : offPeriodApplies (carriers.map (·.1)) = true := by
    simp only [offPeriodApplies, List.all_eq_true, List.mem_map]
    rintro b ⟨c, hc, rfl⟩
    simp [h c hc]
  simp [caOffMet, hb]

/-- Intra-band concurrent Uu and sidelink: the OFF period applies to each
component carrier only when all of them are OFF. -/
@[req "REQ-38101-1-6.3E.3.4-002"]
def slOffPeriodApplies (carrierOn : List Bool) : Bool := offPeriodApplies carrierOn

/-! ## Which mask applies -/

/-- How a carrier transmits in a combined configuration. -/
inductive CarrierKind
  | nr
  | nrUlMimo
  | nrTxDiversity
  | sharedSpectrum
  | sidelinkLicensed
  | sidelinkUnlicensed
  deriving DecidableEq, Repr, Inhabited

/-- The clause that gives the ON/OFF time mask of a carrier. -/
@[req "REQ-38101-1-6.3F.3A.1-001" "REQ-38101-1-6.3H.3.3-001" "REQ-38101-1-6.3L.3.3-001"]
def maskClause : CarrierKind → String
  | .nr => "6.3.3.1"
  | .nrUlMimo => "6.3D.3"
  | .nrTxDiversity => "6.3G.3"
  | .sharedSpectrum => "6.3F.3"
  | .sidelinkLicensed => "6.3E.3.2"
  | .sidelinkUnlicensed => "6.3E.3F.2"

/-- A carrier without antenna-port diversity or shared spectrum access takes the
general mask. -/
theorem maskClause_nr : maskClause .nr = "6.3.3.1" := rfl

/-- UL MIMO masks apply at each transmit antenna connector (and each TAB
connector for ATG). -/
def perConnectorOffMet (connectors : List (Bool × Db)) : Bool :=
  connectors.all fun c => c.1 || offPowerMet c.2

/-! ## Sidelink -/

/-- Priority of NR Uu against NR sidelink (TS 38.321, TS 38.213). -/
inductive RatPriority
  | uuHigher
  | slHigher
  | same
  deriving DecidableEq, Repr, Inhabited

/-- The radio access technology of a switching time mask. -/
inductive Rat
  | uu
  | sl
  deriving DecidableEq, Repr, Inhabited

/-- The switching time mask between NR Uu and NR sidelink: Figure 6.3E.3.4-1
on the same carrier with the same bandwidth (TDM), Figure 6.3E.3.4-2 on
different carriers. -/
@[req "REQ-38101-1-6.3E.3.4-003" "REQ-38101-1-6.3E.3.4-004"]
def uuSlSwitchingFigure (sameCarrier : Bool) : String :=
  if sameCarrier then "6.3E.3.4-1" else "6.3E.3.4-2"

/-- With different carriers the switching time is located on the technology of
low priority; with equal priorities it is up to the UE implementation. -/
@[req "REQ-38101-1-6.3E.3.4-005"]
def switchingTimeRat : RatPriority → Option Rat
  | .uuHigher => some .sl
  | .slHigher => some .uu
  | .same => none

/-- The switching time never takes resources from the higher priority. -/
theorem switchingTimeRat_protects (p : RatPriority) (r : Rat) (h : switchingTimeRat p = some r) :
    (p = .uuHigher → r ≠ .uu) ∧ (p = .slHigher → r ≠ .sl) := by
  cases p <;> simp_all [switchingTimeRat] <;> rw [← h] <;> decide

/-- Switching time masks do not include the timing advance difference between
NR Uu and NR sidelink, which is added to the switching time. -/
@[req "REQ-38101-1-6.3E.3.4-006"]
def switchingTimeWithTa (maskNs taUuNs taSlNs : Int) : Int := maskNs + (taUuNs - taSlNs).natAbs

theorem mask_le_switchingTimeWithTa (m a b : Int) : m ≤ switchingTimeWithTa m a b := by
  unfold switchingTimeWithTa
  omega

end FiveGLean.TS38101
