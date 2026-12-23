/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.PowerClass

/-!
# TS 38.101-1 clause 6.2: which power class requirements apply (duty cycle and P-Max)

A UE that supports a power class above the default one of a band falls back to
the requirements of a lower class when it transmits too often or when the
network caps its power (clauses 6.2.1, 6.2A.1, 6.2C.1, 6.2H.3.1). The
percentage of uplink symbols is evaluated over at least one radio frame.
Percentages are natural numbers in percent.

The main theorems:

* `appliedClass_le`: the applied class never exceeds the supported one.
* `appliedClass_mono`: sending more uplink never raises the applied class.
* `deltaPDuty_eq`: the `∆P_PowerClass` of clause 6.2.4, transcribed
  independently, equals the difference between the nominal powers of the
  supported class and of the class selected by clause 6.2.1.
-/

namespace FiveGLean.TS38101

/-- Nominal maximum output power of a class (dBm, tenths). -/
def PowerClass.nominal : PowerClass → Db
  | .pc1 => 310
  | .pc1_5 => 290
  | .pc2 => 260
  | .pc3 => 230
  | .pc5 => 200

/-- The nominal powers of Table 6.2.1-1 agree with `PowerClass.nominal`. -/
theorem powerClassTable_nominal :
    (powerClassTable.all fun r => r.entries.all fun e => e.power == e.cls.nominal) = true := by
  decide +kernel

/-- Table 6.2.1-1 lists each band once and only non-negative tolerances. -/
theorem powerClassTable_wellFormed :
    rowsDistinct powerClassTable = true ∧ tolerancesNonneg powerClassTable = true := by
  decide +kernel

/-- The UE's duty cycle situation: the capabilities it reports, the share of
uplink symbols it transmits and the P-Max it is configured with. `capPc2` is
`maxUplinkDutyCycle-PC2-FR1` (or the inter-band CA or SUL variant), `capMpe`
is `maxUplinkDutyCycle-PC1dot5-MPE-FR1`. -/
structure DutyInput where
  capPc2 : Option Nat
  capMpe : Option Nat
  ulPercent : Nat
  pMax : Option Db
  deriving DecidableEq, Repr, Inhabited

/-- Which parts of the fallback conditions a configuration uses. When the
capabilities are absent, `absentDefault` is the uplink share above which the
default class applies and `absentPc2` the share above which power class 2
applies. `useMpe` says whether the MPE capability is taken into account. -/
structure DutyRule where
  absentDefault : Option Nat
  absentPc2 : Option Nat
  useMpe : Bool
  deriving DecidableEq, Repr

/-- The capability for MPE counts only when the rule uses it. -/
def DutyRule.mpe (r : DutyRule) (i : DutyInput) : Option Nat :=
  if r.useMpe then i.capMpe else none

/-- Requirements of the default power class apply. -/
def DutyRule.toDefault (r : DutyRule) (i : DutyInput) : Bool :=
  (i.capPc2.isNone && (r.mpe i).isNone && r.absentDefault.any (· < i.ulPercent)) ||
  i.capPc2.any (· < i.ulPercent) ||
  (r.mpe i).any (fun m => 2 * m < i.ulPercent) ||
  i.pMax.any (· ≤ 230)

/-- Requirements of power class 2 apply to a UE supporting a higher class. -/
def DutyRule.toPc2 (r : DutyRule) (i : DutyInput) : Bool :=
  (i.capPc2.isNone && (r.mpe i).isNone && r.absentPc2.any (· < i.ulPercent)) ||
  i.capPc2.any (fun c => c < 2 * i.ulPercent) ||
  (r.mpe i).any (· < i.ulPercent) ||
  i.pMax.any (· ≤ 260)

/-- Clause 6.2.1: single carrier. -/
def singleCarrierRule : DutyRule := ⟨some 50, some 25, true⟩

/-- Clause 6.2A.1: intra-band uplink CA with power class 2 ignores the MPE
capability; with power class 1.5 it uses the single carrier rule. The P-Max of
`DutyInput` is then the smaller of the summed P-Max of the cells and
`P_EMAX,CA`. -/
def intraCaRule (supported : PowerClass) : DutyRule :=
  if supported = .pc2 then ⟨some 50, none, false⟩ else singleCarrierRule

/-- Inter-band uplink CA (and its UL MIMO variant) and SUL combinations: only
the reported duty cycle capability and P-Max trigger the fallback. -/
def interBandRule : DutyRule := ⟨none, none, false⟩

/-- The class whose requirements apply to a UE supporting `supported` on a band
whose default class is `dflt`. -/
@[req "REQ-38101-1-6.2.1-002" "REQ-38101-1-6.2.1-003" "REQ-38101-1-6.2.1-004"]
def appliedClass (r : DutyRule) (dflt supported : PowerClass) (i : DutyInput) : PowerClass :=
  if supported.nominal ≤ dflt.nominal then supported
  else if r.toDefault i then dflt
  else if supported.nominal ≤ PowerClass.pc2.nominal then supported
  else if r.toPc2 i then .pc2
  else supported

/-- Intra-band contiguous CA, UE supporting power class 2. -/
@[req "REQ-38101-1-6.2A.1.1-001" "REQ-38101-1-6.2A.1.1-002"]
def intraContiguousPc2Class (i : DutyInput) : PowerClass :=
  appliedClass (intraCaRule .pc2) .pc3 .pc2 i

/-- Intra-band contiguous CA, UE supporting power class 1.5: default class,
power class 2 or 1.5. -/
@[req "REQ-38101-1-6.2A.1.1-003" "REQ-38101-1-6.2A.1.1-004" "REQ-38101-1-6.2A.1.1-005"]
def intraContiguousPc15Class (i : DutyInput) : PowerClass :=
  appliedClass (intraCaRule .pc1_5) .pc3 .pc1_5 i

/-- Intra-band non-contiguous CA with two uplink carriers, power class 2. -/
@[req "REQ-38101-1-6.2A.1.2-001" "REQ-38101-1-6.2A.1.2-002"]
def intraNonContiguousPc2Class (i : DutyInput) : PowerClass :=
  appliedClass (intraCaRule .pc2) .pc3 .pc2 i

/-- Intra-band non-contiguous CA with two uplink carriers, power class 1.5. -/
@[req "REQ-38101-1-6.2A.1.2-003" "REQ-38101-1-6.2A.1.2-004" "REQ-38101-1-6.2A.1.2-005"]
def intraNonContiguousPc15Class (i : DutyInput) : PowerClass :=
  appliedClass (intraCaRule .pc1_5) .pc3 .pc1_5 i

/-- Inter-band uplink CA with two bands: `capPc2` is
`maxUplinkDutyCycle-interBandCA-PC2`. -/
@[req "REQ-38101-1-6.2A.1.3-003" "REQ-38101-1-6.2A.1.3-004" "REQ-38101-1-6.2A.1.3-005"]
def interBandCaClass (supported : PowerClass) (i : DutyInput) : PowerClass :=
  appliedClass interBandRule .pc3 supported i

/-- The applied class never has more power than the supported one. -/
theorem appliedClass_le (r : DutyRule) (dflt supported : PowerClass) (i : DutyInput) :
    (appliedClass r dflt supported i).nominal ≤ supported.nominal := by
  unfold appliedClass
  generalize r.toDefault i = a
  generalize r.toPc2 i = b
  cases dflt <;> cases supported <;> cases a <;> cases b <;> decide

/-- A condition `threshold < share` stays true when the share grows. -/
private theorem any_mono (o : Option Nat) (f : Nat → Nat → Bool) {a b : Nat}
    (hf : ∀ t, f t a = true → f t b = true) (h : (o.any fun t => f t a) = true) :
    (o.any fun t => f t b) = true := by
  cases o with
  | none => simp at h
  | some t => exact hf t h

/-- The default fallback is monotone in the uplink share. -/
theorem DutyRule.toDefault_mono (r : DutyRule) {i j : DutyInput}
    (hc : i.capPc2 = j.capPc2) (hm : i.capMpe = j.capMpe) (hp : i.pMax = j.pMax)
    (h : i.ulPercent ≤ j.ulPercent) (hi : r.toDefault i = true) : r.toDefault j = true := by
  have hmpe : r.mpe i = r.mpe j := by simp [DutyRule.mpe, hm]
  simp only [DutyRule.toDefault, Bool.or_eq_true, Bool.and_eq_true, ← hc, ← hp, ← hmpe] at hi ⊢
  rcases hi with ((⟨h0, h1⟩ | h1) | h1) | h1
  · exact .inl (.inl (.inl ⟨h0, any_mono _ (fun t u => decide (t < u))
      (fun t ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) h1⟩))
  · exact .inl (.inl (.inr (any_mono _ (fun t u => decide (t < u))
      (fun t ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) h1)))
  · exact .inl (.inr (any_mono _ (fun t u => decide (2 * t < u))
      (fun t ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) h1))
  · exact .inr h1

/-- The power class 2 fallback is monotone in the uplink share. -/
theorem DutyRule.toPc2_mono (r : DutyRule) {i j : DutyInput}
    (hc : i.capPc2 = j.capPc2) (hm : i.capMpe = j.capMpe) (hp : i.pMax = j.pMax)
    (h : i.ulPercent ≤ j.ulPercent) (hi : r.toPc2 i = true) : r.toPc2 j = true := by
  have hmpe : r.mpe i = r.mpe j := by simp [DutyRule.mpe, hm]
  simp only [DutyRule.toPc2, Bool.or_eq_true, Bool.and_eq_true, ← hc, ← hp, ← hmpe] at hi ⊢
  rcases hi with ((⟨h0, h1⟩ | h1) | h1) | h1
  · exact .inl (.inl (.inl ⟨h0, any_mono _ (fun t u => decide (t < u))
      (fun t ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) h1⟩))
  · exact .inl (.inl (.inr (any_mono _ (fun t u => decide (t < 2 * u))
      (fun t ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) h1)))
  · exact .inl (.inr (any_mono _ (fun t u => decide (t < u))
      (fun t ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) h1))
  · exact .inr h1

/-- The conditions of clause 6.2.4 for the largest fallback (6 dB for power
class 1.5, 3 dB for power class 2). -/
def deltaPSix (i : DutyInput) : Bool :=
  i.pMax.any (· ≤ 230) ||
  (i.capPc2.isNone && i.capMpe.isNone && 50 < i.ulPercent) ||
  i.capPc2.any (· < i.ulPercent) ||
  i.capMpe.any (fun m => 2 * m < i.ulPercent)

/-- The conditions of clause 6.2.4 for a 3 dB fallback of power class 1.5. -/
def deltaPThree (i : DutyInput) : Bool :=
  i.pMax.any (fun p => 230 < p && p ≤ 260) ||
  (i.capPc2.isNone && i.capMpe.isNone && 25 < i.ulPercent && i.ulPercent ≤ 50) ||
  i.capPc2.any (fun c => c < 2 * i.ulPercent && i.ulPercent ≤ c) ||
  i.capMpe.any (· < i.ulPercent)

/-- The duty cycle and P-Max part of ∆P_PowerClass in clause 6.2.4, written
from its own list of conditions. -/
def deltaPDuty (supported : PowerClass) (i : DutyInput) : Db :=
  match supported with
  | .pc2 => if deltaPSix i then 30 else 0
  | .pc1_5 => if deltaPSix i then 60 else if deltaPThree i then 30 else 0
  | _ => 0

/-- On bands with default power class 3, clause 6.2.4 and clause 6.2.1 agree:
∆P_PowerClass is the nominal power lost by the fallback. -/
theorem deltaPDuty_eq (supported : PowerClass) (i : DutyInput)
    (hs : supported = .pc2 ∨ supported = .pc1_5) :
    deltaPDuty supported i =
      supported.nominal - (appliedClass singleCarrierRule .pc3 supported i).nominal := by
  have h6 : deltaPSix i = singleCarrierRule.toDefault i := by
    obtain ⟨cap, mpe, ul, pm⟩ := i
    rw [Bool.eq_iff_iff]
    cases cap <;> cases mpe <;> cases pm <;>
      simp [deltaPSix, singleCarrierRule, DutyRule.toDefault, DutyRule.mpe] <;> grind
  have h3 : singleCarrierRule.toDefault i = false →
      deltaPThree i = singleCarrierRule.toPc2 i := by
    obtain ⟨cap, mpe, ul, pm⟩ := i
    intro h
    rw [Bool.eq_iff_iff]
    cases cap <;> cases mpe <;> cases pm <;>
      simp [deltaPThree, singleCarrierRule, DutyRule.toDefault, DutyRule.toPc2,
        DutyRule.mpe] at h ⊢ <;> grind
  rcases hs with rfl | rfl <;> simp only [deltaPDuty, appliedClass, h6] <;>
    cases hd : singleCarrierRule.toDefault i <;>
    simp [PowerClass.nominal, h3, hd] <;>
    cases singleCarrierRule.toPc2 i <;> simp

/-- Sending more uplink symbols never raises the applied class. -/
theorem appliedClass_mono (r : DutyRule) (dflt supported : PowerClass) {i j : DutyInput}
    (hc : i.capPc2 = j.capPc2) (hm : i.capMpe = j.capMpe) (hp : i.pMax = j.pMax)
    (h : i.ulPercent ≤ j.ulPercent)
    (hd : dflt.nominal ≤ PowerClass.pc2.nominal) :
    (appliedClass r dflt supported j).nominal ≤ (appliedClass r dflt supported i).nominal := by
  have h1 := r.toDefault_mono hc hm hp h
  have h2 := r.toPc2_mono hc hm hp h
  unfold appliedClass
  generalize r.toDefault i = a at h1 ⊢
  generalize r.toDefault j = a' at h1 ⊢
  generalize r.toPc2 i = b at h2 ⊢
  generalize r.toPc2 j = b' at h2 ⊢
  cases a <;> cases a' <;> simp at h1 <;> cases b <;> cases b' <;> simp at h2 <;>
    cases dflt <;> cases supported <;> revert hd <;> decide

/-- A UE with a 26 dBm capability and 30 % uplink keeps power class 2 if it
reports a duty cycle of at least 30 %, and falls back to 23 dBm otherwise. -/
example : appliedClass singleCarrierRule .pc3 .pc2 ⟨some 40, none, 30, none⟩ = .pc2 := by decide
example : appliedClass singleCarrierRule .pc3 .pc2 ⟨some 20, none, 30, none⟩ = .pc3 := by decide
example : appliedClass singleCarrierRule .pc3 .pc1_5 ⟨none, none, 30, none⟩ = .pc2 := by decide
example : appliedClass singleCarrierRule .pc3 .pc1_5 ⟨none, none, 60, none⟩ = .pc3 := by decide

end FiveGLean.TS38101
