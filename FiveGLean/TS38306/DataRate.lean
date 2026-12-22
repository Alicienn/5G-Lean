/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38306.Bandwidth

/-!
# TS 38.306 clause 4.1: supported max data rate and layer 2 buffer size

The data rate of clause 4.1.2 is

`10⁻⁶ · Σ_j ( v_j · Q_j · f_j · R_max · N_PRB^j · 12 / T_s^μ · (1 − OH_j) )` Mbps,

with `R_max = 948/1024` and `T_s^μ = 10⁻³ / (14 · 2^μ)`. The formula was checked on a rendering
of the equation objects of the locked document. All values are exact: a data rate is the pair
made of a numerator (`rateNum`, ...) and the common denominator `rateDen`, in bit/s. The
component `v · Q · f` of a carrier is held in hundredths (`comp`), and the overhead in
thousandths.
-/

namespace FiveGLean.TS38306

/-- Transmission direction. -/
inductive Dir where
  /-- Downlink. -/
  | dl
  /-- Uplink. -/
  | ul
  deriving DecidableEq, Repr

/-- The overhead `OH` of clause 4.1.2, in thousandths. -/
def overhead : Dir → FR → Nat
  | .dl, .fr1 => 140
  | .dl, .fr2 => 180
  | .ul, .fr1 => 80
  | .ul, .fr2 => 100

/-- The overhead of clause 4.1.5 (NR sidelink), in thousandths. -/
def overheadSl : FR → Nat
  | .fr1 => 217
  | .fr2 => 250

/-- The scaling factor `f`: one of 1, 0.8, 0.75 and 0.4. -/
inductive Scaling where
  /-- `f = 1`. -/
  | one
  /-- `f = 0.8`. -/
  | f0p8
  /-- `f = 0.75`. -/
  | f0p75
  /-- `f = 0.4`. -/
  | f0p4
  deriving DecidableEq, Repr

/-- The scaling factor in hundredths. -/
def Scaling.hundredths : Scaling → Nat
  | .one => 100
  | .f0p8 => 80
  | .f0p75 => 75
  | .f0p4 => 40

/-- One component carrier `j` of the formula. -/
structure Carrier where
  /-- `v_Layers`: `maxNumberMIMO-LayersPDSCH` (DL), or the maximum of the CB and non-CB PUSCH
  layers (UL). -/
  layers : Nat
  /-- `Q_m`: `supportedModulationOrderDL` or `supportedModulationOrderUL`. -/
  qm : Nat
  /-- `f`: `scalingFactor`. -/
  f : Scaling
  /-- Numerology `μ`. -/
  mu : Nat
  /-- `N_PRB^{BW,μ}`, see `nRbMax`. -/
  nPrb : Nat
  /-- Frequency range of the carrier. -/
  fr : FR
  deriving DecidableEq, Repr

/-- The component `v · Q · f` of a carrier, in hundredths. -/
def Carrier.comp (c : Carrier) : Nat := c.layers * c.qm * c.f.hundredths

/-- Common denominator of the data rates: `f` in hundredths, `R_max` over 1024, the overhead in
thousandths. -/
def rateDen : Nat := 100 * 1024 * 1000

/-- Numerator, over `rateDen`, of one term of the formula in bit/s: component `comp` (in
hundredths), numerology `μ`, `N` resource blocks and overhead `oh` (in thousandths).
`14000 · 2^μ = 1 / T_s^μ`. -/
def termNum (oh comp mu n : Nat) : Nat := comp * 948 * (n * 12) * (14000 * 2 ^ mu) * (1000 - oh)

/-- Numerator of the term of one carrier. -/
def carrierNum (d : Dir) (c : Carrier) : Nat := termNum (overhead d c.fr) c.comp c.mu c.nPrb

/-- Numerator of the data rate of aggregated carriers (the sum over `j`), in bit/s. -/
def rateNum (d : Dir) (cs : List Carrier) : Nat := (cs.map (carrierNum d)).sum

/-- The data rate in whole Mbit/s (rounded down). -/
def rateMbps (d : Dir) (cs : List Carrier) : Nat := rateNum d cs / (rateDen * 1000000)

/-- Clause 4.1.2: the approximate maximum data rate is the maximum over the supported band and
band combinations. -/
def maxRateNum (d : Dir) (combos : List (List Carrier)) : Nat :=
  (combos.map (rateNum d)).foldr max 0

/-- Clause 4.1.1: a UE supporting NR supports the calculated data rate; `supportedNum` is what
it can actually sustain, over `rateDen`. -/
@[req "REQ-38306-4.1.1-001"]
def SupportsCalculatedRate (d : Dir) (supportedNum : Nat) (combos : List (List Carrier)) : Prop :=
  maxRateNum d combos ≤ supportedNum

/-! ## Single carrier NR SA operation -/

/-- Clause 4.1.2, 1024QAM: for a carrier where the UE supports `pdsch-1024QAM-2MIMO-FR1-r17`,
the rate is the larger of the rate with 256QAM and, when an MCS table with 1024QAM is
configured (`mcs-Table-r17` or `mcs-TableDCI-1-2-r17`), of the rate with 1024QAM. `c` carries the
256QAM parameters and `c1024` the 1024QAM ones (`Q_m = 10`, `scalingFactor-1024QAM-FR1`). -/
@[req "REQ-38306-4.1.2-001"]
def carrierNum1024 (table1024 : Bool) (c c1024 : Carrier) : Nat :=
  if table1024 then max (carrierNum .dl { c with qm := 8 }) (carrierNum .dl { c1024 with qm := 10 })
  else carrierNum .dl { c with qm := 8 }

/-- Configuring the 1024QAM table never lowers the data rate. -/
theorem carrierNum1024_mono (c c1024 : Carrier) :
    carrierNum1024 false c c1024 ≤ carrierNum1024 true c c1024 := by
  simp only [carrierNum1024, Bool.false_eq_true, ite_false, ite_true]
  exact Nat.le_max_left ..

/-- Clause 4.1.2: outside eRedCap, a single carrier supports at least the rate of the formula with
the component `v · Q · f` not smaller than 4. -/
def singleCarrierMinNum (d : Dir) (c : Carrier) : Nat :=
  termNum (overhead d c.fr) (max c.comp 400) c.mu c.nPrb

/-- The minimum supported data rate of a single carrier in NR SA operation. -/
@[req "REQ-38306-4.1.2-002"]
def SingleCarrierRateOk (d : Dir) (supportedNum : Nat) (c : Carrier) : Prop :=
  singleCarrierMinNum d c ≤ supportedNum

/-- The minimum is never below the formula itself. -/
theorem carrierNum_le_singleCarrierMin (d : Dir) (c : Carrier) :
    carrierNum d c ≤ singleCarrierMinNum d c := by
  unfold carrierNum singleCarrierMinNum termNum
  have : c.comp ≤ max c.comp 400 := Nat.le_max_left ..
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)))

/-- A UE with a component of at least 4 just has to support the formula. -/
theorem singleCarrierMin_eq {d : Dir} {c : Carrier} (h : 400 ≤ c.comp) :
    singleCarrierMinNum d c = carrierNum d c := by
  simp [singleCarrierMinNum, carrierNum, Nat.max_eq_left h]

/-- The component of an eRedCap UE (in hundredths): 0.75 (one layer) or 0.8 (two layers) with
`eRedCapNotReducedBB-BW-r18`, 3.2 otherwise. -/
def eRedCapComp (notReducedBb twoLayers : Bool) : Nat :=
  if notReducedBb then (if twoLayers then 80 else 75) else 320

/-- The number of resource blocks of an eRedCap UE for `μ = 0` (`mu1 = false`) or `μ = 1`. -/
def eRedCapPrb (notReducedBb mu1 : Bool) : Nat :=
  if notReducedBb then (if mu1 then 51 else 106) else (if mu1 then 12 else 25)

/-- Clause 4.1.2: the data rate of the single carrier of a UE supporting `supportOfERedCap-r18`
(an equality, not a lower bound). -/
@[req "REQ-38306-4.1.2-003"]
def eRedCapNum (d : Dir) (notReducedBb twoLayers mu1 : Bool) : Nat :=
  termNum (overhead d .fr1) (eRedCapComp notReducedBb twoLayers) (if mu1 then 1 else 0)
    (eRedCapPrb notReducedBb mu1)

/-- Both eRedCap variants give a downlink peak rate close to 10 Mbit/s: between 10 and 11.5
Mbit/s whatever the numerology and the number of layers. -/
theorem eRedCap_dl_about_10Mbps (a b m : Bool) :
    10000000 * rateDen ≤ eRedCapNum .dl a b m ∧ eRedCapNum .dl a b m ≤ 11500000 * rateDen := by
  cases a <;> cases b <;> cases m <;> decide

/-! ## Properties of the formula -/

theorem termNum_mono {oh c c' mu mu' n n' : Nat} (hc : c ≤ c') (hm : mu ≤ mu') (hn : n ≤ n') :
    termNum oh c mu n ≤ termNum oh c' mu' n' := by
  unfold termNum
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc)
    (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_left _ ?_))
  exact Nat.pow_le_pow_right (by decide) hm

/-- More layers, a higher modulation order, more resource blocks or a higher numerology never
lower the data rate of a carrier. -/
theorem carrierNum_mono (d : Dir) {c c' : Carrier} (hv : c.layers ≤ c'.layers) (hq : c.qm ≤ c'.qm)
    (hf : c.f.hundredths ≤ c'.f.hundredths) (hm : c.mu ≤ c'.mu) (hn : c.nPrb ≤ c'.nPrb)
    (hfr : c.fr = c'.fr) : carrierNum d c ≤ carrierNum d c' := by
  unfold carrierNum
  rw [hfr]
  exact termNum_mono (Nat.mul_le_mul (Nat.mul_le_mul hv hq) hf) hm hn

theorem rateNum_nil (d : Dir) : rateNum d [] = 0 := rfl

theorem rateNum_cons (d : Dir) (c : Carrier) (cs : List Carrier) :
    rateNum d (c :: cs) = carrierNum d c + rateNum d cs := by
  simp [rateNum]

/-- Aggregation is additive. -/
theorem rateNum_append (d : Dir) (a b : List Carrier) :
    rateNum d (a ++ b) = rateNum d a + rateNum d b := by
  induction a with
  | nil => simp [rateNum_nil]
  | cons c cs ih => simp [rateNum_cons, ih, Nat.add_assoc]

/-- The maximum data rate is at least the rate of every supported band combination. -/
theorem rateNum_le_max (d : Dir) {cs : List Carrier} {combos : List (List Carrier)}
    (h : cs ∈ combos) : rateNum d cs ≤ maxRateNum d combos := by
  induction combos with
  | nil => cases h
  | cons x xs ih =>
    simp only [maxRateNum, List.map_cons, List.foldr_cons] at ih ⊢
    cases h with
    | head => exact Nat.le_max_left ..
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- A UE that supports the calculated maximum supports the rate of each band combination. -/
theorem supportsCalculated_combo {d s combos cs} (h : SupportsCalculatedRate d s combos)
    (hc : cs ∈ combos) : rateNum d cs ≤ s :=
  Nat.le_trans (rateNum_le_max d hc) h

/-! ## MR-DC (clause 4.1.2) -/

/-- The E-UTRA part of MR-DC: `10⁻³ · Σ_j TBS_j` Mbps, i.e. bits per millisecond. `tbs` lists the
maximum transport block bits per 1 ms TTI of each E-UTRA carrier (TS 36.213). -/
def eutraRateBps (tbs : List Nat) : Nat := 1000 * tbs.sum

/-- MR-DC: the sum of the NR and E-UTRA rates, as a numerator over `rateDen`. -/
def mrDcRateNum (d : Dir) (nr : List Carrier) (eutraTbs : List Nat) : Nat :=
  rateNum d nr + eutraRateBps eutraTbs * rateDen

theorem rateNum_le_mrDc (d : Dir) (nr : List Carrier) (t : List Nat) :
    rateNum d nr ≤ mrDcRateNum d nr t := Nat.le_add_right ..

/-! ## Sidelink (clause 4.1.5) -/

/-- Numerator of the NR sidelink data rate (one carrier; `v` given by rank 2 support and
`rankTwoReception`, `Q_m` 6 or 8, `f` the sidelink scaling factor). -/
def slRateNum (c : Carrier) : Nat := termNum (overheadSl c.fr) c.comp c.mu c.nPrb

/-- Clause 4.1.1: a UE supporting NR sidelink communication supports the calculated rate. -/
@[req "REQ-38306-4.1.1-002"]
def SupportsCalculatedSlRate (supportedNum : Nat) (c : Carrier) : Prop := slRateNum c ≤ supportedNum

/-- With the same parameters, the sidelink rate is below the downlink rate (larger overhead). -/
theorem slRate_le_dlRate (c : Carrier) : slRateNum c ≤ carrierNum .dl c := by
  unfold slRateNum carrierNum termNum
  refine Nat.mul_le_mul_left _ ?_
  cases c.fr <;> decide

/-! ## Total layer 2 buffer size (clauses 4.1.4 and 4.1.6) -/

/-- Table 4.1.4-1: RLC round trip time (ms) of an NR cell group per numerology. -/
def rlcRttNr : Nat → Option Nat
  | 0 => some 50
  | 1 => some 40
  | 2 => some 30
  | 3 => some 20
  | 5 => some 20
  | 6 => some 20
  | _ => none

/-- RLC round trip time (ms) of an E-UTRA cell group. -/
def rlcRttEutra : Nat := 75

/-- Table 4.1.6-1: RLC round trip time (ms) of NR sidelink per numerology. -/
def rlcRttSl : Nat → Option Nat
  | 0 => some 200
  | 1 => some 100
  | 2 => some 50
  | 3 => some 25
  | _ => none

/-- The X2/Xn delay plus queuing of clause 4.1.4: 25 ms if the other cell group is NR, 55 ms if it
is E-UTRA. -/
def interNodeDelay (otherIsNr : Bool) : Nat := if otherIsNr then 25 else 55

/-- Outside MR-DC: `MaxDLDataRate · RLC RTT + MaxULDataRate · RLC RTT`. The result is in
bit·ms/s, i.e. thousandths of a bit, when the rates are in bit/s. -/
def l2Buffer (dl ul rtt : Nat) : Nat := dl * rtt + ul * rtt

/-- One cell group of MR-DC: maximum data rates and RLC round trip time. -/
structure CellGroup where
  /-- Maximum downlink data rate. -/
  dl : Nat
  /-- Maximum uplink data rate. -/
  ul : Nat
  /-- RLC round trip time (ms). -/
  rtt : Nat
  /-- The cell group is NR (else E-UTRA). -/
  isNr : Bool
  deriving Repr

/-- The MR-DC layer 2 buffer: the larger of the two equations of clause 4.1.4. -/
def l2BufferMrDc (mn sn : CellGroup) : Nat :=
  max (mn.ul * mn.rtt + sn.ul * sn.rtt + sn.dl * sn.rtt +
      mn.dl * (sn.rtt + interNodeDelay sn.isNr))
    (mn.ul * mn.rtt + sn.ul * sn.rtt + mn.dl * mn.rtt +
      sn.dl * (mn.rtt + interNodeDelay mn.isNr))

/-- NR sidelink (clause 4.1.6): `MaxSLtxDataRate · RLC RTT + MaxSLrxDataRate · RLC RTT`. -/
def l2BufferSl (tx rx rtt : Nat) : Nat := l2Buffer rx tx rtt

/-- The MR-DC buffer covers the uplink windows of both cell groups and the downlink window of the
SN. -/
theorem l2BufferMrDc_covers (mn sn : CellGroup) :
    mn.ul * mn.rtt + sn.ul * sn.rtt + sn.dl * sn.rtt ≤ l2BufferMrDc mn sn := by
  unfold l2BufferMrDc
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left ..)

/-- When both cell groups have the same round trip time (NR-DC with one numerology), the MR-DC
buffer is at least the sum of the stand-alone buffers of the two cell groups. -/
theorem l2BufferMrDc_ge_sum {mn sn : CellGroup} (h : mn.rtt = sn.rtt) :
    l2Buffer mn.dl mn.ul mn.rtt + l2Buffer sn.dl sn.ul sn.rtt ≤ l2BufferMrDc mn sn := by
  unfold l2BufferMrDc l2Buffer
  refine Nat.le_trans ?_ (Nat.le_max_left ..)
  have : mn.dl * mn.rtt ≤ mn.dl * (sn.rtt + interNodeDelay sn.isNr) :=
    Nat.mul_le_mul_left _ (h ▸ Nat.le_add_right ..)
  omega

/-! ## Examples -/

/-- One FR1 carrier of 100 MHz at 30 kHz, four layers, 256QAM, `f = 1`. -/
def exampleCarrier : Carrier :=
  { layers := 4, qm := 8, f := .one, mu := 1, nPrb := 273, fr := .fr1 }

#guard rateMbps .dl [exampleCarrier] == 2337
#guard rateMbps .ul [{ exampleCarrier with layers := 2 }] == 1250
#guard rateMbps .dl [exampleCarrier, exampleCarrier] == 4674

end FiveGLean.TS38306
