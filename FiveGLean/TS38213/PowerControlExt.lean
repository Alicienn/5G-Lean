/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PowerControl
import FiveGLean.TS38213.RandomAccess

/-!
# TS 38.213 clause 7: path loss reference, `Δ_TF`, power headroom, Msg3 power

Remainders of the uplink power control of clause 7:

* path loss estimate `PL = referenceSignalPower − higher layer filtered RSRP` and
  the selection of the path loss reference signal of a PUSCH (clause 7.1.1);
* `Δ_TF = 10 log₁₀((2^{K_s · BPRE} − 1) · β_offset)` of PUSCH (fixed point);
* Type 1 and Type 3 power headroom reports, actual and reference formats
  (clauses 7.7.1 and 7.7.3), choice of the report with two UL carriers;
* power of the PUSCH carrying Msg3 (`j = 2`): `P_O`, `α` and the initial closed
  loop state `f(0) = ΔP_rampup + δ_msg2` (clause 7.1.1; the PRACH power itself is
  in `RandomAccess.lean`).

Powers are in milli-dB / mdBm. The equations are absent from the converted text
(AMB-3801); the selection of the path loss RS follows the order of the bullets
of the clause (AMB-3804).
-/

namespace FiveGLean.TS38213

/-! ### Path loss -/

/-- `referenceSignalPower`: `ss-PBCH-BlockPower`, or with a periodic CSI-RS the
SSB power plus `powerControlOffsetSS` (0 dB if not provided). -/
@[req "REQ-38213-7.1.1-142" "REQ-38213-7.1.1-143" "REQ-38213-7.1.1-144"]
def referenceSignalPower (ssbPower : Int) (csiRs : Bool) (offsetSS : Option Int) : Int :=
  if csiRs then ssbPower + offsetSS.getD 0 else ssbPower

/-- `PL = referenceSignalPower − higher layer filtered RSRP`. -/
@[req "REQ-38213-7.1.1-141"]
def pathLoss (refPower rsrp : Int) : Int := refPower - rsrp

/-- Where the path loss RS of a PUSCH comes from. -/
inductive PlRsSource
  /-- the SS/PBCH block used to obtain the MIB -/
  | mibSsb
  /-- same RS as the corresponding PRACH transmission (RAR UL grant, Type-2 RA) -/
  | prachRs
  /-- RS of the `PUSCH-PathlossReferenceRS-Id` mapped to the SRI field -/
  | sriMapped
  /-- same RS as the PUCCH resource with the lowest index -/
  | pucchRs
  /-- RS of the SRS resource set associated with the PUSCH (`enableDefaultBeamPL-ForSRS`) -/
  | srsRs
  /-- the periodic `typeD` RS of the lowest CORESET -/
  | coresetTypeD
  /-- `PUSCH-PathlossReferenceRS-Id = 0` -/
  | id0
  deriving DecidableEq, Repr

/-- Inputs of the path loss RS selection of a PUSCH. -/
structure PlCtx where
  /-- `PUSCH-PathlossReferenceRS` provided -/
  plRsProvided : Bool := false
  /-- `enableDefaultBeamPL-ForSRS` provided -/
  defaultBeamSrs : Bool := false
  /-- dedicated higher layer parameters provided -/
  dedicated : Bool := true
  /-- scheduled by a RAR UL grant, or Type-2 random access PUSCH -/
  rarOrType2 : Bool := false
  /-- scheduled by DCI format 0_0 -/
  dci00 : Bool := false
  /-- DCI format includes an SRI field -/
  hasSri : Bool := false
  /-- `SRI-PUSCH-PowerControl` with more than one `PUSCH-PathlossReferenceRS-Id` provided -/
  sriPcProvided : Bool := false
  /-- a PUCCH spatial setting is provided (lowest-index PUCCH resource) -/
  pucchSpatial : Bool := false
  /-- `enableDefaultBeamPL-ForPUSCH0-0` provided -/
  defaultBeam00 : Bool := false
  deriving Repr

/-- The MIB SS/PBCH block is the path loss RS before dedicated parameters are
provided (or without `PUSCH-PathlossReferenceRS` and `enableDefaultBeamPL-ForSRS`). -/
@[req "REQ-38213-7.1.1-096" "REQ-38213-7.1.1-097"]
def plUsesMibSsb (c : PlCtx) : Bool := (!c.plRsProvided && !c.defaultBeamSrs) || !c.dedicated

/-- A PUSCH scheduled by a RAR UL grant or of Type-2 random access uses the RS of
the corresponding PRACH transmission. -/
@[req "REQ-38213-7.1.1-102"]
def plUsesPrach (c : PlCtx) : Bool := c.rarOrType2

/-- DCI format 0_0 with a PUCCH spatial setting: the RS of that PUCCH setting. -/
@[req "REQ-38213-7.1.1-105" "REQ-38213-7.1.1-106" "REQ-38213-7.1.1-107"]
def plUsesPucchRs (c : PlCtx) : Bool := c.dci00 && c.pucchSpatial

/-- DCI format 0_0 without a PUCCH spatial setting and with
`enableDefaultBeamPL-ForPUSCH0-0`: the periodic RS of `typeD` of the lowest
CORESET. -/
@[req "REQ-38213-7.1.1-118" "REQ-38213-7.1.1-124"]
def plUsesCoresetTypeD (c : PlCtx) : Bool := c.dci00 && !c.pucchSpatial && c.defaultBeam00

/-- Not DCI format 0_0, `enableDefaultBeamPL-ForSRS` and no path loss RS: the RS of
an SRS resource. -/
@[req "REQ-38213-7.1.1-108"]
def plUsesSrs (c : PlCtx) : Bool := c.defaultBeamSrs && !c.plRsProvided

/-- With `SRI-PUSCH-PowerControl`, the path loss RS mapped from the SRI field. -/
@[req "REQ-38213-7.1.1-103"]
def plUsesSri (c : PlCtx) : Bool := c.hasSri && c.sriPcProvided

/-- Path loss RS selection, in the order of the clause; the fallback is the RS
with `PUSCH-PathlossReferenceRS-Id` equal to zero. -/
@[req "REQ-38213-7.1.1-110" "REQ-38213-7.1.1-111" "REQ-38213-7.1.1-112"
  "REQ-38213-7.1.1-113"]
def selectPlRs (c : PlCtx) : PlRsSource :=
  if plUsesMibSsb c then .mibSsb
  else if plUsesPrach c then .prachRs
  else if c.dci00 then
    if plUsesPucchRs c then .pucchRs
    else if plUsesCoresetTypeD c then .coresetTypeD
    else .id0
  else if plUsesSrs c then .srsRs
  else if plUsesSri c then .sriMapped
  else .id0

/-- Before dedicated parameters the MIB SSB is always the reference. -/
theorem selectPlRs_before_dedicated (c : PlCtx) (h : c.dedicated = false) :
    selectPlRs c = .mibSsb := by
  simp [selectPlRs, plUsesMibSsb, h]

/-- A RAR UL grant PUSCH uses the PRACH reference signal (once dedicated
parameters with a path loss RS exist). -/
theorem selectPlRs_rar (c : PlCtx) (h1 : c.plRsProvided = true) (h2 : c.rarOrType2 = true)
    (h3 : c.dedicated = true) : selectPlRs c = .prachRs := by
  simp [selectPlRs, plUsesMibSsb, plUsesPrach, h1, h2, h3]

/-! ### `Δ_TF` -/

/-- `2^{f}` for `f = num / den ∈ [0, 1)` scaled by `2^30`, from the exponential
series of `e^{f ln 2}` (16 terms). -/
def pow2Frac (num den : Nat) : Nat :=
  let sc : Nat := 2 ^ 30
  let x := num * sc / den * 693147 / 1000000
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, t, acc =>
      let t' := t * x / sc / (16 - k)
      go k t' (acc + t')
  go 16 sc sc

/-- `Δ_TF` in milli-dB for `K_s = 1.25`: `10 log₁₀((2^{1.25 · BPRE} − 1) · β)` with
`BPRE = bNum / bDen > 0` and `β = betaX100 / 100`. `none` for `BPRE = 0`. -/
@[req "REQ-38213-7.1.1-145" "REQ-38213-7.1.1-146" "REQ-38213-7.1.1-147"]
def deltaTfMdb (bNum bDen betaX100 : Nat) : Option Int :=
  if bNum = 0 || bDen = 0 then none else
  let e := 5 * bNum          -- exponent 1.25 * BPRE = e / (4 * bDen)
  let d := 4 * bDen
  let q := e / d
  let r := e % d
  let sc : Nat := 2 ^ 30
  let p := pow2Frac r d * 2 ^ q          -- 2^{exponent} * 2^30
  let v := (p - sc) * betaX100 / 100
  if v = 0 then none else some (tenLog10 v - tenLog10 sc)

/-- `Δ_TF = 0` when `deltaMCS` is not enabled (`K_s = 0`). -/
@[req "REQ-38213-7.1.1-145"]
def deltaTf (deltaMcsEnabled : Bool) (bNum bDen betaX100 : Nat) : Int :=
  if deltaMcsEnabled then (deltaTfMdb bNum bDen betaX100).getD 0 else 0

theorem deltaTf_disabled (a b c : Nat) : deltaTf false a b c = 0 := by simp [deltaTf]

/-- `BPRE` for UL-SCH data: `Σ K_r / N_RE` as a fraction. -/
@[req "REQ-38213-7.1.1-148"]
def bpreData (sumK nRe : Nat) : Nat × Nat := (sumK, nRe)

/-- `BPRE` for CSI without UL-SCH data: `Q_m · R / β_offset` with the code rate
`R` as `rateX1024 / 1024` and `β_offset = betaX100 / 100`. -/
def bpreCsi (qm rateX1024 betaX100 : Nat) : Nat × Nat := (qm * rateX1024 * 100, 1024 * betaX100)

/-! ### Power headroom -/

/-- The unclamped PUSCH formula (the quantity inside `min(P_CMAX, ·)`). -/
def puschFormula (p : PuschPower) : Int :=
  p.p0 + bwTerm p.mu p.mRb + alphaPl p.alphaPct p.pl + p.deltaTf + p.f

theorem puschPower_eq_min (p : PuschPower) : puschPower p = min p.pcmax (puschFormula p) := rfl

/-- Type 1 power headroom, actual PUSCH: `P̃_CMAX − formula` (no `min`). -/
@[req "REQ-38213-7.7.1-001" "REQ-38213-7.7.1-009" "REQ-38213-7.7.1-010"
  "REQ-38213-7.7.1-011"]
def phType1Actual (p : PuschPower) : Int := p.pcmax - puschFormula p

/-- Reference PUSCH: `P̃_CMAX` computed with MPR = A-MPR = P-MPR = ΔT_C = 0 (a
parameter `pcmaxRef`), `P_O` / `α` of set 0, path loss RS 0, the closed loop state
`f(i, 0)` of adjustment state `l = 0`, and no bandwidth or `Δ_TF` term. -/
@[req "REQ-38213-7.7.1-021" "REQ-38213-7.7.1-029" "REQ-38213-7.7.1-031"
  "REQ-38213-7.7.1-033"]
def phType1Reference (pcmaxRef p0 alphaPct pl f : Int) : Int :=
  pcmaxRef - (p0 + alphaPl alphaPct pl + f)

/-- Type 3 power headroom, actual SRS. -/
@[req "REQ-38213-7.7.3-001" "REQ-38213-7.7.3-002" "REQ-38213-7.7.3-003"]
def phType3Actual (p : SrsPower) : Int :=
  p.pcmax - (p.p0 + bwTerm p.mu p.mSrs + alphaPl p.alphaPct p.pl + p.h)

/-- Type 3 power headroom, reference SRS (SRS resource set 0). -/
@[req "REQ-38213-7.7.3-004" "REQ-38213-7.7.3-005" "REQ-38213-7.7.3-006"]
def phType3Reference (pcmaxRef p0 alphaPct pl h : Int) : Int :=
  pcmaxRef - (p0 + alphaPl alphaPct pl + h)

/-- The headroom is non-negative exactly when the transmission is not power limited. -/
theorem phType1Actual_nonneg_iff (p : PuschPower) : 0 ≤ phType1Actual p ↔ puschFormula p ≤ p.pcmax := by
  unfold phType1Actual; omega

/-- The PUSCH power is `P_CMAX` minus the headroom clamped at 0. -/
theorem puschPower_eq_pcmax_sub_ph (p : PuschPower) : puschPower p = p.pcmax - max 0 (phType1Actual p) := by
  unfold puschPower phType1Actual puschFormula
  omega

/-- Which report a serving cell with two UL carriers provides: Type 1 when both
reports are actual or both reference, otherwise the one based on an actual
transmission. -/
inductive PhrChoice | type1 | type3
  deriving DecidableEq, Repr

@[req "REQ-38213-7.7-009" "REQ-38213-7.7-010" "REQ-38213-7.7-011"]
def phrChoice (t1Actual t3Actual : Bool) : PhrChoice :=
  if t1Actual == t3Actual then .type1 else if t1Actual then .type1 else .type3

/-- Whether a report is based on an actual transmission: the grant (or the
configured transmission) is known by the cut-off time. -/
@[req "REQ-38213-7.7-004" "REQ-38213-7.7-005"]
def phrActual (grantKnownAt cutoff : Nat) : Bool := decide (grantKnownAt ≤ cutoff)

theorem phrChoice_actual (t3 : Bool) : phrChoice true t3 = .type1 := by
  cases t3 <;> simp [phrChoice]

/-! ### Msg3 power (`j = 2`) -/

/-- `P_O_PUSCH(2) = P_O_UE(2) + P_O_NOMINAL(2)` with `P_O_UE(2) = 0` and
`P_O_NOMINAL(2) = preambleReceivedTargetPower + Δ_PREAMBLE_Msg3`. -/
@[req "REQ-38213-7.1.1-010" "REQ-38213-7.1.1-011" "REQ-38213-7.1.1-012"]
def msg3P0 (preambleReceivedTargetPower deltaPreambleMsg3 : Int) : Int :=
  preambleReceivedTargetPower + deltaPreambleMsg3

/-- `α(2)`: `msg3-Alpha` (in percent) when provided, otherwise 1. -/
@[req "REQ-38213-7.1.1-069"]
def msg3Alpha (alphaPct : Option Int) : Int := alphaPct.getD 100

/-- Initial closed loop state of the Msg3 PUSCH: `f(0) = ΔP_rampup + δ_msg2` with
`ΔP_rampup = min(max(0, P_CMAX − (P_O + bw + α PL + Δ_TF + δ_msg2)), ΔP_rampuprequested)`
and `δ_msg2` the TPC command of the RAR UL grant. -/
@[req "REQ-38213-7.1.1-202" "REQ-38213-7.1.1-203" "REQ-38213-7.1.1-204"
  "REQ-38213-7.1.1-205"]
def msg3F0 (pcmax p0 bw alphaTimesPl deltaTf deltaMsg2 rampRequested : Int) : Int :=
  min (max 0 (pcmax - (p0 + bw + alphaTimesPl + deltaTf + deltaMsg2))) rampRequested + deltaMsg2

/-- Msg3 PUSCH power: the PUSCH formula with `j = 2` and `f(0)` above. -/
@[req "REQ-38213-7.1.1-095"]
def msg3Power (p : PuschPower) (rampRequested deltaMsg2 : Int) : Int :=
  let f0 := msg3F0 p.pcmax p.p0 (bwTerm p.mu p.mRb) (alphaPl p.alphaPct p.pl) p.deltaTf
    deltaMsg2 rampRequested
  puschPower { p with f := f0 }

/-- The Msg3 power never exceeds `P_CMAX`. -/
theorem msg3Power_le (p : PuschPower) (r d : Int) : msg3Power p r d ≤ p.pcmax := by
  unfold msg3Power
  exact puschPower_le _

/-- With no ramp-up requested the Msg3 power is the plain formula with
`f = δ_msg2` (when `ΔP_rampup ≥ 0`, i.e. a non-negative request is capped at 0). -/
theorem msg3F0_zero_ramp (pc p0 bw apl dtf dm : Int) :
    msg3F0 pc p0 bw apl dtf dm 0 = min (max 0 (pc - (p0 + bw + apl + dtf + dm))) 0 + dm := rfl

/-- The ramp-up is within the requested amount (when the request is non-negative). -/
theorem msg3F0_rampup_le (pc p0 bw apl dtf dm r : Int) :
    msg3F0 pc p0 bw apl dtf dm r - dm ≤ r := by
  unfold msg3F0; omega

end FiveGLean.TS38213
