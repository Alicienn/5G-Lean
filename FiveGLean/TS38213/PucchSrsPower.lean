/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clauses 7.1, 7.2.1 and 7.3: PUCCH terms, antenna port scaling and splitting

* the PUCCH parameter `P_O_PUCCH(q_u)`, `Δ_F_PUCCH(F)`, `Δ_TF` for the five PUCCH formats and
  the UCI bit counts it uses;
* the scaling of the linear PUSCH power with `ul-FullPowerTransmission` and the split across
  antenna ports of PUSCH and SRS.

Powers are in milli-dB / mdBm; linear powers are non-negative integers.
-/

namespace FiveGLean.TS38213.Pucch

/-! ### `P_O_PUCCH` -/

/-- `P_O_NOMINAL_PUCCH`: `p0-nominal` (the SBFD value in SBFD symbols), 0 dBm if absent. -/
@[req "REQ-38213-7.2.1-015"]
def p0Nominal (p0 p0Sbfd : Option Int) (sbfd : Bool) : Int :=
  ((if sbfd then p0Sbfd else none).or p0).getD 0

/-- `P_O_UE_PUCCH(q_u)`: the entry `q_u` of `p0-Set`, 0 when `p0-Set` is not provided. -/
@[req "REQ-38213-7.2.1-016" "REQ-38213-7.2.1-017"]
def p0Ue (p0Set : Option (List Int)) (qu : Nat) : Int :=
  match p0Set with
  | none => 0
  | some s => s.getD qu 0

theorem p0Ue_absent (q : Nat) : p0Ue none q = 0 := rfl

/-- With a spatial relation, `p0-PUCCH-Id` maps the relation to a `p0-PUCCH-Value`; with
activated sets of power control parameters, their values. -/
@[req "REQ-38213-7.2.1-018" "REQ-38213-7.2.1-019" "REQ-38213-7.2.1-021"]
def p0OfRelation (relationToId : List (Nat × Nat)) (values : List (Nat × Int))
    (relation : Nat) : Option Int :=
  ((relationToId.find? fun e => e.1 == relation).map (·.2)).bind fun id =>
    (values.find? fun v => v.1 == id).map (·.2)

/-- Without spatial relation and activated sets: the value with the smallest
`p0-PUCCH-Id` of `p0-Set`. -/
@[req "REQ-38213-7.2.1-023"]
def p0Default (values : List (Nat × Int)) : Option Int :=
  ((values.map (·.1)).min?).bind fun id => (values.find? fun v => v.1 == id).map (·.2)

/-! ### `Δ_F_PUCCH` and `Δ_TF` -/

/-- PUCCH formats 0 to 4. -/
inductive Format | f0 | f1 | f2 | f3 | f4
  deriving Repr, DecidableEq

/-- `Δ_F_PUCCH(F)`: `deltaF-PUCCH-f0 … f4` if provided, else 0. -/
@[req "REQ-38213-7.2.1-045"]
def deltaF (cfg : Format → Option Int) (f : Format) : Int := (cfg f).getD 0

/-- `N_ref`: 2 for format 0 and `N_symb^slot` for format 1. -/
@[req "REQ-38213-7.2.1-049" "REQ-38213-7.2.1-050"]
def nRef (nSymbSlot : Nat) : Format → Option Nat
  | .f0 => some 2
  | .f1 => some nSymbSlot
  | _ => none

/-- `Δ_UCI` in milli-dB: 0 for format 0 and for multicast HARQ-ACK with the second reporting
mode, otherwise `10 log₁₀(O_UCI)` for format 1. -/
@[req "REQ-38213-7.2.1-051" "REQ-38213-7.2.1-053" "REQ-38213-7.2.1-054"]
def deltaUci (f : Format) (multicastMode2 : Bool) (oUci : Nat) : Int :=
  if f = .f1 && !multicastMode2 then tenLog10 oUci else 0

theorem deltaUci_format0 (b : Bool) (o : Nat) : deltaUci .f0 b o = 0 := by
  simp [deltaUci]

/-- `Δ_TF` of formats 0 and 1: `10 log₁₀(N_ref / N_symb) + Δ_UCI`. -/
@[req "REQ-38213-7.2.1-047" "REQ-38213-7.2.1-048"]
def deltaTfShort (f : Format) (nSymbSlot nSymb : Nat) (multicastMode2 : Bool) (oUci : Nat) :
    Option Int :=
  (nRef nSymbSlot f).map fun r => tenLog10 r - tenLog10 nSymb + deltaUci f multicastMode2 oUci

/-- `K1 = 6`. -/
@[req "REQ-38213-7.2.1-056"]
def k1 : Nat := 6

/-- `Δ_TF` of formats 2 to 4 with at most 11 UCI bits:
`10 log₁₀(K1 · (n_HARQ + O_SR + O_CSI) / N_RE)`. -/
@[req "REQ-38213-7.2.1-055"]
def deltaTfSmallUci (nHarq oSr oCsi nRe : Nat) : Int :=
  tenLog10 (k1 * (nHarq + oSr + oCsi)) - tenLog10 nRe

/-- `N_RE = M_RB · N_sc,ctrl · N_symb,UCI`. -/
@[req "REQ-38213-7.2.1-061" "REQ-38213-7.2.1-070"]
def nRe (mRb scCtrl symbUci : Nat) : Nat := mRb * scCtrl * symbUci

/-- `n_HARQ-ACK` (and `O_ACK`) without any HARQ-ACK codebook configured: 1 when the PUCCH
carries a HARQ-ACK bit, else 0. -/
@[req "REQ-38213-7.2.1-058" "REQ-38213-7.2.1-066"]
def nHarqUnconfigured (carriesAck : Bool) : Nat := if carriesAck then 1 else 0

/-- `BPRE = (O_ACK + O_SR + O_CSI + O_CRC) / N_RE` as a fraction. -/
@[req "REQ-38213-7.2.1-064"]
def bpre (oAck oSr oCsi oCrc nReCount : Nat) : Nat × Nat := (oAck + oSr + oCsi + oCrc, nReCount)

/-- `K2 = 2.4` in tenths. -/
@[req "REQ-38213-7.2.1-063"]
def k2Tenths : Nat := 24

/-- The value of `10 log₁₀` differences used by format 0 is exact when `N_symb = N_ref`. -/
theorem deltaTfShort_f0_ref (s : Nat) (b : Bool) (o : Nat) :
    deltaTfShort .f0 s 2 b o = some 0 := by
  simp [deltaTfShort, nRef, deltaUci]

/-! ### Linear power across antenna ports -/

/-- How `ul-FullPowerTransmission` is configured. -/
inductive FullPower | absent | mode1 | mode2 | fullpower
  deriving Repr, DecidableEq

/-- Inputs of the scaling of the linear PUSCH power. -/
structure ScaleCtx where
  mode : FullPower := .absent
  /-- every SRS resource of the codebook set has more than one port -/
  multiPortResources : Bool := false
  /-- number of ports with non-zero PUSCH power -/
  nonZeroPorts : Nat := 1
  /-- maximum number of SRS ports of one resource supported by the UE -/
  maxSrsPorts : Nat := 1
  /-- number of ports of the indicated SRS resource -/
  indicatedPorts : Nat := 1
  /-- the TPMI is reported by the UE as full power -/
  fullPowerTpmi : Bool := false
  deriving Repr

/-- The scaling factor `s` as a fraction `(numerator, denominator)`. -/
@[req "REQ-38213-7.1-004" "REQ-38213-7.1-006" "REQ-38213-7.1-007" "REQ-38213-7.1-008"]
def puschScale (c : ScaleCtx) : Nat × Nat :=
  match c.mode with
  | .fullpower => (1, 1)
  | .mode1 =>
    if c.multiPortResources then (c.nonZeroPorts, c.maxSrsPorts) else (1, 1)
  | .mode2 =>
    if c.indicatedPorts = 1 || c.fullPowerTpmi then (1, 1) else (c.nonZeroPorts, c.indicatedPorts)
  | .absent =>
    if c.multiPortResources then (c.nonZeroPorts, c.maxSrsPorts) else (1, 1)

/-- Linear PUSCH power after scaling. -/
@[req "REQ-38213-7.1-003" "REQ-38213-7.1-009"]
def scaledPower (linear : Nat) (s : Nat × Nat) : Nat := linear * s.1 / s.2

/-- Scaling by a factor not above 1 never increases the power. -/
theorem scaledPower_le (linear : Nat) (s : Nat × Nat) (h : s.1 ≤ s.2) :
    scaledPower linear s ≤ linear := by
  unfold scaledPower
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h)

/-- Power of each of `ports` antenna ports with non-zero power. -/
@[req "REQ-38213-7.1-010"]
def splitEqually (linear ports : Nat) : List Nat := List.replicate ports (linear / ports)

/-- The split never exceeds the total power. -/
theorem splitEqually_sum_le (linear ports : Nat) : (splitEqually linear ports).sum ≤ linear := by
  unfold splitEqually
  rw [List.sum_replicate_nat]
  exact Nat.mul_div_le linear ports

/-- The SRS ports that share the power of one symbol: all ports of a resource, except port
1003 with `fourPortSRS-3Tx`. -/
@[req "REQ-38213-7.3-002" "REQ-38213-7.3-003" "REQ-38213-7.3-004"]
def srsSharedPorts (threeTx : Bool) (ports : List Nat) : List Nat :=
  if threeTx then ports.filter (· != 1003) else ports

theorem srsSharedPorts_no1003 (ports : List Nat) : 1003 ∉ srsSharedPorts true ports := by
  simp [srsSharedPorts]

/-- `P_O_SRS(q_s)` is `p0` of the resource set plus its UE component. -/
@[req "REQ-38213-7-014"]
def srsP0 (ueComponent setP0 : Int) : Int := ueComponent + setP0

/-- Positioning SRS: the power without any closed loop state. -/
@[req "REQ-38213-7.3.1-051" "REQ-38213-7.3.1-052" "REQ-38213-7.3.1-054"]
def srsPosPower (pcmax p0 bw alphaTimesPl : Int) : Int := min pcmax (p0 + bw + alphaTimesPl)

theorem srsPosPower_le (pc p0 bw apl : Int) : srsPosPower pc p0 bw apl ≤ pc := Int.min_le_left _ _

end FiveGLean.TS38213.Pucch
