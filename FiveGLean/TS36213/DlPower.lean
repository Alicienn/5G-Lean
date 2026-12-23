/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 5.2: downlink power allocation

What a UE may assume about the energy per resource element (EPRE) of downlink signals: constant
cell-specific and CSI reference signal power, the PDSCH to cell-specific RS ratio `ρ_A`,
the cell-specific ratio `ρ_B / ρ_A` (Table 5.2-1), the PDSCH to UE-specific RS ratio of
transmission modes 7 to 10 and the PMCH ratio. Ratios in dB are integers in milli-dB;
`10 log₁₀ 2` is 3010 milli-dB.
-/

namespace FiveGLean.TS36213.DlPower

/-- `10 log₁₀ 2` in milli-dB. -/
def tenLog10Two : Int := 3010

/-! ### Constant EPRE -/

/-- An EPRE assumption over a set of subframes: the same value in every pair of them. -/
def ConstantOn (epre : Nat → Int) (inSet : Nat → Bool) : Prop :=
  ∀ i j, inSet i = true → inSet j = true → epre i = epre j

/-- For RSRP and RSRQ on a discovery signal, and for a cell that is not a LAA SCell, the UE may
assume a constant cell-specific RS EPRE, until a new power value is received. -/
@[req "REQ-36213-5.2-001" "REQ-36213-5.2-002"]
def CrsConstantNonLaa (epre : Nat → Int) (inSet : Nat → Bool) (newPowerAt : Option Nat) : Prop :=
  ConstantOn epre (fun n => inSet n && match newPowerAt with
    | none => true
    | some t => decide (n < t))

/-- On a LAA SCell, the cell-specific RS EPRE of subframe `n` equals that of `n − 1` when all
OFDM symbols of at least the second slot of `n − 1` are occupied. -/
@[req "REQ-36213-5.2-003"]
def CrsConstantLaa (epre : Nat → Int) (secondSlotOccupied : Nat → Bool) : Prop :=
  ∀ n, secondSlotOccupied n = true → epre (n + 1) = epre n

/-- With every second slot occupied, the LAA assumption gives a constant EPRE. -/
theorem crsConstantLaa_all (epre : Nat → Int) (h : CrsConstantLaa epre (fun _ => true)) (n : Nat) :
    epre n = epre 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [h k rfl, ih]

/-! ### The PDSCH ratio `ρ_A` -/

/-- The inputs of the `ρ_A` assumption. `pA` is `P_A`, `servCellPa` the value of
`servCellp-a-r12`, `scPtmPa` that of `p-a-r13` for SC-PTM, `mustPa` that of `p-a-must-r14`. -/
structure RhoAInput where
  pA : Int
  servCellPa : Option Int := none
  mustConfigured : Bool := false
  mustPa : Option Int := none
  mustPresent : Bool := false
  muMimoOffset : Int := 0
  txDiversity4Ports : Bool := false

/-- The UE specific `P_A` used: `p-a-must-r14` when MUST is configured, configured with a value
and indicated as present, and `P_A` otherwise. -/
@[req "REQ-36213-5.2-005" "REQ-36213-5.2-007"]
def effectivePa (base : Int) (i : RhoAInput) : Int :=
  match i.mustPa with
  | some p => if i.mustConfigured && i.mustPresent then p else base
  | none => base

/-- `ρ_A` for transmission modes 1 to 7 and 8 to 10 without UE-specific RS:
`δ_power-offset + P_A`, plus `10 log₁₀ 2` for transmit diversity with four antenna ports. -/
@[req "REQ-36213-5.2-004"]
def rhoA (i : RhoAInput) : Int :=
  i.muMimoOffset + effectivePa i.pA i + (if i.txDiversity4Ports then tenLog10Two else 0)

/-- `ρ_A` of a UE configured with `servCellp-a-r12`, for QPSK on a single layer scheduled with
C-RNTI: the same formula with that parameter and no power offset. -/
@[req "REQ-36213-5.2-006"]
def rhoAServCell (i : RhoAInput) (pa : Int) : Int :=
  effectivePa pa i + (if i.txDiversity4Ports then tenLog10Two else 0)

/-- `ρ_A` of an SC-PTM PDSCH scrambled by G-RNTI: `P''_A`, plus `10 log₁₀ 2` for transmit
diversity with four antenna ports, with `P''_A = 0` when `p-a-r13` is not configured. -/
@[req "REQ-36213-5.2-008" "REQ-36213-5.2-009"]
def rhoAScPtm (paR13 : Option Int) (txDiversity4Ports : Bool) : Int :=
  paR13.getD 0 + (if txDiversity4Ports then tenLog10Two else 0)

/-- Without the higher layer parameter the SC-PTM ratio of a single antenna port is 0 dB. -/
theorem rhoAScPtm_default : rhoAScPtm none false = 0 := rfl

/-- Without MUST the effective `P_A` is the configured one. -/
theorem effectivePa_noMust (base : Int) (i : RhoAInput) (h : i.mustPresent = false) :
    effectivePa base i = base := by
  unfold effectivePa; split <;> simp [h]

/-! ### The cell-specific ratio `ρ_B / ρ_A` (Table 5.2-1) -/

/-- Table 5.2-1: the ratio as a pair (numerator, denominator) by `P_B` and the number of cell
specific antenna ports. -/
def rhoBOverA (pB : Fin 4) (onePort : Bool) : Nat × Nat :=
  match pB, onePort with
  | 0, true => (1, 1) | 0, false => (5, 4)
  | 1, true => (4, 5) | 1, false => (1, 1)
  | 2, true => (3, 5) | 2, false => (3, 4)
  | 3, true => (2, 5) | 3, false => (1, 2)

/-- With two or four ports the ratio of the table is 5/4 times the one-port ratio. -/
theorem rhoBOverA_ports (pB : Fin 4) :
    (rhoBOverA pB false).1 * (rhoBOverA pB true).2 * 4 =
      (rhoBOverA pB true).1 * (rhoBOverA pB false).2 * 5 := by
  revert pB; decide

/-- The ratio of a G-RNTI PDSCH without `p-b-r13` is 1. -/
@[req "REQ-36213-5.2-018"]
def rhoBOverAScPtm (pBR13 : Option (Fin 4)) (onePort : Bool) : Nat × Nat :=
  match pBR13 with
  | some p => rhoBOverA p onePort
  | none => (1, 1)

/-! ### Ratio to UE-specific reference signals and PMCH -/

/-- Modulations of PDSCH and PMCH. -/
inductive Modulation where
  | qpsk
  | qam16
  | qam64
  | qam256
  | qam1024
deriving DecidableEq, Repr

/-- Transmission mode 7: the ratio of PDSCH to UE-specific RS EPRE is one constant over the
symbols that carry them, and 0 dB for 16QAM and higher. -/
@[req "REQ-36213-5.2-010" "REQ-36213-5.2-011"]
def Tm7Ratio (m : Modulation) (ratioBySymbol : List Int) : Prop :=
  (∃ r, ∀ x ∈ ratioBySymbol, x = r) ∧ (m ≠ .qpsk → ∀ x ∈ ratioBySymbol, x = 0)

/-- The ratio assumed in dB for transmission modes 8, 9 and 10: 0 dB in mode 8; in modes 9 and
10, 0 dB for at most two layers and -3 dB otherwise. -/
@[req "REQ-36213-5.2-012" "REQ-36213-5.2-013"]
def ueRsRatioDb (tm layers : Nat) : Int :=
  if tm = 8 then 0 else if layers ≤ 2 then 0 else -3

/-- PMCH with 16QAM, 64QAM or 256QAM has the EPRE of the MBSFN RS: ratio 0 dB; nothing is
assumed for QPSK. -/
@[req "REQ-36213-5.2-019"]
def pmchRatioDb : Modulation → Option Int
  | .qam16 | .qam64 | .qam256 => some 0
  | _ => none

/-! ### Positioning and CSI reference signals -/

/-- The EPRE of the positioning RS is constant over the resource elements of one positioning
occasion. -/
@[req "REQ-36213-5.2-014"]
def PrsConstant (epreByResource : List Int) : Prop :=
  ∀ x ∈ epreByResource, ∀ y ∈ epreByResource, x = y

/-- For discovery signal RSRP and RSRQ on CSI-RS, and for a cell that is not a LAA SCell with
CSI-RS, the CSI-RS EPRE is constant over the subframes, per CSI-RS resource. -/
@[req "REQ-36213-5.2-015" "REQ-36213-5.2-016"]
def CsiRsConstant (epre : Nat → Nat → Int) (inSet : Nat → Bool) : Prop :=
  ∀ resource, ConstantOn (epre resource) inSet

/-- On a LAA SCell, the CSI-RS EPRE of subframe `n2` equals that of an earlier subframe `n1`
when all subframes from `n1` to `n2` have all symbols occupied. -/
@[req "REQ-36213-5.2-017"]
def CsiRsConstantLaa (epre : Nat → Int) (occupied : Nat → Bool) : Prop :=
  ∀ n1 n2, n1 ≤ n2 → (∀ n, n1 ≤ n → n < n2 → occupied n = true) → epre n2 = epre n1

/-- The LAA rule for CSI-RS implies the same-EPRE rule between adjacent occupied subframes. -/
theorem csiRsConstantLaa_adjacent (epre : Nat → Int) (occupied : Nat → Bool)
    (h : CsiRsConstantLaa epre occupied) (n : Nat) (ho : occupied n = true) :
    epre (n + 1) = epre n :=
  h n (n + 1) (Nat.le_succ n) (fun m hm1 hm2 => by
    have : m = n := by omega
    exact this ▸ ho)

end FiveGLean.TS36213.DlPower
