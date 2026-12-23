/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.Ns
import FiveGLean.TS38101.Data.Ns04
import FiveGLean.TS38101.Mpr
import FiveGLean.TS38101.Pcmax

/-!
# TS 38.101-1 clause 6.2.3: additional maximum power reduction (A-MPR)

The network signals an NS value (Table 6.2.3.1-1, in `nsTable`) to require
additional emission requirements, for which the UE may reduce power further.
This module gives the lookup of NS values and models the NS_04 (band n41/n90)
rules of the power classes 1.5, 2 and 3 completely: the choice between the
IMD3 region, the regrowth region and plain MPR, with all region edges and
frequency offsets of Table 6.2.3.2-1, computed in integers.
-/

namespace FiveGLean.TS38101

/-- The row of an NS label. -/
def nsRow (label : String) : Option NsRow := nsTable.find? (·.label == label)

/-- Whether an NS value is defined for a band. -/
def nsAppliesToBand (label : String) (band : Nat) : Bool :=
  (nsRow label).any fun r => r.bands.any fun (bs, _) => bs.contains band

/-- NS labels are unique in the table. -/
theorem nsTable_labels_distinct :
    (nsTable.map (·.label)).Nodup := by decide +kernel

example : nsAppliesToBand "NS_04" 41 = true := by decide +kernel
example : nsAppliesToBand "NS_04" 78 = false := by decide +kernel

/-! ## NS_04 -/

/-- The inputs of the NS_04 region conditions. Frequencies and bandwidths are
in kHz. `fcKHz` is the carrier centre, `fUlLowKHz` the lower edge of the
band's uplink. -/
structure Ns04Input where
  scsKHz : Nat
  bwKHz : Nat
  fcKHz : Nat
  fUlLowKHz : Nat
  rbStart : Nat
  lCrb : Nat
  waveform : Waveform
  deriving DecidableEq, Repr

/-- The lower channel edge is below `F_UL_low + offset`. -/
def Ns04Input.lowerEdgeBelow (i : Ns04Input) (offsetKHz : Nat) : Bool :=
  decide (i.fcKHz < i.fUlLowKHz + offsetKHz + i.bwKHz / 2)

/-- IMD3 region: `RB_start ≤ 0.33 BW / (12 SCS)`, `L_CRB ≤ 4 MHz / (12 SCS)`
and the lower channel edge below `F_UL_low + (BW - 6 MHz)`. -/
def Ns04Input.inImd3 (i : Ns04Input) : Bool :=
  decide (100 * (i.rbStart * 12 * i.scsKHz) ≤ 33 * i.bwKHz) &&
  decide (i.lCrb * 12 * i.scsKHz ≤ 4000) &&
  i.lowerEdgeBelow (i.bwKHz - 6000)

/-- The regrowth offset: `max(10 MHz, 0.25 BW)` for CP-OFDM and
`max(10 MHz, 0.45 BW)` for DFT-s-OFDM. -/
def Ns04Input.regrowthOffsetKHz (i : Ns04Input) : Nat :=
  max 10000 ((match i.waveform with | .cp => 25 | .dftS => 45) * i.bwKHz / 100)

/-- Regrowth region: `RB_start ≤ L_CRB/2 + 0.08 BW / (12 SCS)`,
`L_CRB ≤ 100 MHz / (12 SCS)` and the lower channel edge below
`F_UL_low + offset_regrowth`. -/
def Ns04Input.inRegrowth (i : Ns04Input) : Bool :=
  decide (100 * (2 * (i.rbStart * 12 * i.scsKHz)) ≤
    100 * (i.lCrb * 12 * i.scsKHz) + 16 * i.bwKHz) &&
  decide (i.lCrb * 12 * i.scsKHz ≤ 100000) &&
  i.lowerEdgeBelow i.regrowthOffsetKHz

/-- `A-MPR'`: the IMD3 value inside the IMD3 region, else the regrowth value
inside the regrowth region, else 0 (only MPR applies). `none` for a power class
or modulation that the table does not list. -/
def ns04AmprPrime (cls : PowerClass) (m : Modulation) (i : Ns04Input) : Option Db :=
  (ns04Table.find? fun r => r.waveform == i.waveform && r.modulation == m).bind fun r =>
    let pair : Option (Db × Db) := match cls with
      | .pc3 => some (r.a1, r.a2)
      | .pc2 => some (r.a3, r.a4)
      | .pc1_5 => some (r.a5, r.a6)
      | _ => none
    pair.map fun (regrowth, imd3) =>
      if i.inImd3 then imd3 else if i.inRegrowth then regrowth else 0

/-- For NS_04 `A-MPR = max(MPR, A-MPR')`, and `A-MPR' = 0` means plain MPR. -/
def ns04Ampr (mpr : Db) (amprPrime : Db) : Db := max mpr amprPrime

/-- With NS_04 the MPR is set to zero in the P_CMAX equations, since the A-MPR
already includes it. -/
@[req "REQ-38101-1-6.2.3.2-001"]
def ns04PcmaxInput (i : PcmaxInput) (mpr amprPrime : Db) : PcmaxInput :=
  { i with mpr := 0, aMpr := ns04Ampr mpr amprPrime }

/-- Setting MPR to zero avoids double counting and changes nothing else: the
reduction is the same as with MPR and A-MPR kept together, as long as ∆MPR and
MPR are not negative. -/
theorem ns04PcmaxInput_reduction (i : PcmaxInput) (mpr a : Db) (h0 : 0 ≤ mpr) (ha : 0 ≤ a)
    (hd : i.dMpr = 0) :
    (ns04PcmaxInput i mpr a).reduction =
      ({ i with mpr := mpr, aMpr := a } : PcmaxInput).reduction := by
  simp only [ns04PcmaxInput, ns04Ampr, PcmaxInput.reduction, hd]
  omega

/-- A 100 MHz n41 carrier at the lower band edge (2496 MHz), 30 kHz SCS, one RB
at the bottom: IMD3 region, so A-MPR' for power class 3 QPSK DFT-s-OFDM is 4 dB. -/
example : ns04AmprPrime .pc3 .qpsk ⟨30, 100000, 2546000, 2496000, 0, 1, .dftS⟩ = some 40 := by
  decide +kernel

/-- The same allocation in the middle of the band needs no A-MPR'. -/
example : ns04AmprPrime .pc3 .qpsk ⟨30, 100000, 2600000, 2496000, 130, 1, .dftS⟩ = some 0 := by
  decide +kernel

end FiveGLean.TS38101
