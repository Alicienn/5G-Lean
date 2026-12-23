/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PuschPower

/-!
# TS 36.213 clauses 5.1.2 and 5.1.3: PUCCH and SRS power control

Powers are integers in milli-dB, as in `PuschPower.lean`.

* PUCCH power of formats 1 to 3 and 4/5, the format dependent term `h(n_CQI, n_HARQ, n_SR)`,
  the virtual power, the TPC command selection and tables, and the closed loop state `g`.
* SRS power for trigger type 2 (and frame structures with their own `f_SRS`) and otherwise, and
  the reset of the SRS accumulation.
-/

namespace FiveGLean.TS36213.Power

open FiveGLean.TS38213 (tenLog10 alphaPl adjState)

/-! ### The format dependent term `h` -/

/-- `n / d` in milli-dB, rounded down. -/
def fracMilli (n d : Int) : Int := 1000 * n / d

/-- The PUCCH formats that have their own `h(n_CQI, n_HARQ, n_SR)`. -/
inductive HFormat where
  /-- Formats 1, 1a, 1b; `selectionMultiCell` is format 1b with channel selection of a UE with
  more than one serving cell. -/
  | format1 (selectionMultiCell : Bool)
  /-- Formats 2, 2a, 2b with normal or extended cyclic prefix. -/
  | format2 (extendedCp : Bool)
  /-- Format 3 and the slot and subslot formats other than 4; `high` when two antenna ports are
  configured or more than 11 bits are sent; `withCsi` when periodic CSI is also sent. -/
  | format3 (high withCsi : Bool)

/-- `h` in milli-dB for `n_CQI` channel quality bits, `n_HARQ` HARQ-ACK bits and `n_SR`. -/
def hTerm (fmt : HFormat) (nCqi nHarq nSr : Nat) : Int :=
  match fmt with
  | .format1 false => 0
  | .format1 true => fracMilli (nHarq - 1) 2
  | .format2 false => if 4 ≤ nCqi then tenLog10 nCqi - tenLog10 4 else 0
  | .format2 true => if 4 ≤ nCqi + nHarq then tenLog10 (nCqi + nHarq) - tenLog10 4 else 0
  | .format3 high withCsi =>
    fracMilli ((nHarq : Int) + nSr + (if withCsi then nCqi else 0) - 1) (if high then 3 else 2)

/-- The term of the plain format 1 is zero for any payload. -/
theorem hTerm_format1_zero (nCqi nHarq nSr : Nat) : hTerm (.format1 false) nCqi nHarq nSr = 0 :=
  rfl

/-- One HARQ-ACK bit and no scheduling request add nothing with format 3. -/
theorem hTerm_format3_one_bit (high : Bool) : hTerm (.format3 high false) 0 1 0 = 0 := by
  cases high <;> decide

/-! ### PUCCH power -/

/-- The parameters of the PUCCH power formula for formats 1 to 3. `deltaF` is
`Δ_F_PUCCH(F)` and `deltaTxD` is `Δ_TxD(F')` (0 with a single antenna port). -/
structure PucchPower where
  pcmax : Int
  p0 : Int
  pl : Int
  h : Int
  deltaF : Int
  deltaTxD : Int
  g : Int

/-- `P_PUCCH = min(P_CMAX, P_0_PUCCH + PL + h + Δ_F_PUCCH + Δ_TxD + g)`. -/
def pucchPower (p : PucchPower) : Int :=
  min p.pcmax (p.p0 + p.pl + p.h + p.deltaF + p.deltaTxD + p.g)

/-- The PUCCH power of formats 4 and 5: the bandwidth term and `Δ_TF` replace `h`. -/
def pucchPowerF45 (pcmax p0 pl bw deltaTf deltaF g : Int) : Int :=
  min pcmax (p0 + pl + bw + deltaTf + deltaF + g)

/-- The PUCCH power never exceeds the configured maximum. -/
theorem pucchPower_le (p : PucchPower) : pucchPower p ≤ p.pcmax := Int.min_le_left _ _

/-- The virtual PUCCH power for the accumulation of TPC commands when no PUCCH is sent:
`min(P_CMAX, P_0_PUCCH + PL + g)`. -/
@[req "REQ-36213-5.1.2.1-001"]
def virtualPucchPower (pcmax p0 pl g : Int) : Int := min pcmax (p0 + pl + g)

/-- The `P_CMAX` assumed for the virtual PUCCH power: the one of clause 5.1.1.1 when PUSCH is
sent without PUCCH. -/
@[req "REQ-36213-5.1.2.1-002"]
def virtualPucchPcmaxWithPusch (puschPcmax : Int) : Int := puschPcmax

/-- With neither channel sent, `P_CMAX` is computed with no reductions. -/
@[req "REQ-36213-5.1.2.1-003"]
def virtualPucchPcmaxNoTransmission (pPowerClass : Int) : Int :=
  virtualPcmaxNoTransmission pPowerClass

/-! ### TPC command of the PUCCH -/

/-- The commands a UE can detect for the PUCCH of one subframe: the value in a downlink
assignment of the primary cell that uses the TPC field for power control, and the value of a
DCI format 3/3A. -/
structure PucchTpc where
  assignment : Option Int
  group : Option Int

/-- `δ_PUCCH`: the assignment value, else the group value, else 0 dB. -/
@[req "REQ-36213-5.1.2.1-004" "REQ-36213-5.1.2.1-005" "REQ-36213-5.1.2.1-006"]
def deltaPucch (t : PucchTpc) : Int :=
  match t.assignment, t.group with
  | some a, _ => a
  | none, some g => g
  | none, none => 0

/-- No command means no change. -/
theorem deltaPucch_none : deltaPucch ⟨none, none⟩ = 0 := rfl

/-- A detected assignment command hides a group command. -/
theorem deltaPucch_assignment (a : Int) (g : Option Int) : deltaPucch ⟨some a, g⟩ = a := rfl

/-- For a slot or subslot PUCCH without a PDCCH/SPDCCH: the group command of DCI format 3/3A
must be received no later than subframe `I − 4`. -/
@[req "REQ-36213-5.1.2.1-007"]
def spsPucchCommandUsable (received i : Nat) : Bool := decide (received + 4 ≤ i)

/-- For a slot PUCCH without a PDCCH/SPDCCH, the command must be received no later than
subframe `I − k_m`, `k_m` from the downlink association set of Table 10.1.3.1-1. -/
@[req "REQ-36213-5.1.2.1-008"]
def spsSlotPucchCommandUsable (received i km : Nat) : Bool := decide (received + km ≤ i)

/-- `ΔP_rampup + δ_msg2` of the PUCCH state after a random access: zero for a UE configured
with `ul-ConfigInfo-r14`. -/
@[req "REQ-36213-5.1.2.1-009"]
def firstPucchState (rampUp deltaMsg2 : Int) (ulConfigInfo : Bool) : Int :=
  if ulConfigInfo then 0 else rampUp + deltaMsg2

/-- The closed loop update of `g`: accumulation with the saturation rules (no positive command
once the maximum power of the primary cell is reached, no negative one at the minimum). -/
@[req "REQ-36213-5.1.2.1-010" "REQ-36213-5.1.2.1-011"]
def accumulatePucch (g delta : Int) (atMax atMin : Bool) : Int := adjState true g delta atMax atMin

/-- The events that reset the PUCCH accumulation. -/
inductive PucchReset where
  | p0UeChanged
  | rarPrimaryCell
  | purTransmission
deriving DecidableEq, Repr

/-- The value of `g` after an event: every one of the three events resets it to 0. -/
@[req "REQ-36213-5.1.2.1-012"]
def resetPucchState (_e : PucchReset) : Int := 0

/-- `g(i) = g(i − 1)` when subframe `i` is not an uplink subframe. -/
def pucchStateAfter (isUplink : Bool) (g delta : Int) : Int := if isUplink then g + delta else g

/-- A non-uplink subframe does not change the state. -/
theorem pucchStateAfter_dl (g delta : Int) : pucchStateAfter false g delta = g := rfl

/-! ### SRS power -/

/-- SRS power when the SRS has its own loop (trigger type 2, or a frame structure type 3
serving cell): `min(P_CMAX, 10 log₁₀ M_SRS + P_O_SRS + α_SRS PL + f_SRS)`. -/
def srsPowerOwnLoop (pcmax mSrs p0Srs alphaPct pl fSrs : Int) : Int :=
  min pcmax (mSrs + p0Srs + alphaPl alphaPct pl + fSrs)

/-- SRS power otherwise: tied to the PUSCH loop with `P_SRS_OFFSET`. -/
def srsPowerPuschLoop (pcmax offset mSrs p0 alphaPct pl f : Int) : Int :=
  min pcmax (offset + mSrs + p0 + alphaPl alphaPct pl + f)

/-- Both SRS powers respect the configured maximum. -/
theorem srsPower_le (pcmax a b c d e f : Int) :
    srsPowerOwnLoop pcmax a b c d e ≤ pcmax ∧ srsPowerPuschLoop pcmax a b c d e f ≤ pcmax :=
  ⟨Int.min_le_left _ _, Int.min_le_left _ _⟩

/-- The events that reset the SRS accumulation. -/
inductive SrsReset where
  | p0UeSrsChanged
  | rarServingCell
deriving DecidableEq, Repr

/-- `f_SRS` after a reset event. -/
@[req "REQ-36213-5.1.3.1-001"]
def resetSrsState (_e : SrsReset) : Int := 0

end FiveGLean.TS36213.Power
