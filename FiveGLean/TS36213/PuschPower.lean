/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common
import FiveGLean.TS38213.PowerControl

/-!
# TS 36.213 clause 5.1.1: PUSCH power control and power headroom

Powers are integers in milli-dB (mdBm for absolute power), as in the TS 38.213 model, whose
fixed point `10·log₁₀` and closed loop state update are reused: the LTE and NR accumulation
rules and the accumulated and absolute TPC columns (Table 5.1.1.1-2) coincide.

* The PUSCH power with and without simultaneous PUCCH, and the virtual power assumed when no
  PUSCH is sent (5.1.1.1).
* The closed loop state: which of `f_c` and `f_c,2` is current, which TPC command counts, the
  saturation rules and the reset events.
* The TDD value of `K_PUSCH` (Table 5.1.1.1-1) and the power headroom report (5.1.1.2).
-/

namespace FiveGLean.TS36213.Power

open FiveGLean.TS38213 (tenLog10 alphaPl adjState)

/-! ### Transmit power -/

/-- `10 log₁₀ M` in milli-dB for a bandwidth of `m` resource blocks. -/
def bwTerm (m : Nat) : Int := tenLog10 m

/-- `10 log₁₀ M` for a sub-PRB allocation (uplink resource allocation type 5):
`M = (M_sc^RU + Q_m − 2) / 12` resource blocks. -/
def bwTermSubPrb (nScRu qm : Nat) : Int := tenLog10 (nScRu + qm - 2) - tenLog10 12

/-- The parameters of the PUSCH power formula. `p0 j` and `alpha` are those selected for the
grant type `j`; `bw` is `10 log₁₀ M_PUSCH`. -/
structure PuschPower where
  pcmax : Int
  bw : Int
  p0 : Int
  alphaPct : Int
  pl : Int
  deltaTf : Int
  f : Int

/-- The open loop plus closed loop sum of clause 5.1.1.1. -/
def PuschPower.sum (p : PuschPower) : Int :=
  p.bw + p.p0 + alphaPl p.alphaPct p.pl + p.deltaTf + p.f

/-- PUSCH without simultaneous PUCCH: `min(P_CMAX, sum)`. -/
def puschPower (p : PuschPower) : Int := min p.pcmax p.sum

/-- PUSCH with simultaneous PUCCH: the ceiling is `10 log₁₀(P̂_CMAX − P̂_PUCCH)`, given here
as `residual`. -/
def puschPowerWithPucch (p : PuschPower) (residual : Int) : Int := min residual p.sum

/-- The power never exceeds the configured maximum. -/
theorem puschPower_le_pcmax (p : PuschPower) : puschPower p ≤ p.pcmax := Int.min_le_left _ _

/-- The virtual power assumed for the accumulation of DCI format 3/3A commands when no PUSCH
is sent: `min(P_CMAX, P_O_PUSCH(1) + α(1) PL + f)`. -/
@[req "REQ-36213-5.1.1.1-001"]
def virtualPuschPower (pcmax p0 alphaPct pl f : Int) : Int :=
  min pcmax (p0 + alphaPl alphaPct pl + f)

/-- The `P_CMAX` assumed in the virtual computation: that of clause 5.1.2.1 when PUCCH is sent
without PUSCH. -/
@[req "REQ-36213-5.1.1.1-002"]
def virtualPcmaxWithPucch (pucchPcmax : Int) : Int := pucchPcmax

/-- The configured maximum output power before power management reductions, with the four
reductions of TS 36.101 given as arguments. -/
def pcmaxWithReductions (pPowerClass mpr aMpr pMpr deltaTc : Int) : Int :=
  pPowerClass - (mpr + aMpr + pMpr + deltaTc)

/-- When neither PUSCH nor PUCCH is sent, `P_CMAX` is computed with `MPR`, `A-MPR`, `P-MPR`
and `ΔT_C` all 0 dB. -/
@[req "REQ-36213-5.1.1.1-003"]
def virtualPcmaxNoTransmission (pPowerClass : Int) : Int :=
  pcmaxWithReductions pPowerClass 0 0 0 0

/-- With no reductions the assumed maximum is the power class. -/
theorem virtualPcmaxNoTransmission_eq (p : Int) : virtualPcmaxNoTransmission p = p := by
  unfold virtualPcmaxNoTransmission pcmaxWithReductions; omega

/-! ### Closed loop adjustment state -/

/-- With `UplinkPowerControlDedicated-v12x0`, a subframe of uplink power control subframe
set 2 uses the state `f_c,2` for PUSCH, PH and SRS; every other case uses `f_c`. -/
@[req "REQ-36213-5.1.1.1-004" "REQ-36213-5.1.1.2-003" "REQ-36213-5.1.3.1-003"]
def currentState (configuredV12 inSet2 : Bool) (f f2 : Int) : Int :=
  if configuredV12 ∧ inSet2 then f2 else f

/-- Without the configuration there is only one state. -/
theorem currentState_single (s : Bool) (f f2 : Int) : currentState false s f f2 = f := by
  simp [currentState]

/-- Where a TPC command for PUSCH comes from. -/
inductive TpcSource where
  /-- An uplink grant (DCI format 0, 0A, 0B, 0C, 4, 4A, 4B) that schedules the PUSCH. -/
  | ulGrant
  /-- A slot or subslot uplink grant (DCI format 7-0A, 7-0B). -/
  | slotGrant
  /-- A BL/CE uplink grant (DCI format 6-0A). -/
  | ceGrant
  /-- A group command of DCI format 3 or 3A. -/
  | group
deriving DecidableEq, Repr

/-- A detected TPC command: its source and value. -/
structure TpcCommand where
  source : TpcSource
  value : Int
deriving DecidableEq, Repr

/-- The command the UE uses for one PUSCH transmission: the one of a grant (the DCI of the
uplink grant that schedules it, the slot grant or the BL/CE grant) when one is detected, and a
group command only otherwise. -/
@[req "REQ-36213-5.1.1.1-005" "REQ-36213-5.1.1.1-016" "REQ-36213-5.1.1.1-018"]
def selectTpc (commands : List TpcCommand) : Option TpcCommand :=
  match commands.find? (fun c => c.source != .group) with
  | some c => some c
  | none => commands.find? (fun c => c.source == .group)

/-- When a grant is among the detected commands, the selected command is a grant command, so a
simultaneous DCI format 3/3A is ignored. -/
@[req "REQ-36213-5.1.1.1-006" "REQ-36213-5.1.1.1-007" "REQ-36213-5.1.1.1-009"]
theorem selectTpc_grant_wins (commands : List TpcCommand) (c : TpcCommand) (hc : c ∈ commands)
    (hg : c.source ≠ .group) : ∃ d, selectTpc commands = some d ∧ d.source ≠ .group := by
  unfold selectTpc
  cases h : commands.find? (fun c => c.source != .group) with
  | none =>
    exact absurd (List.find?_eq_none.1 h c hc) (by simpa using hg)
  | some d =>
    refine ⟨d, rfl, ?_⟩
    simpa using List.find?_some h

/-- For a slot or subslot PUSCH without a PDCCH/SPDCCH, the group command must be received no
later than subframe `I − K_PUSCH`. -/
@[req "REQ-36213-5.1.1.1-008"]
def spsGroupCommandUsable (received i kPusch : Nat) : Bool := decide (received + kPusch ≤ i)

/-- The closed loop update in accumulation mode: the accumulated state of TS 38.213 (no positive
commands once the maximum power is reached, no negative ones once the minimum is). -/
@[req "REQ-36213-5.1.1.1-010" "REQ-36213-5.1.1.1-011"]
def accumulate (f delta : Int) (atMax atMin : Bool) : Int := adjState true f delta atMax atMin

/-- At maximum power a positive command does not raise the state. -/
theorem accumulate_atMax (f delta : Int) (h : 0 ≤ delta) : accumulate f delta true false = f :=
  FiveGLean.TS38213.adjState_atMax_le f delta h

/-- At minimum power a negative command does not lower the state. -/
theorem accumulate_atMin (f delta : Int) (h : delta ≤ 0) : accumulate f delta false true = f :=
  FiveGLean.TS38213.adjState_atMin_ge f delta h

/-- The events that can reset the accumulation of a PUSCH closed loop state. -/
inductive ResetEvent where
  /-- Higher layers change `P_O_UE_PUSCH`. -/
  | p0Changed
  /-- Higher layers change `P_O_UE_PUSCH,2` of subframe set 2. -/
  | p0Set2Changed
  /-- Higher layers change the UE specific `α`. -/
  | alphaUeChanged
  /-- A random access response is received for the serving cell. -/
  | rarReceived
  /-- A BL/CE UE in CEModeA sends PUSCH on a preconfigured uplink resource. -/
  | purTransmission
deriving DecidableEq, Repr

/-- The power control configuration that selects the reset rules. -/
structure PcConfig where
  v12 : Bool := false
  v15 : Bool := false
  blCeModeA : Bool := false
deriving Repr

/-- Without `UplinkPowerControlDedicated-v12x0`, `f_c` is reset when `P_O_UE_PUSCH` changes,
when a random access response is received, or (BL/CE, CEModeA) after a PUR transmission. -/
@[req "REQ-36213-5.1.1.1-012"]
def resetsSingle (cfg : PcConfig) : ResetEvent → Bool
  | .p0Changed | .rarReceived => true
  | .purTransmission => cfg.blCeModeA
  | .p0Set2Changed | .alphaUeChanged => false

/-- Whether an event resets `f_c`. -/
@[req "REQ-36213-5.1.1.1-013" "REQ-36213-5.1.1.1-015"]
def resetsF (cfg : PcConfig) (e : ResetEvent) : Bool :=
  if cfg.v12 then
    (e == .p0Changed || e == .rarReceived || (cfg.v15 && e == .alphaUeChanged))
  else resetsSingle cfg e || (cfg.v15 && e == .alphaUeChanged)

/-- With subframe sets, `f_c,2` is reset when `P_O_UE_PUSCH,2` changes. -/
@[req "REQ-36213-5.1.1.1-014"]
def resetsF2 (cfg : PcConfig) (e : ResetEvent) : Bool := cfg.v12 && e == .p0Set2Changed

/-- A change of the set 2 parameter leaves `f_c` alone, and the other way around. -/
theorem resets_separate (cfg : PcConfig) (h : cfg.v12 = true) :
    resetsF cfg .p0Set2Changed = false ∧ resetsF2 cfg .p0Changed = false := by
  unfold resetsF resetsF2
  simp [h]

/-- `ΔP_rampup` and `δ_msg2` of the first value of the state after a random access: both zero
for a transmission configured by `ul-ConfigInfo-r14`, and `δ_msg2` zero for a non-contention
based procedure with `pusch-EnhancementsConfig`. -/
@[req "REQ-36213-5.1.1.1-017"]
def firstState (rampUp deltaMsg2 : Int) (ulConfigInfo ncbraEnhanced : Bool) : Int :=
  if ulConfigInfo then 0
  else rampUp + (if ncbraEnhanced then 0 else deltaMsg2)

/-- PUSCH configured by `ul-ConfigInfo-r14` follows the procedures of the PUSCH scheduled by a
random access response grant. -/
inductive PuschKind where
  | semiPersistent
  | dynamic
  | rarGrant
deriving DecidableEq, Repr

/-- See `PuschKind`. -/
@[req "REQ-36213-5.1.1-003"]
def puschKindOfUlConfigInfo : PuschKind := .rarGrant

/-! ### `K_PUSCH` for TDD (Table 5.1.1.1-1) -/

/-- Table 5.1.1.1-1: `K_PUSCH` of TDD UL/DL configurations 0 to 6 for uplink subframe `i`;
`none` when subframe `i` is not uplink for the configuration. -/
def kPuschTdd (config i : Nat) : Option Nat :=
  match config, i with
  | 0, 2 | 0, 7 => some 6
  | 0, 3 | 0, 8 => some 7
  | 0, 4 | 0, 9 => some 4
  | 1, 2 | 1, 7 => some 6
  | 1, 3 | 1, 8 => some 4
  | 2, 2 | 2, 7 => some 4
  | 3, 2 | 3, 3 | 3, 4 => some 4
  | 4, 2 | 4, 3 => some 4
  | 5, 2 => some 4
  | 6, 2 | 6, 3 | 6, 7 => some 7
  | 6, 4 => some 5
  | 6, 8 => some 7
  | _, _ => none

/-- Every value of the table is at least 4 subframes. -/
theorem kPuschTdd_ge4 (config i k : Nat) (h : kPuschTdd config i = some k) : 4 ≤ k := by
  unfold kPuschTdd at h
  split at h <;> simp at h <;> omega

/-! ### Power headroom (clause 5.1.1.2) -/

/-- The reported headroom: the value in milli-dB rounded to the closest dB (half up) and
limited to the range -23 dB to 40 dB. -/
@[req "REQ-36213-5.1.1.2-002"]
def reportedPh (milli : Int) : Int := max (-23) (min 40 ((milli + 500) / 1000))

/-- The report is always within the range of the clause. -/
theorem reportedPh_range (m : Int) : -23 ≤ reportedPh m ∧ reportedPh m ≤ 40 := by
  unfold reportedPh; omega

/-- Inside the range the report is within half a dB of the value. -/
theorem reportedPh_close (m : Int) (h : -23000 ≤ m) (h' : m ≤ 40000) :
    1000 * reportedPh m - m ≤ 500 ∧ m - 1000 * reportedPh m ≤ 500 := by
  unfold reportedPh; omega

/-- Type 1 headroom when the PUSCH is sent: `P_CMAX` minus the power the formula asks for. -/
def phType1 (p : PuschPower) : Int := p.pcmax - p.sum

/-- The power headroom is nonnegative exactly when the PUSCH power is not limited. -/
theorem phType1_nonneg_iff (p : PuschPower) : 0 ≤ phType1 p ↔ puschPower p = p.sum := by
  unfold phType1 puschPower; omega

/-- With `phr-ModeOtherCG-r12` set to `virtual`, the headroom reported on a cell group assumes
that the other group sends neither PUSCH nor PUCCH. -/
@[req "REQ-36213-5.1.1.2-001"]
def otherGroupPowerInPh (virtualMode : Bool) (otherGroupPower : Int) : Option Int :=
  if virtualMode then none else some otherGroupPower

end FiveGLean.TS36213.Power
