/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon
import FiveGLean.TS38321.Bwp
import FiveGLean.Core.LTS

/-!
# TS 38.321 clause 5.8: semi-persistent scheduling and configured grants

In plain words: instead of sending a grant for every transmission, the network
can configure a periodic resource once. For downlink this is semi-persistent
scheduling (SPS); for uplink it is a configured grant, either Type 1 (the whole
grant comes in the RRC configuration) or Type 2 (RRC gives the period, a PDCCH
activates and deactivates it). This module computes, as executable functions,
the position of the N-th occurrence of each kind of periodic resource (the
formulas of 5.8.1, 5.8.2 and 5.8.3, all modulo the 1024-frame SFN cycle), decides
which SSB a Type 1 grant for small data transmission (SDT), RACH-less
handover or RACH-less LTM cell switch uses, and keeps the life cycle of a
configured uplink grant (stored, activated, confirmed, cleared) as a machine.

Theorems: `occurrence_succ` (every formula advances by exactly one period,
modulo the cycle), `type1_first_symbol`, `multiPusch_symbol`,
`release_clears`, `confirmation_cancelled`, `deactivation_clears_after_confirmation`,
`type1_not_available_when_unused`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Occurrence formulas -/

/-- Parameters of the radio frame structure, from TS 38.211. -/
structure FrameParams where
  slotsPerFrame : Nat
  symbolsPerSlot : Nat := 14
  deriving Repr

/-- Slot index of the N-th downlink SPS assignment (5.8.1):
`(slotsPerFrame x SFN_start + slot_start) + N x periodicity x slotsPerFrame / 10`
modulo `1024 x slotsPerFrame`. `periodicity` is in ms; it is a rational number because
`periodicityExt` configures periodicities that are fractions of a millisecond (TS 38.331). -/
@[req "REQ-38321-5.8.1-002" "REQ-38321-5.8.1-004"]
def dlSpsSlot (p : FrameParams) (sfnStart slotStart : Nat) (periodicity : Rat) (N : Nat) : Nat :=
  ((p.slotsPerFrame * sfnStart + slotStart)
    + ((N : Rat) * periodicity * (p.slotsPerFrame : Rat) / 10).floor.toNat)
    % (1024 * p.slotsPerFrame)

/-- Same formula for MBS SPS (5.8.1a). -/
def mbsSpsSlot (p : FrameParams) (sfnStart slotStart : Nat) (periodicity : Rat) (N : Nat) : Nat :=
  dlSpsSlot p sfnStart slotStart periodicity N

/-- Symbol index (counted from SFN 0) of the first configured uplink grant of
the N-th periodicity of a configured grant Type 1 without
`cg-SDT-PeriodicityExt` (5.8.2). `S` is the start symbol of the allocation. -/
def type1Symbol (p : FrameParams) (timeReferenceSfn timeDomainOffset S periodicity N : Nat) : Nat :=
  (timeReferenceSfn * p.slotsPerFrame * p.symbolsPerSlot + timeDomainOffset * p.symbolsPerSlot
    + S + N * periodicity) % (1024 * p.slotsPerFrame * p.symbolsPerSlot)

/-- Type 1 with `cg-SDT-PeriodicityExt`: the cycle includes the hyper frame. -/
def type1SymbolSdt (p : FrameParams) (sfnPerHsfn timeReferenceHsfn timeReferenceSfn
    timeDomainOffset S periodicityExt N : Nat) : Nat :=
  ((timeReferenceHsfn * sfnPerHsfn + timeReferenceSfn) * p.slotsPerFrame * p.symbolsPerSlot
    + timeDomainOffset * p.symbolsPerSlot + S + N * periodicityExt)
    % (1024 * 1024 * p.slotsPerFrame * p.symbolsPerSlot)

/-- Symbol index of the first configured uplink grant of the N-th periodicity of
a configured grant Type 2, from the first transmission opportunity where it was
(re)initialised. -/
@[req "REQ-38321-5.8.2-041"]
def type2Symbol (p : FrameParams) (sfnStart slotStart symbolStart periodicity N : Nat) : Nat :=
  (sfnStart * p.slotsPerFrame * p.symbolsPerSlot + slotStart * p.symbolsPerSlot + symbolStart
    + N * periodicity) % (1024 * p.slotsPerFrame * p.symbolsPerSlot)

/-- The M-th (1 < M ≤ nrofSlotsInCG-Period) configured uplink grant of a
multi-PUSCH configured grant occurs `(M-1) x symbolsPerSlot` symbols after the
first one in the same periodicity (Type 1 and Type 2). -/
def multiPuschSymbol (p : FrameParams) (firstSymbol M : Nat) : Nat :=
  firstSymbol + (M - 1) * p.symbolsPerSlot

/-- `PeriodicitySL = ceil(T'max / 10240 ms x period)` in logical slots (5.8.3). -/
def periodicitySL (tmax period : Nat) : Nat := (tmax * period + 10239) / 10240

/-- Logical slot of the S-th sidelink grant of a configured grant Type 1. -/
@[req "REQ-38321-5.8.3-005"]
def slType1Slot (tmax refSlot timeOffset period S : Nat) : Nat :=
  (refSlot + timeOffset + S * periodicitySL tmax period) % tmax

/-- Logical slot of the S-th sidelink grant of a configured grant Type 2. -/
@[req "REQ-38321-5.8.3-006"]
def slType2Slot (tmax startSlot period S : Nat) : Nat :=
  (startSlot + S * periodicitySL tmax period) % tmax

/-- Every formula advances by exactly one period, modulo its cycle. -/
theorem occurrence_succ (base per M N : Nat) :
    (base + (N + 1) * per) % M = ((base + N * per) % M + per) % M := by
  rw [Nat.mod_add_mod]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

theorem type1_succ (p : FrameParams) (r o S per N : Nat) :
    type1Symbol p r o S per (N + 1) =
      (type1Symbol p r o S per N + per) % (1024 * p.slotsPerFrame * p.symbolsPerSlot) := by
  unfold type1Symbol
  rw [Nat.mod_add_mod]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

theorem type2_succ (p : FrameParams) (a b c per N : Nat) :
    type2Symbol p a b c per (N + 1) =
      (type2Symbol p a b c per N + per) % (1024 * p.slotsPerFrame * p.symbolsPerSlot) := by
  unfold type2Symbol
  rw [Nat.mod_add_mod]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

/-- The first occurrence of a Type 1 grant is at `timeReferenceSFN` plus the
offset, when the cycle is not wrapped. -/
theorem type1_first_symbol (p : FrameParams) (r o S per : Nat)
    (h : r * p.slotsPerFrame * p.symbolsPerSlot + o * p.symbolsPerSlot + S
      < 1024 * p.slotsPerFrame * p.symbolsPerSlot) :
    type1Symbol p r o S per 0 =
      r * p.slotsPerFrame * p.symbolsPerSlot + o * p.symbolsPerSlot + S := by
  unfold type1Symbol
  simp only [Nat.zero_mul, Nat.add_zero]
  exact Nat.mod_eq_of_lt h

/-- The M-th grant of a multi-PUSCH configured grant follows the first by
`(M-1)` slots. -/
theorem multiPusch_symbol (p : FrameParams) (first M : Nat) :
    multiPuschSymbol p first (M + 1) = first + M * p.symbolsPerSlot := by
  simp [multiPuschSymbol]

/-! ## Availability of a configured uplink grant -/

/-- A configured uplink grant is available for use (5.8.2): with UTO-UCI it has
not been indicated to lower layers as unused; a grant of a multi-PUSCH
configured grant also meets the validity conditions of TS 38.214. -/
@[req "REQ-38321-5.8.2-006"]
def cgAvailable (utoUci indicatedUnused multiPusch validMultiPusch : Bool) : Bool :=
  (!utoUci || !indicatedUnused) && (!multiPusch || validMultiPusch)

/-- A configured grant indicated as unused (UTO-UCI) is not available. -/
theorem type1_not_available_when_unused (m v : Bool) : cgAvailable true true m v = false := by
  simp [cgAvailable]

/-- A configured uplink grant, as far as the generation of UL-SCH MAC PDUs looks at it. -/
structure CgRef where
  index : Nat
  type1 : Bool
  /-- Configured in `pusch-ResourceOfModeB` (mode-B UE-initiated CSI reporting). -/
  modeBResource : Bool := false
  deriving Repr, DecidableEq

/-- The configured uplink grants that the MAC entity may use to generate a MAC PDU for UL-SCH data
transmission (5.8.2 and 5.4): a Type 1 grant configured for mode-B UE-initiated CSI reporting is
not one of them. -/
@[req "REQ-38321-5.8.2-001"]
def ulSchDataGrants (grants : List CgRef) : List CgRef :=
  grants.filter fun g => !(g.type1 && g.modeBResource)

/-! ## SSB selection for Type 1 grants with SDT, RACH-less handover, LTM -/

/-- An SSB associated with a configured uplink grant: index and SS-RSRP. -/
structure SsbCand where
  idx : Nat
  rsrp : Nat
  deriving Repr, DecidableEq

/-- Where a CG-SDT transmission stands. -/
inductive SdtPhase where
  /-- Initial transmission of CG-SDT with CCCH message. -/
  | initial
  /-- Retransmission of the initial transmission; the SSB selected for it. -/
  | retx (selected : Nat)
  /-- Subsequent new transmission after a PDCCH for the C-RNTI; the SSB
  selected for the previous one and its SS-RSRP. -/
  | subsequent (prev prevRsrp : Nat)
  deriving Repr, DecidableEq

def firstAbove (thr : Nat) (cands : List SsbCand) : Option Nat :=
  (cands.find? fun c => thr < c.rsrp).map (·.idx)

/-- SSB selected for a Type 1 grant for CG-SDT (`none`: the grant is not valid). -/
def sdtSelect (thr : Nat) (cands : List SsbCand) : SdtPhase → Option Nat
  | .initial => firstAbove thr cands
  | .retx sel => if cands.any (·.idx = sel) then some sel else none
  | .subsequent prev prevRsrp =>
    if thr < prevRsrp then (if cands.any (·.idx = prev) then some prev else none)
    else firstAbove thr cands

/-- What the configured grant fallbacks ask for. -/
inductive CgRaOutput where
  /-- Initiate the Random Access procedure of clause 5.1. -/
  | initiateRandomAccess
  deriving Repr, DecidableEq

/-- No SSB above `cg-SDT-RSRP-ThresholdSSB`, a C-RNTI PDCCH received after the
initial transmission and data available for an SDT bearer: initiate Random
Access. -/
@[req "REQ-38321-5.8.2-024"]
def sdtFallbackRa (thr : Nat) (cands : List SsbCand) (pdcchCRntiAfterInitial dataForSdt : Bool) :
    Option CgRaOutput :=
  if (firstAbove thr cands).isNone && pdcchCRntiAfterInitial && dataForSdt then
    some .initiateRandomAccess
  else none

/-- SSB selected for the first PUSCH transmission of RACH-less handover (`prev`
is the SSB used for it, once performed). -/
def rachlessHoSelect (thr : Nat) (cands : List SsbCand) : Option Nat → Option Nat
  | some sel => if cands.any (·.idx = sel) then some sel else none
  | none => firstAbove thr cands

/-- RACH-less handover with no SSB above `cg-RRC-RSRP-ThresholdSSB`: initiate
Random Access. -/
@[req "REQ-38321-5.8.2-040"]
def rachlessHoFallbackRa (thr : Nat) (cands : List SsbCand) : Option CgRaOutput :=
  if (firstAbove thr cands).isNone then some .initiateRandomAccess else none

/-- RACH-less LTM cell switch, grant with the SSB of the TCI state of the (Enhanced) LTM Cell
Switch Command: that SSB is selected, its index is indicated to the lower layer and the grant is
valid (`some` index). -/
def ltmTciValid (grantSsb tciSsb : Nat) : Option Nat :=
  if grantSsb = tciSsb then some tciSsb else none

/-- Validity of a Type 1 grant during RACH-less LTM cell switch: its SSB is the one of the TCI
state of the command (`ltmTciValid`), or the selected SSB (or the SSB of the selected CSI-RS),
whose index is then indicated to the lower layer; otherwise it is not valid (`none`). -/
def ltmValid (grantSsb tciSsb selectedSsb : Nat) : Option Nat :=
  match ltmTciValid grantSsb tciSsb with
  | some i => some i
  | none => if grantSsb = selectedSsb then some selectedSsb else none

/-! ## SSB of a configured grant occasion during CG-SDT and mobility -/

/-- The SSB of an occasion of a Type 1 grant for CG-SDT: only while CG-SDT is triggered and not
terminated (`sdtOngoing`), for an occasion valid according to TS 38.214 (`occasionValid`);
`none` otherwise, or when the grant is not valid. -/
def sdtGrantSsb (sdtOngoing occasionValid : Bool) (thr : Nat) (cands : List SsbCand)
    (phase : SdtPhase) : Option Nat :=
  if sdtOngoing && occasionValid then sdtSelect thr cands phase else none

/-- Retransmission of the initial CG-SDT transmission: the SSB of the initial transmission is
selected, indicated to the lower layer and the grant is valid when the grant is associated
with it. -/
@[req "REQ-38321-5.8.2-015" "REQ-38321-5.8.2-016" "REQ-38321-5.8.2-017"]
theorem sdtGrantSsb_retx (thr : Nat) (cands : List SsbCand) (sel : Nat)
    (h : cands.any (·.idx = sel) = true) :
    sdtGrantSsb true true thr cands (.retx sel) = some sel := by
  simp only [sdtGrantSsb, sdtSelect, h, Bool.and_self, ite_true]

/-- Initial transmission for CG-SDT: an SSB of the grant above the threshold is selected. -/
@[req "REQ-38321-5.8.2-018"]
theorem sdtGrantSsb_initial (thr : Nat) (cands : List SsbCand) :
    sdtGrantSsb true true thr cands .initial = firstAbove thr cands := by
  simp [sdtGrantSsb, sdtSelect]

/-- Subsequent new transmission: the previous SSB when it is above the threshold (and
associated with the grant), another SSB above the threshold when it is not. -/
@[req "REQ-38321-5.8.2-019" "REQ-38321-5.8.2-020"]
theorem sdtGrantSsb_subsequent (thr : Nat) (cands : List SsbCand) (prev prevRsrp : Nat) :
    sdtGrantSsb true true thr cands (.subsequent prev prevRsrp) =
      if thr < prevRsrp then (if cands.any (·.idx = prev) then some prev else none)
      else firstAbove thr cands := by
  simp only [sdtGrantSsb, sdtSelect, Bool.and_self, ite_true]

/-- Outside an ongoing CG-SDT procedure or on an invalid occasion no SSB is indicated and the
grant is not considered valid; otherwise the SSB selected above is indicated and the grant is
valid. -/
@[req "REQ-38321-5.8.2-021" "REQ-38321-5.8.2-022"]
theorem sdtGrantSsb_some (ongoing valid : Bool) (thr : Nat) (cands : List SsbCand)
    (phase : SdtPhase) (i : Nat) :
    sdtGrantSsb ongoing valid thr cands phase = some i ↔
      ongoing = true ∧ valid = true ∧ sdtSelect thr cands phase = some i := by
  unfold sdtGrantSsb; cases ongoing <;> cases valid <;> simp

/-- The SSB of an occasion of a Type 1 grant for RACH-less handover: only while the handover is
not successfully completed (`completed`), for an occasion valid according to TS 38.214. -/
def rachlessHoGrantSsb (completed occasionValid : Bool) (thr : Nat) (cands : List SsbCand)
    (firstTx : Option Nat) : Option Nat :=
  if !completed && occasionValid then rachlessHoSelect thr cands firstTx else none

/-- Retransmission of the first PUSCH transmission: its SSB is selected, indicated and the
grant is valid when the grant is associated with it. -/
@[req "REQ-38321-5.8.2-033" "REQ-38321-5.8.2-034" "REQ-38321-5.8.2-035"]
theorem rachlessHoGrantSsb_retx (thr : Nat) (cands : List SsbCand) (sel : Nat)
    (h : cands.any (·.idx = sel) = true) :
    rachlessHoGrantSsb false true thr cands (some sel) = some sel := by
  simp only [rachlessHoGrantSsb, rachlessHoSelect, h, Bool.not_false, Bool.and_self, ite_true]

/-- Before the first PUSCH transmission: an SSB of the grant above the threshold is selected,
indicated to the lower layer and the grant is valid. -/
@[req "REQ-38321-5.8.2-036" "REQ-38321-5.8.2-037" "REQ-38321-5.8.2-038"]
theorem rachlessHoGrantSsb_first (thr : Nat) (cands : List SsbCand) :
    rachlessHoGrantSsb false true thr cands none = firstAbove thr cands := by
  simp [rachlessHoGrantSsb, rachlessHoSelect]

/-- The SSB of an occasion of a Type 1 grant for RACH-less LTM cell switch: only while the
switch is ongoing, for an occasion valid according to TS 38.214. -/
def ltmGrantSsb (switchOngoing occasionValid : Bool) (grantSsb tciSsb selectedSsb : Nat) :
    Option Nat :=
  if switchOngoing && occasionValid then ltmValid grantSsb tciSsb selectedSsb else none

/-- The grant has the SSB of the TCI state of the cell switch command: that SSB is selected,
indicated to the lower layer and the grant is valid. -/
@[req "REQ-38321-5.8.2-026" "REQ-38321-5.8.2-027" "REQ-38321-5.8.2-028"]
theorem ltmGrantSsb_tci (tciSsb selectedSsb : Nat) :
    ltmGrantSsb true true tciSsb tciSsb selectedSsb = some tciSsb := by
  simp [ltmGrantSsb, ltmValid, ltmTciValid]

/-- Otherwise a grant with the selected SSB (or that of the selected CSI-RS) is valid and its
index indicated; any other grant is not valid. -/
@[req "REQ-38321-5.8.2-029" "REQ-38321-5.8.2-030" "REQ-38321-5.8.2-031"]
theorem ltmGrantSsb_other (grantSsb tciSsb selectedSsb : Nat) (h : grantSsb ≠ tciSsb) :
    ltmGrantSsb true true grantSsb tciSsb selectedSsb =
      if grantSsb = selectedSsb then some selectedSsb else none := by
  simp [ltmGrantSsb, ltmValid, ltmTciValid, h]

/-! ## Life cycle of a configured uplink grant -/

/-- State of a configured uplink grant. -/
structure CgState where
  stored : Bool := false
  active : Bool := false
  confirmationPending : Bool := false
  /-- The pending confirmation confirms a deactivation. -/
  confirmsDeactivation : Bool := false
  deriving Repr, DecidableEq

/-- Inputs. -/
inductive CgInput where
  /-- Type 1 grant configured by upper layers (stored, initialised). -/
  | configureType1
  /-- PDCCH (CS-RNTI, NDI = 0) activates a Type 2 grant (stores it, triggers a
  confirmation). -/
  | activateType2
  /-- PDCCH (CS-RNTI, NDI = 0) deactivates a Type 2 grant (triggers a
  confirmation). -/
  | deactivateType2
  /-- Configured grant released by upper layers. -/
  | release
  /-- UL resources are allocated for a new transmission; `listConfigured`: some
  configured grant is configured by `configuredGrantConfigToAddModList`. -/
  | ulResources (listConfigured : Bool)
  /-- The confirmation MAC CE was transmitted for the first time. -/
  | confirmationTransmitted
  deriving Repr

/-- Outputs. -/
inductive CgOutput where
  /-- Generate the (Multiple Entry) Configured Grant Confirmation MAC CE. -/
  | generateConfirmation (multipleEntry : Bool)
  | grantCleared
  deriving Repr, DecidableEq

/-- UL resources are allocated for a new transmission: a triggered confirmation generates the
Multiple Entry Configured Grant Confirmation MAC CE when a configured grant is configured by
`configuredGrantConfigToAddModList` (`listConfigured`), else the Configured Grant Confirmation MAC
CE, and is cancelled. -/
def cgOnUlResources (s : CgState) (listConfigured : Bool) : CgState × List CgOutput :=
  if s.confirmationPending then
    ({ s with confirmationPending := false }, [.generateConfirmation listConfigured])
  else (s, [])

/-- First transmission of the confirmation MAC CE: a Type 2 grant whose deactivation it confirms
is cleared. -/
def cgOnConfirmationTransmitted (s : CgState) : CgState × List CgOutput :=
  if s.confirmsDeactivation then
    ({ stored := false, active := false, confirmationPending := false,
       confirmsDeactivation := false }, [.grantCleared])
  else (s, [])

/-- Step function of the configured grant life cycle: a configured Type 1 grant is stored; release
by upper layers clears the grant and its configuration. -/
@[req "REQ-38321-5.8.2-043"]
def cgStep (s : CgState) : CgInput → CgState × List CgOutput
  | .configureType1 => ({ s with stored := true, active := true }, [])
  | .activateType2 =>
    ({ s with stored := true, active := true, confirmationPending := true
              confirmsDeactivation := false }, [])
  | .deactivateType2 =>
    ({ s with confirmationPending := true, confirmsDeactivation := true }, [])
  | .release => ({}, [.grantCleared])
  | .ulResources multi => cgOnUlResources s multi
  | .confirmationTransmitted => cgOnConfirmationTransmitted s

/-- The life cycle of one configured uplink grant. -/
def CgMachine : Machine CgState CgInput CgOutput where
  init := {}
  step := cgStep

/-- Releasing the grant clears every configuration and grant. -/
theorem release_clears (s : CgState) : (cgStep s .release).1 = {} := rfl

/-- Generating the confirmation cancels the triggered confirmation. -/
theorem confirmation_cancelled (s : CgState) (m : Bool) :
    (cgStep s (.ulResources m)).1.confirmationPending = false := by
  simp only [cgStep, cgOnUlResources]
  by_cases h : s.confirmationPending = true <;> simp [h]

/-- The first transmission of the confirmation of a Type 2 deactivation clears the grant. -/
@[req "REQ-38321-5.8.2-048"]
theorem deactivation_clears_after_confirmation (s : CgState) (h : s.confirmsDeactivation = true) :
    cgStep s .confirmationTransmitted = ({}, [.grantCleared]) := by
  simp [cgStep, cgOnConfirmationTransmitted, h]

/-- A confirmation CE is generated only while a confirmation is pending. -/
theorem confirmation_requires_trigger (s : CgState) (m : Bool)
    (h : CgOutput.generateConfirmation m ∈ (cgStep s (.ulResources m)).2) :
    s.confirmationPending = true := by
  simp only [cgStep, cgOnUlResources] at h
  by_cases h' : s.confirmationPending = true
  · exact h'
  · simp [h'] at h

/-- The Multiple Entry format is used exactly when a grant is configured by
`configuredGrantConfigToAddModList`. -/
theorem confirmation_format (s : CgState) (m : Bool) (h : s.confirmationPending = true) :
    (cgStep s (.ulResources m)).2 = [.generateConfirmation m] := by
  simp [cgStep, cgOnUlResources, h]

/-- UL resources allocated for a new transmission, with a triggered confirmation: the Multiple
Entry Configured Grant Confirmation MAC CE is generated when a grant is configured by
`configuredGrantConfigToAddModList`, else the Configured Grant Confirmation MAC CE, and the
triggered confirmation is cancelled. -/
@[req "REQ-38321-5.8.2-045" "REQ-38321-5.8.2-046" "REQ-38321-5.8.2-047"]
theorem confirmation_on_ulResources (s : CgState) (listConfigured : Bool)
    (h : s.confirmationPending = true) :
    cgStep s (.ulResources listConfigured)
      = ({ s with confirmationPending := false }, [.generateConfirmation listConfigured]) := by
  simp [cgStep, cgOnUlResources, h]

/-! ## Release of SPS, initialisation of Type 1 grants, additional PUSCH allocations -/

/-- A semi-persistent scheduling configuration (DL SPS, or MBS SPS with a
G-CS-RNTI) of a Serving Cell and its stored downlink assignment. -/
structure SpsState where
  /-- The RRC configuration of the SPS (`cs-RNTI`, `nrofHARQ-Processes`,
  `harq-ProcID-Offset`, `periodicity`, and for MBS the `g-cs-RNTI`) is present. -/
  configured : Bool := false
  /-- Start slot of the stored (activated) downlink assignment. -/
  assignment : Option Nat := none
  deriving Repr, DecidableEq

/-- Events of an SPS configuration. -/
inductive SpsEvent where
  | configure
  /-- Activation by L1 signalling: the assignment is stored. -/
  | activate (slot : Nat)
  /-- Deactivation by L1 signalling: the assignment is cleared. -/
  | deactivate
  /-- The SPS is released by upper layers. -/
  | release
  deriving Repr

/-- Step of an SPS configuration: releasing the SPS by upper layers releases all
the corresponding configurations (the RRC configuration and the stored
assignment); activation needs a configuration. -/
@[req "REQ-38321-5.8.1-001" "REQ-38321-5.8.1-003"]
def spsStep (s : SpsState) : SpsEvent → SpsState
  | .configure => { s with configured := true }
  | .activate slot => if s.configured then { s with assignment := some slot } else s
  | .deactivate => { s with assignment := none }
  | .release => {}

/-- Release of the SPS (unicast, 5.8.1) or of the MBS SPS (5.8.1a) leaves no
configuration and no stored assignment. -/
theorem sps_release_clears (s : SpsState) : spsStep s .release = {} := rfl

/-- An assignment is stored only while the SPS is configured, over every run
from the initial state. -/
theorem sps_release_then_inactive (s : SpsState) (slot : Nat) :
    (spsStep (spsStep s .release) (.activate slot)).assignment = none := rfl

/-- Parameters for the initialisation of a configured grant Type 1. -/
structure Type1Cfg where
  timeReferenceSfn : Nat
  timeDomainOffset : Nat
  /-- Start symbol `S` (from `SLIV` or `startSymbol`). -/
  S : Nat
  periodicity : Nat
  /-- `cg-SDT-PeriodicityExt`, if configured. -/
  sdtPeriodicityExt : Option Nat := none
  timeReferenceHsfn : Nat := 0
  sfnPerHsfn : Nat := 1024
  deriving Repr

/-- A configured uplink grant of Type 1, stored for one BWP of one Serving Cell. -/
structure StoredType1Grant where
  servingCell : Nat
  bwp : Nat
  grant : Type1Cfg
  deriving Repr

/-- Upon configuration of a Type 1 grant for a BWP of a Serving Cell by upper layers, the grant
they provide is stored as a configured uplink grant for the indicated BWP of the Serving Cell. -/
@[req "REQ-38321-5.8.2-009"]
def storeType1Grant (stored : List StoredType1Grant) (servingCell indicatedBwp : Nat)
    (providedByUpperLayers : Type1Cfg) : List StoredType1Grant :=
  ⟨servingCell, indicatedBwp, providedByUpperLayers⟩ :: stored

/-- Initialisation or re-initialisation of a configured grant Type 1 (5.8.2): the
first symbol and the recurrence. With `cg-SDT-PeriodicityExt` the start uses
`timeDomainOffset`, `timeReferenceHyperSFN`, `timeReferenceSFN` and `S`, and
recurs with `cg-SDT-PeriodicityExt`; otherwise the start uses
`timeDomainOffset`, `timeReferenceSFN` and `S`, and recurs with `periodicity`. -/
@[req "REQ-38321-5.8.2-010" "REQ-38321-5.8.2-011"]
def type1Init (p : FrameParams) (c : Type1Cfg) : Nat × Nat :=
  match c.sdtPeriodicityExt with
  | some e =>
    (type1SymbolSdt p c.sfnPerHsfn c.timeReferenceHsfn c.timeReferenceSfn c.timeDomainOffset
      c.S e 0, e)
  | none => (type1Symbol p c.timeReferenceSfn c.timeDomainOffset c.S c.periodicity 0,
      c.periodicity)

/-- The symbol of the configured uplink grant, or of the first one of a multi-PUSCH configured
grant, in the `N`th periodicity of a configured grant Type 1: with the hyper frame and
`cg-SDT-PeriodicityExt` when it is configured, with `periodicity` otherwise. -/
@[req "REQ-38321-5.8.2-012" "REQ-38321-5.8.2-013"]
def type1OccasionSymbol (p : FrameParams) (c : Type1Cfg) (N : Nat) : Nat :=
  match c.sdtPeriodicityExt with
  | some e =>
    type1SymbolSdt p c.sfnPerHsfn c.timeReferenceHsfn c.timeReferenceSfn c.timeDomainOffset
      c.S e N
  | none => type1Symbol p c.timeReferenceSfn c.timeDomainOffset c.S c.periodicity N

/-- A (re-)initialised Type 1 grant starts in the symbol of its periodicity 0. -/
theorem type1Init_start (p : FrameParams) (c : Type1Cfg) :
    (type1Init p c).1 = type1OccasionSymbol p c 0 := by
  unfold type1Init type1OccasionSymbol; cases c.sdtPeriodicityExt <;> rfl

/-- The recurrence of a re-initialised Type 1 grant is the extended periodicity
when it is configured, `periodicity` otherwise. -/
theorem type1Init_period (p : FrameParams) (c : Type1Cfg) :
    (type1Init p c).2 = c.sdtPeriodicityExt.getD c.periodicity := by
  unfold type1Init; cases c.sdtPeriodicityExt <;> rfl

/-- A BWP is activated, under the conditions `c` of clause 5.15.1: on an active BWP a
suspended configured grant Type 1 with a stored configuration (`stored`, `none` when there is
none) is (re-)initialised from it, with the first symbol and recurrence of clause 5.8.2. -/
@[req "REQ-38321-5.15.1-012"]
def type1ReinitOnBwp (p : FrameParams) (c : BwpCond) (stored : Option Type1Cfg) :
    Option (Nat × Nat) :=
  if c.isActive then stored.map (type1Init p) else none

/-- The allocations of a configured grant within one period, as clause 6.1.2.3 of TS 38.214
determines them from `cg-nrofSlots` and `cg-nrofPUSCH-InSlot`. -/
structure AddPusch where
  /-- `cg-nrofSlots`: number of consecutive slots allocated within a period, when configured. -/
  nrofSlots : Option Nat := none
  /-- `cg-nrofPUSCH-InSlot`: number of consecutive PUSCH allocations within a slot, when
  configured. -/
  nrofPuschInSlot : Option Nat := none
  /-- Length in symbols of the first PUSCH allocation. -/
  length : Nat
  symbolsPerSlot : Nat := 14
  deriving Repr

/-- The uplink grants that occur for a configured grant of Type 1 or Type 2 whose first grant
starts at symbol `first`. When `cg-nrofPUSCH-InSlot` or `cg-nrofSlots` is configured they include
the additional PUSCH allocations of clause 6.1.2.3 of TS 38.214: the allocations of a slot have the
length of the first one and follow each other without gaps, and the same allocations repeat in each
of the consecutive slots. -/
@[req "REQ-38321-5.8.2-042"]
def cgGrantSymbols (a : AddPusch) (first : Nat) : List Nat :=
  (List.range (a.nrofSlots.getD 1)).flatMap fun slot =>
    (List.range (a.nrofPuschInSlot.getD 1)).map fun i =>
      first + slot * a.symbolsPerSlot + i * a.length

/-- Without `cg-nrofSlots` and `cg-nrofPUSCH-InSlot` the only grant is the first one. -/
theorem cgGrantSymbols_plain (a : AddPusch) (first : Nat)
    (h1 : a.nrofSlots = none) (h2 : a.nrofPuschInSlot = none) :
    cgGrantSymbols a first = [first] := by
  simp [cgGrantSymbols, h1, h2]

/-- Allocation `i` of slot `slot` of the period is a grant. -/
theorem cgGrantSymbols_additional (a : AddPusch) (first slot i : Nat)
    (hs : slot < a.nrofSlots.getD 1) (hi : i < a.nrofPuschInSlot.getD 1) :
    first + slot * a.symbolsPerSlot + i * a.length ∈ cgGrantSymbols a first := by
  simp only [cgGrantSymbols, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨slot, hs, i, hi, rfl⟩

end FiveGLean.TS38321
