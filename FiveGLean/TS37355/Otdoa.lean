/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.NrCommon

/-!
# TS 37.355 clause 6.5.1: OTDOA positioning (LTE and NB-IoT PRS)

Assistance data, muting patterns, search windows and the conditional inclusion of fields in the
RSTD report.
-/

namespace FiveGLean.TS37355.Otdoa

open FiveGLean.Spec

/-! ## Assistance data -/

/-- When both the LTE and NB-IoT reference cells are given they are the same cell, so PRS and NPRS
antenna ports may be assumed quasi co-located. -/
@[req "REQ-37355-6.5.1.1-002"]
def sameReferenceCell (lte nb : Option Nat) : Bool :=
  match lte, nb with
  | some a, some b => a == b
  | _, _ => true

/-- LPP asks the lower layers to start inter-frequency RSTD measurements for a cell on another
frequency than the serving cell, giving the information about it. -/
@[req "REQ-37355-6.5.1.2-001" "REQ-37355-6.5.1.2-011"]
def interFrequency (servingEarfcn : Nat) (cells : List (Nat × Nat)) : List (Nat × Nat) :=
  cells.filter (·.2 ≠ servingEarfcn)

theorem interFrequency_none (serving : Nat) (cells : List (Nat × Nat))
    (h : ∀ c ∈ cells, c.2 = serving) : interFrequency serving cells = [] := by
  simpa [interFrequency, List.filter_eq_nil_iff] using fun a b hab => h (a, b) hab

/-- A server adds the global identity of a cell when the physical identity alone is ambiguous. -/
@[req "REQ-37355-6.5.1.2-002" "REQ-37355-6.5.1.2-012"]
def includeGlobalId (physCellId : Nat) (cells : List Nat) : Bool :=
  NrCommon.needsDisambiguation physCellId cells

/-- A transmission point is identified by the physical cell identity together with a transmission
point or PRS identity, for cells that share the physical identity. -/
@[req "REQ-37355-6.5.1.2-003" "REQ-37355-6.5.1.2-019"]
structure TransmissionPointId where
  physCellId : Nat
  tpId : Option Nat := none
  prsId : Option Nat := none
  deriving DecidableEq, Repr

/-- CRS and PRS antenna ports may be assumed quasi co-located when the CRS cyclic prefix is
given. -/
@[req "REQ-37355-6.5.1.2-004" "REQ-37355-6.5.1.2-022"]
def crsPrsQuasiColocated (cpLengthCrs : Option Nat) : Bool := cpLengthCrs.isSome

/-- The TDD uplink and downlink configuration is given when the cell is TDD and the configuration
differs from the primary cell's, or the primary cell is FDD. -/
@[req "REQ-37355-6.5.1.2-005" "REQ-37355-6.5.1.2-025"]
def includeTddConfig (cellTdd : Option Nat) (primaryTdd : Option Nat) : Bool :=
  match cellTdd with
  | some c => primaryTdd != some c
  | none => false

theorem includeTddConfig_same (c : Nat) : includeTddConfig (some c) (some c) = false := by
  simp [includeTddConfig]

/-- The same for the NB-IoT reference and neighbour cells, also when the serving cell is FDD. -/
@[req "REQ-37355-6.5.1.2-027" "REQ-37355-6.5.1.2-041"]
def includeNbSubframeConfig (cellConfig servingConfig : Nat) (servingFdd : Bool) : Bool :=
  servingFdd || cellConfig != servingConfig

/-! ## Muting -/

/-- What a target assumes about muting: none without muting information, and no PRS at all from a
cell whose muting information cannot be placed in time because the SFN is unknown. -/
structure MutingKnowledge where
  info : Option (List Bool)
  sfnKnown : Bool
  deriving Repr

@[req "REQ-37355-6.5.1.2-006"]
def mutingInUse (k : MutingKnowledge) : Bool := k.info.isSome

@[req "REQ-37355-6.5.1.2-007" "REQ-37355-6.5.1.2-029" "REQ-37355-6.5.1.2-031"]
def mayAssumeNoPrs (k : MutingKnowledge) : Bool := k.info.isSome && !k.sfnKnown

/-- A muting pattern of `tRep` bits for a period of `tPrs` subframes that would exceed 10240
subframes is cut to the first `10240 / tPrs` bits. -/
@[req "REQ-37355-6.5.1.2-008" "REQ-37355-6.5.1.2-032"]
def mutingPattern (tPrs : Nat) (bits : List Bool) : List Bool :=
  if 10240 < bits.length * tPrs then bits.take (10240 / tPrs) else bits

/-- The pattern used never covers more than 10240 subframes. -/
theorem mutingPattern_fits {tPrs : Nat} (bits : List Bool) :
    (mutingPattern tPrs bits).length * tPrs ≤ 10240 := by
  unfold mutingPattern
  split
  · calc (bits.take (10240 / tPrs)).length * tPrs
        ≤ (10240 / tPrs) * tPrs := Nat.mul_le_mul_right _ (List.length_take_le ..)
      _ ≤ 10240 := Nat.div_mul_le_self ..
  · omega

/-! ## Neighbour cells -/

/-- A target that signals support for additional neighbour cells may be given up to 3 times 24
cells, of one or several frequency layers, highest priority first. -/
@[req "REQ-37355-6.5.1.2-009"]
def neighbourLimit (additionalSupported : Bool) : Nat := if additionalSupported then 3 * 24 else 24

/-- Measurements are reported in the order the server listed the cells. -/
@[req "REQ-37355-6.5.1.2-010"]
def reportOrder (listed : List Nat) (measured : Nat → Option Int) : List (Nat × Int) :=
  listed.filterMap fun c => (measured c).map (c, ·)

theorem reportOrder_sublist (listed : List Nat) (measured : Nat → Option Int) :
    (reportOrder listed measured).map (·.1) |>.Sublist listed := by
  induction listed with
  | nil => simp [reportOrder]
  | cons a l ih =>
    simp only [reportOrder, List.filterMap_cons] at ih ⊢
    cases measured a with
    | none => simpa using ih.trans (List.sublist_cons_self a l)
    | some v => simpa using ih.cons_cons a

/-- On the same frequency as the reference cell, PRS occasions overlap with an offset of at most
half a subframe, and the periodicity is the same. Times in microseconds. -/
@[req "REQ-37355-6.5.1.2-013" "REQ-37355-6.5.1.2-023" "REQ-37355-6.5.1.2-034"]
def occasionsAligned (referenceStart neighbourStart : Int) : Prop :=
  (referenceStart - neighbourStart).natAbs ≤ 500

instance (a b : Int) : Decidable (occasionsAligned a b) := inferInstanceAs (Decidable (_ ≤ _))

@[req "REQ-37355-6.5.1.2-014" "REQ-37355-6.5.1.2-024" "REQ-37355-6.5.1.2-035"]
def assumedPeriodicity (referencePeriodicity : Nat) (own : Option Nat) : Nat :=
  own.getD referencePeriodicity

/-- The current slot number of a neighbour, from the offset and the reference cell's slot. -/
@[req "REQ-37355-6.5.1.2-015"]
def neighbourSlot (referenceSlot offset : Nat) : Nat := (referenceSlot + offset) % 20

/-- A missing PRS subframe offset on another frequency is zero, as is a missing NPRS offset. -/
@[req "REQ-37355-6.5.1.2-016" "REQ-37355-6.5.1.2-038"]
def subframeOffset (offset : Option Nat) : Nat := offset.getD 0

/-- The search window of the neighbour's subframe in units of 3 Ts: centred on the reception time
of the reference subframe shifted by `expected - 8192`, with the given uncertainty. -/
@[req "REQ-37355-6.5.1.2-017" "REQ-37355-6.5.1.2-018" "REQ-37355-6.5.1.2-039"]
def rstdWindow (referenceTime : Int) (expected uncertainty : Nat) : Int × Int :=
  let centre := referenceTime + ((expected : Int) - 8192)
  (centre - uncertainty, centre + uncertainty)

theorem rstdWindow_contains_centre (t : Int) (e u : Nat) :
    (rstdWindow t e u).1 ≤ t + ((e : Int) - 8192) ∧
      t + ((e : Int) - 8192) ≤ (rstdWindow t e u).2 := by
  simp only [rstdWindow]
  omega

/-! ## PRS-only transmission points and NB-IoT carriers -/

/-- For a PRS-only transmission point no other signal is assumed, and the physical cell identity is
used only to generate the PRS, and only when there is no PRS identity. -/
@[req "REQ-37355-6.5.1.2-020" "REQ-37355-6.5.1.2-021"]
def prsGenerationId (prsOnly : Bool) (physCellId : Nat) (prsId : Option Nat) : Option Nat :=
  if prsOnly then some (prsId.getD physCellId) else prsId

/-- On a standalone NB-IoT carrier signalled as such no NPRS is transmitted. -/
@[req "REQ-37355-6.5.1.2-026" "REQ-37355-6.5.1.2-036"]
def nprsTransmitted (standaloneSignalled : Bool) : Bool := !standaloneSignalled

/-- With NPRS carriers configured, their antenna ports may be assumed quasi co-located. -/
@[req "REQ-37355-6.5.1.2-028"]
def nprsCarriersColocated (carriers : List Nat) : Bool := decide (1 < carriers.length)

/-- More NPRS subframes than the NPRS period holds means no NPRS may be assumed for the cell. -/
@[req "REQ-37355-6.5.1.2-030"]
def nprsAbsent (numSf period : Nat) : Bool := decide (period < numSf)

/-- Subframes 1 and 2 are not used for NPRS. -/
@[req "REQ-37355-6.5.1.2-033"]
def nprsSubframeUsable (subframe : Nat) : Bool := !(subframe == 1 || subframe == 2)

/-- What a UE may use to find the SIB1-NB subframes of a neighbour cell. The derivation itself is
that of TS 36.213, outside this specification. -/
@[req "REQ-37355-6.5.1.2-037"]
structure Sib1NbInputs where
  nprsSfnOffset : Nat
  nprsSlotNumberOffset : Nat
  sib1Repetitions : Nat
  deriving Repr

/-- The PRS and NPRS ports of an indicated neighbour cell are quasi co-located. -/
@[req "REQ-37355-6.5.1.2-040"]
def colocatedPrsCell (prsNeighbourCellIndex : Option Nat) : Option Nat := prsNeighbourCellIndex

/-! ## Request and report -/

/-- A physical cell identity sent with a field that stands for "unknown" is ignored by the
server. -/
@[req "REQ-37355-6.5.1.3-001"]
def serverPhysCellId (arbitrary : Bool) (value : Nat) : Option Nat :=
  if arbitrary then none else some value

/-- Cells of an RSTD report. The reference cell need not be that of the assistance data. -/
@[req "REQ-37355-6.5.1.5-001" "REQ-37355-6.5.1.5-018"]
structure ReportReference where
  physCellId : Nat
  earfcn : Nat
  deriving DecidableEq, Repr

/-- LPP tells the lower layers when inter-frequency RSTD reporting stops. -/
@[req "REQ-37355-6.5.1.5-002" "REQ-37355-6.5.1.5-019"]
def onStopReporting (interFrequencyActive : Bool) : Option String :=
  if interFrequencyActive then some "inter-frequency RSTD measurements stopped" else none

/-- The EARFCN of the reference cell of the report is given when it differs from that of the
assistance data reference cell. -/
@[req "REQ-37355-6.5.1.5-003" "REQ-37355-6.5.1.5-004" "REQ-37355-6.5.1.5-020"]
def referenceEarfcnField (report assistance : Nat) : Option Nat :=
  if report != assistance then some report else none

/-- The EARFCN of a neighbour is given when it differs from that of the reference cell. -/
@[req "REQ-37355-6.5.1.5-005" "REQ-37355-6.5.1.5-006" "REQ-37355-6.5.1.5-021"]
def neighbourEarfcnField (neighbour reference : Nat) : Option Nat :=
  if neighbour != reference then some neighbour else none

theorem referenceEarfcnField_isSome (r a : Nat) :
    (referenceEarfcnField r a).isSome ↔ r ≠ a := by
  simp [referenceEarfcnField]

/-- What the assistance data said about a transmission point, and whether it is an NB-IoT only
cell. -/
structure CellKnowledge where
  tpId : Option Nat := none
  prsId : Option Nat := none
  nprsId : Option Nat := none
  nbOnly : Bool := false
  deriving Repr

/-- The identities given in the assistance data come back in the report. -/
@[req "REQ-37355-6.5.1.5-007" "REQ-37355-6.5.1.5-008" "REQ-37355-6.5.1.5-022"
  "REQ-37355-6.5.1.5-023"]
def reportedIds (c : CellKnowledge) : Option Nat × Option Nat := (c.tpId, c.prsId)

@[req "REQ-37355-6.5.1.5-009" "REQ-37355-6.5.1.5-024"]
def reportedNprsId (c : CellKnowledge) : Option Nat := if c.nbOnly then c.nprsId else none

@[req "REQ-37355-6.5.1.5-010" "REQ-37355-6.5.1.5-025"]
def reportedNbOnly (c : CellKnowledge) : Option Bool := if c.nbOnly then some true else none

theorem reportedNprsId_lte (c : CellKnowledge) (h : c.nbOnly = false) :
    reportedNprsId c = none := by
  simp [reportedNprsId, h]

/-- The hyper SFN of the reference cell and the ECGI of reference and neighbour cells are given
when the target could determine them. -/
@[req "REQ-37355-6.5.1.5-011" "REQ-37355-6.5.1.5-012" "REQ-37355-6.5.1.5-026"
  "REQ-37355-6.5.1.5-027"]
def referenceFields (hyperSfn ecgi : Option Nat) : Option Nat × Option Nat := (hyperSfn, ecgi)

@[req "REQ-37355-6.5.1.5-015" "REQ-37355-6.5.1.5-028"]
def neighbourEcgi (determinedAtMeasurement : Option Nat) : Option Nat := determinedAtMeasurement

/-- The measurement quality: the error of the time difference, without the motion error when the
report also carries the delta SFN and the motion time source. -/
@[req "REQ-37355-6.5.1.5-013" "REQ-37355-6.5.1.5-016"]
def quality (error motionError : Nat) (deltaSfn motionTimeSource : Bool) : Nat :=
  if deltaSfn && motionTimeSource then error else error + motionError

theorem quality_excludes_motion (e m m' : Nat) : quality e m true true = quality e m' true true :=
  rfl

/-- A motion time source comes with the sensor motion information. -/
@[req "REQ-37355-6.5.1.5-014" "REQ-37355-6.5.1.5-017"]
def sensorMotionNeeded (motionTimeSource : Option Nat) : Bool := motionTimeSource.isSome

/-- A target may ask the server for more OTDOA assistance data when the request says so. -/
@[req "REQ-37355-6.5.1.6-001"]
def mayRequestAssistance (assistanceAvailability : Bool) : Bool := assistanceAvailability

/-- With the later band list, the legacy band field takes its maximum value. -/
@[req "REQ-37355-6.5.1.7-001"]
def bandFields (maxFbi band : Nat) : Nat × Option Nat :=
  if maxFbi < band then (maxFbi, some band) else (band, none)

/-- When a capability says nothing about periodic reporting, the server may assume it is not
supported. -/
@[req "REQ-37355-6.5.1.7-002"]
def periodicSupported (field : Option Bool) : Bool := field.getD false

end FiveGLean.TS37355.Otdoa
