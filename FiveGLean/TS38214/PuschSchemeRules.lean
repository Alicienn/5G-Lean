/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.Pusch
import FiveGLean.TS38214.PuschCodebook

/-!
# TS 38.214 clauses 6.1.1.1 and 6.1.1.2: further rules of the two uplink schemes

Completes `Pusch` and `PuschCodebook`: the SRS resource set read for each DCI
format, the number of SRI and TPMI fields, properties of the SRS transmission an
SRI refers to, and the aperiodic SRS and CSI-RS triggering conditions.
-/

namespace FiveGLean.TS38214

/-- With `txConfig` set to either value, every uplink DCI format schedules PUSCH
under that scheme, except format 0_0, which is not tied to a scheme. -/
@[req "REQ-38214-6.1.1.2-001"]
theorem puschSchemeFor_configured (cfg : TxConfig) (f : PuschDciFormat) :
    (puschSchemeFor (some cfg) f).isSome = true := by
  cases f <;> rfl

/-- Which higher layer list defines the SRS resource sets seen by a DCI format:
`srs-ResourceSetToAddModListDCI-0-2` for formats 0_2 and 1_2,
`srs-ResourceSetToAddModList` for the others. -/
@[req "REQ-38214-6.1.1.1-004" "REQ-38214-6.1.1.2-003" "REQ-38214-6.1.1.2-032"]
def srsSetList {α : Type} (format02or12 : Bool) (list list02 : α) : α :=
  if format02or12 then list02 else list

/-- Where the SRI, TPMI and rank of a codebook based PUSCH come from. -/
inductive CodebookPuschSource where
  | dci01
  | dci02
  | dci03
  /-- A configured grant; `second` says that `srs-ResourceIndicator2` and
  `precodingAndNumberOfLayers2` are provided. -/
  | configured (second : Bool)
  deriving DecidableEq, Repr

/-- The fields that give the precoders: DCI fields, each of one SRS resource indicator and one
Precoding information and number of layers, or the `srs-ResourceIndicator` and
`precodingAndNumberOfLayers` parameters of `rrc-ConfiguredUplinkGrant`. -/
inductive PrecoderFields where
  | dci (fields : Nat)
  | rrc (indications : Nat)
  deriving DecidableEq, Repr

/-- The UE determines its precoders from SRI, TPMI and rank: one DCI field of each with DCI 0_3 or
a single SRS resource set, two with two sets in DCI 0_1 and 0_2; a configured grant takes them
from RRC parameters. -/
@[req "REQ-38214-6.1.1.1-002" "REQ-38214-6.1.1.1-003" "REQ-38214-6.1.1.1-006"]
def precoderFields (source : CodebookPuschSource) (srsSets : Nat) : PrecoderFields :=
  match source with
  | .dci01 | .dci02 => .dci (if srsSets ≤ 1 then 1 else 2)
  | .dci03 => .dci 1
  | .configured second => .rrc (if second then 2 else 1)

/-- Without `multipanelSchemeSDM` or `SFN` and with two SRS resource sets, a repetition associated
with SRS resource set `repetitionSet` uses the SRI and TPMI given for that set: by the first of the
two DCI fields when the codepoint selects one set, by the first and second field with `10`. -/
@[req "REQ-38214-6.1.1.1-012"]
def repetitionPrecoder (codepoint : Nat) (first second : Nat × Nat) (repetitionSet : Fin 2) :
    Option (Nat × Nat) :=
  match srsSetIndicator codepoint with
  | some .firstSet => if repetitionSet = 0 then some first else none
  | some .secondSet => if repetitionSet = 1 then some first else none
  | some .bothSets => some (if repetitionSet = 0 then first else second)
  | none => none

/-- With `multipanelSchemeSDM` or `SFN` and two SRS resource sets, two SRIs and TPMIs are given by
the two DCI fields of 0_1 and 0_2, or by both indications of `configuredGrantConfig`. -/
@[req "REQ-38214-6.1.1.1-020" "REQ-38214-6.1.1.1-030"]
def multiPanelPrecoderFields (scheme : PanelScheme) (srsSets : Nat)
    (source : CodebookPuschSource) : Option PrecoderFields :=
  if scheme == .none || srsSets != 2 then none
  else match source with
    | .dci01 | .dci02 => some (.dci 2)
    | .configured true => some (.rrc 2)
    | _ => none

/-- The layers of the first and second TPMI of a multi panel PUSCH. With codepoint `10` (2) or
both configured grant indications, SDM stacks `v2` layers after `v1`, each at most `maxRankSDM`,
and SFN applies both to the same `v ≤ maxRankSFN` layers; with `00` or `01` only the first TPMI
is used, over `v ≤ maxRank` layers. -/
@[req "REQ-38214-6.1.1.1-021" "REQ-38214-6.1.1.1-022" "REQ-38214-6.1.1.1-031"
  "REQ-38214-6.1.1.1-032"]
def codebookLayers (scheme : PanelScheme) (codepoint : Nat) (bothConfigured : Bool)
    (v1 v2 maxRankPanel maxRank : Nat) : Option (List Nat × Option (List Nat)) :=
  if codepoint == 2 || bothConfigured then
    match scheme with
    | .sdm => if v1 ≤ maxRankPanel ∧ v2 ≤ maxRankPanel then
        some (List.range v1, some (List.range' v1 v2)) else none
    | .sfn => if v1 ≤ maxRankPanel ∧ v2 = v1 then
        some (List.range v1, some (List.range v1)) else none
    | .none => none
  else if codepoint ≤ 1 ∧ v1 ≤ maxRank then some (List.range v1, none)
  else none

/-- With multi panel schemes too, at least one SRS resource is configured and the two SRS
resource sets have as many resources each. -/
@[req "REQ-38214-6.1.1.1-027" "REQ-38214-6.1.1.1-029" "REQ-38214-6.1.1.1-037"
  "REQ-38214-6.1.1.1-039"]
def setsValidMultiPanel (first second : Nat) : Bool :=
  PuschCodebook.setsValid first (some second)

theorem precoderFields_dci03 (sets : Nat) : precoderFields .dci03 sets = .dci 1 := rfl

/-- A TPMI applies to layers `0` to `ν - 1` on the SRS resource selected by its
SRI, which is the only resource when a single one is configured. -/
@[req "REQ-38214-6.1.1.1-008" "REQ-38214-6.1.1.1-014"]
def tpmiTarget (resources : List Nat) (sri rank : Nat) : Option (Nat × List Nat) :=
  (if resources.length = 1 then resources.head? else resources[sri]?).map
    fun r => (r, List.range rank)

theorem tpmiTarget_single (r sri rank : Nat) :
    tpmiTarget [r] sri rank = some (r, List.range rank) := rfl

/-- Both schemes need at least one SRS resource, and two resource sets need the
same number of resources. -/
theorem setsValid_two (a b : Nat) :
    PuschCodebook.setsValid a (some b) = true ↔ 1 ≤ a ∧ b = a := by
  simp [PuschCodebook.setsValid]

@[req "REQ-38214-6.1.1.2-013" "REQ-38214-6.1.1.2-025" "REQ-38214-6.1.1.2-027"
  "REQ-38214-6.1.1.2-043"]
theorem setsValid_needs_resource (a : Nat) (b : Option Nat)
    (h : PuschCodebook.setsValid a b = true) : 1 ≤ a := by
  simp only [PuschCodebook.setsValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The transmission an SRI refers to is the latest one before the PDCCH, where
two PDCCH candidates count from the earlier one. -/
theorem sriTransmission_most_recent (t c : List Nat) (x y : Nat)
    (h : sriTransmission t c = some x) (hy : y ∈ t) (hlt : y < c.min?.getD 0) : y ≤ x := by
  have hmax := (List.max?_eq_some_iff.mp h).2
  exact hmax y (List.mem_filter.mpr ⟨hy, decide_eq_true hlt⟩)

/-- Aperiodic SRS is transmitted when the SRS request field triggers it
(codepoint other than 0). -/
@[req "REQ-38214-6.1.1.1-059"]
def aperiodicSrsTriggered (request : Nat) : Bool := request != 0

/-- DCI formats that can carry an SRS request. -/
inductive SrsRequestDci where
  | f01 | f11 | f02 | f12 | f03 | f13
  deriving DecidableEq, Repr

/-- The associated NZP CSI-RS is indicated by the SRS request field of formats
0_1, 1_1, 0_3 and 1_3, and of 0_2 and 1_2 when the field is present. -/
@[req "REQ-38214-6.1.1.2-031"]
def carriesSrsRequest (fieldIn02or12 : Bool) : SrsRequestDci → Bool
  | .f02 | .f12 => fieldIn02or12
  | _ => true

/-- A non-codebook SRS precoder may be computed from a set of 2 to 4 NZP CSI-RS
resources that together form 48, 64 or 128 ports. -/
@[req "REQ-38214-6.1.1.2-029"]
def aggregatedCsiRsOk (resources ports : Nat) : Bool :=
  decide (2 ≤ resources ∧ resources ≤ 4) && [48, 64, 128].contains ports

end FiveGLean.TS38214
