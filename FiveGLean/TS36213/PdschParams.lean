/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clauses 7.1.8 to 7.1.11: soft buffer, resource mapping parameters, quasi
co-location and BL/CE subframes

The soft channel bits a UE keeps, the parameter set that fixes resource element mapping and
quasi co-location, the antenna ports a UE may assume quasi co-located, and the subframes in
which a BL/CE UE receives a repeated PDSCH.
-/

namespace FiveGLean.TS36213.Pdsch

/-! ### Soft channel bits (clause 7.1.8) -/

/-- The number of transport blocks for which soft bits are kept: `K_MIMO` times the number of
HARQ processes, capped by `M_limit`. -/
def storedTransportBlocks (kMimo mDlHarq mLimit : Nat) : Nat := kMimo * min mDlHarq mLimit

/-- The number of soft bits kept per code block:
`n_SB = min(N_cb, floor(N'_soft / (C N_cells K_MIMO min(M_DL_HARQ, M_limit))))`. -/
def softBitsPerCodeBlock (nCb nSoft c nCells kMimo mDlHarq mLimit : Nat) : Nat :=
  min nCb (nSoft / (c * nCells * storedTransportBlocks kMimo mDlHarq mLimit))

/-- The positions in the circular buffer a UE keeps: `n_SB` positions from the start `k`, so
that lower values of `k` come first. -/
@[req "REQ-36213-7.1.8-001" "REQ-36213-7.1.8-002"]
def keptSoftBits (k nSb nCb : Nat) : List Nat := (List.range nSb).map fun j => (k + j) % nCb

/-- The kept positions are positions of the circular buffer, `n_SB` of them. -/
theorem keptSoftBits_spec (k nSb nCb : Nat) (h : 0 < nCb) :
    (keptSoftBits k nSb nCb).length = nSb ∧ ∀ x ∈ keptSoftBits k nSb nCb, x < nCb := by
  refine ⟨by simp [keptSoftBits], fun x hx => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ h

/-- All code blocks of all stored transport blocks of all cells fit in the soft buffer. -/
theorem softBits_fit (nCb nSoft c nCells kMimo mDlHarq mLimit : Nat) :
    softBitsPerCodeBlock nCb nSoft c nCells kMimo mDlHarq mLimit
      * (c * nCells * storedTransportBlocks kMimo mDlHarq mLimit) ≤ nSoft := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) ?_
  exact Nat.div_mul_le_self _ _

/-- A range of kept positions may hold positions that no received soft bit belongs to; those
are kept empty. -/
@[req "REQ-36213-7.1.8-003"]
def receivedAmongKept (received : Nat → Bool) (kept : List Nat) : List Nat :=
  kept.filter received

/-! ### PDSCH resource mapping parameters (clause 7.1.9) -/

/-- Table 7.1.9-1: the parameter set of a 'PDSCH RE Mapping and Quasi-Co-Location indicator'
for Type B quasi co-location. -/
def parameterSetB (field : Fin 4) : Nat := field.val + 1

/-- Table 7.1.9-1A: the parameter sets of codewords 0 and 1 for Type C, codeword 1 taking the
set of codeword 0 when it has none configured. -/
@[req "REQ-36213-7.1.9-001" "REQ-36213-7.1.9-002"]
def parameterSetsC (field : Fin 4) (codeword1Configured : Bool) : Nat × Nat :=
  let cw0 := 2 * field.val + 1
  (cw0, if codeword1Configured then cw0 + 1 else cw0)

/-- Without a set for codeword 1 both codewords use the same set. -/
theorem parameterSetsC_single (f : Fin 4) :
    (parameterSetsC f false).1 = (parameterSetsC f false).2 := rfl

/-- The eight sets of Table 7.1.9-1A are distinct. -/
theorem parameterSetsC_injective : ∀ a b : Fin 4,
    (parameterSetsC a true).1 = (parameterSetsC b true).1 ∨
      (parameterSetsC a true).2 = (parameterSetsC b true).2 → a = b := by
  decide

/-- A PDSCH without a control channel uses the set of the format 2D that activated the
semi-persistent schedule. -/
@[req "REQ-36213-7.1.9-003"]
def spsParameterSet (activationField : Fin 4) (_occasion : Nat) : Nat :=
  parameterSetB activationField

/-- With format 1A in transmission mode 10 and port 7, parameter set 1 is used, also for
semi-persistent transmissions activated by format 1A. -/
@[req "REQ-36213-7.1.9-004" "REQ-36213-7.1.9-005"]
def format1AParameterSet : Nat := 1

/-- The zero-power CSI-RS resource used for format 1A on ports 0 to 3: the configured one with
the lowest index. -/
@[req "REQ-36213-7.1.9-006"]
def lowestZpResource (configured : List Nat) : Option Nat := configured.min?

/-- The resource chosen is configured and no configured one has a lower index. -/
theorem lowestZpResource_spec (l : List Nat) (m : Nat) (h : lowestZpResource l = some m) :
    m ∈ l ∧ ∀ x ∈ l, m ≤ x :=
  List.min?_eq_some_iff.mp h

/-- With SPDCCH, resource element mapping follows `rateMatchingMode` of the SPDCCH-PRB set and
the used or unused indication, when present. -/
structure SpdcchMapping where
  rateMatchingMode : Nat
  unusedIndication : Option Bool

/-- The inputs of the mapping for a PDSCH assigned by SPDCCH. -/
@[req "REQ-36213-7.1.9-007"]
def spdcchMapping (mode : Nat) (indication : Option Bool) : SpdcchMapping :=
  { rateMatchingMode := mode, unusedIndication := indication }

/-- Table 7.1.9-2: the aperiodic zero-power CSI-RS resource of the indicator field. -/
@[req "REQ-36213-7.1.9-008"]
def aperiodicZpResource (field : Fin 4) : Nat := field.val + 1

/-! ### Quasi co-location (clause 7.1.10) -/

/-- The five large-scale properties of a channel that quasi co-location refers to. -/
inductive QclProperty where
  | delaySpread
  | dopplerSpread
  | dopplerShift
  | averageGain
  | averageDelay
deriving DecidableEq, Repr

/-- The four properties used when average gain is not included. -/
def noGain : List QclProperty := [.dopplerShift, .dopplerSpread, .averageDelay, .delaySpread]

/-- A set of antenna ports a UE may assume quasi co-located and the properties concerned. -/
structure QclAssumption where
  ports : List Nat
  properties : List QclProperty

private def portRange (a b : Nat) : List Nat := List.range' a (b + 1 - a)

/-- Transmission modes 8 to 10: ports 7 to 14 of one subframe, all five properties. -/
@[req "REQ-36213-7.1.10-001"]
def qclModes8to10 : QclAssumption :=
  { ports := portRange 7 14, properties := .averageGain :: noGain }

/-- Transmission modes 1 to 9: ports 0 to 3, 5 and 7 to 46, without average gain. -/
@[req "REQ-36213-7.1.10-002"]
def qclModes1to9 : QclAssumption :=
  { ports := portRange 0 3 ++ [5] ++ portRange 7 46, properties := noGain }

/-- The quasi co-location types configured in transmission mode 10. -/
inductive QclType where
  | typeA
  | typeB
  | typeC
deriving DecidableEq, Repr

/-- The groups of quasi co-located ports for a UE in mode 10 of each type: for types B and C,
the CSI-RS ports 15 to 46 of the indicated resource with the PDSCH ports 7 to 14, for type C
one group per codeword. -/
@[req "REQ-36213-7.1.10-003" "REQ-36213-7.1.10-004" "REQ-36213-7.1.10-005"]
def qclGroups : QclType → List QclAssumption
  | .typeA => [{ ports := portRange 0 3 ++ portRange 7 46, properties := noGain }]
  | .typeB => [{ ports := portRange 15 46 ++ portRange 7 14, properties := noGain }]
  | .typeC => List.replicate 2 { ports := portRange 15 46 ++ portRange 7 14, properties := noGain }

/-- Average gain is assumed common only by the ports 7 to 14 of one subframe. -/
theorem qclGroups_noGain (t : QclType) :
    (qclGroups t).all (fun a => !a.properties.contains .averageGain) = true := by
  cases t <;> decide

/-- Types B and C do not tie the CRS ports 0 to 3 to the PDSCH. -/
theorem qclGroups_noCrs : ∀ t, t ≠ QclType.typeA →
    (qclGroups t).all (fun a => !a.ports.contains 0) = true := by
  intro t h; cases t
  · exact absurd rfl h
  all_goals decide

/-! ### BL/CE PDSCH subframes (clause 7.1.11) -/

/-- The `j`th BL/CE downlink subframe after `n`, `j` from 1, in the sorted list `dls`. -/
def jthDlAfter (dls : List Nat) (n j : Nat) : Option Nat := (dls.filter (n < ·))[j - 1]?

/-- The `count` consecutive BL/CE downlink subframes from the `j`th one after `n`. -/
@[req "REQ-36213-7.1.11-001"]
def blceSubframes (dls : List Nat) (n j count : Nat) : List Nat :=
  ((dls.filter (n < ·)).drop (j - 1)).take count

/-- The assigned subframes are BL/CE downlink subframes after `n`, at most `count`. -/
theorem blceSubframes_spec (dls : List Nat) (n j count : Nat) :
    (blceSubframes dls n j count).length ≤ count ∧
      ∀ x ∈ blceSubframes dls n j count, x ∈ dls ∧ n < x := by
  refine ⟨List.length_take_le _ _, fun x hx => ?_⟩
  have h := List.mem_filter.mp (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  exact ⟨h.1, of_decide_eq_true h.2⟩

/-- A transmission without MPDCCH starting in `n + k_0` uses `count` consecutive BL/CE
downlink subframes from there. -/
@[req "REQ-36213-7.1.11-002"]
def blceSpsSubframes (dls : List Nat) (start count : Nat) : List Nat :=
  (dls.filter (start ≤ ·)).take count

/-- The transport block of the `i`th assigned subframe, numbered from 0: without interleaving
each block takes `count` subframes in turn; interleaved, blocks of `c` subframes go round the
`nTb` transport blocks. -/
def tbOfSubframe (interleaved : Bool) (c count nTb i : Nat) : Nat :=
  if interleaved then (i / c) % nTb else i / count

/-- Interleaved, subframe `c (b nTb + r) + l` belongs to transport block `r`. -/
theorem tbOfSubframe_interleaved (c count nTb b r l : Nat) (hl : l < c) (hr : r < nTb) :
    tbOfSubframe true c count nTb (c * (b * nTb + r) + l) = r := by
  have hc : 0 < c := by omega
  simp only [tbOfSubframe, ite_true]
  rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hr]

/-- Not interleaved, the subframes `r count + l` belong to transport block `r`. -/
theorem tbOfSubframe_plain (c count nTb r l : Nat) (hl : l < count) :
    tbOfSubframe false c count nTb (r * count + l) = r := by
  have h : 0 < count := by omega
  simp only [tbOfSubframe, Bool.false_eq_true, ite_false]
  rw [Nat.mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt hl, Nat.add_zero]

/-- With `multiTB-Gap` for G-RNTI, the next subframe is the first BL/CE downlink subframe
after the previous one, plus the gap when a new transport block starts. -/
def nextGapSubframe (dls : List Nat) (gap count i prev : Nat) : Option Nat :=
  dls.find? (prev + (if i % count = 0 then gap else 0) < ·)

/-- A new transport block starts more than the gap after the previous subframe. -/
theorem nextGapSubframe_gap (dls : List Nat) (gap count i prev x : Nat) (h : i % count = 0)
    (hx : nextGapSubframe dls gap count i prev = some x) : prev + gap < x := by
  unfold nextGapSubframe at hx
  have := of_decide_eq_true (List.find?_some (p := fun y => decide (prev + _ < y)) hx)
  simpa [h] using this

/-- A PDSCH in the narrowband of a SystemInformationBlockType1-BR transmission in the same
subframe is dropped. -/
@[req "REQ-36213-7.1.11-003"]
def dropForSib1 (isSib1 sib1InNarrowband : Bool) : Bool := sib1InNarrowband && !isSib1

/-- A PDSCH in the narrowband of an SI message is dropped unless it is
SystemInformationBlockType1-BR. -/
@[req "REQ-36213-7.1.11-004"]
def dropForSiMessage (isSib1 isSi siInNarrowband : Bool) : Bool :=
  siInNarrowband && !isSib1 && !isSi

/-- SystemInformationBlockType1-BR is never dropped by either rule. -/
theorem sib1_not_dropped (a b : Bool) :
    dropForSib1 true a = false ∧ dropForSiMessage true false b = false := by
  cases a <;> cases b <;> decide

/-- With port 0, transmit diversity or closed-loop spatial multiplexing, a PDSCH in a BL/CE
downlink subframe configured as MBSFN is dropped. -/
@[req "REQ-36213-7.1.11-005"]
def dropInMbsfn (crsScheme mbsfn : Bool) : Bool := crsScheme && mbsfn

/-- The maximum repetition parameter that applies: the SC-MTCH one for G-RNTI. -/
@[req "REQ-36213-7.1.11-006" "REQ-36213-7.1.11-007"]
def maxRepetitionFor (gRnti : Bool) (unicast scMtch : Option Nat) : Option Nat :=
  if gRnti then scMtch else unicast

/-- Table 7.1.11-1: the repetition levels of format 6-1A for
`pdsch-maxNumRepetitionCEmodeA`. -/
def repetitions6_1A : Option Nat → Option (List Nat)
  | none => some [1, 2, 4, 8]
  | some 16 => some [1, 4, 8, 16]
  | some 32 => some [1, 4, 16, 32]
  | _ => none

/-- Table 7.1.11-2: the repetition levels of format 6-1B. -/
def repetitions6_1B : Option Nat → Option (List Nat)
  | none => some [4, 8, 16, 32, 64, 128, 256, 512]
  | some 192 => some [1, 4, 8, 16, 32, 64, 128, 192]
  | some 256 => some [4, 8, 16, 32, 64, 128, 192, 256]
  | some 384 => some [4, 16, 32, 64, 128, 192, 256, 384]
  | some 512 => some [4, 16, 64, 128, 192, 256, 384, 512]
  | some 768 => some [8, 32, 128, 192, 256, 384, 512, 768]
  | some 1024 => some [4, 8, 16, 64, 128, 256, 512, 1024]
  | some 1536 => some [4, 16, 64, 256, 512, 768, 1024, 1536]
  | some 2048 => some [4, 16, 64, 128, 256, 512, 1024, 2048]
  | _ => none

/-- Table 7.1.11-3: the repetition levels of format 6-2 for its 2-bit DCI subframe repetition
number. -/
def repetitions6_2 : Fin 4 → List Nat
  | 0 => [1, 2, 4, 8, 16, 32, 64, 128]
  | 1 => [4, 8, 16, 32, 64, 128, 192, 256]
  | 2 => [32, 64, 128, 192, 256, 384, 512, 768]
  | 3 => [192, 256, 384, 512, 768, 1024, 1536, 2048]

/-- In each row of the three tables the levels increase, and the largest level of a configured
format 6-1B row is the configured maximum. -/
theorem repetitions_increasing :
    (∀ m ∈ [none, some 16, some 32], (repetitions6_1A m).any (·.Pairwise (· < ·)) = true) ∧
    (∀ m ∈ [192, 256, 384, 512, 768, 1024, 1536, 2048],
      (repetitions6_1B (some m)).any (fun l => decide (l.Pairwise (· < ·)) &&
        l.getLast? == some m) = true) ∧
    ∀ f, (repetitions6_2 f).Pairwise (· < ·) := by
  decide

/-- A half-duplex FDD CEModeA UE with HARQ-ACK bundling flag 1 receives once. -/
@[req "REQ-36213-7.1.11-008"]
def halfDuplexBundlingRepetitions (bundlingFlag : Bool) (n : Nat) : Nat :=
  if bundlingFlag then 1 else n

end FiveGLean.TS36213.Pdsch
