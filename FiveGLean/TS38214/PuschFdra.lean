/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Alloc
import FiveGLean.TS38214.DefaultTables
import FiveGLean.TS38214.Pusch

/-!
# TS 38.214 clauses 6.1.2.1.1 and 6.1.2.2: PUSCH tables and frequency allocation

The rows of the default PUSCH tables (checked against the tables already in the
library), valid symbol types with SBFD, the uplink resource allocation types 0,
1 and 2 (interlaces and RB sets), their SBFD mapping and the PRBs used with
transform precoding.
-/

namespace FiveGLean.TS38214

/-! ### Default tables (clause 6.1.2.1.1) -/

/-- Rows 1 to 4 of Table 6.1.2.1.1-2. -/
@[req "REQ-38214-6.1.2.1.1-057" "REQ-38214-6.1.2.1.1-058" "REQ-38214-6.1.2.1.1-059"
  "REQ-38214-6.1.2.1.1-060"]
theorem puschDefaultA_rows1 : puschDefaultA.take 4 =
    [⟨1, .typeA, 0, 0, 14⟩, ⟨2, .typeA, 0, 0, 12⟩, ⟨3, .typeA, 0, 0, 10⟩,
      ⟨4, .typeB, 0, 2, 10⟩] := rfl

/-- Rows 5 to 8 of Table 6.1.2.1.1-2. -/
@[req "REQ-38214-6.1.2.1.1-061" "REQ-38214-6.1.2.1.1-062" "REQ-38214-6.1.2.1.1-063"
  "REQ-38214-6.1.2.1.1-064"]
theorem puschDefaultA_rows2 : (puschDefaultA.drop 4).take 4 =
    [⟨5, .typeB, 0, 4, 10⟩, ⟨6, .typeB, 0, 4, 8⟩, ⟨7, .typeB, 0, 4, 6⟩,
      ⟨8, .typeA, 1, 0, 14⟩] := rfl

/-- Rows 9 to 12 of Table 6.1.2.1.1-2. -/
@[req "REQ-38214-6.1.2.1.1-065" "REQ-38214-6.1.2.1.1-066" "REQ-38214-6.1.2.1.1-067"
  "REQ-38214-6.1.2.1.1-068"]
theorem puschDefaultA_rows3 : (puschDefaultA.drop 8).take 4 =
    [⟨9, .typeA, 1, 0, 12⟩, ⟨10, .typeA, 1, 0, 10⟩, ⟨11, .typeA, 2, 0, 14⟩,
      ⟨12, .typeA, 2, 0, 12⟩] := rfl

/-- Rows 13 to 16 of Table 6.1.2.1.1-2. -/
@[req "REQ-38214-6.1.2.1.1-069" "REQ-38214-6.1.2.1.1-070" "REQ-38214-6.1.2.1.1-071"
  "REQ-38214-6.1.2.1.1-072"]
theorem puschDefaultA_rows4 : puschDefaultA.drop 12 =
    [⟨13, .typeA, 2, 0, 10⟩, ⟨14, .typeB, 0, 8, 6⟩, ⟨15, .typeA, 3, 0, 14⟩,
      ⟨16, .typeA, 3, 0, 10⟩] := rfl

/-- Rows 1 to 4 of Table 6.1.2.1.1-3 (extended CP). -/
@[req "REQ-38214-6.1.2.1.1-075" "REQ-38214-6.1.2.1.1-076" "REQ-38214-6.1.2.1.1-077"
  "REQ-38214-6.1.2.1.1-078"]
theorem puschDefaultAExt_rows1 : puschDefaultAExt.take 4 =
    [⟨1, .typeA, 0, 0, 8⟩, ⟨2, .typeA, 0, 0, 12⟩, ⟨3, .typeA, 0, 0, 10⟩,
      ⟨4, .typeB, 0, 2, 10⟩] := rfl

/-- Rows 5 to 8 of Table 6.1.2.1.1-3. -/
@[req "REQ-38214-6.1.2.1.1-079" "REQ-38214-6.1.2.1.1-080" "REQ-38214-6.1.2.1.1-081"
  "REQ-38214-6.1.2.1.1-082"]
theorem puschDefaultAExt_rows2 : (puschDefaultAExt.drop 4).take 4 =
    [⟨5, .typeB, 0, 4, 4⟩, ⟨6, .typeB, 0, 4, 8⟩, ⟨7, .typeB, 0, 4, 6⟩,
      ⟨8, .typeA, 1, 0, 8⟩] := rfl

/-- Rows 9 to 12 of Table 6.1.2.1.1-3. -/
@[req "REQ-38214-6.1.2.1.1-083" "REQ-38214-6.1.2.1.1-084" "REQ-38214-6.1.2.1.1-085"
  "REQ-38214-6.1.2.1.1-086"]
theorem puschDefaultAExt_rows3 : (puschDefaultAExt.drop 8).take 4 =
    [⟨9, .typeA, 1, 0, 12⟩, ⟨10, .typeA, 1, 0, 10⟩, ⟨11, .typeA, 2, 0, 6⟩,
      ⟨12, .typeA, 2, 0, 12⟩] := rfl

/-- Rows 13 to 16 of Table 6.1.2.1.1-3. -/
@[req "REQ-38214-6.1.2.1.1-087" "REQ-38214-6.1.2.1.1-088" "REQ-38214-6.1.2.1.1-089"
  "REQ-38214-6.1.2.1.1-090"]
theorem puschDefaultAExt_rows4 : puschDefaultAExt.drop 12 =
    [⟨13, .typeA, 2, 0, 10⟩, ⟨14, .typeB, 0, 8, 4⟩, ⟨15, .typeA, 3, 0, 8⟩,
      ⟨16, .typeA, 3, 0, 10⟩] := rfl

/-- Table 6.1.2.1.1-4, `j` for `μ` 0 to 3. -/
@[req "REQ-38214-6.1.2.1.1-093" "REQ-38214-6.1.2.1.1-094" "REQ-38214-6.1.2.1.1-095"
  "REQ-38214-6.1.2.1.1-096"]
theorem puschJ_low : [0, 1, 2, 3].map puschJ = [some 1, some 1, some 2, some 3] := rfl

/-- Table 6.1.2.1.1-4, `j` for `μ` 5 and 6. -/
@[req "REQ-38214-6.1.2.1.1-097" "REQ-38214-6.1.2.1.1-098"]
theorem puschJ_high : [5, 6].map puschJ = [some 11, some 21] := rfl

/-- Table 6.1.2.1.1-5, `Δ` for `μ` 0 to 3. -/
@[req "REQ-38214-6.1.2.1.1-101" "REQ-38214-6.1.2.1.1-102" "REQ-38214-6.1.2.1.1-103"
  "REQ-38214-6.1.2.1.1-104"]
theorem puschDelta_low : [0, 1, 2, 3].map puschDelta = [some 2, some 3, some 4, some 6] := rfl

/-- Table 6.1.2.1.1-5, `Δ` for `μ` 5 and 6. -/
@[req "REQ-38214-6.1.2.1.1-105" "REQ-38214-6.1.2.1.1-106"]
theorem puschDelta_high : [5, 6].map puschDelta = [some 24, some 48] := rfl

/-- A RAR or fallbackRAR PUSCH adds `Δ` to `K2`. -/
@[req "REQ-38214-6.1.2.1.1-003" "REQ-38214-6.1.2.1.1-004"]
def rarK2 (k2 mu : Nat) : Option Nat := (puschDelta mu).map (k2 + ·)

/-! ### Valid symbol type with SBFD -/

/-- How the valid symbol type of a multi-slot PUSCH is determined. -/
inductive ValidTypeSource where
  /-- `symbolType` of `rrc-ConfiguredUplinkGrant`. -/
  | rrcSymbolType
  /-- The first transmission occasion of the activation or scheduling. -/
  | firstOccasion
  /-- The first actual repetition. -/
  | firstActualRepetition
  deriving DecidableEq, Repr

/-- Type 1 grants, Type 2 and SP-CSI, and type B. -/
@[req "REQ-38214-6.1.2.1.1-110" "REQ-38214-6.1.2.1.1-111" "REQ-38214-6.1.2.1.1-112"
  "REQ-38214-6.1.2.1.1-114"]
def validTypeSource (type1 typeB : Bool) : ValidTypeSource :=
  if type1 then .rrcSymbolType else if typeB then .firstActualRepetition else .firstOccasion

/-- The first occasion of the DCI or RAR grant is not mapped to both symbol types,
except for type B. -/
@[req "REQ-38214-6.1.2.1.1-113" "REQ-38214-6.1.2.1.1-115"]
def firstOccasionOk (typeB : Bool) (types : List SymbolType) : Bool :=
  typeB || types.all fun a => types.all (· == a)

/-- Only occasions of the valid type are sent unless `sbfd-Config2-Transmission` lets
both be used. -/
@[req "REQ-38214-6.1.2.1.1-108" "REQ-38214-6.1.2.1.1-109" "REQ-38214-6.1.2.1.1-121"
  "REQ-38214-6.1.2.1.1-122"]
def occasionSent (config2 : Bool) (valid : SymbolType) (occasion : List SymbolType) : Bool :=
  config2 || occasion.all (· == valid)

/-- A slot counts when all its allocated symbols are of the valid type and none is a
DL, SS/PBCH or CORESET symbol excluded by that type. -/
@[req "REQ-38214-6.1.2.1.1-116" "REQ-38214-6.1.2.1.1-117" "REQ-38214-6.1.2.1.1-118"
  "REQ-38214-6.1.2.1.1-120"]
def slotCountsForValidType (valid : SymbolType) (occasion : List (SymbolType × Bool)) : Bool :=
  occasion.all fun s => s.1 == valid && !s.2

/-- A type B nominal repetition is segmented at SBFD boundaries; an actual repetition
of the other type is dropped without `sbfd-Config2-Transmission`. -/
@[req "REQ-38214-6.1.2.1.1-126" "REQ-38214-6.1.2.1.1-127" "REQ-38214-6.1.2.1.1-128"
  "REQ-38214-6.1.2.1.1-124"]
def sbfdSegments (symbols : List (Nat × SymbolType)) (valid : SymbolType) (config2 : Bool) :
    List (Nat × SymbolType) :=
  if config2 then symbols else symbols.filter (·.2 == valid)

theorem sbfdSegments_sublist (s : List (Nat × SymbolType)) (v : SymbolType) (c : Bool) :
    (sbfdSegments s v c).Sublist s := by
  unfold sbfdSegments
  split
  · exact List.Sublist.refl s
  · exact List.filter_sublist

/-! ### Uplink resource allocation types (clause 6.1.2.2) -/

/-- Uplink frequency allocation types. -/
inductive UlRaType where
  | type0
  | type1
  | type2
  deriving DecidableEq, Repr

/-- Type 0 needs transform precoding disabled. -/
@[req "REQ-38214-6.1.2.2-002" "REQ-38214-6.1.2.2-003" "REQ-38214-6.1.2.2-004"]
def ulRaTypeAllowed (transformPrecoding : Bool) : UlRaType → Bool
  | .type0 => !transformPrecoding
  | .type1 | .type2 => true

/-- The type of a scheduling: type 2 with interlaces (DCI 0_1, 0_3 with the dedicated
parameter, DCI 0_0 with either), else type 1 for DCI 0_0, else the field (dynamic
switch) or the configured `resourceAllocation`. -/
@[req "REQ-38214-6.1.2.2-005" "REQ-38214-6.1.2.2-006" "REQ-38214-6.1.2.2-007"
  "REQ-38214-6.1.2.2-008"]
def ulRaTypeOf (f : PuschDciFormat) (interlaceCommon interlaceDedicated dynamicSwitch : Bool)
    (indicated configured : UlRaType) : UlRaType :=
  match f with
  | .f00 => if interlaceCommon || interlaceDedicated then .type2 else .type1
  | _ =>
    if interlaceDedicated then .type2 else if dynamicSwitch then indicated else configured

/-- `useInterlacePUCCH-PUSCH` is configured in both the common and dedicated BWP
parameters or in neither. -/
@[req "REQ-38214-6.1.2.2-009"]
def interlaceConfigOk (common dedicated : Bool) : Bool := common == dedicated

/-- The BWP of the RB numbering: the indicated one with a BWP indicator and support,
else the active one; RBs are numbered from its lowest. -/
@[req "REQ-38214-6.1.2.2-010" "REQ-38214-6.1.2.2-011" "REQ-38214-6.1.2.2-012"
  "REQ-38214-6.1.2.2-013"]
def ulAllocationBwp (active : Nat) (indicator : Option Nat) (supportsSwitch : Bool) : Nat :=
  if supportsSwitch then indicator.getD active else active

/-! ### Type 0 and type 1 -/

/-- Uplink type 0: the PRBs of the set RBGs, RBG 0 being the MSB of the bitmap. -/
@[req "REQ-38214-6.1.2.2.1-001" "REQ-38214-6.1.2.2.1-012" "REQ-38214-6.1.2.2.1-014"
  "REQ-38214-6.1.2.2.1-015"]
def ulType0Prbs (bwpStart bwpSize p : Nat) (bitmap : List Bool) : List Nat :=
  type0Prbs bwpStart bwpSize p bitmap

/-- Table 6.1.2.2.1-1, same sizes as downlink. -/
@[req "REQ-38214-6.1.2.2.1-002" "REQ-38214-6.1.2.2.1-004" "REQ-38214-6.1.2.2.1-005"
  "REQ-38214-6.1.2.2.1-006"]
def ulNominalRbgSize (bwpSize cfg : Nat) : Option Nat := nominalRbgSize bwpSize cfg

/-- The RBG sizes: `P` except the first and last, indexed from the lowest
frequency. -/
@[req "REQ-38214-6.1.2.2.1-008" "REQ-38214-6.1.2.2.1-009" "REQ-38214-6.1.2.2.1-010"
  "REQ-38214-6.1.2.2.1-011"]
def ulRbgSizes (bwpStart bwpSize p : Nat) : List Nat := rbgSizes bwpStart bwpSize p

/-- Uplink type 1: a RIV for a contiguous allocation inside the BWP. -/
@[req "REQ-38214-6.1.2.2.2-001" "REQ-38214-6.1.2.2.2-002" "REQ-38214-6.1.2.2.2-005"
  "REQ-38214-6.1.2.2.2-008"]
def ulRiv (bwpSize rbStart lRbs : Nat) : Nat := riv bwpSize rbStart lRbs

/-- DCI 0_0 sized on the initial BWP but applied to another: the RIV is in units of
`K` over the initial size. -/
@[req "REQ-38214-6.1.2.2.2-011" "REQ-38214-6.1.2.2.2-016"]
def ulRivFallback (nBwp nInit rbStart lRbs : Nat) : Nat := rivFallback nBwp nInit rbStart lRbs

/-- DCI 0_2 and 0_3: the RIV counts RBGs. -/
@[req "REQ-38214-6.1.2.2.2-017" "REQ-38214-6.1.2.2.2-018" "REQ-38214-6.1.2.2.2-021"]
def ulRivRbg (nRbg rbgStart lRbgs : Nat) : Nat := riv nRbg rbgStart lRbgs

/-- The SBFD PRBs: the start of the UL subband intersection plus the start shifted by
the offset, modulo its size. -/
@[req "REQ-38214-6.1.2.2.1-024" "REQ-38214-6.1.2.2.1-031" "REQ-38214-6.1.2.2.2-025"
  "REQ-38214-6.1.2.2.2-031"]
def sbfdRbStart (ulsbStart nUlsb rbStart : Nat) (offset : Option Nat) : Nat :=
  ulsbStart + (rbStart + offset.getD 0) % nUlsb

@[req "REQ-38214-6.1.2.2.1-026" "REQ-38214-6.1.2.2.1-027" "REQ-38214-6.1.2.2.1-028"
  "REQ-38214-6.1.2.2.2-028"]
theorem sbfdRbStart_in (a n s : Nat) (o : Option Nat) (hn : 0 < n) :
    a ≤ sbfdRbStart a n s o ∧ sbfdRbStart a n s o < a + n := by
  unfold sbfdRbStart
  have := Nat.mod_lt (s + o.getD 0) hn
  omega

/-- The RB offset comes from the RRC grant for Type 1 and from `PUSCH-Config`
otherwise. -/
@[req "REQ-38214-6.1.2.2.1-029" "REQ-38214-6.1.2.2.1-030" "REQ-38214-6.1.2.2.2-029"
  "REQ-38214-6.1.2.2.2-030"]
def sbfdRbOffset (type1 : Bool) (grantOffset bwpOffset : Option Nat) : Option Nat :=
  if type1 then grantOffset else bwpOffset

/-- Type 0 in SBFD symbols: each RBG of the non-SBFD bitmap moves to its SBFD start and
keeps its size. RBGs are `(start, size)` pairs. -/
@[req "REQ-38214-6.1.2.2.1-021" "REQ-38214-6.1.2.2.1-022" "REQ-38214-6.1.2.2.1-023"]
def sbfdType0Rbgs (ulsbStart nUlsb : Nat) (offset : Option Nat) (rbgs : List (Nat × Nat)) :
    List (Nat × Nat) :=
  rbgs.map fun r => (sbfdRbStart ulsbStart nUlsb r.1 offset, r.2)

theorem sbfdType0Rbgs_sizes (a n : Nat) (o : Option Nat) (r : List (Nat × Nat)) :
    (sbfdType0Rbgs a n o r).map (·.2) = r.map (·.2) := by
  simp [sbfdType0Rbgs, Function.comp_def]

/-- Type 1 in SBFD symbols: the start moves, `L_RBs` stays that of non-SBFD symbols. -/
@[req "REQ-38214-6.1.2.2.2-022" "REQ-38214-6.1.2.2.2-023" "REQ-38214-6.1.2.2.2-024"]
def sbfdType1Alloc (ulsbStart nUlsb : Nat) (offset : Option Nat) (rbStart lRbs : Nat) : Nat × Nat :=
  (sbfdRbStart ulsbStart nUlsb rbStart offset, lRbs)

/-- Only the RBs inside both the UL BWP and the UL subband are used, and no RBG fully
outside them or PRBs overlapping outside are assigned. -/
@[req "REQ-38214-6.1.2.2.1-019" "REQ-38214-6.1.2.2.1-020" "REQ-38214-6.1.2.2.1-032"
  "REQ-38214-6.1.2.2.2-032"]
def sbfdAssignmentOk (assigned usable : List Nat) : Bool := assigned.all usable.contains

/-- FR2 has no non-contiguous CP-OFDM uplink allocation; FR1 only almost
contiguous. -/
@[req "REQ-38214-6.1.2.2.1-016" "REQ-38214-6.1.2.2.1-017"]
def nonContiguousUlOk (fr2 almostContiguous contiguous : Bool) : Bool :=
  contiguous || (!fr2 && almostContiguous)

/-! ### Type 2: interlaces and RB sets -/

/-- The interlace indications for `RIV ≥ M(M+1)/2` of Table 6.1.2.2.3-1. -/
def interlaceExtraRows : List (Nat × List Nat) :=
  [(0, [0, 5]), (0, [0, 1, 5, 6]), (1, [0, 5]), (1, [0, 1, 2, 3, 5, 6, 7, 8]), (2, [0, 5]),
    (2, [0, 1, 2, 5, 6, 7]), (3, [0, 5]), (4, [0, 5])]

/-- Rows 0 to 3 of Table 6.1.2.2.3-1. -/
@[req "REQ-38214-6.1.2.2.3-025" "REQ-38214-6.1.2.2.3-026" "REQ-38214-6.1.2.2.3-027"
  "REQ-38214-6.1.2.2.3-028"]
theorem interlaceExtraRows_low :
    interlaceExtraRows.take 4 =
      [(0, [0, 5]), (0, [0, 1, 5, 6]), (1, [0, 5]), (1, [0, 1, 2, 3, 5, 6, 7, 8])] := rfl

/-- Rows 4 to 7 of Table 6.1.2.2.3-1. -/
@[req "REQ-38214-6.1.2.2.3-029" "REQ-38214-6.1.2.2.3-030" "REQ-38214-6.1.2.2.3-031"
  "REQ-38214-6.1.2.2.3-032"]
theorem interlaceExtraRows_high :
    interlaceExtraRows.drop 4 = [(2, [0, 5]), (2, [0, 1, 2, 5, 6, 7]), (3, [0, 5]), (4, [0, 5])] :=
  rfl

/-- For `μ = 0` (`M` interlaces), the RIV of contiguous interlaces `m0 .. m0+L−1`
or, past `M(M+1)/2`, a row of Table 6.1.2.2.3-1. -/
@[req "REQ-38214-6.1.2.2.3-008" "REQ-38214-6.1.2.2.3-009" "REQ-38214-6.1.2.2.3-011"
  "REQ-38214-6.1.2.2.3-015"]
def interlacesOfRiv (m riv_ : Nat) : Option (List Nat) :=
  if riv_ < m * (m + 1) / 2 then
    let (m0, l) := rivDecode m riv_
    some (List.range' m0 l)
  else
    (interlaceExtraRows[riv_ - m * (m + 1) / 2]?).map fun r => r.2.map (r.1 + ·)

/-- For `μ = 1` a bitmap of `M` interlaces, interlace 0 first. -/
@[req "REQ-38214-6.1.2.2.3-033" "REQ-38214-6.1.2.2.3-034" "REQ-38214-6.1.2.2.3-035"
  "REQ-38214-6.1.2.2.3-036"]
def interlacesOfBitmap (bitmap : List Bool) : List Nat :=
  (List.range bitmap.length).filter fun i => bitmap.getD i false

/-- The number of bits of the RB set field: `⌈log2(N(N+1)/2)⌉`. -/
@[req "REQ-38214-6.1.2.2.3-037"]
def rbSetFieldBits (n : Nat) : Nat :=
  let v := n * (n + 1) / 2
  if v ≤ 1 then 0 else Nat.log2 (v - 1) + 1

/-- The RIV of `L` contiguous RB sets from set `start` among `N`. -/
@[req "REQ-38214-6.1.2.2.3-038" "REQ-38214-6.1.2.2.3-040" "REQ-38214-6.1.2.2.3-042"
  "REQ-38214-6.1.2.2.3-044"]
def rbSetRiv (n start l : Nat) : Nat := riv n start l

/-- The RB sets of a RIV. -/
@[req "REQ-38214-6.1.2.2.3-039" "REQ-38214-6.1.2.2.3-045"]
def rbSetsOfRiv (n v : Nat) : List Nat :=
  let (s, l) := rivDecode n v
  List.range' s l

/-- The uplink RB set of DCI 0_0 in a CSS: the lowest set intersecting the lowest CCE
of the PDCCH, else set 0. -/
@[req "REQ-38214-6.1.2.2.3-003" "REQ-38214-6.1.2.2.3-004" "REQ-38214-6.1.2.2.3-006"]
def dci00UlRbSet (intersecting : List Nat) : Nat := intersecting.min?.getD 0

/-- The allocation is the intersection of the interlaces with the RB sets (and the
guard bands between them). -/
@[req "REQ-38214-6.1.2.2.3-002"]
def interlaceAllocation (interlacePrbs rbSetPrbs : List Nat) : List Nat :=
  interlacePrbs.filter rbSetPrbs.contains

theorem interlaceAllocation_sub (a b : List Nat) : ∀ p ∈ interlaceAllocation a b, p ∈ a ∧ p ∈ b := by
  intro p hp
  simp only [interlaceAllocation, List.mem_filter, List.contains_iff_mem] at hp
  exact hp

/-- The number of the form `2^a · 3^b · 5^c`. -/
def is235 (n : Nat) : Bool :=
  let strip (k m : Nat) : Nat := (List.range 16).foldl (fun x _ => if x % k == 0 then x / k else x) m
  n != 0 && strip 5 (strip 3 (strip 2 n)) == 1

/-- With transform precoding the PUSCH uses the lowest `M_RB` PRBs of the allocation,
`M_RB` the largest number of the form `2^α 3^β 5^γ` not above the allocated count. -/
@[req "REQ-38214-6.1.2.2.3-046"]
def transformPrecodedPrbs (allocated : List Nat) : List Nat :=
  allocated.take (((List.range (allocated.length + 1)).filter is235).max?.getD 0)

theorem transformPrecodedPrbs_prefix (a : List Nat) : transformPrecodedPrbs a <+: a :=
  List.take_prefix _ a

/-! ### Checks -/

#guard interlacesOfRiv 10 55 = some [0, 5]
#guard interlacesOfRiv 10 10 = some [0, 1]
#guard rbSetsOfRiv 4 (rbSetRiv 4 1 2) = [1, 2]
#guard (transformPrecodedPrbs (List.range 14)).length = 12
#guard rbSetFieldBits 1 = 0 ∧ rbSetFieldBits 2 = 2 ∧ rbSetFieldBits 5 = 4

end FiveGLean.TS38214
