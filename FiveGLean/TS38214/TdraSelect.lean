/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.DefaultTables

/-!
# TS 38.214 clauses 5.1.2.1.1 and 6.1.2.1.1: which time domain allocation table applies

The tables 5.1.2.1.1-1, 5.1.2.1.1-1A, 5.1.2.1.1-1B (PDSCH) and 6.1.2.1.1-1,
6.1.2.1.1-1A, 6.1.2.1.1-1B, 6.1.2.1.1-1C (PUSCH) select, from the RNTI, the
search space, the SS/PBCH block and CORESET multiplexing pattern and the RRC
configuration, either a default table (A, B or C) or one of the RRC lists. This
module models that selection and the default table behind it; the default tables
themselves are in `DefaultTables.lean`. Broadcast and multicast RNTIs
(MCCH-RNTI, G-RNTI, …) are not modelled.
-/

namespace FiveGLean.TS38214

/-- The source of the time domain allocation list that applies. -/
inductive TdraSource where
  | defaultA
  | defaultB
  | defaultC
  /-- The `*-TimeDomainAllocationList` of `PDSCH-ConfigCommon`/`pusch-ConfigCommon`. -/
  | commonList
  /-- The `*-TimeDomainAllocationList` of `PDSCH-Config`/`pusch-Config`. -/
  | dedicatedList
  /-- `pdsch-TimeDomainAllocationListForMultiPDSCH` (DCI format 1_1 only). -/
  | multiPdsch
  /-- `pdsch-TimeDomainAllocationListDCI-1-2`. -/
  | dci12List
  /-- `pdsch-TimeDomainAllocationListForMultiPDSCH-DCI-1-3`. -/
  | multiPdschDci13
  /-- `pusch-TimeDomainAllocationListDCI-0-1`. -/
  | dci01List
  /-- `pusch-TimeDomainAllocationListForMultiPUSCH`. -/
  | multiPusch
  /-- `pusch-TimeDomainAllocationListDCI-0-2`. -/
  | dci02List
  /-- `pusch-TimeDomainAllocationListForMultiPUSCH-DCI-0-3`. -/
  | multiPuschDci03
  deriving DecidableEq, Repr

/-! ### PDSCH -/

/-- RNTI and search space classes of Table 5.1.2.1.1-1 that are modelled. -/
inductive PdschCase where
  /-- SI-RNTI in a Type0 common search space. -/
  | siType0
  /-- SI-RNTI in a Type0A common search space. -/
  | siType0A
  /-- RA-RNTI, MsgB-RNTI or TC-RNTI in a Type1 common search space. -/
  | raType1
  /-- P-RNTI in a Type2 common search space. -/
  | pType2
  /-- C-RNTI, MCS-C-RNTI or CS-RNTI in a common search space associated with CORESET 0. -/
  | cRntiCoreset0
  /-- C-RNTI, MCS-C-RNTI or CS-RNTI in a common search space not associated with
  CORESET 0, or in the UE specific search space. -/
  | cRntiOther
  deriving DecidableEq, Repr

/-- DCI format class for the selection of Tables 5.1.2.1.1-1, -1A and -1B. -/
inductive TdraPdschDci where
  /-- Formats 1_0, 1_1, 4_0, 4_1, 4_2 (`is11` for DCI format 1_1). -/
  | other (is11 : Bool)
  | dci12
  | dci13
  deriving DecidableEq, Repr

/-- The RRC lists that are configured. -/
structure PdschLists where
  /-- `PDSCH-ConfigCommon` includes `pdsch-TimeDomainAllocationList`. -/
  common : Bool
  /-- `PDSCH-Config` includes `pdsch-TimeDomainAllocationList`. -/
  dedicated : Bool
  /-- `pdsch-TimeDomainAllocationListForMultiPDSCH` (DCI 1_1) or
  `pdsch-TimeDomainAllocationListDCI-1-2` (DCI 1_2) or
  `pdsch-TimeDomainAllocationListForMultiPDSCH-DCI-1-3` (DCI 1_3). -/
  special : Bool
  deriving DecidableEq, Repr

/-- Default table for a multiplexing pattern 1, 2 or 3 (A, B, C). -/
def defaultOfPattern (pattern : Nat) : Option TdraSource :=
  match pattern with
  | 1 => some .defaultA
  | 2 => some .defaultB
  | 3 => some .defaultC
  | _ => none

/-- Table 5.1.2.1.1-1, SI-RNTI in a Type0 common search space: default A, B or C
according to the multiplexing pattern. -/
@[req "REQ-38214-5.1.2.1.1-017" "REQ-38214-5.1.2.1.1-018" "REQ-38214-5.1.2.1.1-019"]
def pdschTdraSiType0 (pattern : Nat) : Option TdraSource :=
  defaultOfPattern pattern

/-- Table 5.1.2.1.1-1, SI-RNTI in a Type0A common search space. -/
@[req "REQ-38214-5.1.2.1.1-023" "REQ-38214-5.1.2.1.1-025" "REQ-38214-5.1.2.1.1-027" "REQ-38214-5.1.2.1.1-029"]
def pdschTdraSiType0A (pattern : Nat) (l : PdschLists) : Option TdraSource :=
  if l.common then some .commonList else defaultOfPattern pattern

/-- Table 5.1.2.1.1-1, RA-RNTI, MsgB-RNTI or TC-RNTI in a Type1 common search space. -/
@[req "REQ-38214-5.1.2.1.1-033" "REQ-38214-5.1.2.1.1-035"]
def pdschTdraRaType1 (l : PdschLists) : Option TdraSource :=
  if l.common then some .commonList else some .defaultA

/-- Table 5.1.2.1.1-1, P-RNTI in a Type2 common search space. -/
@[req "REQ-38214-5.1.2.1.1-039" "REQ-38214-5.1.2.1.1-041" "REQ-38214-5.1.2.1.1-043" "REQ-38214-5.1.2.1.1-045"]
def pdschTdraPType2 (pattern : Nat) (l : PdschLists) : Option TdraSource :=
  if l.common then some .commonList else defaultOfPattern pattern

/-- Table 5.1.2.1.1-1, C-RNTI, MCS-C-RNTI or CS-RNTI in a common search space
associated with CORESET 0. -/
@[req "REQ-38214-5.1.2.1.1-117" "REQ-38214-5.1.2.1.1-119"]
def pdschTdraCRntiCoreset0 (l : PdschLists) : Option TdraSource :=
  if l.common then some .commonList else some .defaultA

/-- Table 5.1.2.1.1-1, C-RNTI, MCS-C-RNTI or CS-RNTI in a common search space not
associated with CORESET 0, or in the UE specific search space. -/
@[req "REQ-38214-5.1.2.1.1-125" "REQ-38214-5.1.2.1.1-128" "REQ-38214-5.1.2.1.1-131" "REQ-38214-5.1.2.1.1-134"]
def pdschTdraCRntiOther (is11 : Bool) (l : PdschLists) : Option TdraSource :=
  if is11 && l.special then some .multiPdsch
  else if l.dedicated then some .dedicatedList
  else if l.common then some .commonList else some .defaultA

/-- Table 5.1.2.1.1-1A: DCI format 1_2. -/
@[req "REQ-38214-5.1.2.1.1-149" "REQ-38214-5.1.2.1.1-150" "REQ-38214-5.1.2.1.1-151" "REQ-38214-5.1.2.1.1-152"]
def pdschTdraDci12 (l : PdschLists) : Option TdraSource :=
  if l.special then some .dci12List
  else if l.dedicated then some .dedicatedList
  else if l.common then some .commonList else some .defaultA

/-- Table 5.1.2.1.1-1B: DCI format 1_3. -/
@[req "REQ-38214-5.1.2.1.1-155" "REQ-38214-5.1.2.1.1-156" "REQ-38214-5.1.2.1.1-157" "REQ-38214-5.1.2.1.1-158"]
def pdschTdraDci13 (l : PdschLists) : Option TdraSource :=
  if l.special then some .multiPdschDci13
  else if l.dedicated then some .dedicatedList
  else if l.common then some .commonList else some .defaultA

/-- Tables 5.1.2.1.1-1, 5.1.2.1.1-1A and 5.1.2.1.1-1B: the allocation table that
applies. `pattern` is the SS/PBCH block and CORESET multiplexing pattern
(1, 2 or 3); it matters only for the common search spaces with default A/B/C.
`none` if the combination is not allowed by the table. -/
@[req "REQ-38214-5.1.2.1.1-001" "REQ-38214-5.1.2.1.1-002"]
def pdschTdra (c : PdschCase) (dci : TdraPdschDci) (pattern : Nat) (l : PdschLists) :
    Option TdraSource :=
  match dci with
  | .dci12 => pdschTdraDci12 l
  | .dci13 => pdschTdraDci13 l
  | .other is11 =>
    match c with
    | .siType0 => pdschTdraSiType0 pattern
    | .siType0A => pdschTdraSiType0A pattern l
    | .raType1 => pdschTdraRaType1 l
    | .pType2 => pdschTdraPType2 pattern l
    | .cRntiCoreset0 => pdschTdraCRntiCoreset0 l
    | .cRntiOther => pdschTdraCRntiOther is11 l

/-- The default PDSCH table: A uses Table 5.1.2.1.1-2 (normal CP) or 5.1.2.1.1-3
(extended CP), B and C are given for normal CP only (tables 5.1.2.1.1-4 and
5.1.2.1.1-5). -/
def pdschDefaultTable (s : TdraSource) (extendedCp : Bool) : Option (List TdRow) :=
  match s, extendedCp with
  | .defaultA, false => some pdschDefaultA
  | .defaultA, true => some pdschDefaultAExt
  | .defaultB, false => some pdschDefaultB
  | .defaultC, false => some pdschDefaultC
  | _, _ => none

/-! ### PUSCH -/

/-- RNTI and search space classes of Table 6.1.2.1.1-1. -/
inductive PuschCase where
  /-- PUSCH scheduled by a RAR, a fallbackRAR, or MsgA PUSCH. -/
  | rar
  /-- C-RNTI, MCS-C-RNTI, TC-RNTI or CS-RNTI in a common search space associated with CORESET 0. -/
  | coreset0
  /-- C-RNTI, MCS-C-RNTI, TC-RNTI or CS-RNTI in a common search space not
  associated with CORESET 0, or DCI format 0_0 in the UE specific search space. -/
  | commonOrDci00
  /-- DCI format 0_1 in the UE specific search space. -/
  | dci01
  /-- DCI format 0_2 in the UE specific search space. -/
  | dci02
  /-- DCI format 0_3 in the UE specific search space. -/
  | dci03
  deriving DecidableEq, Repr

/-- The RRC lists that are configured for PUSCH. -/
structure PuschLists where
  /-- `pusch-ConfigCommon` includes `pusch-TimeDomainAllocationList`. -/
  common : Bool
  /-- `pusch-Config` includes `pusch-TimeDomainAllocationList`. -/
  dedicated : Bool
  /-- `pusch-TimeDomainAllocationListDCI-0-1` (DCI 0_1 and 0_3) or `…DCI-0-2` (DCI 0_2). -/
  dciList : Bool
  /-- `pusch-TimeDomainAllocationListForMultiPUSCH` (DCI 0_1) or
  `…ForMultiPUSCH-DCI-0-3` (DCI 0_3). -/
  multi : Bool
  deriving DecidableEq, Repr

/-- Table 6.1.2.1.1-1, PUSCH scheduled by a RAR, a fallbackRAR or MsgA. -/
@[req "REQ-38214-6.1.2.1.1-011" "REQ-38214-6.1.2.1.1-013" "REQ-38214-6.1.2.1.1-015"]
def puschTdraRar (l : PuschLists) : TdraSource :=
  if l.common then .commonList else .defaultA

/-- Table 6.1.2.1.1-1, common search space associated with CORESET 0. -/
@[req "REQ-38214-6.1.2.1.1-019" "REQ-38214-6.1.2.1.1-021"]
def puschTdraCoreset0 (l : PuschLists) : TdraSource :=
  if l.common then .commonList else .defaultA

/-- Table 6.1.2.1.1-1, common search space not associated with CORESET 0, or DCI
format 0_0 in the UE specific search space. -/
@[req "REQ-38214-6.1.2.1.1-028" "REQ-38214-6.1.2.1.1-031" "REQ-38214-6.1.2.1.1-034"]
def puschTdraCommonOrDci00 (l : PuschLists) : TdraSource :=
  if l.dedicated then .dedicatedList
  else if l.common then .commonList else .defaultA

/-- Table 6.1.2.1.1-1A, rows without a DCI specific list (DCI format 0_1). -/
@[req "REQ-38214-6.1.2.1.1-037" "REQ-38214-6.1.2.1.1-038"]
def puschTdraDci01Fallback (l : PuschLists) : TdraSource :=
  if l.common then .commonList else .defaultA

/-- Table 6.1.2.1.1-1A: DCI format 0_1 in the UE specific search space. For DCI
format 0_1 the table lists the multi-PUSCH list only when the DCI-0-1 list is
absent. -/
@[req "REQ-38214-6.1.2.1.1-039" "REQ-38214-6.1.2.1.1-040" "REQ-38214-6.1.2.1.1-041"]
def puschTdraDci01 (l : PuschLists) : TdraSource :=
  if l.dedicated then .dedicatedList
  else if l.dciList then .dci01List
  else if l.multi then .multiPusch
  else puschTdraDci01Fallback l

/-- Table 6.1.2.1.1-1B, rows without a DCI specific list (DCI format 0_2). -/
@[req "REQ-38214-6.1.2.1.1-044" "REQ-38214-6.1.2.1.1-045"]
def puschTdraDci02Fallback (l : PuschLists) : TdraSource :=
  if l.common then .commonList else .defaultA

/-- Table 6.1.2.1.1-1B: DCI format 0_2 in the UE specific search space. -/
@[req "REQ-38214-6.1.2.1.1-046" "REQ-38214-6.1.2.1.1-047"]
def puschTdraDci02 (l : PuschLists) : TdraSource :=
  if l.dedicated then .dedicatedList
  else if l.dciList then .dci02List
  else puschTdraDci02Fallback l

/-- Table 6.1.2.1.1-1C, rows without a DCI specific list (DCI format 0_3). -/
@[req "REQ-38214-6.1.2.1.1-050" "REQ-38214-6.1.2.1.1-051"]
def puschTdraDci03Fallback (l : PuschLists) : TdraSource :=
  if l.common then .commonList else .defaultA

/-- Table 6.1.2.1.1-1C: DCI format 0_3 in the UE specific search space; the multi
list takes precedence over every other list. -/
@[req "REQ-38214-6.1.2.1.1-052" "REQ-38214-6.1.2.1.1-053" "REQ-38214-6.1.2.1.1-054"]
def puschTdraDci03 (l : PuschLists) : TdraSource :=
  if l.multi then .multiPuschDci03
  else if l.dedicated then .dedicatedList
  else if l.dciList then .dci01List
  else puschTdraDci03Fallback l

/-- Tables 6.1.2.1.1-1, -1A, -1B and -1C. -/
@[req "REQ-38214-6.1.2.1.1-001"]
def puschTdra (c : PuschCase) (l : PuschLists) : TdraSource :=
  match c with
  | .rar => puschTdraRar l
  | .coreset0 => puschTdraCoreset0 l
  | .commonOrDci00 => puschTdraCommonOrDci00 l
  | .dci01 => puschTdraDci01 l
  | .dci02 => puschTdraDci02 l
  | .dci03 => puschTdraDci03 l

/-- The default PUSCH table (normal or extended CP). -/
def puschDefaultTable (extendedCp : Bool) : List UlTdRow :=
  if extendedCp then puschDefaultAExt else puschDefaultA

/-- Without any configured list the default is A for all PUSCH cases (a rule
without exception in the tables). -/
theorem puschTdra_unconfigured (c : PuschCase) :
    puschTdra c ⟨false, false, false, false⟩ = .defaultA := by
  cases c <;> rfl

/-- With only `pusch-ConfigCommon` list configured, it applies in every case. -/
theorem puschTdra_commonOnly (c : PuschCase) :
    puschTdra c ⟨true, false, false, false⟩ = .commonList := by
  cases c <;> rfl

/-- DCI format 0_2 and 0_1 prefer the dedicated lists of `pusch-Config`; the
`pusch-TimeDomainAllocationList` of `pusch-Config` beats the common one for the
UE specific search space. -/
theorem puschTdra_dedicated_beats_common (c : PuschCase) (hc : c ≠ .rar ∧ c ≠ .coreset0 ∧ c ≠ .dci03) :
    puschTdra c ⟨true, true, false, false⟩ = .dedicatedList := by
  cases c <;> simp_all [puschTdra, puschTdraCommonOrDci00, puschTdraDci01, puschTdraDci02]

/-- With no RRC list at all the PDSCH default A applies for every unicast case
except the system information and paging cases, which depend on the
multiplexing pattern. -/
theorem pdschTdra_unconfigured_A (c : PdschCase) (dci : TdraPdschDci)
    (hc : c ≠ .siType0 ∧ c ≠ .siType0A ∧ c ≠ .pType2) :
    pdschTdra c dci 1 ⟨false, false, false⟩ = some .defaultA := by
  rcases hc with ⟨h1, h2, h3⟩
  cases c <;> cases dci <;> simp_all [pdschTdra, pdschTdraDci12, pdschTdraDci13, pdschTdraRaType1,
    pdschTdraCRntiCoreset0, pdschTdraCRntiOther]

/-- The multiplexing pattern selects default A, B or C for the SI-RNTI in Type0. -/
theorem pdschTdra_siType0 (dci : Bool) :
    (List.range 5).map (fun p => pdschTdra .siType0 (.other dci) p ⟨false, false, false⟩) =
      [none, some .defaultA, some .defaultB, some .defaultC, none] := by
  cases dci <;> decide

/-! ### Tests -/

-- Table 5.1.2.1.1-1
#guard pdschTdra .siType0 (.other false) 2 ⟨true, true, true⟩ == some .defaultB
#guard pdschTdra .siType0A (.other false) 3 ⟨false, false, false⟩ == some .defaultC
#guard pdschTdra .siType0A (.other false) 3 ⟨true, false, false⟩ == some .commonList
#guard pdschTdra .raType1 (.other false) 3 ⟨false, false, false⟩ == some .defaultA
#guard pdschTdra .pType2 (.other false) 2 ⟨false, false, false⟩ == some .defaultB
#guard pdschTdra .pType2 (.other false) 2 ⟨true, false, false⟩ == some .commonList
#guard pdschTdra .cRntiCoreset0 (.other false) 1 ⟨false, true, false⟩ == some .defaultA
#guard pdschTdra .cRntiOther (.other false) 1 ⟨false, false, false⟩ == some .defaultA
#guard pdschTdra .cRntiOther (.other false) 1 ⟨true, false, false⟩ == some .commonList
#guard pdschTdra .cRntiOther (.other false) 1 ⟨true, true, false⟩ == some .dedicatedList
#guard pdschTdra .cRntiOther (.other true) 1 ⟨true, true, true⟩ == some .multiPdsch
#guard pdschTdra .cRntiOther (.other false) 1 ⟨true, true, true⟩ == some .dedicatedList
-- Tables 5.1.2.1.1-1A and -1B
#guard pdschTdra .cRntiOther .dci12 1 ⟨false, false, false⟩ == some .defaultA
#guard pdschTdra .cRntiOther .dci12 1 ⟨true, true, true⟩ == some .dci12List
#guard pdschTdra .cRntiOther .dci13 1 ⟨true, false, false⟩ == some .commonList
#guard pdschTdra .cRntiOther .dci13 1 ⟨true, true, true⟩ == some .multiPdschDci13
-- default tables
#guard (pdschDefaultTable .defaultA false).map (·.length) == some 23
#guard (pdschDefaultTable .defaultA true).isSome
#guard (pdschDefaultTable .defaultB true).isNone
#guard (pdschDefaultTable .commonList false).isNone
-- Tables 6.1.2.1.1-1 to -1C
#guard puschTdra .rar ⟨false, true, true, true⟩ == .defaultA
#guard puschTdra .rar ⟨true, false, false, false⟩ == .commonList
#guard puschTdra .commonOrDci00 ⟨true, true, false, false⟩ == .dedicatedList
#guard puschTdra .dci01 ⟨true, false, true, true⟩ == .dci01List
#guard puschTdra .dci01 ⟨true, false, false, true⟩ == .multiPusch
#guard puschTdra .dci02 ⟨true, false, true, false⟩ == .dci02List
#guard puschTdra .dci03 ⟨false, true, true, true⟩ == .multiPuschDci03
#guard puschTdra .dci03 ⟨false, false, true, false⟩ == .dci01List
#guard (puschDefaultTable true).length == 16

end FiveGLean.TS38214
