/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Phr

/-!
# TS 38.321 clause 5.4.6: values obtained from the physical layer for a PHR

In plain words: when a Power Headroom Report is generated, the MAC entity does
not compute the headroom itself. For every serving cell it asks the physical
layer for the numbers that go into the MAC CE: the power headroom (Type 1,
Type 3, or two Type 1 values for a cell with two transmission panels), the
maximum transmit power `P_CMAX`, the multi-path exposure field (MPE) of FR2
cells, the power class change field (DPC) of FR1 cells, and for a dual
connectivity with an E-UTRA cell group the Type 2 headroom of the other
group's primary cell. Which values are requested depends on the configuration
of the MAC entity and of the cell, and on whether a real PUSCH transmission
takes place in the slot of the PHR.

`phrMultiQueries` lists what is asked, for one serving cell, when the Multiple
Entry PHR is used (`multiplePHR` true); `phrSingleQueries` for the PCell when a
Single Entry PHR is used; `phrOtherCellQueries` the request about the SpCell of
the other (E-UTRA) MAC entity. The values themselves come back from the
environment and are not computed here.

Modelling choice (AMB-9711): the clause tests "this MAC entity" and "the MAC
entity this Serving Cell belongs to" separately; both flags are inputs of the
cell context (`cellMacTwoPhr`, `cellMacMpe`), which makes the branches of the
text for `twoPHRMode` reachable when the two MAC entities of a dual connectivity
are configured differently.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-- A value that the MAC entity obtains from the physical layer. -/
inductive PhrQuery where
  /-- Two values of the Type 1 power headroom. -/
  | type1Two
  /-- Two values of Type 1 or the value of Type 3. -/
  | type1TwoOrType3
  /-- The value of Type 1 or Type 3 (clause 5.1.1.2 of TS 36.213 for E-UTRA). -/
  | type1OrType3
  /-- Type 1 of the real PUSCH associated with the first / second TCI state. -/
  | type1RealTci1
  | type1RealTci2
  /-- Type 1 of the first real transmission (multiple TRP repetition). -/
  | type1RealFirst
  /-- Type 1 of the reference PUSCH associated with the first TCI state. -/
  | type1RefTci1
  /-- Type 1 of the reference PUSCH of the `SRS-ResourceSet` with the lower id. -/
  | type1RefSrsLow
  /-- The same, or the Type 3 value. -/
  | type1RefSrsLowOrType3
  /-- One Type 1 value (Single Entry PHR). -/
  | type1
  /-- `P_CMAX,f,c` for the assumed PUSCH, if available. -/
  | pcmaxAssumed
  | pcmax
  | mpe
  /-- Two `P_CMAX,f,c,k` / `MPE_k` fields. -/
  | pcmaxK2
  | mpeK2
  /-- `P_CMAX,f,c` / MPE for the PUSCH of the first / second TCI state. -/
  | pcmaxTci1
  | mpeTci1
  | pcmaxTci2
  | mpeTci2
  | mpeI
  | resourceI
  | dpc
  /-- Type 2 headroom of the SpCell of the other (E-UTRA) MAC entity. -/
  | type2Other
  | pcmaxOther
  deriving Repr, DecidableEq

/-- The situation of one serving cell when a PHR is generated. -/
structure PhrCellCtx where
  /-- Configured with `multipanelSchemeSDM` or `multipanelSchemeSFN`. -/
  multipanel : Bool := false
  /-- Configured with multiple TRP PUSCH repetition (and not multipanel). -/
  mtrp : Bool := false
  fr2 : Bool := false
  fr1 : Bool := false
  /-- The cell is associated with this MAC entity. -/
  assocThisMac : Bool := true
  /-- The MAC entity the cell belongs to is configured with `twoPHRMode`. -/
  cellMacTwoPhr : Bool := false
  /-- `mpe-Reporting-FR2` is configured for the MAC entity the cell belongs to. -/
  cellMacMpe : Bool := false
  /-- At least one real PUSCH transmission in the slot of the PHR MAC CE. -/
  realPusch : Bool := false
  /-- The first TCI state is applied for a real PUSCH transmission (otherwise
  the second one). -/
  firstTciApplied : Bool := true
  /-- This MAC entity has UL resources allocated on this cell. -/
  ulResources : Bool := true
  /-- The other MAC entity has UL resources on this cell. -/
  otherMacUlResources : Bool := false
  /-- `dynamicTransformPrecoderFieldPresenceDCI-0-1/0-2-r18` enabled in the active BWP. -/
  dynTransformPrecoder : Bool := false
  /-- Power class change reporting is triggered. -/
  dpcTriggered : Bool := false
  deriving Repr

/-- This MAC entity or the other one (with `phr-ModeOtherCG` real) has UL
resources on the cell. -/
def PhrCellCtx.hasUl (c : PhrConfig) (x : PhrCellCtx) : Bool :=
  x.ulResources || (x.otherMacUlResources && c.modeOtherCgReal)

/-- Multiple Entry PHR power headroom queries when this MAC entity is configured with
`twoPHRMode` (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-005" "REQ-38321-5.4.6-006" "REQ-38321-5.4.6-007" "REQ-38321-5.4.6-008"]
def phrMultiHeadroomTwoPhr (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.multipanel && x.cellMacTwoPhr then [.type1Two]
  else if x.mtrp && x.cellMacTwoPhr then
    (if c.mtrpType1Reporting then [.type1Two] else [.type1TwoOrType3])
  else [.type1OrType3]

/-- Multiple Entry PHR power headroom queries when this MAC entity is not configured with
`twoPHRMode` and a real PUSCH transmission takes place in the slot (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-009" "REQ-38321-5.4.6-010" "REQ-38321-5.4.6-011"]
def phrMultiHeadroomOnePhrReal (x : PhrCellCtx) : List PhrQuery :=
  if x.multipanel then
    (if x.firstTciApplied then [.type1RealTci1] else [.type1RealTci2])
  else [.type1RealFirst]

/-- Multiple Entry PHR power headroom queries when this MAC entity is not configured with
`twoPHRMode` and there is no real PUSCH transmission in the slot (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-012" "REQ-38321-5.4.6-013" "REQ-38321-5.4.6-014"]
def phrMultiHeadroomOnePhrRef (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.multipanel then [.type1RefTci1]
  else if c.mtrpType1Reporting then [.type1RefSrsLow] else [.type1RefSrsLowOrType3]

/-- The power headroom values requested for one cell with the Multiple Entry
PHR, first part: the Type 1 / Type 3 values (5.4.6, REQ 005 to 015). -/
@[req "REQ-38321-5.4.6-015"]
def phrMultiHeadroom (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode then phrMultiHeadroomTwoPhr c x
  else if (x.mtrp || x.multipanel) && x.cellMacTwoPhr then
    if x.realPusch then phrMultiHeadroomOnePhrReal x
    else phrMultiHeadroomOnePhrRef c x
  else [.type1OrType3]

/-- Multiple Entry PHR `P_CMAX` and MPE fields with `phr-AssumedPUSCH-Reporting` (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-016" "REQ-38321-5.4.6-017" "REQ-38321-5.4.6-018"]
def phrMultiFieldsAssumed (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.hasUl c then
    (if x.dynTransformPrecoder then [.pcmaxAssumed] else [])
    ++ [.pcmax]
    ++ (if c.mpeReportingFr2 && x.fr2 && x.assocThisMac then [.mpe] else [])
  else []

/-- Multiple Entry PHR two-panel `P_CMAX,f,c,k` and `MPE_k` fields under `twoPHRMode`
(clause 5.4.6). -/
@[req "REQ-38321-5.4.6-019" "REQ-38321-5.4.6-020"]
def phrMultiFieldsTwoPhrMultipanel (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode && c.anyMultipanel && x.multipanel && x.cellMacTwoPhr then
    [.pcmaxK2] ++ (if x.cellMacMpe && x.fr2 then [.mpeK2] else [])
  else []

/-- Multiple Entry PHR per-TCI `P_CMAX,f,c` and MPE fields for a real PUSCH transmission
(clause 5.4.6). -/
@[req "REQ-38321-5.4.6-021" "REQ-38321-5.4.6-022" "REQ-38321-5.4.6-023" "REQ-38321-5.4.6-024"]
def phrMultiFieldsTci (x : PhrCellCtx) (mpeOn : Bool) : List PhrQuery :=
  if x.firstTciApplied && x.realPusch then
    [.pcmaxTci1] ++ (if mpeOn then [.mpeTci1] else [])
  else if !x.firstTciApplied && x.realPusch then
    [.pcmaxTci2] ++ (if mpeOn then [.mpeTci2] else [])
  else []

/-- Multiple Entry PHR standard `P_CMAX,f,c` and FR2 MPE fields (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-025" "REQ-38321-5.4.6-026"]
def phrMultiFieldsPcmaxMpe (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.hasUl c then
    [.pcmax] ++ (if c.mpeReportingFr2 && x.fr2 && x.assocThisMac then [.mpe] else [])
  else []

/-- Multiple Entry PHR `MPE_i`, `Resource_i` and DPC fields (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-027" "REQ-38321-5.4.6-028" "REQ-38321-5.4.6-029"]
def phrMultiFieldsExt (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  (if c.mpeReportingFr2R17 && x.fr2 && x.assocThisMac then [.mpeI, .resourceI] else [])
  ++ (if c.dpcReportingFr1 && x.dpcTriggered && x.fr1 && x.assocThisMac then [.dpc] else [])

/-- Second part: the `P_CMAX`, MPE, MPE_i, Resource_i and DPC fields requested
for one cell with the Multiple Entry PHR (REQ 016 to 029). -/
def phrMultiFields (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  let mpeOn := x.cellMacMpe && x.fr2
  if c.assumedPusch then phrMultiFieldsAssumed c x
  else if c.twoPhrMode && c.anyMultipanel && x.multipanel && x.cellMacTwoPhr then
    phrMultiFieldsTwoPhrMultipanel c x
  else if (!c.twoPhrMode || (c.twoPhrMode && c.anyMtrpRepetition))
      && x.multipanel && x.cellMacTwoPhr then
    phrMultiFieldsTci x mpeOn
  else if x.hasUl c then
    phrMultiFieldsPcmaxMpe c x ++ phrMultiFieldsExt c x
  else []

/-- The Type 2 headroom and `P_CMAX` of the SpCell of the other (E-UTRA) MAC
entity, requested with the Multiple Entry PHR (`multiplePHR` true) when
`phr-Type2OtherCell` is true (REQ 030, 031). -/
@[req "REQ-38321-5.4.6-030" "REQ-38321-5.4.6-031"]
def phrOtherCellQueries (c : PhrConfig) : List PhrQuery :=
  if c.multiplePhr && c.type2OtherCell && c.otherMacEutra then
    [.type2Other] ++ (if c.modeOtherCgReal then [.pcmaxOther] else [])
  else []

/-- All the values requested for one serving cell with the Multiple Entry PHR. -/
def phrMultiQueries (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  phrMultiHeadroom c x ++ phrMultiFields c x

/-- Single Entry PHR power headroom values for the PCell (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-037" "REQ-38321-5.4.6-038"]
def phrSingleHeadroom (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode && (x.multipanel || x.mtrp) then [.type1Two] else [.type1]

/-- Single Entry PHR `P_CMAX,f,c` for assumed PUSCH when enabled (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-039"]
def phrSingleAssumed (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.assumedPusch && x.dynTransformPrecoder then [.pcmaxAssumed] else []

/-- Single Entry PHR two-panel `P_CMAX,f,c,k` and `MPE_k` fields (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-040" "REQ-38321-5.4.6-041"]
def phrSingleTwoPhrFields (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode && x.multipanel then
    [.pcmaxK2] ++ (if c.mpeReportingFr2 && x.fr2 && x.assocThisMac then [.mpeK2] else [])
  else []

/-- Single Entry PHR standard `P_CMAX,f,c` and FR2 MPE fields (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-042" "REQ-38321-5.4.6-043"]
def phrSingleStdPcmaxMpe (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  [.pcmax] ++ (if c.mpeReportingFr2 && x.fr2 then [.mpe] else [])

/-- Single Entry PHR `MPE_i`, `Resource_i` and DPC fields (clause 5.4.6). -/
@[req "REQ-38321-5.4.6-044" "REQ-38321-5.4.6-045" "REQ-38321-5.4.6-046"]
def phrSingleStdExt (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  (if c.mpeReportingFr2R17 && x.fr2 && x.assocThisMac then [.mpeI, .resourceI] else [])
  ++ (if c.dpcReportingFr1 && x.fr1 then [.dpc] else [])

/-- The values requested for the PCell with the Single Entry PHR (REQ 037 to 046). -/
def phrSingleQueries (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  phrSingleHeadroom c x
  ++ phrSingleAssumed c x
  ++ (if c.twoPhrMode && x.multipanel then phrSingleTwoPhrFields c x
      else phrSingleStdPcmaxMpe c x ++ phrSingleStdExt c x)

/-- The fields with a value from the physical layer in the Multiple Entry PHR
of an FR1 cell never include an MPE field. -/
theorem phrMultiFields_fr1_no_mpe (c : PhrConfig) (x : PhrCellCtx) (h : x.fr2 = false) :
    PhrQuery.mpe ∉ phrMultiFields c x ∧ PhrQuery.mpeI ∉ phrMultiFields c x := by
  unfold phrMultiFields phrMultiFieldsAssumed phrMultiFieldsTwoPhrMultipanel
    phrMultiFieldsTci phrMultiFieldsPcmaxMpe phrMultiFieldsExt
  simp only [h, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

/-- With the assumed PUSCH reporting, the `P_CMAX` of the assumed PUSCH is
requested only if the transform precoder field is enabled. -/
theorem pcmaxAssumed_needs_dyn (c : PhrConfig) (x : PhrCellCtx)
    (h : PhrQuery.pcmaxAssumed ∈ phrMultiFields c x) : x.dynTransformPrecoder = true := by
  unfold phrMultiFields phrMultiFieldsAssumed phrMultiFieldsTwoPhrMultipanel
    phrMultiFieldsTci phrMultiFieldsPcmaxMpe phrMultiFieldsExt at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all

/-- The Single Entry PHR of an FR1 cell never includes an MPE field. -/
theorem phrSingleQueries_fr1_no_mpe (c : PhrConfig) (x : PhrCellCtx) (h : x.fr2 = false) :
    PhrQuery.mpe ∉ phrSingleQueries c x ∧ PhrQuery.mpeI ∉ phrSingleQueries c x := by
  unfold phrSingleQueries phrSingleHeadroom phrSingleAssumed phrSingleTwoPhrFields
    phrSingleStdPcmaxMpe phrSingleStdExt
  simp only [h, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  split <;> (try split) <;> (try split) <;> simp_all

/-! ## Tests -/

#guard phrMultiQueries {} {} == [.type1OrType3, .pcmax]
#guard phrMultiQueries {} { fr2 := true } == [.type1OrType3, .pcmax]
#guard phrMultiQueries { mpeReportingFr2 := true } { fr2 := true } == [.type1OrType3, .pcmax, .mpe]
#guard phrOtherCellQueries { multiplePhr := true, type2OtherCell := true, otherMacEutra := true }
  == [.type2Other]
#guard phrOtherCellQueries
  { multiplePhr := true, type2OtherCell := true, otherMacEutra := true, modeOtherCgReal := true }
    == [.type2Other, .pcmaxOther]
#guard phrOtherCellQueries { type2OtherCell := true, otherMacEutra := true } == []
#guard phrSingleQueries {} {} == [.type1, .pcmax]

end FiveGLean.TS38321
