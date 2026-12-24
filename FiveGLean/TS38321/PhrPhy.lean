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
def phrMultiHeadroomTwoPhr (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.multipanel && x.cellMacTwoPhr then [.type1Two]
  else if x.mtrp && x.cellMacTwoPhr then
    (if c.mtrpType1Reporting then [.type1Two] else [.type1TwoOrType3])
  else [.type1OrType3]

/-- Multiple Entry PHR power headroom queries when this MAC entity is not configured with
`twoPHRMode` and a real PUSCH transmission takes place in the slot (clause 5.4.6). -/
def phrMultiHeadroomOnePhrReal (x : PhrCellCtx) : List PhrQuery :=
  if x.multipanel then
    (if x.firstTciApplied then [.type1RealTci1] else [.type1RealTci2])
  else [.type1RealFirst]

/-- Multiple Entry PHR power headroom queries when this MAC entity is not configured with
`twoPHRMode` and there is no real PUSCH transmission in the slot (clause 5.4.6). -/
def phrMultiHeadroomOnePhrRef (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.multipanel then [.type1RefTci1]
  else if c.mtrpType1Reporting then [.type1RefSrsLow] else [.type1RefSrsLowOrType3]

/-- The power headroom values requested for one cell with the Multiple Entry
PHR, first part: the Type 1 / Type 3 values (5.4.6, REQ 005 to 015). -/
def phrMultiHeadroom (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode then phrMultiHeadroomTwoPhr c x
  else if (x.mtrp || x.multipanel) && x.cellMacTwoPhr then
    if x.realPusch then phrMultiHeadroomOnePhrReal x
    else phrMultiHeadroomOnePhrRef c x
  else [.type1OrType3]

/-- Multiple Entry PHR `P_CMAX` and MPE fields with `phr-AssumedPUSCH-Reporting` (clause 5.4.6). -/
def phrMultiFieldsAssumed (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.hasUl c then
    (if x.dynTransformPrecoder then [.pcmaxAssumed] else [])
    ++ [.pcmax]
    ++ (if c.mpeReportingFr2 && x.fr2 && x.assocThisMac then [.mpe] else [])
  else []

/-- Multiple Entry PHR two-panel `P_CMAX,f,c,k` and `MPE_k` fields under `twoPHRMode`
(clause 5.4.6). -/
def phrMultiFieldsTwoPhrMultipanel (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode && c.anyMultipanel && x.multipanel && x.cellMacTwoPhr then
    [.pcmaxK2] ++ (if x.cellMacMpe && x.fr2 then [.mpeK2] else [])
  else []

/-- Multiple Entry PHR per-TCI `P_CMAX,f,c` and MPE fields for a real PUSCH transmission
(clause 5.4.6). -/
def phrMultiFieldsTci (x : PhrCellCtx) (mpeOn : Bool) : List PhrQuery :=
  if x.firstTciApplied && x.realPusch then
    [.pcmaxTci1] ++ (if mpeOn then [.mpeTci1] else [])
  else if !x.firstTciApplied && x.realPusch then
    [.pcmaxTci2] ++ (if mpeOn then [.mpeTci2] else [])
  else []

/-- Multiple Entry PHR standard `P_CMAX,f,c` and FR2 MPE fields (clause 5.4.6). -/
def phrMultiFieldsPcmaxMpe (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if x.hasUl c then
    [.pcmax] ++ (if c.mpeReportingFr2 && x.fr2 && x.assocThisMac then [.mpe] else [])
  else []

/-- Multiple Entry PHR `MPE_i`, `Resource_i` and DPC fields (clause 5.4.6). -/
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
def phrOtherCellQueries (c : PhrConfig) : List PhrQuery :=
  if c.multiplePhr && c.type2OtherCell && c.otherMacEutra then
    [.type2Other] ++ (if c.modeOtherCgReal then [.pcmaxOther] else [])
  else []

/-- All the values requested for one serving cell with the Multiple Entry PHR. -/
def phrMultiQueries (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  phrMultiHeadroom c x ++ phrMultiFields c x

/-- Single Entry PHR power headroom values for the PCell (clause 5.4.6). -/
def phrSingleHeadroom (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode && (x.multipanel || x.mtrp) then [.type1Two] else [.type1]

/-- Single Entry PHR `P_CMAX,f,c` for assumed PUSCH when enabled (clause 5.4.6). -/
def phrSingleAssumed (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.assumedPusch && x.dynTransformPrecoder then [.pcmaxAssumed] else []

/-- Single Entry PHR two-panel `P_CMAX,f,c,k` and `MPE_k` fields (clause 5.4.6). -/
def phrSingleTwoPhrFields (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  if c.twoPhrMode && x.multipanel then
    [.pcmaxK2] ++ (if c.mpeReportingFr2 && x.fr2 && x.assocThisMac then [.mpeK2] else [])
  else []

/-- Single Entry PHR standard `P_CMAX,f,c` and FR2 MPE fields (clause 5.4.6). -/
def phrSingleStdPcmaxMpe (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  [.pcmax] ++ (if c.mpeReportingFr2 && x.fr2 then [.mpe] else [])

/-- Single Entry PHR `MPE_i`, `Resource_i` and DPC fields (clause 5.4.6). -/
def phrSingleStdExt (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  (if c.mpeReportingFr2R17 && x.fr2 && x.assocThisMac then [.mpeI, .resourceI] else [])
  ++ (if c.dpcReportingFr1 && x.fr1 then [.dpc] else [])

/-- The values requested for the PCell with the Single Entry PHR (REQ 037 to 046). -/
def phrSingleQueries (c : PhrConfig) (x : PhrCellCtx) : List PhrQuery :=
  phrSingleHeadroom c x
  ++ phrSingleAssumed c x
  ++ (if c.twoPhrMode && x.multipanel then phrSingleTwoPhrFields c x
      else phrSingleStdPcmaxMpe c x ++ phrSingleStdExt c x)

/-! ## The requests made when a PHR MAC CE is generated -/

/-- A Serving Cell as seen by the Multiple Entry PHR: its situation, whether it is activated with
a configured uplink, and whether its active DL BWP is the dormant one. -/
structure PhrServingCell where
  ctx : PhrCellCtx
  activated : Bool := true
  configuredUl : Bool := true
  dormantDlBwp : Bool := false
  deriving Repr

/-- The cell has an entry in the Multiple Entry PHR. -/
def PhrServingCell.reported (x : PhrServingCell) : Bool :=
  x.activated && x.configuredUl && !x.dormantDlBwp

/-- The values requested from the physical layer on a new UL resource: none unless a PHR is
triggered and not cancelled and the resources accommodate the MAC CE; then, with `multiplePHR`,
one list for each reported Serving Cell and one for the other MAC entity, and otherwise the list of
the PCell (`pcell`). -/
def phrGenerationQueries (c : PhrConfig) (triggered accommodates : Bool) (pcell : PhrCellCtx)
    (cells : List PhrServingCell) : List (List PhrQuery) :=
  if triggered && accommodates then
    if c.multiplePhr then
      (cells.filter PhrServingCell.reported).map (fun x => phrMultiQueries c x.ctx)
        ++ [phrOtherCellQueries c]
    else [phrSingleQueries c pcell]
  else []

/-- A value asked for a reported cell is requested when a Multiple Entry PHR is generated. -/
theorem phrGen_multi {c : PhrConfig} {p : PhrCellCtx} {cells : List PhrServingCell}
    {x : PhrServingCell} {q : PhrQuery} (hm : c.multiplePhr = true) (hx : x ∈ cells)
    (hr : x.reported = true) (hq : q ∈ phrMultiQueries c x.ctx) :
    ∃ l ∈ phrGenerationQueries c true true p cells, q ∈ l := by
  refine ⟨phrMultiQueries c x.ctx, ?_, hq⟩
  simp only [phrGenerationQueries, Bool.and_true, ite_true, hm, List.mem_append, List.mem_map,
    List.mem_filter]
  exact .inl ⟨x, ⟨hx, hr⟩, rfl⟩

/-- The same for the Single Entry PHR of the PCell. -/
theorem phrGen_single {c : PhrConfig} {p : PhrCellCtx} {cells : List PhrServingCell}
    {q : PhrQuery} (hm : c.multiplePhr = false) (hq : q ∈ phrSingleQueries c p) :
    ∃ l ∈ phrGenerationQueries c true true p cells, q ∈ l := by
  refine ⟨phrSingleQueries c p, ?_, hq⟩
  simp [phrGenerationQueries, hm]

/-- Multiple Entry PHR, this MAC entity configured with `twoPHRMode`: two Type 1 values for a
multipanel cell; for a multiple TRP repetition cell two Type 1 values if the UE supports the
reporting and otherwise two Type 1 or the Type 3 value; one Type 1 or Type 3 value otherwise. -/
@[req "REQ-38321-5.4.6-005" "REQ-38321-5.4.6-006" "REQ-38321-5.4.6-007" "REQ-38321-5.4.6-008"]
theorem phrGen_headroom_twoPhr (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ht : c.twoPhrMode = true) :
    ∃ q, (∃ l ∈ phrGenerationQueries c true true p cells, q ∈ l) ∧
      q = if x.ctx.multipanel && x.ctx.cellMacTwoPhr then .type1Two
        else if x.ctx.mtrp && x.ctx.cellMacTwoPhr then
          (if c.mtrpType1Reporting then .type1Two else .type1TwoOrType3)
        else .type1OrType3 := by
  refine ⟨_, phrGen_multi hm hx hr ?_, rfl⟩
  unfold phrMultiQueries phrMultiHeadroom phrMultiHeadroomTwoPhr
  cases x.ctx.multipanel <;> cases x.ctx.cellMacTwoPhr <;> cases x.ctx.mtrp <;>
    cases c.mtrpType1Reporting <;> simp [ht]

/-- This MAC entity without `twoPHRMode`, a multipanel or multiple TRP cell of a MAC entity with
it, and a real PUSCH in the slot: the Type 1 value of the transmission associated with the applied
TCI state (multipanel) or of the first transmission (repetition). -/
@[req "REQ-38321-5.4.6-009" "REQ-38321-5.4.6-010" "REQ-38321-5.4.6-011"]
theorem phrGen_headroom_real (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ht : c.twoPhrMode = false) (hc : x.ctx.cellMacTwoPhr = true)
    (hk : x.ctx.mtrp = true ∨ x.ctx.multipanel = true) (hp : x.ctx.realPusch = true) :
    ∃ l ∈ phrGenerationQueries c true true p cells,
      (if x.ctx.multipanel then
        (if x.ctx.firstTciApplied then PhrQuery.type1RealTci1 else .type1RealTci2)
      else .type1RealFirst) ∈ l := by
  refine phrGen_multi hm hx hr ?_
  have hk' : (x.ctx.mtrp || x.ctx.multipanel) = true := by simpa using hk
  unfold phrMultiQueries phrMultiHeadroom phrMultiHeadroomOnePhrReal
  cases h1 : x.ctx.multipanel <;> cases x.ctx.firstTciApplied <;> simp_all

/-- The same with no real PUSCH in the slot: the Type 1 value of the reference PUSCH. -/
@[req "REQ-38321-5.4.6-012" "REQ-38321-5.4.6-013" "REQ-38321-5.4.6-014"]
theorem phrGen_headroom_reference (c : PhrConfig) (p : PhrCellCtx)
    (cells : List PhrServingCell) (x : PhrServingCell) (hm : c.multiplePhr = true)
    (hx : x ∈ cells) (hr : x.reported = true) (ht : c.twoPhrMode = false)
    (hc : x.ctx.cellMacTwoPhr = true) (hk : x.ctx.mtrp = true ∨ x.ctx.multipanel = true)
    (hp : x.ctx.realPusch = false) :
    ∃ l ∈ phrGenerationQueries c true true p cells,
      (if x.ctx.multipanel then PhrQuery.type1RefTci1
      else if c.mtrpType1Reporting then .type1RefSrsLow else .type1RefSrsLowOrType3) ∈ l := by
  refine phrGen_multi hm hx hr ?_
  have hk' : (x.ctx.mtrp || x.ctx.multipanel) = true := by simpa using hk
  unfold phrMultiQueries phrMultiHeadroom phrMultiHeadroomOnePhrRef
  cases h1 : x.ctx.multipanel <;> cases c.mtrpType1Reporting <;> simp_all

/-- This MAC entity without `twoPHRMode` and any other cell: the Type 1 or Type 3 value. -/
@[req "REQ-38321-5.4.6-015"]
theorem phrGen_headroom_other (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ht : c.twoPhrMode = false)
    (hk : ¬ ((x.ctx.mtrp = true ∨ x.ctx.multipanel = true) ∧ x.ctx.cellMacTwoPhr = true)) :
    ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.type1OrType3 ∈ l := by
  refine phrGen_multi hm hx hr ?_
  unfold phrMultiQueries phrMultiHeadroom
  cases h1 : x.ctx.mtrp <;> cases h2 : x.ctx.multipanel <;> cases h3 : x.ctx.cellMacTwoPhr <;>
    simp_all

/-- With `phr-AssumedPUSCH-Reporting` and UL resources on the cell: the `P_CMAX` of the assumed
PUSCH when the transform precoder field is enabled, `P_CMAX`, and the MPE value on FR2. -/
@[req "REQ-38321-5.4.6-016" "REQ-38321-5.4.6-017" "REQ-38321-5.4.6-018"]
theorem phrGen_fields_assumed (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = true) (hu : x.ctx.hasUl c = true) :
    (x.ctx.dynTransformPrecoder = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmaxAssumed ∈ l) ∧
      (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmax ∈ l) ∧
      (c.mpeReportingFr2 = true → x.ctx.fr2 = true → x.ctx.assocThisMac = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpe ∈ l) := by
  refine ⟨fun hd => phrGen_multi hm hx hr ?_, phrGen_multi hm hx hr ?_,
    fun h1 h2 h3 => phrGen_multi hm hx hr ?_⟩ <;>
    simp_all [phrMultiQueries, phrMultiFields, phrMultiFieldsAssumed]

/-- Without the assumed PUSCH reporting, `twoPHRMode` and a multipanel cell: two `P_CMAX`
values, and two MPE values on FR2 when configured for the MAC entity of the cell. -/
@[req "REQ-38321-5.4.6-019" "REQ-38321-5.4.6-020"]
theorem phrGen_fields_multipanel (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = false) (ht : c.twoPhrMode = true) (hany : c.anyMultipanel = true)
    (hmp : x.ctx.multipanel = true) (hc : x.ctx.cellMacTwoPhr = true) :
    (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmaxK2 ∈ l) ∧
      (x.ctx.cellMacMpe = true → x.ctx.fr2 = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpeK2 ∈ l) := by
  refine ⟨phrGen_multi hm hx hr ?_, fun h1 h2 => phrGen_multi hm hx hr ?_⟩ <;>
    simp_all [phrMultiQueries, phrMultiFields, phrMultiFieldsTwoPhrMultipanel]

/-- Otherwise, a multipanel cell of a MAC entity with `twoPHRMode`: the `P_CMAX` of the real
PUSCH of the applied TCI state, and its MPE value on FR2 when configured. -/
@[req "REQ-38321-5.4.6-021" "REQ-38321-5.4.6-022" "REQ-38321-5.4.6-023" "REQ-38321-5.4.6-024"]
theorem phrGen_fields_tci (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = false) (hn : (c.twoPhrMode && c.anyMultipanel) = false)
    (ht : c.twoPhrMode = false ∨ c.anyMtrpRepetition = true)
    (hmp : x.ctx.multipanel = true) (hc : x.ctx.cellMacTwoPhr = true)
    (hp : x.ctx.realPusch = true) :
    (∃ l ∈ phrGenerationQueries c true true p cells,
        (if x.ctx.firstTciApplied then PhrQuery.pcmaxTci1 else .pcmaxTci2) ∈ l) ∧
      (x.ctx.cellMacMpe = true → x.ctx.fr2 = true →
        ∃ l ∈ phrGenerationQueries c true true p cells,
          (if x.ctx.firstTciApplied then PhrQuery.mpeTci1 else .mpeTci2) ∈ l) := by
  have ht' : (!c.twoPhrMode || (c.twoPhrMode && c.anyMtrpRepetition)) = true := by
    rcases ht with h | h <;> cases h2 : c.twoPhrMode <;> simp_all
  have hno : ¬ (c.twoPhrMode = true ∧ c.anyMultipanel = true) := by
    intro h
    simp [h.1, h.2] at hn
  refine ⟨phrGen_multi hm hx hr ?_, fun h1 h2 => phrGen_multi hm hx hr ?_⟩ <;>
    cases h3 : x.ctx.firstTciApplied <;>
    simp [phrMultiQueries, phrMultiFields, phrMultiFieldsTci, *]

/-- In the remaining case, with UL resources on the cell: `P_CMAX`, the MPE value on FR2, the
`MPE_i` and `Resource_i` values with `mpe-Reporting-FR2-r17`, and the DPC value on FR1 when the
power class change reporting is triggered. -/
@[req "REQ-38321-5.4.6-025" "REQ-38321-5.4.6-026" "REQ-38321-5.4.6-027"
  "REQ-38321-5.4.6-028"]
theorem phrGen_fields_standard (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = false)
    (hk : ¬ (x.ctx.multipanel = true ∧ x.ctx.cellMacTwoPhr = true))
    (hu : x.ctx.hasUl c = true) :
    (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmax ∈ l) ∧
      (c.mpeReportingFr2 = true → x.ctx.fr2 = true → x.ctx.assocThisMac = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpe ∈ l) ∧
      (c.mpeReportingFr2R17 = true → x.ctx.fr2 = true → x.ctx.assocThisMac = true →
        (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpeI ∈ l) ∧
          ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.resourceI ∈ l) := by
  have hk' : (x.ctx.multipanel && x.ctx.cellMacTwoPhr) = false := by
    cases h1 : x.ctx.multipanel <;> cases h2 : x.ctx.cellMacTwoPhr <;> simp_all
  have hq : phrMultiFields c x.ctx
      = phrMultiFieldsPcmaxMpe c x.ctx ++ phrMultiFieldsExt c x.ctx := by
    unfold phrMultiFields
    cases h1 : x.ctx.multipanel <;> cases h2 : x.ctx.cellMacTwoPhr <;> simp_all
  refine ⟨phrGen_multi hm hx hr ?_, fun h1 h2 h3 => phrGen_multi hm hx hr ?_,
    fun h1 h2 h3 => ⟨phrGen_multi hm hx hr ?_, phrGen_multi hm hx hr ?_⟩⟩ <;>
    simp_all [phrMultiQueries, phrMultiFieldsPcmaxMpe, phrMultiFieldsExt]

/-- In the same case the DPC value of an FR1 cell associated with this MAC entity is requested
when the reporting is configured and triggered. -/
@[req "REQ-38321-5.4.6-029"]
theorem phrGen_fields_dpc (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = false)
    (hk : ¬ (x.ctx.multipanel = true ∧ x.ctx.cellMacTwoPhr = true))
    (hu : x.ctx.hasUl c = true) (hd : c.dpcReportingFr1 = true) (ht : x.ctx.dpcTriggered = true)
    (hf : x.ctx.fr1 = true) (hs : x.ctx.assocThisMac = true) :
    ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.dpc ∈ l := by
  refine phrGen_multi hm hx hr ?_
  have hq : phrMultiFields c x.ctx
      = phrMultiFieldsPcmaxMpe c x.ctx ++ phrMultiFieldsExt c x.ctx := by
    unfold phrMultiFields
    cases h1 : x.ctx.multipanel <;> cases h2 : x.ctx.cellMacTwoPhr <;> simp_all
  simp_all [phrMultiQueries, phrMultiFieldsExt]

/-- With `phr-Type2OtherCell` and an E-UTRA other MAC entity: the Type 2 value of its SpCell,
and its `P_CMAX` when `phr-ModeOtherCG` is real. -/
@[req "REQ-38321-5.4.6-030" "REQ-38321-5.4.6-031"]
theorem phrGen_otherCell (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (hm : c.multiplePhr = true) (ht : c.type2OtherCell = true) (he : c.otherMacEutra = true) :
    (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.type2Other ∈ l) ∧
      (c.modeOtherCgReal = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmaxOther ∈ l) := by
  have h : phrOtherCellQueries c ∈ phrGenerationQueries c true true p cells := by
    simp [phrGenerationQueries, hm]
  refine ⟨⟨_, h, ?_⟩, fun hr => ⟨_, h, ?_⟩⟩ <;> simp_all [phrOtherCellQueries]

/-- Single Entry PHR: two Type 1 values of the PCell with `twoPHRMode` for a multipanel or
multiple TRP cell, one otherwise; the `P_CMAX` of the assumed PUSCH when reported. -/
@[req "REQ-38321-5.4.6-037" "REQ-38321-5.4.6-038" "REQ-38321-5.4.6-039"]
theorem phrGen_single_headroom (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (hm : c.multiplePhr = false) :
    (∃ l ∈ phrGenerationQueries c true true p cells,
        (if c.twoPhrMode && (p.multipanel || p.mtrp) then PhrQuery.type1Two else .type1) ∈ l) ∧
      (c.assumedPusch = true → p.dynTransformPrecoder = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmaxAssumed ∈ l) := by
  refine ⟨phrGen_single hm ?_, fun h1 h2 => phrGen_single hm ?_⟩
  · unfold phrSingleQueries phrSingleHeadroom
    cases h : (c.twoPhrMode && (p.multipanel || p.mtrp)) <;> simp
  · simp [phrSingleQueries, phrSingleAssumed, h1, h2]

/-- Single Entry PHR, `twoPHRMode` and a multipanel PCell: two `P_CMAX` values, and two MPE
values on FR2. -/
@[req "REQ-38321-5.4.6-040" "REQ-38321-5.4.6-041"]
theorem phrGen_single_multipanel (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (hm : c.multiplePhr = false) (ht : c.twoPhrMode = true) (hmp : p.multipanel = true) :
    (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmaxK2 ∈ l) ∧
      (c.mpeReportingFr2 = true → p.fr2 = true → p.assocThisMac = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpeK2 ∈ l) := by
  refine ⟨phrGen_single hm ?_, fun h1 h2 h3 => phrGen_single hm ?_⟩ <;>
    simp_all [phrSingleQueries, phrSingleTwoPhrFields]

/-- Single Entry PHR otherwise: `P_CMAX`, the MPE value on FR2, `MPE_i` and `Resource_i` with
`mpe-Reporting-FR2-r17`, and the DPC value on FR1. -/
@[req "REQ-38321-5.4.6-042" "REQ-38321-5.4.6-043" "REQ-38321-5.4.6-044"
  "REQ-38321-5.4.6-045"]
theorem phrGen_single_standard (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (hm : c.multiplePhr = false) (hk : (c.twoPhrMode && p.multipanel) = false) :
    (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmax ∈ l) ∧
      (c.mpeReportingFr2 = true → p.fr2 = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpe ∈ l) ∧
      (c.mpeReportingFr2R17 = true → p.fr2 = true → p.assocThisMac = true →
        (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpeI ∈ l) ∧
          ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.resourceI ∈ l) := by
  have hno : ¬ (c.twoPhrMode = true ∧ p.multipanel = true) := by
    intro h
    simp [h.1, h.2] at hk
  refine ⟨phrGen_single hm ?_, fun h1 h2 => phrGen_single hm ?_,
    fun h1 h2 h3 => ⟨phrGen_single hm ?_, phrGen_single hm ?_⟩⟩ <;>
    simp [phrSingleQueries, phrSingleStdPcmaxMpe, phrSingleStdExt, *]

/-- In the same case the DPC value of an FR1 PCell is requested when configured. -/
@[req "REQ-38321-5.4.6-046"]
theorem phrGen_single_dpc (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (hm : c.multiplePhr = false) (hk : (c.twoPhrMode && p.multipanel) = false)
    (hd : c.dpcReportingFr1 = true) (hf : p.fr1 = true) :
    ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.dpc ∈ l := by
  refine phrGen_single hm ?_
  have hno : ¬ (c.twoPhrMode = true ∧ p.multipanel = true) := by
    intro h
    simp [h.1, h.2] at hk
  simp [phrSingleQueries, phrSingleStdExt, *]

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
