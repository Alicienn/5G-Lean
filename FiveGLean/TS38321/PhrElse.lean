/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.PhrPhy

/-!
# TS 38.321 clause 5.4.6: the last branch of the Multiple Entry PHR fields

The branch taken by a Serving Cell to which neither of the two multipanel branches before it
applies, stated on the conditions of those two branches.
-/

namespace FiveGLean.TS38321

/-- Without the assumed PUSCH reporting, and for a Serving Cell that takes neither of the two
multipanel branches (two values per field under `twoPHRMode` with a multipanel cell in this MAC
entity; one value per TCI state otherwise, without `twoPHRMode` or with multiple TRP PUSCH
repetition), when this MAC entity, or the other one with `phr-ModeOtherCG` real, has UL resources
on the cell: `P_CMAX` is obtained, and on FR2 for a cell of this MAC entity the MPE value with
`mpe-Reporting-FR2` and the `MPE_i` and `Resource_i` values with `mpe-Reporting-FR2-r17`. -/
@[req "REQ-38321-5.4.6-025" "REQ-38321-5.4.6-026" "REQ-38321-5.4.6-027"
  "REQ-38321-5.4.6-028"]
theorem phrGen_fields_else (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = false)
    (hTwoValues : ¬ (c.twoPhrMode = true ∧ c.anyMultipanel = true ∧
      x.ctx.multipanel = true ∧ x.ctx.cellMacTwoPhr = true))
    (hPerTci : ¬ ((c.twoPhrMode = false ∨ c.anyMtrpRepetition = true) ∧
      x.ctx.multipanel = true ∧ x.ctx.cellMacTwoPhr = true))
    (hu : x.ctx.hasUl c = true) :
    (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.pcmax ∈ l) ∧
      (c.mpeReportingFr2 = true → x.ctx.fr2 = true → x.ctx.assocThisMac = true →
        ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpe ∈ l) ∧
      (c.mpeReportingFr2R17 = true → x.ctx.fr2 = true → x.ctx.assocThisMac = true →
        (∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.mpeI ∈ l) ∧
          ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.resourceI ∈ l) := by
  have hq : phrMultiFields c x.ctx
      = phrMultiFieldsPcmaxMpe c x.ctx ++ phrMultiFieldsExt c x.ctx := by
    unfold phrMultiFields
    cases h1 : x.ctx.multipanel <;> cases h2 : x.ctx.cellMacTwoPhr <;>
      cases h3 : c.twoPhrMode <;> cases h4 : c.anyMultipanel <;>
      cases h5 : c.anyMtrpRepetition <;> simp_all
  refine ⟨phrGen_multi hm hx hr ?_, fun h1 h2 h3 => phrGen_multi hm hx hr ?_,
    fun h1 h2 h3 => ⟨phrGen_multi hm hx hr ?_, phrGen_multi hm hx hr ?_⟩⟩ <;>
    simp_all [phrMultiQueries, phrMultiFieldsPcmaxMpe, phrMultiFieldsExt]

/-- In the same last branch, the DPC value of an FR1 cell associated with this MAC entity is
obtained when `dpc-Reporting-FR1` is configured and the power class change reporting is
triggered. -/
@[req "REQ-38321-5.4.6-029"]
theorem phrGen_dpc_else (c : PhrConfig) (p : PhrCellCtx) (cells : List PhrServingCell)
    (x : PhrServingCell) (hm : c.multiplePhr = true) (hx : x ∈ cells) (hr : x.reported = true)
    (ha : c.assumedPusch = false)
    (hTwoValues : ¬ (c.twoPhrMode = true ∧ c.anyMultipanel = true ∧
      x.ctx.multipanel = true ∧ x.ctx.cellMacTwoPhr = true))
    (hPerTci : ¬ ((c.twoPhrMode = false ∨ c.anyMtrpRepetition = true) ∧
      x.ctx.multipanel = true ∧ x.ctx.cellMacTwoPhr = true))
    (hu : x.ctx.hasUl c = true) (hd : c.dpcReportingFr1 = true) (ht : x.ctx.dpcTriggered = true)
    (hf : x.ctx.fr1 = true) (hs : x.ctx.assocThisMac = true) :
    ∃ l ∈ phrGenerationQueries c true true p cells, PhrQuery.dpc ∈ l := by
  refine phrGen_multi hm hx hr ?_
  have hq : phrMultiFields c x.ctx
      = phrMultiFieldsPcmaxMpe c x.ctx ++ phrMultiFieldsExt c x.ctx := by
    unfold phrMultiFields
    cases h1 : x.ctx.multipanel <;> cases h2 : x.ctx.cellMacTwoPhr <;>
      cases h3 : c.twoPhrMode <;> cases h4 : c.anyMultipanel <;>
      cases h5 : c.anyMtrpRepetition <;> simp_all
  simp_all [phrMultiQueries, phrMultiFieldsExt]

end FiveGLean.TS38321
