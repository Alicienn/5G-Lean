/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Reestablishment
import FiveGLean.TS38331.ReceptionInvariants

/-!
# TS 38.331 clause 5.3.7: re-establishment keeps the configuration consistent

Every stage of the re-establishment preserves `Reception.WellFormed`: unique
logical channel and flow identities, measurement identities that refer to
configured objects and reporting configurations, and unique conditional entries.
-/

namespace FiveGLean.TS38331.Reest

open FiveGLean.TS38331.Reception (Config WellFormed Preserves)

/-- A stage that keeps a consistent configuration consistent. -/
def Keeps (f : Stage) : Prop := ∀ d, WellFormed d → WellFormed (f d).1

theorem Keeps.seq {f g : Stage} (hf : Keeps f) (hg : Keeps g) : Keeps (f.then g) :=
  fun d h => hg _ (hf d h)

theorem keeps_lift {f : Reception.Stage} (h : Preserves f) : Keeps (lift f) := h

private theorem keeps_releaseRadio (c : Ctx) : Keeps (releaseRadio c) := by
  refine .seq (fun d h => { h with mcg := h.mcg }) (fun d h => ?_)
  split
  · exact Reception.preserves_mrdcRelease c.reception d h
  · exact h

private theorem keeps_suspend (a b : Bool) : Keeps (suspendBearers a b) :=
  fun _ h => { h with }

private theorem keeps_releaseLtm : Keeps releaseLtm :=
  .seq (keeps_lift (Reception.preserves_ltmRelease false))
    (keeps_lift (Reception.preserves_ltmRelease true))

private theorem keeps_assistance : Keeps releaseAssistance := fun _ h => { h with }

private theorem keeps_strip (c : Ctx) : Keeps (strip c) :=
  .seq (keeps_releaseRadio c)
    (.seq (keeps_suspend _ _) (.seq keeps_releaseLtm keeps_assistance))

private theorem keeps_daps : Keeps releaseDapsSource := by
  intro d h
  unfold releaseDapsSource
  split
  · refine { h with mcg := ?_ }
    have hm := h.mcg
    unfold CellGroup.LcidsUnique at *
    simp only [lift, Reception.Stage.then, Reception.dapsReleaseBearers,
      Reception.dapsReleaseSource, List.map_map]
    exact hm
  · exact h

private theorem keeps_always (c : Ctx) : Keeps (releaseAlways c) := by
  refine .seq (fun d h => { h with }) (.seq keeps_daps (.seq (fun d h => { h with mcg := h.mcg })
    (.seq (fun d h => ?_) (.seq (fun d h => ?_) (fun d h => ?_)))))
  · unfold releaseSlIndirect
    split
    · exact { h with }
    · exact h
  · split
    · exact { h with }
    · exact h
  · split
    · exact { h with }
    · exact h

theorem keeps_initiate (c : Ctx) : Keeps (initiate c) := by
  refine .seq (fun d h => ?_) (.seq (keeps_always c) (fun _ h => h))
  split
  · exact h
  · exact keeps_strip c d h

private theorem keeps_cleanUp : Keeps cleanUp := by
  refine .seq (fun d h => { h with cond := by simp [Conditional.IdsUnique] })
    (.seq keeps_releaseLtm (fun d h => ?_))
  exact { h with meas := removeCondMeas_wf _ h.meas, cond := h.cond }

private theorem keeps_request (c : CellCtx) : Keeps (requestRecovery c) := by
  refine .seq (fun d h => ?_) (.seq keeps_cleanUp (fun _ h => h))
  split
  · exact (Keeps.seq (keeps_releaseRadio _) (.seq keeps_assistance (keeps_suspend _ _))) d h
  · exact h

theorem keeps_onSelectedCell (c : CellCtx) : Keeps (onSelectedCell c) := by
  refine .seq (fun _ h => h) (fun d h => ?_)
  split
  · exact h
  · exact h
  · exact keeps_request c d h

theorem keeps_onSelectedRelay (n t s : Bool) : Keeps (onSelectedRelay n t s) :=
  fun _ h => { h with }

theorem keeps_resumeSrb1 (r a b : Bool) : Keeps (resumeSrb1 r a b) := fun _ h => { h with }

theorem keeps_onAnswer (c : AnswerCtx) : Keeps (onAnswer c) := by
  refine .seq (fun _ h => h) (.seq (fun _ h => { h with }) (.seq (fun d h => ?_)
    (fun _ h => { h with })))
  split
  · exact { h with }
  · exact h

theorem wellFormed_recordCell (t : Trigger) (cell : Nat) (d : Config) (h : WellFormed d) :
    WellFormed (recordCell t cell d) := by
  unfold recordCell
  split
  · exact { h with }
  · exact h

theorem wellFormed_onT311Expiry (t : Trigger) (d : Config) (h : WellFormed d) :
    WellFormed (onT311Expiry t d) := by
  unfold onT311Expiry
  split <;> first | exact { h with } | exact h

end FiveGLean.TS38331.Reest
