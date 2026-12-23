/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Witness
import FiveGLean.TS38413.Composition.UeContext
import FiveGLean.TS38413.Composition.UeContextAgree

/-!
# Witness of the agreement of the NGAP UE context

`agree_run` keeps the two ends of an NG connection in agreement over every
coherent schedule. A schedule where no end ever holds a context would agree
trivially: here the context is attached on both sides and an INITIAL CONTEXT
SETUP REQUEST travels from the AMF to the NG-RAN node, after which both hold
the AMF UE NGAP ID.
-/

namespace FiveGLean.Witnesses.Ngap

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext FiveGLean.TS38413.Composition.UeCtx
open FiveGLean.TS38413.Composition.UeCtx.Witness (cfg0 link0)

/-- A coherent schedule that sets up the context. -/
def setup : List UIn :=
  [.envA (.attach 7 9), .envB (.attach 7 9), .envB (.sendIcs 7 [] false true {}), .deliverBA]

theorem coherent : ∀ i ∈ setup, Coh 7 9 i := by
  intro i h
  simp [setup] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [Coh]

/-- After `setup` both ends hold the context. -/
theorem both_hold_context :
    (link0.run link0.init setup).1.a.st.amfId = some 7 ∧
      (link0.run link0.init setup).1.b.amfId = some 7 := by
  decide +kernel

witness agree_run :=
  ⟨7, 9, setup, link0.init, Agree.init 7 9 .reliable cfg0 .canonical cfg0.params, coherent⟩

end FiveGLean.Witnesses.Ngap
