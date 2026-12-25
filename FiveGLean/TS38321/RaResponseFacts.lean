/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.321 clause 5.1.4: Random Access Response reception, facts computed

Statements of the reception of a Random Access Response that compute what the handler takes as
an input, or name the configuration that a window comes from.
-/

namespace FiveGLean.TS38321

/-- Not a contention-free beam failure recovery, terrestrial network, preamble repeated: the
window of `RACH-ConfigCommon` starts at the first PDCCH occasion from the end of all
repetitions (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-007"]
theorem raResponseWindowPlan_tn_repetitions (sib1 : Bool) :
    (raResponseWindowPlan false false true sib1).config = .rachConfigCommon ∧
      (raResponseWindowPlan false false true sib1).anchor = .firstPdcchAfterAllRepetitions :=
  ⟨rfl, rfl⟩

/-- A Random Access Response reception is successful when the response contains a MAC subPDU
whose Random Access Preamble identifier is the transmitted `PREAMBLE_INDEX`; `rapids` are the
identifiers of its subPDUs (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-015"]
def rarSuccessful (rapids : List Nat) (preambleIndex : Nat) : Bool :=
  rapids.contains preambleIndex

end FiveGLean.TS38321
