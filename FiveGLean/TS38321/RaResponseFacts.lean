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

open FiveGLean.Core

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

/-- After the successful reception of a Random Access Response with the transmitted
`PREAMBLE_INDEX`, the MAC entity may stop `ra-ResponseWindow`: `stops` is its choice. Without
such a reception the sentence says nothing (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-033"]
def mayStopRaResponseWindow (rapids : List Nat) (preambleIndex : Nat) (stops : Bool) :
    Option (List (TimerCmd RaTimer)) :=
  if rarSuccessful rapids preambleIndex then
    some (if stops then [.stop .raResponseWindow] else [])
  else none

/-- A MSGB with a fallbackRAR MAC subPDU whose Random Access Preamble identifier is the
transmitted `PREAMBLE_INDEX` is received successfully; `fallbackRapids` are the identifiers of
its fallbackRAR subPDUs (clause 5.1.4a). -/
@[req "REQ-38321-5.1.4-050"]
def msgBFallbackSuccessful (fallbackRapids : List Nat) (preambleIndex : Nat) : Bool :=
  fallbackRapids.contains preambleIndex

end FiveGLean.TS38321
