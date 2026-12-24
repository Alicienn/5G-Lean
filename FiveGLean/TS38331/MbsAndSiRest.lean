/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# The change-of-node rule

TS 38.331 clause 11.2.3.
-/

namespace FiveGLean.TS38331.MbsAndSi

open FiveGLean.Spec

/-- The candidate cell lists of the inter-node messages. -/
inductive CandidateCellList where
  | cgConfigListSn
  | cgConfigListSnEutra
  | cgConfigInfoListMn
  | cgConfigInfoListMnEutra
  | cgConfigInfoListSn
  | cgConfigInfoListSnEutra
  deriving Repr, DecidableEq

/-- The candidate cell lists that need not be included in a procedure: all of
them when it does not involve a change of node. -/
@[req "REQ-38331-11.2.3-006"]
def candidateCellListsNotNeeded (procedureInvolvesChangeOfNode : Bool) :
    List CandidateCellList :=
  if procedureInvolvesChangeOfNode then []
  else [.cgConfigListSn, .cgConfigListSnEutra, .cgConfigInfoListMn, .cgConfigInfoListMnEutra,
    .cgConfigInfoListSn, .cgConfigInfoListSnEutra]

end FiveGLean.TS38331.MbsAndSi
