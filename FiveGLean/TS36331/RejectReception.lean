/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.8: reception of the rejection

The timers, what a rejected setup, suspended resume or inactive resume releases
and what upper layers are told.
-/

namespace FiveGLean.TS36331.RejectReception

inductive Request
  | setup
  | resumeSuspended (suspendIndication earlyReactivation : Bool)
  | resumeInactive (upperRequest upperTriggered rnaUpdate : Bool)
  deriving Repr, DecidableEq

inductive Step
  | stopT302
  | forwardExtendedWait
  | startT325
  | storeDeprioritisation
  | releaseAll
  | discardContext
  | earlyFallback
  | suspendSrb1
  | releaseMac
  | discardKeys
  | setPendingRnaUpdate
  | failedNoSuspend
  | failedSuspend
  | accessBarringCategories
  | resumeFailed
  | establishFailed
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

@[req "REQ-36331-5.3.3.8-003" "REQ-36331-5.3.3.8-006" "REQ-36331-5.3.3.8-007"
  "REQ-36331-5.3.3.8-008"]
def common (t302Running extendedWait nbIot delayTolerant deprioritisation : Bool) :
    List Step :=
  when_ t302Running [.stopT302] ++
  when_ (nbIot || extendedWait && delayTolerant) [.forwardExtendedWait] ++
  when_ deprioritisation [.startT325, .storeDeprioritisation]

@[req "REQ-36331-5.3.3.8-010" "REQ-36331-5.3.3.8-011" "REQ-36331-5.3.3.8-012"
  "REQ-36331-5.3.3.8-013"]
def request : Request → List Step
  | .setup => [.releaseMac, .establishFailed]
  | .resumeSuspended false _ => [.releaseAll, .discardContext, .failedNoSuspend]
  | .resumeSuspended true early =>
    (if early then [.earlyFallback] else [.suspendSrb1]) ++ [.failedSuspend]
  | .resumeInactive upper triggered rna =>
    [.releaseMac] ++ when_ upper [.accessBarringCategories] ++ when_ triggered [.resumeFailed] ++
    when_ rna [.setPendingRnaUpdate] ++ [.discardKeys, .suspendSrb1]

theorem suspended_without_indication (e : Bool) :
    .discardContext ∈ request (.resumeSuspended false e) := by
  simp [request]

end FiveGLean.TS36331.RejectReception
