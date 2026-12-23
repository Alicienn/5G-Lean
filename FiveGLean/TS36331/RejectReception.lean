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

@[req "REQ-36331-5.3.3.8-014" "REQ-36331-5.3.3.8-015"]
theorem suspended_with_indication :
    request (.resumeSuspended true false) = [.suspendSrb1, .failedSuspend] := rfl

theorem suspended_without_indication (e : Bool) :
    .discardContext ∈ request (.resumeSuspended false e) := by
  simp [request]

@[req "REQ-36331-5.3.3.8-016" "REQ-36331-5.3.3.8-017" "REQ-36331-5.3.3.8-018"
  "REQ-36331-5.3.3.8-019"]
theorem inactive_messages :
    request (.resumeInactive true true true) =
      [.releaseMac, .accessBarringCategories, .resumeFailed, .setPendingRnaUpdate, .discardKeys,
        .suspendSrb1] := rfl

@[req "REQ-36331-5.3.3.8-020" "REQ-36331-5.3.3.8-021"]
theorem inactive_discards_keys (u t r : Bool) :
    .discardKeys ∈ request (.resumeInactive u t r) ∧
      (request (.resumeInactive u t r)).getLast? = some .suspendSrb1 := by
  cases u <;> cases t <;> cases r <;> decide

@[req "REQ-36331-5.3.3.8-022" "REQ-36331-5.3.3.8-023"]
theorem setup_releases_mac : request .setup = [.releaseMac, .establishFailed] := rfl

/-- Paging is monitored while T302 runs. -/
@[req "REQ-36331-5.3.3.8-009"]
def monitorsPaging (t302Running : Bool) : Bool := t302Running

/-- The UE shall. -/
@[req "REQ-36331-5.3.3.8-001"]
def receive (t : Bool) (e n d p : Bool) (q : Request) : List Step := common t e n d p ++ request q

end FiveGLean.TS36331.RejectReception
