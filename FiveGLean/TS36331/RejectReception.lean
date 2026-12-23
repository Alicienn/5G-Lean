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

/-- The access that upper layers are told is barred. -/
inductive Barred
  | mobileOriginatingCalls
  | mobileOriginatingSignalling
  | mobileTerminating
  | mobileOriginatingCsfb

/-- All of them, without CS fallback for NB-IoT. -/
def barred (nbIot : Bool) : List Barred :=
  [.mobileOriginatingCalls, .mobileOriginatingSignalling, .mobileTerminating] ++
  if nbIot then [] else [.mobileOriginatingCsfb]

inductive Step
  | stopT300
  | resetMac
  | startT302 (waitTime : Nat)
  | stopT302
  | forwardExtendedWait
  | startT325 (minutes : Nat)
  | storeDeprioritisation
  | releaseAll
  | discardContext
  | earlyFallback
  | suspendSrb1
  | releaseMac
  | discardKeys
  | setPendingRnaUpdate
  /-- Resume failed, with or without suspend indication, and what is barred. -/
  | resumeFailedSuspended (suspendIndication : Bool) (barred : List Barred)
  | accessBarringCategories
  | resumeFailed
  | establishFailed

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

/-- A deprioritisation request starts T325 and is stored. -/
@[req "REQ-36331-5.3.3.8-007" "REQ-36331-5.3.3.8-008"]
def deprioritisationSteps (supported : Bool) : Option Nat → List Step
  | some t => when_ supported [.startT325 t, .storeDeprioritisation]
  | none => []

/-- What every rejection does. -/
@[req "REQ-36331-5.3.3.8-003" "REQ-36331-5.3.3.8-005" "REQ-36331-5.3.3.8-006"]
def common (t302Running extendedWait nbIot delayTolerant supportsDeprioritisation : Bool)
    (waitTime : Nat) (deprioritisation : Option Nat) : List Step :=
  [.stopT300] ++ when_ t302Running [.stopT302] ++ [.resetMac] ++
  when_ (!nbIot) [.startT302 waitTime] ++
  when_ (nbIot || extendedWait && delayTolerant) [.forwardExtendedWait] ++
  deprioritisationSteps supportsDeprioritisation deprioritisation

@[req "REQ-36331-5.3.3.8-010" "REQ-36331-5.3.3.8-011" "REQ-36331-5.3.3.8-012"
  "REQ-36331-5.3.3.8-013"]
def request (nbIot : Bool) : Request → List Step
  | .setup => [.releaseMac, .establishFailed]
  | .resumeSuspended false _ =>
    [.releaseAll, .discardContext, .resumeFailedSuspended false (barred nbIot)]
  | .resumeSuspended true early =>
    (if early then [.earlyFallback] else [.suspendSrb1]) ++
    [.resumeFailedSuspended true (barred nbIot)]
  | .resumeInactive upper triggered rna =>
    [.releaseMac] ++ when_ upper [.accessBarringCategories] ++ when_ triggered [.resumeFailed] ++
    when_ rna [.setPendingRnaUpdate] ++ [.discardKeys, .suspendSrb1]

theorem suspended_without_indication (n e : Bool) :
    .discardContext ∈ request n (.resumeSuspended false e) := by
  simp [request]

end FiveGLean.TS36331.RejectReception
