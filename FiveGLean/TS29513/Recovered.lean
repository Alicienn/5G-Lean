/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.Discovery
import FiveGLean.TS29513.Race

/-!
# TS 29.513: list items of analytics, PCF selection and race conditions

The additional information per exception of clause 5.4.3, the selection factors
of the PCF in clause 8.2 and the ends of a waiting period in clause 9.2.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS29513

open FiveGLean.Spec

/-! ## Exceptions reported by analytics (clause 5.4.3) -/

/-- An abnormal behaviour report: the Exception Id and, optionally, the
additional information of TS 29.520. -/
structure ExceptionReport (κ α : Type) where
  exceptionId : κ
  additional : Option α := none

/-- The additional information is per Exception Id: reports of other
exceptions do not give it. -/
@[req "REQ-29513-5.4.3-038"]
def additionalFor {κ α : Type} [BEq κ] (id : κ) (reports : List (ExceptionReport κ α)) :
    List α :=
  reports.filterMap fun r => if r.exceptionId == id then r.additional else none

theorem additionalFor_other {κ α : Type} [BEq κ] [LawfulBEq κ] (id : κ)
    (r : ExceptionReport κ α) (h : r.exceptionId ≠ id) : additionalFor id [r] = [] := by
  simp [additionalFor, h]

/-! ## PCF selection by the AMF (clause 8.2) -/

/-- The services for which the NRF stores the support of a PCF. -/
inductive ServiceSupport where
  | v2x | a2x | prose | rangingSidelink
  deriving DecidableEq, Repr

/-- What the NRF knows about a PCF. -/
structure PcfProfile where
  instanceId : String
  features : List String := []
  services : List ServiceSupport := []
  deriving Repr

/-- The PCF supports what the AMF needs: features such as
"DNNReplacementControl", and V2X, A2X, ProSe and Ranging/SL services stored in
the NRF. -/
@[req "REQ-29513-8.2-018" "REQ-29513-8.2-019" "REQ-29513-8.2-020" "REQ-29513-8.2-021"]
def pcfSupports (features : List String) (services : List ServiceSupport) (p : PcfProfile) :
    Bool :=
  features.all p.features.contains && services.all p.services.contains

/-- ProSe and Ranging/SL support are stored in the NRF like the others. -/
@[req "REQ-29513-8.2-022"]
theorem pcfSupports_missing_service (s : ServiceSupport) (p : PcfProfile)
    (h : s ∉ p.services) : pcfSupports [] [s] p = false := by
  simp [pcfSupports, h]

/-- The PCF selection assistance information of the UDM: the PCF instances that
serve established PDU sessions or PDN connections are preferred. -/
@[req "REQ-29513-8.2-023"]
def selectByAssistance (serving : List String) (candidates : List PcfProfile) :
    Option PcfProfile :=
  candidates.find? (fun p => serving.contains p.instanceId) <|> candidates.head?

theorem selectByAssistance_mem (serving : List String) (cs : List PcfProfile) (p : PcfProfile)
    (h : selectByAssistance serving cs = some p) : p ∈ cs := by
  unfold selectByAssistance at h
  cases hf : cs.find? (fun p => serving.contains p.instanceId) with
  | some q =>
    simp only [hf, Option.orElse_eq_orElse, Option.orElse_some, Option.some.injEq] at h
    exact h ▸ List.mem_of_find?_eq_some hf
  | none =>
    simp only [hf, Option.orElse_eq_orElse, Option.orElse_none] at h
    exact List.mem_of_head? h

/-! ## The end of the waiting period (clause 9.2) -/

/-- The ongoing transaction completes: the association is updated and the
incoming request is processed normally. -/
@[req "REQ-29513-9.2-015" "REQ-29513-9.2-016"]
theorem wait_completed_processes : Race.onWaitEnd .completed = .process := rfl

/-- The waiting period expires: the request is rejected. -/
@[req "REQ-29513-9.2-017"]
theorem wait_expired_rejects : Race.onWaitEnd .expired = .rejectPending := rfl

/-- After a collision the producer does not retry before it has answered the
consumer's retry, so both never retry at once. -/
@[req "REQ-29513-9.2-018"]
theorem retries_not_concurrent (limit : Nat) (p : Race.Rejected) (hp : p.sender = .producer)
    (h : p.answeredRetry = false) : Race.mayRetry limit true p = false :=
  Race.no_simultaneous_retry limit p hp h

/-- The only exception to the rules: a termination request is handled apart. -/
@[req "REQ-29513-9.2-019"]
theorem termination_is_apart : Race.handledApart .termination = true := rfl

end FiveGLean.TS29513
