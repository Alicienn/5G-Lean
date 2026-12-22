/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Framework

/-!
# TS 29.500: handling of late requests (clause 6.11)

Sender timestamp and maximum response time. Times are milliseconds on an NTP synchronized
clock; the header syntax is that of clause 5.2.3.3.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-- The two timing headers of a request. -/
@[req "REQ-29500-6.11.2.2-001"]
structure RequestTiming where
  sentAt : Nat
  maxRspTime : Nat
  deriving DecidableEq, Repr

/-- Absolute time at which the request times out at the client. -/
def RequestTiming.deadline (t : RequestTiming) : Nat := t.sentAt + t.maxRspTime

/-- Clause 6.11.2.1: the procedure needs NTP synchronized peers, within a PLMN, or between
PLMNs if policy allows. -/
@[req "REQ-29500-6.11.1-001" "REQ-29500-6.11.2.1-001" "REQ-29500-6.11.2.1-002"]
def timingApplicable (synchronized samePlmn interPlmnAllowed : Bool) : Bool :=
  synchronized && (samePlmn || interPlmnAllowed)

/-- Clause 6.11.2.2: a retry carries a new sender timestamp and its own maximum time. -/
@[req "REQ-29500-6.11.2.2-002"]
def retryTiming (now maxRspTime : Nat) : RequestTiming := ⟨now, maxRspTime⟩

/-- Clause 6.11.2.2: a proxy forwards the headers unchanged, or restamps them keeping the
client's deadline. -/
@[req "REQ-29500-6.11.2.2-003"]
def forwardTiming (restamp : Bool) (now : Nat) (t : RequestTiming) : RequestTiming :=
  if restamp then ⟨now, t.deadline - now⟩ else t

theorem forwardTiming_deadline (r : Bool) (now : Nat) (t : RequestTiming)
    (h : now ≤ t.deadline) : (forwardTiming r now t).deadline = t.deadline := by
  unfold forwardTiming
  split
  · simp only [RequestTiming.deadline] at h ⊢; omega
  · rfl

/-- Clause 6.11.2.2: whether the request already timed out at the client. -/
@[req "REQ-29500-6.11.2.2-004" "REQ-29500-6.11.2.2-006"]
def timedOut (now : Nat) (t : RequestTiming) : Bool := decide (t.deadline < now)

/-- Clause 6.11.2.2: timing of the request towards an upstream service: a strictly smaller
maximum than the one received. -/
@[req "REQ-29500-6.11.2.2-005"]
def upstreamTiming (now margin : Nat) (t : RequestTiming) : Option RequestTiming :=
  let remaining := min (t.maxRspTime - (max margin 1)) (t.deadline - now)
  if remaining = 0 then none else some ⟨now, remaining⟩

theorem upstreamTiming_smaller (now m : Nat) (t u : RequestTiming)
    (h : upstreamTiming now m t = some u) : u.maxRspTime < t.maxRspTime := by
  unfold upstreamTiming at h
  simp only at h
  split at h
  · simp at h
  · cases h; dsimp; omega

/-- Server reaction to a late request. -/
inductive LateAction where
  | process
  | reject (status : Nat) (cause : String)
  | drop
  deriving DecidableEq, Repr

/-- Clause 6.11.2.2: per configuration, 504 `TIMED_OUT_REQUEST` or drop. -/
@[req "REQ-29500-6.11.2.2-007"]
def onRequest (now : Nat) (rejectLate drop : Bool) (t : RequestTiming) : LateAction :=
  if timedOut now t && rejectLate then
    if drop then .drop else .reject 504 "TIMED_OUT_REQUEST"
  else .process

/-- Clause 6.11.2.2: resources already created upstream should then be released. -/
@[req "REQ-29500-6.11.2.2-008"]
def resourcesToRelease (a : LateAction) (createdUpstream : List String) : List String :=
  match a with
  | .process => []
  | _ => createdUpstream

end FiveGLean.TS29500
