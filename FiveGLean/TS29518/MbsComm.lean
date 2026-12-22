/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: Namf_MBSCommunication service (clause 5.7)

Computable model of `N2MessageTransfer` (5.7.2.2), by which the MB-SMF sends an
MBS related N2 message to the NG-RAN nodes of a multicast MBS session, and of the
failure `Notify` (5.7.2.3).
-/

namespace FiveGLean.TS29518.MbsComm

open FiveGLean.Spec FiveGLean.TS29500

abbrev RanId := String

/-- `MbsN2MessageTransferReqData`. -/
@[req "REQ-29518-5.7.2.2-003" "REQ-29518-5.7.2.2-004" "REQ-29518-5.7.2.2-005"
  "REQ-29518-5.7.2.2-006"]
structure TransferReq where
  /-- MBS Session ID (TMGI, plus NID in an SNPN). -/
  sessionId : String
  n2Info : String
  areaSessionId : Option Nat := none
  ranIds : List RanId := []
  notifyUri : Option String := none
  correlationId : Option String := none
  deriving DecidableEq, Repr

/-- Failure of an MBS related N2 procedure with one NG-RAN node. -/
structure RanFailure where
  ran : RanId
  cause : String
  deriving DecidableEq, Repr

/-- AMF context for a transfer. -/
structure AmfEnv where
  /-- Whether the AMF supports the `RAN-ID-LIST` feature. -/
  ranIdList : Bool
  /-- NG-RAN nodes with shared delivery established, as stored by the AMF. -/
  sharedDelivery : List RanId
  deriving DecidableEq, Repr

/-- NG-RAN nodes the message is distributed to. -/
@[req "REQ-29518-5.7.2.2-007" "REQ-29518-5.7.2.2-010"]
def targets (env : AmfEnv) (r : TransferReq) : List RanId :=
  if env.ranIdList && !r.ranIds.isEmpty then r.ranIds else env.sharedDelivery

theorem targets_listed (env : AmfEnv) (r : TransferReq) (h : env.ranIdList = true)
    (hr : r.ranIds ≠ []) : targets env r = r.ranIds := by
  cases hl : r.ranIds with
  | nil => exact absurd hl hr
  | cons a l => simp [targets, h, hl]

/-- "200 OK" with `MbsN2MessageTransferRspData`. -/
structure TransferRsp where
  failureList : List RanFailure := []
  deriving DecidableEq, Repr

/-- Whether failures are to be reported to the consumer. -/
@[req "REQ-29518-5.7.2.2-008" "REQ-29518-5.7.2.2-013"]
def reportsFailures (env : AmfEnv) (r : TransferReq) : Bool :=
  env.ranIdList && !r.ranIds.isEmpty && r.notifyUri.isSome

/-- Answer sent as soon as one NG-RAN accepted the message; `answers` lists the
results received so far (`none` for success). No success, no answer yet. -/
@[req "REQ-29518-5.7.2.2-001" "REQ-29518-5.7.2.2-002" "REQ-29518-5.7.2.2-011"
  "REQ-29518-5.7.2.2-012"]
def respond (env : AmfEnv) (r : TransferReq) (answers : List (RanId × Option String)) :
    Option TransferRsp :=
  if answers.any (·.2.isNone) then
    some { failureList :=
      if reportsFailures env r then answers.filterMap fun a => a.2.map (⟨a.1, ·⟩) else [] }
  else none

/-- Content of the failure `Notify`. -/
@[req "REQ-29518-5.7.2.3-004" "REQ-29518-5.7.2.3-005" "REQ-29518-5.7.2.3-006"
  "REQ-29518-5.7.2.3-007"]
structure FailureNotify where
  uri : String
  sessionId : String
  areaSessionId : Option Nat
  failures : List RanFailure
  correlationId : Option String
  deriving DecidableEq, Repr

/-- The `Notify` for failures learnt after the response, towards the
notification URI, echoing the correlation ID. -/
@[req "REQ-29518-5.7.2.3-001" "REQ-29518-5.7.2.3-002" "REQ-29518-5.7.2.3-003"
  "REQ-29518-5.7.2.3-008"]
def notify (env : AmfEnv) (r : TransferReq) (failures : List RanFailure) :
    Option FailureNotify :=
  match r.notifyUri with
  | some u =>
    if env.ranIdList && !r.ranIds.isEmpty && !failures.isEmpty then
      some ⟨u, r.sessionId, r.areaSessionId, failures, r.correlationId⟩
    else none
  | none => none

/-- A notification always carries at least one failure. -/
theorem notify_failures_ne_nil {env r f n} (h : notify env r f = some n) :
    n.failures ≠ [] := by
  unfold notify at h
  split at h
  · split at h
    · rename_i hc
      injection h with h
      subst h
      intro he
      simp only at he
      simp [he] at hc
    · cases h
  · cases h

/-- The optional notification correlation ID is echoed unchanged. -/
@[req "REQ-29518-5.7.2.2-009"]
theorem notify_correlation {env r f n} (h : notify env r f = some n) :
    n.correlationId = r.correlationId := by
  unfold notify at h
  split at h
  · split at h
    · injection h with h
      subst h
      rfl
    · cases h
  · cases h

/-- Status of the consumer's answer to a `Notify`. -/
@[req "REQ-29518-5.7.2.3-009"]
def notifySuccess : Nat := 204

/-- Failure or redirection answers of both operations. -/
@[req "REQ-29518-5.7.2.2-014" "REQ-29518-5.7.2.2-015" "REQ-29518-5.7.2.3-010"
  "REQ-29518-5.7.2.3-011"]
def failureStatusOk (status : Nat) : Bool :=
  status == 307 || status == 308 || isErrorStatusCode status

end FiveGLean.TS29518.MbsComm
