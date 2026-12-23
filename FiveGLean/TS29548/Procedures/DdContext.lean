/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clause 5.4: SDD_DDContext

Push and pull of data delivery contexts and the ACR event exchange.
-/

namespace FiveGLean.TS29548.Procs.DdContext

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs
open FiveGLean.TS29548.Procs
open FiveGLean.TS29122.Procs (Store)

/-- The DD contexts held by the SEALDD server. -/
def ddContexts : Collection := ⟨"sdd-ddc", "contexts", "DdContextPushReq", ""⟩

/-- Push a DD context with a `POST` of a `DdContextPushReq` to the collection. -/
@[req "REQ-29548-5.4.2.2.2-001"]
def contextPushRequest : HttpReq := createRequest ddContexts

/-- The context is stored and answered `200 OK` with the `DdContextResp`. -/
@[req "REQ-29548-5.4.2.2.2-002"]
def contextPush (s : Store String) (id ctx : String) : Store String × Answer String :=
  (s.put id ctx, { reply := ok200, body := some ctx })

/-- A failed push returns the error status and its details. -/
@[req "REQ-29548-5.4.2.2.2-003"]
def contextPushFailure := failure

/-- Pull a DD context with a `GET` of the collection, filtered by query parameters. -/
@[req "REQ-29548-5.4.2.3.2-001"]
def contextPullRequest (filters : List (String × String)) : HttpReq :=
  apiRequest .get "sdd-ddc" (withQuery "contexts" filters)

/-- `200 OK` with the `DdContextResp`; `404` when there is no such context. -/
@[req "REQ-29548-5.4.2.3.2-002"]
def contextPull (s : Store String) (id : String) : Answer String :=
  match s.get id with
  | some c => { reply := ok200, body := some c }
  | none => { reply := notFound }

/-- A failed pull returns the error status and its details. -/
@[req "REQ-29548-5.4.2.3.2-003"]
def contextPullFailure := failure

/-- A pushed context can be pulled. -/
theorem contextPull_push (s : Store String) (id ctx : String) :
    contextPull (contextPush s id ctx).1 id = { reply := ok200, body := some ctx } := by
  simp [contextPull, contextPush, Store.get_put]

/-- Inform on ACR events with a `POST` of an `InformACREvent` to the custom operation. -/
@[req "REQ-29548-5.4.2.4.2-001"]
def acrInformRequest : HttpReq :=
  apiRequest .post "sdd-ddc" "inform" (some "InformACREvent")

/-- The information is answered `204 No Content`. -/
@[req "REQ-29548-5.4.2.4.2-002"]
def acrInformAnswer : Reply := noContent

/-- A failed request returns the error status and its details. -/
@[req "REQ-29548-5.4.2.4.2-003"]
def acrInformFailure := failure

/-- An ACR event status is notified to `{notifUri}/inform-acr` with the URI given in the inform request. -/
@[req "REQ-29548-5.4.2.5.2-001"]
def acrNotify (notifUri : String) : HttpReq := notify (notifUri ++ "/inform-acr") "AcrEventNotif"

/-- The consumer acknowledges the notification with `204 No Content`. -/
@[req "REQ-29548-5.4.2.5.2-002"]
def acrNotifyAck : Reply := acknowledge

/-- A consumer that cannot process it returns the error status and its details. -/
@[req "REQ-29548-5.4.2.5.2-003"]
def acrNotifyFailure := failure

end FiveGLean.TS29548.Procs.DdContext
