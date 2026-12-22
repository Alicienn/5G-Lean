/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.MbsBroadcast
import FiveGLean.TS29518.MbsComm
import FiveGLean.TS29518.Aiot

/-!
# Tests of the TS 29.518 MBS and AIoT services (clauses 5.6 to 5.8)
-/

namespace FiveGLean.TS29518.MbsAiotTests

section Broadcast
open FiveGLean.TS29518.MbsBroadcast

private def req : CreateReq :=
  { sessionId := { tmgi := "tmgi-1" }, n2 := { kind := .setupOrModRequest },
    notifyUri := "https://mbsmf/notify", snssai := "1-000001", maxResponseTime := some 10 }

private def st1 : State :=
  match create {} 0 ["gnb1", "gnb2"] req with
  | .ok (s, _) => s
  | .error _ => {}

#guard st1.contexts.length == 1
-- A second context for the same session is refused.
#guard (match create st1 0 ["gnb1"] req with | .error f => f.status == 403 | .ok _ => false)
-- First success answers 201, not yet complete; the second one notifies completion.
private def r1 := ranResponse st1 0 "gnb1" true (some { kind := .setupOrModResponse })
#guard r1.2 == [.created 0 req.sessionId [{ ranId := some "gnb1", kind := .setupOrModResponse }] false]
#guard (match (ranResponse r1.1 0 "gnb2" true none).2 with
  | [.notify n] => n.operationStatus == some .complete
  | _ => false)
-- Expiry of the maximum response time reports incompletion once.
#guard (match (tick r1.1 10 0).2 with
  | [.notify n] => n.operationStatus == some .incomplete
  | _ => false)
#guard (tick (tick r1.1 10 0).1 11 0).2 == []
-- All serving NG-RANs release: the context disappears with releaseInd.
#guard (ranReleaseRequire ⟨true⟩ st1 0 ["gnb1", "gnb2"]).1.contexts == []
#guard (match (ranReleaseRequire ⟨true⟩ st1 0 ["gnb1"]).2 with
  | [.notify n] => n.operationEvents == [.ngRanEvent ["gnb1"]]
  | _ => false)
-- After an update, the first NG-RAN success answers the update, not a creation.
private def st2 : State :=
  match update st1 0 0 [] { n2 := some { kind := .setupOrModRequest } } with
  | .ok (s, _) => s
  | .error _ => {}
#guard (ranResponse st2 0 "gnb1" true none).2 == [.noContent]
#guard (match release st1 7 with | .error f => f.status == 404 | .ok _ => false)
#guard mbSmfAnswer (fun _ => true)
    { notifyUri := "u", sessionId := req.sessionId,
      n2MbsSmInfoList := [{ ranId := some "gnb1", kind := .transportRequest }] }
  == .ok [{ ranId := some "gnb1", kind := .transportResponse }]

end Broadcast

section Communication
open FiveGLean.TS29518.MbsComm

private def env : AmfEnv := { ranIdList := true, sharedDelivery := ["gnb9"] }
private def treq : TransferReq :=
  { sessionId := "tmgi-1", n2Info := "x", ranIds := ["gnb1", "gnb2"], notifyUri := some "u",
    correlationId := some "c1" }

#guard targets env treq == ["gnb1", "gnb2"]
#guard targets { env with ranIdList := false } treq == ["gnb9"]
#guard respond env treq [("gnb1", some "timeout")] == none
#guard respond env treq [("gnb1", some "timeout"), ("gnb2", none)]
  == some { failureList := [⟨"gnb1", "timeout"⟩] }
#guard (notify env treq [⟨"gnb1", "timeout"⟩]).bind (·.correlationId) == some "c1"
#guard notify env treq [] == none

end Communication

section Aiot
open FiveGLean.TS29518.Aiot

private def mreq : MessageReq := { messages := [.inventoryRequest "i"], notifyUri := "u" }

#guard (deliver {} none mreq).2.1.status == 204
#guard report (deliver {} none mreq).1 ["r"] == some ⟨"u", ["r"]⟩
#guard report {} ["r"] == none
#guard !notifyResponseOk { status := 500 }

end Aiot

end FiveGLean.TS29518.MbsAiotTests
