/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: Namf_AIoT service (clause 5.8)

Computable model of `MessageDelivery` (5.8.2.2), by which the AIOTF asks the AMF
to send AIoT NGAP messages to NG-RAN, and of the `Notify` operation (5.8.2.3)
relaying NG-RAN reports back to the AIOTF.
-/

namespace FiveGLean.TS29518.Aiot

open FiveGLean.Spec FiveGLean.TS29500

/-- The AIoT NGAP procedures that can be requested. -/
@[req "REQ-29518-5.8.2.2-001"]
inductive AiotMessage where
  | inventoryRequest (payload : String)
  | commandRequest (payload : String)
  | sessionReleaseCommand (payload : String)
  deriving DecidableEq, Repr

/-- `AiotMessageReq`. -/
@[req "REQ-29518-5.8.2.2-003"]
structure MessageReq where
  messages : List AiotMessage
  notifyUri : String
  deriving DecidableEq, Repr

/-- Answer of an operation. -/
structure Response where
  status : Nat
  problem : Option ProblemDetails := none
  deriving DecidableEq, Repr

/-- State: the notification URI of the latest delivery. -/
structure State where
  notifyUri : Option String := none
  deriving DecidableEq, Repr

/-- Deliver the messages: "204 No Content" and forwarding to NG-RAN, or an error
with a `ProblemDetails` cause when delivery is impossible (`failure`). -/
@[req "REQ-29518-5.8.2.2-002" "REQ-29518-5.8.2.2-004" "REQ-29518-5.8.2.2-005"
  "REQ-29518-5.8.2.2-006"]
def deliver (st : State) (failure : Option (Nat × String)) (r : MessageReq) :
    State × Response × List AiotMessage :=
  match failure with
  | some (s, cause) => (st, { status := s, problem := some { status := some s, cause := some cause } }, [])
  | none => ({ notifyUri := some r.notifyUri }, { status := 204 }, r.messages)

theorem deliver_success (st : State) (r : MessageReq) :
    (deliver st none r).2.1.status = 204 ∧ (deliver st none r).2.2 = r.messages := by
  simp [deliver]

/-- `AiotInfoNotification` sent to the AIoT Notification URI. -/
structure Notification where
  uri : String
  messages : List String
  deriving DecidableEq, Repr

/-- Report data received from NG-RAN to the URI given at delivery time. -/
@[req "REQ-29518-5.8.2.3-001" "REQ-29518-5.8.2.3-002" "REQ-29518-5.8.2.3-003"]
def report (st : State) (ranMessages : List String) : Option Notification :=
  st.notifyUri.map (⟨·, ranMessages⟩)

theorem report_after_deliver (st : State) (r : MessageReq) (m : List String) :
    report (deliver st none r).1 m = some ⟨r.notifyUri, m⟩ := by
  simp [report, deliver]

/-- The AIOTF answers "204 No Content" or an error carrying a `ProblemDetails`
with a cause. -/
@[req "REQ-29518-5.8.2.3-004" "REQ-29518-5.8.2.3-005" "REQ-29518-5.8.2.3-006"]
def notifyResponseOk (r : Response) : Bool :=
  if r.status == 204 then r.problem.isNone
  else if r.status == 307 || r.status == 308 then true
  else isErrorStatusCode r.status && (r.problem.bind (·.cause)).isSome

end FiveGLean.TS29518.Aiot
