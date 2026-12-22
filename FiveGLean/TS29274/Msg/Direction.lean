/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Msg.GenDirection

/-!
# Consistency of the message directions of clause 7

A response travels back the way its request came: on each interface it goes
from a node the request is sent to toward a node that sends the request.
-/

namespace FiveGLean.TS29274.Msg

/-- Some request leg uses `i` from a node in `dst` to a node in `src`. -/
def hasReverse (req : List Leg) (i : String) (src dst : List String) : Bool :=
  req.any (fun q => q.interfaces.contains i && q.senders.any dst.contains &&
    q.receivers.any src.contains)

/-- Every response leg reverses a request leg, on every interface it names. -/
def answers (resp req : List Leg) : Bool :=
  resp.all (fun r => r.interfaces.all (fun i => hasReverse req i r.senders r.receivers))

/-- The legs of a message type. -/
def legsOf (msgType : Nat) : List Leg := (legsByType.lookup msgType).getD []

/-- The Create Session Response comes back on the interfaces of the request. -/
theorem createSession_answers :
    answers createSessionResponseLegs createSessionRequestLegs = true := by decide

end FiveGLean.TS29274.Msg
