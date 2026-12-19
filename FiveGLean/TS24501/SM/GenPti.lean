/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.SM.Core

/-!
# TS 24.501 clause 6.2.1: procedure transaction identity (PTI) handling

A transaction related procedure consists of more than one related message. The
sending entity chooses the PTI of every message it sends according to the role
of the message:

* a request message (or a command message that starts a procedure) carries a
  valid PTI, assigned by the entity that starts the transaction;
* a response message echoes the PTI of the request or command it answers;
* a command message sent as a result of a received request echoes the PTI of
  that request; a command that is not triggered by a request carries the value
  "no procedure transaction identity assigned".

The PTI is one octet of the 5GSM header (clause 9.6). The values 1 to 254 are
assigned, 0 is "no procedure transaction identity assigned" and 255 is reserved.

Theorems at the end of the file; scenarios of figures 6.2.1.1 to 6.2.1.4 are
checked by `#guard`.
-/

namespace FiveGLean.TS24501.SM.Gen

/-- A procedure transaction identity (one octet of the 5GSM header). -/
abbrev Pti := Nat

/-- "No procedure transaction identity assigned". -/
def noPti : Pti := 0

/-- A valid, assigned PTI: the values 1 to 254 (0 is "no procedure transaction identity
assigned", 255 is reserved). -/
def Pti.valid (p : Pti) : Bool := 1 ≤ p && p ≤ 254

/-- The role of a message in a transaction related procedure. -/
inductive PtiRole where
  /-- A request message sent by the entity that starts the transaction. -/
  | request
  /-- A response message (accept, reject, complete, ...). -/
  | response
  /-- A command message. -/
  | command
  deriving DecidableEq, Repr

/-- What the sender has received that the message is a result of: nothing (the message
starts a transaction, or a network-initiated command), a request message with its PTI, or a
command message with its PTI. -/
inductive PtiCause where
  | none
  | receivedRequest (pti : Pti)
  | receivedCommand (pti : Pti)
  deriving DecidableEq, Repr

/-- The PTI that the sending entity puts in a message (clause 6.2.1).
`assigned` is the PTI the sender allocated for a transaction it starts. A request carries
`assigned` (it shall be valid, see `Pti.valid`); a response echoes the PTI of the request or
command received; a command echoes the PTI of the request that triggered it and carries
"no procedure transaction identity assigned" otherwise. -/
@[req "REQ-24501-6.2.1-001" "REQ-24501-6.2.1-002" "REQ-24501-6.2.1-003" "REQ-24501-6.2.1-004"]
def ptiToSend (role : PtiRole) (assigned : Pti) (cause : PtiCause) : Pti :=
  match role, cause with
  | .request, _ => assigned
  | .response, .receivedRequest p => p
  | .response, .receivedCommand p => p
  | .response, .none => noPti
  | .command, .receivedRequest p => p
  | .command, _ => noPti

/-- The sender-side check of requirement 6.2.1-001: a request carries a valid PTI. -/
@[req "REQ-24501-6.2.1-001"]
def requestWellFormed (assigned : Pti) : Bool := Pti.valid assigned

/-- A response echoes the PTI of the request it answers. -/
@[req "REQ-24501-6.2.1-002"]
theorem response_echoes_request (a p : Pti) :
    ptiToSend .response a (.receivedRequest p) = p := rfl

/-- A response echoes the PTI of the command it answers. -/
@[req "REQ-24501-6.2.1-002"]
theorem response_echoes_command (a p : Pti) :
    ptiToSend .response a (.receivedCommand p) = p := rfl

/-- A command sent as a result of a request carries the PTI of that request. -/
@[req "REQ-24501-6.2.1-003"]
theorem command_echoes_request (a p : Pti) :
    ptiToSend .command a (.receivedRequest p) = p := rfl

/-- A command that is not a result of a request carries "no procedure transaction identity
assigned", whatever the sender had assigned. -/
@[req "REQ-24501-6.2.1-004"]
theorem command_unsolicited (a : Pti) : ptiToSend .command a .none = noPti := rfl

/-- A command sent while handling a command received (never a request) is also unsolicited. -/
@[req "REQ-24501-6.2.1-004"]
theorem command_after_command (a p : Pti) :
    ptiToSend .command a (.receivedCommand p) = noPti := rfl

/-- A request carries the assigned PTI, which is valid when the check passes. -/
@[req "REQ-24501-6.2.1-001"]
theorem request_valid (a : Pti) (c : PtiCause) (h : requestWellFormed a = true) :
    Pti.valid (ptiToSend .request a c) = true := h

/-- The PTI of a response or of a triggered command is the PTI of the message it follows, so
the whole transaction (request, triggered command, response) carries one PTI (figures 6.2.1.1
to 6.2.1.3). -/
@[req "REQ-24501-6.2.1-002" "REQ-24501-6.2.1-003"]
theorem transaction_single_pti (a : Pti) :
    let req := ptiToSend .request a .none
    let cmd := ptiToSend .command 0 (.receivedRequest req)
    let rsp := ptiToSend .response 0 (.receivedCommand cmd)
    cmd = a ∧ rsp = a := ⟨rfl, rfl⟩

/-- The PTI of a message never depends on the PTI the sender had assigned unless the message
is a request. -/
theorem non_request_ignores_assigned (r : PtiRole) (a b : Pti) (c : PtiCause) (h : r ≠ .request) :
    ptiToSend r a c = ptiToSend r b c := by
  cases r <;> cases c <;> simp_all [ptiToSend]

/-- A message that echoes a received PTI carries a valid PTI whenever the received one was
valid. -/
theorem echo_valid (r : PtiRole) (a p : Pti) (h : Pti.valid p = true) (hr : r ≠ .request) :
    Pti.valid (ptiToSend r a (.receivedRequest p)) = true := by
  cases r <;> simp_all [ptiToSend]

/-! ## Tests: the figures of clause 6.2.1 -/

-- Figure 6.2.1.1 and 6.2.1.2: UE-requested procedure, accepted or rejected.
#guard ptiToSend .request 5 .none = 5
#guard ptiToSend .response 0 (.receivedRequest 5) = 5
-- Figure 6.2.1.3: the request triggers a network-requested procedure with the same PTI.
#guard ptiToSend .command 0 (.receivedRequest 5) = 5
#guard ptiToSend .response 0 (.receivedCommand 5) = 5
-- Figure 6.2.1.4: network-requested procedure not triggered by a request.
#guard ptiToSend .command 7 .none = noPti
#guard Pti.valid 1 && Pti.valid 254
#guard !Pti.valid 0 && !Pti.valid 255
#guard requestWellFormed 42 && !requestWellFormed noPti

end FiveGLean.TS24501.SM.Gen
