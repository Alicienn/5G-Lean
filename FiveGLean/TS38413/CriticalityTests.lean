/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Criticality
import FiveGLean.TS38413.ApId

/-!
# Executable checks of the NGAP error handling

A small receiver that knows the procedures PDU Session Resource Setup (class 1,
no unsuccessful outcome message), UE Context Release Command... and Error
Indication, with a three-IE message definition, and runs every case of clause 10.
-/

namespace FiveGLean.TS38413.Tests

/-- IE 1 mandatory reject, IE 2 optional ignore, IE 3 conditional (condition
false) notify, IE 4 mandatory notify. -/
def specs : List IESpec :=
  [⟨1, .reject, .mandatory, true, true⟩, ⟨2, .ignore, .optional, true, true⟩,
   ⟨3, .notify, .conditional, false, true⟩, ⟨4, .notify, .mandatory, true, true⟩]

def rcv (suff : Bool := true) (peer : Bool := true) : Receiver where
  epOf c := EP.all.find? (·.code == c)
  spec _ _ := specs
  sufficient _ := suff
  peerKnown := peer

def msg (ep : EP) (k : MsgKind) (ies : List (Nat × Criticality)) : Rx :=
  .msg ⟨ep.code, ep.crit, k, ies.map fun (i, c) => ⟨i, c⟩⟩

def pol : Policy := {}

-- Class 1 with an unsuccessful outcome message: NG Setup.
-- Clean message.
#guard (rcv).receive pol (msg .ngSetup .initiating [(1, .reject), (4, .notify)]) == ⟨true, .none⟩
-- Unknown reject IE: unsuccessful outcome message, nothing executed.
#guard match (rcv).receive pol (msg .ngSetup .initiating [(1, .reject), (4, .notify), (9, .reject)]) with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorReject) d⟩ =>
      d.ies == [⟨.reject, 9, .notUnderstood⟩]
  | _ => false
-- Unknown notify IE: executed, reported in the response.
#guard match (rcv).receive pol (msg .ngSetup .initiating [(1, .reject), (4, .notify), (9, .notify)]) with
  | ⟨true, .inResponse d⟩ => d.ies == [⟨.notify, 9, .notUnderstood⟩]
  | _ => false
-- Unknown ignore IE: executed silently.
#guard (rcv).receive pol (msg .ngSetup .initiating [(1, .reject), (4, .notify), (9, .ignore)]) == ⟨true, .none⟩
-- Missing mandatory reject IE: unsuccessful outcome message with the missing IE.
#guard match (rcv).receive pol (msg .ngSetup .initiating [(4, .notify)]) with
  | ⟨false, .failureMsg _ d⟩ => d.ies == [⟨.reject, 1, .missing⟩]
  | _ => false
-- Missing mandatory notify IE: executed and reported.
#guard match (rcv).receive pol (msg .ngSetup .initiating [(1, .reject)]) with
  | ⟨true, .inResponse d⟩ => d.ies == [⟨.notify, 4, .missing⟩]
  | _ => false
-- Wrong order: falsely constructed message.
#guard match (rcv).receive pol (msg .ngSetup .initiating [(4, .notify), (1, .reject)]) with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorFalselyConstructedMessage) _⟩ => true
  | _ => false
-- Erroneously present conditional IE.
#guard match (rcv).receive pol (msg .ngSetup .initiating [(1, .reject), (3, .notify), (4, .notify)]) with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorFalselyConstructedMessage) _⟩ => true
  | _ => false
-- AMB-6001: wrong order and a not comprehended reject IE in the same message; both values of
-- `Policy.falselyConstructedFirst`.
def bothErr : Rx := msg .ngSetup .initiating [(4, .notify), (1, .reject), (9, .reject)]
#guard match (rcv).receive {} bothErr with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorFalselyConstructedMessage) d⟩ =>
      d.ies == [⟨.reject, 9, .notUnderstood⟩]
  | _ => false
#guard match (rcv).receive { falselyConstructedFirst := true } bothErr with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorFalselyConstructedMessage) d⟩ =>
      d.ies == [⟨.reject, 9, .notUnderstood⟩]
  | _ => false
#guard match (rcv).receive { falselyConstructedFirst := false } bothErr with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorReject) d⟩ =>
      d.ies == [⟨.reject, 9, .notUnderstood⟩]
  | _ => false
-- Without a not comprehended reject IE the cause is the same for both values.
#guard match (rcv).receive { falselyConstructedFirst := false }
    (msg .ngSetup .initiating [(4, .notify), (1, .reject)]) with
  | ⟨false, .failureMsg (.protocol .abstractSyntaxErrorFalselyConstructedMessage) _⟩ => true
  | _ => false
-- Insufficient information: Error Indication instead of the failure message.
#guard match (rcv (suff := false)).receive pol (msg .ngSetup .initiating [(1, .reject), (4, .notify), (9, .reject)]) with
  | ⟨false, .errorIndication _ d⟩ => d.procedureCode == some EP.ngSetup.code && d.triggeringMessage == some .initiating
  | _ => false
-- A procedure without unsuccessful outcome message: Error Indication.
#guard match (rcv).receive pol (msg .pduSessionResourceSetup .initiating [(1, .reject), (4, .notify), (9, .reject)]) with
  | ⟨false, .errorIndication (.protocol .abstractSyntaxErrorReject) _⟩ => true
  | _ => false
-- Class 2: ignored IE with notify keeps going and sends an Error Indication.
#guard match (rcv).receive pol (msg .downlinkNASTransport .initiating [(1, .reject), (4, .notify), (9, .notify)]) with
  | ⟨true, .errorIndication _ _⟩ => true
  | _ => false
-- A response with a reject IE: local error handling.
#guard (rcv).receive pol (msg .ngSetup .successful [(1, .reject), (4, .notify), (9, .reject)]) == ⟨false, .localError⟩
-- A response with a notify IE: continues and Error Indication.
#guard match (rcv).receive pol (msg .ngSetup .successful [(1, .reject), (4, .notify), (9, .notify)]) with
  | ⟨true, .errorIndication _ _⟩ => true
  | _ => false
-- Not comprehended procedure code (255 is unused): per criticality.
#guard match (rcv).receive pol (.msg ⟨255, .reject, .initiating, []⟩) with
  | ⟨false, .errorIndication _ d⟩ => d.procedureCriticality == some .reject
  | _ => false
#guard (rcv).receive pol (.msg ⟨255, .ignore, .initiating, []⟩) == ⟨false, .none⟩
-- Transfer syntax error: Error Indication, except inside an Error Indication.
#guard match (rcv).receive pol (.undecodable none) with
  | ⟨false, .errorIndication (.protocol .transferSyntaxError) _⟩ => true
  | _ => false
-- AMB-6003: the cause is a parameter; default "Transfer Syntax Error".
#guard match (rcv).receive { undecodableCause := .protocol .abstractSyntaxErrorFalselyConstructedMessage }
    (.undecodable none) with
  | ⟨false, .errorIndication (.protocol .abstractSyntaxErrorFalselyConstructedMessage) _⟩ => true
  | _ => false
#guard (rcv).receive { initiateEIOnTransferSyntax := false } (.undecodable none) == ⟨false, .none⟩
#guard (rcv).receive pol (.undecodable (some .errorIndication)) == ⟨false, .localError⟩
#guard (rcv).receive { undecodableCause := .protocol .semanticError } (.undecodable (some .errorIndication))
    == ⟨false, .localError⟩
-- Error in an Error Indication message, and an unknown peer: local error handling.
#guard (rcv).receive pol (msg .errorIndication .initiating [(9, .reject)]) == ⟨false, .localError⟩
#guard (rcv (peer := false)).receive pol (msg .ngSetup .initiating [(4, .notify)]) == ⟨false, .localError⟩
-- Logical errors.
#guard match logicalErrorVerdict (rcv) .ngSetup ⟨EP.ngSetup.code, .reject, .initiating, []⟩ (.protocol .semanticError) with
  | ⟨false, .failureMsg _ _⟩ => true
  | _ => false
#guard match logicalErrorVerdict (rcv) .pduSessionResourceSetup ⟨EP.pduSessionResourceSetup.code, .reject, .initiating, []⟩ (.protocol .semanticError) with
  | ⟨false, .errorIndication _ d⟩ => d.triggeringMessage == some .initiating
  | _ => false

-- AP ID rules.
def t0 : List Conn := [⟨some 7, some 11⟩, ⟨some 8, none⟩]
#guard (apReceive t0 9 (.protocol .unspecified) (.other 7 11 false)) == ⟨t0, none⟩
#guard (apReceive t0 9 (.protocol .unspecified) (.other 5 11 false)) == ⟨t0, some ([5, 11], .protocol .unspecified)⟩
#guard (apReceive t0 9 (.protocol .unspecified) (.other 7 12 false)).errorIndication == some ([7, 12], .protocol .unspecified)
#guard (apReceive t0 9 (.protocol .unspecified) (.other 7 12 true)).errorIndication == none
#guard (apReceive t0 9 (.protocol .unspecified) (.firstReturned 8 20)).table == [⟨some 7, some 11⟩, ⟨some 8, some 20⟩]
#guard (apReceive t0 9 (.protocol .unspecified) (.firstReturned 3 20)).errorIndication == some ([3, 20], .protocol .unspecified)
#guard (apReceive t0 9 (.protocol .unspecified) (.first 30)).table == t0 ++ [⟨some 9, some 30⟩]

-- AMB-6002: erroneous AP ID to release; both readings. `t0` has 7/11 and 8/none.
-- Known local AP ID with another remote AP ID: default releases the received remote AP ID only
-- (nothing is stored with remote 12), the other reading also releases the connection of 7.
#guard (apReceive t0 9 (.protocol .unspecified) (.other 7 12 false)).table == t0
#guard (apReceiveWith true t0 9 (.protocol .unspecified) (.other 7 12 false)).table == [⟨some 8, none⟩]
#guard (apReceive t0 9 (.protocol .unspecified) (.other 7 11 false)).table == t0
#guard (apReceiveWith true t0 9 (.protocol .unspecified) (.other 7 11 false)).table == t0
-- Remote AP ID of an existing connection received with an unknown local AP ID.
#guard (apReceive t0 9 (.protocol .unspecified) (.other 5 11 false)).table == [⟨some 7, some 11⟩, ⟨some 8, none⟩]
#guard (apReceiveWith true t0 9 (.protocol .unspecified) (.other 5 11 false)).table == [⟨some 8, none⟩]
-- The Error Indication is the same for both readings.
#guard (apReceiveWith true t0 9 (.protocol .unspecified) (.other 5 11 false)).errorIndication
    == (apReceive t0 9 (.protocol .unspecified) (.other 5 11 false)).errorIndication
#guard (apReceiveWith true t0 9 (.protocol .unspecified) (.other 7 12 true)).errorIndication == none

-- Case 2 of clause 10.3.1 (value outside the logical range): handled by the received criticality.
def rangedRx (c : Criticality) : RxMsg :=
  ⟨EP.ngSetup.code, EP.ngSetup.crit, .initiating, [⟨1, c⟩, ⟨4, .notify⟩]⟩
#guard iesVerdictRanged rcv pol .ngSetup (fun _ => false) (rangedRx .reject) == ⟨true, .none⟩
#guard !(iesVerdictRanged rcv pol .ngSetup (· == 1) (rangedRx .reject)).execute
#guard iesVerdictRanged rcv pol .ngSetup (· == 1) (rangedRx .ignore) == ⟨true, .none⟩

end FiveGLean.TS38413.Tests
