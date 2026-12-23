/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.Basic

/-!
# NGAP error handling (TS 38.413 clause 10)

A generic model of what a node does with a received NGAP message that has a
transfer syntax error, an abstract syntax error (not comprehended IEs, missing
IEs, wrong order, erroneously present conditional IEs) or a logical error.

The model is a pure function from the received message (its procedure code, the
criticality sent with each IE, the order of the IEs) and from the receiver's
knowledge (which procedures and IEs it comprehends, the definition of each
message in the specification version it uses) to a `Verdict`: does the
receiver execute the procedure with the IEs it understands, and how does it
report the problem (response message, unsuccessful outcome message, Error
Indication, or local error handling).

Implementation-dependent points are parameters, never fixed arbitrarily:
* `Receiver.sufficient`: whether the information of the received message is
  sufficient to build the message that reports the outcome (clauses 10.3.4.2,
  10.3.5, 10.3.6);
* `Receiver.peerKnown`: whether the receiver of the report can be determined
  (clause 10.5);
* `Policy.falselyConstructedFirst`: which cause value is returned when a
  message has both a not comprehended "reject" IE and a structural error
  (the specification does not order the two; see `ambiguities.md`, AMB-6001);
* `Policy.undecodableCause`: the "appropriate cause value" of the Error Indication
  for a transfer syntax error or an undecodable Type of Message (AMB-6003).
-/

namespace FiveGLean.RanAp.Crit

open FiveGLean.TS38413 FiveGLean.Spec

/-! ## Receiver knowledge and received messages -/

/-- Definition of one IE position in a message, in the specification version
used by the receiver. -/
structure IESpec where
  id : Nat
  crit : Criticality
  presence : Presence
  /-- Truth of the condition of a conditional IE for the received message.
  Ignored unless `presence = .conditional`. -/
  condHolds : Bool := true
  /-- An IE that is not supported is not comprehended (clause 10.3.2). -/
  supported : Bool := true
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An IE (or IE group) of a received message: its identifier and the
criticality the originator sent with it. -/
structure RxIE where
  id : Nat
  crit : Criticality
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A received, successfully decoded NGAP-PDU. -/
structure RxMsg where
  procCode : Nat
  /-- Criticality received with the procedure code. -/
  procCrit : Criticality
  kind : MsgKind
  ies : List RxIE
  deriving DecidableEq, Repr, Inhabited, BEq

/-- What the error handling needs to know of a procedure of an application
protocol: its class (clause 3.1), whether it has an unsuccessful outcome message,
and whether it is the Error Indication procedure. -/
class ProcInfo (ε : Type) where
  cls : ε → EPClass
  hasFailure : ε → Bool
  isErrorIndication : ε → Bool

/-- What a receiving node knows and can do. `ε` is the type of the elementary
procedures of the application protocol. -/
structure Receiver (ε : Type) where
  /-- The comprehended elementary procedures: `none` for a procedure code that
  is not supported (clause 10.3.2). -/
  epOf : Nat → Option ε
  /-- The definition of each message, IEs in the order of the specification. -/
  spec : ε → MsgKind → List IESpec
  /-- Whether the received message gives enough information to build the
  message that reports the outcome (response or unsuccessful outcome). -/
  sufficient : RxMsg → Bool
  /-- Whether the node to which a report would be sent is known (clause 10.5). -/
  peerKnown : Bool := true

variable {ε : Type} [ProcInfo ε]

/-- Free choices of the error handling that the specification leaves open. -/
structure Policy where
  /-- With both a "reject" abstract syntax error and a structural error
  (clause 10.3.6), return the "falsely constructed message" cause. -/
  falselyConstructedFirst : Bool := true
  /-- Clause 10.2 says the receiver "should" initiate an Error Indication for a
  transfer syntax error: `false` models a receiver that does not. -/
  initiateEIOnTransferSyntax : Bool := true
  /-- The cause of the Error Indication for a transfer syntax error or an undecodable
  Type of Message. The default is the cause of clause 10.2, "Transfer Syntax Error";
  any other cause is the other reading of "appropriate cause value" (clause
  10.3.4.1A). -/
  undecodableCause : Cause := .protocol .transferSyntaxError
  deriving DecidableEq, Repr, Inhabited

/-! ## Reactions of the receiver -/

/-- The IE is comprehended when the receiver's definition of the message
contains it and the receiver supports it. -/
def comprehends (specs : List IESpec) (id : Nat) : Bool :=
  specs.any fun s => s.id == id && s.supported

/-- The fate of one received IE or IE group (clauses 10.3.2 and 10.3.4.2). -/
inductive IEReaction where
  | accepted
  | rejected
  | notified
  | ignored
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The reaction to a received IE: a comprehended IE is processed, a not
comprehended IE is treated according to its own criticality. -/
def reactionOf (specs : List IESpec) (ie : RxIE) : IEReaction :=
  if comprehends specs ie.id then .accepted
  else match ie.crit with
    | .reject => .rejected
    | .notify => .notified
    | .ignore => .ignored

/-- The IEs of the message that are reported as not understood. -/
def notUnderstood (specs : List IESpec) (ies : List RxIE) : List IEDiag :=
  ies.filterMap fun ie =>
    match reactionOf specs ie with
    | .rejected => some ⟨.reject, ie.id, .notUnderstood⟩
    | .notified => some ⟨.notify, ie.id, .notUnderstood⟩
    | _ => none

/-- An IE position that must be present: mandatory, or conditional with a true
condition (clause 10.3.3), and supported. -/
def requiredSpec (s : IESpec) : Bool :=
  s.supported && (s.presence == .mandatory || (s.presence == .conditional && s.condHolds))

/-- The missing IEs with their specified criticality (clause 10.3.5). Only
"reject" and "notify" are reported; a missing "ignore" IE is silently skipped. -/
def missingIEs (specs : List IESpec) (ies : List RxIE) : List IEDiag :=
  specs.filterMap fun s =>
    if requiredSpec s && !(ies.any fun ie => ie.id == s.id) then
      match s.crit with
      | .reject => some ⟨.reject, s.id, .missing⟩
      | .notify => some ⟨.notify, s.id, .missing⟩
      | .ignore => none
    else none

/-- Position of an IE in the definition of the message. -/
def specIndex (specs : List IESpec) (id : Nat) : Option Nat :=
  (specs.map IESpec.id).idxOf? id

/-- Strictly increasing list of naturals. -/
def strictlyIncreasing : List Nat → Bool
  | a :: b :: rest => decide (a < b) && strictlyIncreasing (b :: rest)
  | _ => true

/-- Order and multiplicity check of clause 10.3.6: the IEs specified in the
receiver's version must appear in the order of the definition, each at most
once. IEs that the version does not specify are not considered; an IE that it
specifies but the receiver does not support still is. -/
def orderedOk (specs : List IESpec) (ies : List RxIE) : Bool :=
  strictlyIncreasing (ies.filterMap fun ie => specIndex specs ie.id)

/-- A conditional IE is present although its condition is false (clause 10.3.3). -/
def erroneouslyPresent (specs : List IESpec) (ies : List RxIE) : Bool :=
  specs.any fun s =>
    s.supported && s.presence == .conditional && !s.condHolds &&
      ies.any fun ie => ie.id == s.id

/-- Cases 4 and 5 of clause 10.2: wrong order, too many occurrences, or an
erroneously present conditional IE. -/
def structuralError (specs : List IESpec) (ies : List RxIE) : Bool :=
  !orderedOk specs ies || erroneouslyPresent specs ies

/-! ## Verdicts -/

/-- How a problem is reported to the peer or handled locally. -/
inductive Report where
  /-- Nothing to report. -/
  | none
  /-- Reported in the response message of the procedure (successful outcome). -/
  | inResponse (d : CritDiag)
  /-- Reported in the message used for the unsuccessful outcome. -/
  | failureMsg (cause : Cause) (d : CritDiag)
  /-- An Error Indication procedure is initiated. -/
  | errorIndication (cause : Cause) (d : CritDiag)
  /-- Local error handling; nothing is sent. -/
  | localError
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The decision of the receiver for one received message. -/
structure Verdict where
  /-- Whether the procedure continues with the IEs that were understood. -/
  execute : Bool
  report : Report
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The criticality diagnostics of a report made with an Error Indication
(procedure code, triggering message and procedure criticality included,
clauses 10.3.4.1, 10.3.4.2 and 10.3.5). -/
def eiDiag (m : RxMsg) (ies : List IEDiag) : CritDiag :=
  ⟨some m.procCode, some m.kind, some m.procCrit, ies⟩

/-- The criticality diagnostics of a report made in a response message: only
the IE items are mandatory. -/
def respDiag (ies : List IEDiag) : CritDiag := ⟨none, none, none, ies⟩

/-- Handling of a procedure code that is not comprehended (clause 10.3.4.1). -/
def procCodeVerdict (m : RxMsg) : Verdict :=
  match m.procCrit with
  | .reject =>
      ⟨false, .errorIndication (.protocol .abstractSyntaxErrorReject) (eiDiag m [])⟩
  | .notify =>
      ⟨false, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify) (eiDiag m [])⟩
  | .ignore => ⟨false, .none⟩

/-- Reports the termination of a received initiating message: with the
unsuccessful outcome message when the procedure has one and the information is
sufficient, otherwise with an Error Indication (clauses 10.3.4.2, 10.3.5, 10.3.6). -/
def terminate (r : Receiver ε) (ep : ε) (m : RxMsg) (cause : Cause)
    (ies : List IEDiag) : Verdict :=
  if ProcInfo.hasFailure ep && r.sufficient m then ⟨false, .failureMsg cause (respDiag ies)⟩
  else ⟨false, .errorIndication cause (eiDiag m ies)⟩

/-- Reports ignored IEs while the procedure continues. A procedure with a
response message reports in it when the information is sufficient; otherwise
the procedure is terminated with an Error Indication. A procedure without a
response message continues and reports with an Error Indication. -/
def notifyOnly (r : Receiver ε) (ep : ε) (m : RxMsg) (ies : List IEDiag) : Verdict :=
  match ProcInfo.cls ep with
  | .class1 =>
      if r.sufficient m then ⟨true, .inResponse (respDiag ies)⟩
      else ⟨false, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify)
        (eiDiag m ies)⟩
  | .class2 =>
      ⟨true, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify) (eiDiag m ies)⟩

/-- All reportable abstract syntax errors of a message, not comprehended IEs
first, then missing IEs. -/
def diagsOf (specs : List IESpec) (ies : List RxIE) : List IEDiag :=
  notUnderstood specs ies ++ missingIEs specs ies

/-- Whether one of the diagnostics asks for rejection. -/
def hasReject (ds : List IEDiag) : Bool := ds.any fun d => d.iECriticality == .reject

/-- Handling of a message of a comprehended procedure
(clauses 10.3.4.2, 10.3.5 and 10.3.6). -/
def iesVerdict (r : Receiver ε) (pol : Policy) (ep : ε) (m : RxMsg) : Verdict :=
  let specs := r.spec ep m.kind
  let ds := diagsOf specs m.ies
  let structural := structuralError specs m.ies
  let rej := hasReject ds
  match m.kind with
  | .initiating =>
      if structural && (pol.falselyConstructedFirst || !rej) then
        terminate r ep m (.protocol .abstractSyntaxErrorFalselyConstructedMessage) ds
      else if rej then terminate r ep m (.protocol .abstractSyntaxErrorReject) ds
      else if structural then
        terminate r ep m (.protocol .abstractSyntaxErrorFalselyConstructedMessage) ds
      else if ds.isEmpty then ⟨true, .none⟩
      else notifyOnly r ep m ds
  | .successful | .unsuccessful =>
      if structural || rej then ⟨false, .localError⟩
      else if ds.isEmpty then ⟨true, .none⟩
      else ⟨true, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify) (eiDiag m ds)⟩

/-! ## Reception -/

/-- What a node gets from its lower layer for one NGAP-PDU. -/
inductive Rx (ε : Type) where
  /-- The PDU cannot be decoded (transfer syntax error, clause 10.2). `ep` is the
  procedure when it was recognised (it matters only for the Error Indication
  message). -/
  | undecodable (ep : Option ε)
  /-- The type of message cannot be decoded (clause 10.3.4.1A). -/
  | unknownType (ep : Option ε)
  | msg (m : RxMsg)
  deriving Repr, Inhabited

/-- The report is sent to the peer. -/
def Report.isSent : Report → Bool
  | .inResponse _ | .failureMsg _ _ | .errorIndication _ _ => true
  | _ => false

/-- Precedence rules of clause 10.5, applied to a verdict computed from the
other clauses: an error in an Error Indication message never triggers an Error
Indication (local error handling instead, without changing whether the message
is acted on), and a report whose receiver cannot be determined terminates the
procedure with local error handling. -/
def applyPrecedence (r : Receiver ε) (isEI : Bool) (v : Verdict) : Verdict :=
  if v.report = .none then v
  else if isEI then ⟨v.execute, .localError⟩
  else if v.report.isSent && !r.peerKnown then ⟨false, .localError⟩
  else v

/-- Transfer syntax error (clause 10.2): an Error Indication with a cause of the
transfer syntax group, when the node follows the "should" of the clause. -/
def undecodableVerdict (pol : Policy) : Verdict :=
  ⟨false, if pol.initiateEIOnTransferSyntax then
    .errorIndication pol.undecodableCause ⟨none, none, none, []⟩ else .none⟩

/-- Undecodable type of message (clause 10.3.4.1A): an Error Indication is
always initiated. -/
def unknownTypeVerdict (pol : Policy) : Verdict :=
  ⟨false, .errorIndication pol.undecodableCause ⟨none, none, none, []⟩⟩

/-- The complete reaction of a receiver to one NGAP-PDU (clause 10). -/
def Receiver.receive (r : Receiver ε) (pol : Policy) : Rx ε → Verdict
  | .undecodable ep =>
      applyPrecedence r (ep.any ProcInfo.isErrorIndication) (undecodableVerdict pol)
  | .unknownType ep =>
      applyPrecedence r (ep.any ProcInfo.isErrorIndication) (unknownTypeVerdict pol)
  | .msg m =>
      match r.epOf m.procCode with
      | none => applyPrecedence r false (procCodeVerdict m)
      | some ep =>
          applyPrecedence r (ProcInfo.isErrorIndication ep) (iesVerdict r pol ep m)

/-! ## Logical errors (clause 10.4) -/

/-- Reaction to a logical error found in a comprehended message: it depends on
the class of the procedure and on the kind of message, never on the criticality
of the IEs holding the erroneous values. `cause` is the appropriate cause
value, typically "semantic error" or "message not compatible with receiver
state". -/
def logicalErrorVerdict (r : Receiver ε) (ep : ε) (m : RxMsg) (cause : Cause) : Verdict :=
  let v : Verdict :=
    match ProcInfo.cls ep, m.kind with
    | .class1, .initiating =>
        if ProcInfo.hasFailure ep then ⟨false, .failureMsg cause (respDiag [])⟩
        else ⟨false, .errorIndication cause (eiDiag m [])⟩
    | .class1, _ => ⟨false, .localError⟩
    | .class2, _ => ⟨false, .errorIndication cause (eiDiag m [])⟩
  applyPrecedence r (ProcInfo.isErrorIndication ep) v

/-! ## Properties -/

/-- Every received IE gets exactly one reaction (clause 10.3.2). -/
theorem reaction_total (specs : List IESpec) (ies : List RxIE) :
    (ies.map (reactionOf specs)).length = ies.length := by
  simp

/-- An IE is accepted exactly when it is comprehended. -/
theorem reaction_accepted_iff (specs : List IESpec) (ie : RxIE) :
    reactionOf specs ie = .accepted ↔ comprehends specs ie.id = true := by
  unfold reactionOf
  cases h : comprehends specs ie.id <;> cases hc : ie.crit <;> simp

/-- Without any abstract syntax error, a message is executed and nothing is
reported. -/
theorem iesVerdict_clean (r : Receiver ε) (pol : Policy) (ep : ε) (m : RxMsg)
    (hd : diagsOf (r.spec ep m.kind) m.ies = [])
    (hs : structuralError (r.spec ep m.kind) m.ies = false) :
    iesVerdict r pol ep m = ⟨true, .none⟩ := by
  unfold iesVerdict
  simp only [hd, hs, hasReject, List.any_nil]
  cases m.kind <;> simp

/-- A message that initiates a procedure is not executed whenever a "reject"
diagnostic exists. -/
theorem iesVerdict_reject_not_executed (r : Receiver ε) (pol : Policy) (ep : ε) (m : RxMsg)
    (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true) :
    (iesVerdict r pol ep m).execute = false := by
  unfold iesVerdict
  simp only [hk]
  unfold terminate
  split <;> simp_all <;> split <;> simp_all

/-- Clause 10.5, third bullet: terminating a procedure reports the cause of the
terminating error, not the one of an ignored error. -/
theorem terminate_cause (r : Receiver ε) (ep : ε) (m : RxMsg) (c : Cause)
    (ies : List IEDiag) :
    (∃ d, (terminate r ep m c ies).report = .failureMsg c d) ∨
      (∃ d, (terminate r ep m c ies).report = .errorIndication c d) := by
  unfold terminate
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

omit [ProcInfo ε] in
/-- An error in an Error Indication message never triggers an Error Indication
(clause 10.5): the report is the local error handling or nothing. -/
theorem ei_never_answers_ei (r : Receiver ε) (v : Verdict) :
    (applyPrecedence r true v).report = .none ∨
      (applyPrecedence r true v).report = .localError := by
  unfold applyPrecedence
  split
  · rename_i h
    exact Or.inl h
  · simp

end FiveGLean.RanAp.Crit
