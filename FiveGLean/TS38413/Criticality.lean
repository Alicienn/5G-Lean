/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.Procedure
import FiveGLean.TS38413.ApId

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
  (the specification does not order the two; see `ambiguities.md`).
-/

namespace FiveGLean.TS38413

open FiveGLean.Spec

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

/-- What a receiving node knows and can do. -/
structure Receiver where
  /-- The comprehended elementary procedures: `none` for a procedure code that
  is not supported (clause 10.3.2). -/
  epOf : Nat → Option EP
  /-- The definition of each message, IEs in the order of the specification. -/
  spec : EP → MsgKind → List IESpec
  /-- Whether the received message gives enough information to build the
  message that reports the outcome (response or unsuccessful outcome). -/
  sufficient : RxMsg → Bool
  /-- Whether the node to which a report would be sent is known (clause 10.5). -/
  peerKnown : Bool := true

/-- Free choices of the error handling that the specification leaves open. -/
structure Policy where
  /-- With both a "reject" abstract syntax error and a structural error
  (clause 10.3.6), return the "falsely constructed message" cause. -/
  falselyConstructedFirst : Bool := true
  /-- Clause 10.2 says the receiver "should" initiate an Error Indication for a
  transfer syntax error: `false` models a receiver that does not. -/
  initiateEIOnTransferSyntax : Bool := true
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
@[req "REQ-38413-10.3.2-001" "REQ-38413-10.3.2-002" "REQ-38413-10.3.2-003"
  "REQ-38413-10.3.1-003"]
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
@[req "REQ-38413-10.3.5-001" "REQ-38413-10.3.1-001"]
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

/-- Order and multiplicity check of clause 10.3.6: the comprehended IEs must
appear in the order of the definition, each at most once. Only the IEs of the
receiver's version are considered. -/
@[req "REQ-38413-10.3.6-007"]
def orderedOk (specs : List IESpec) (ies : List RxIE) : Bool :=
  strictlyIncreasing
    (ies.filterMap fun ie => if comprehends specs ie.id then specIndex specs ie.id else none)

/-- A conditional IE is present although its condition is false (clause 10.3.3). -/
@[req "REQ-38413-10.3.1-002"]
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
@[req "REQ-38413-10.3.4.1-001" "REQ-38413-10.3.4.1-002" "REQ-38413-10.3.4.1-003"
  "REQ-38413-10.3.4.1-004" "REQ-38413-10.3.4.1-005" "REQ-38413-10.3.2-004"]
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
def terminate (r : Receiver) (ep : EP) (m : RxMsg) (cause : Cause)
    (ies : List IEDiag) : Verdict :=
  if ep.hasFailure && r.sufficient m then ⟨false, .failureMsg cause (respDiag ies)⟩
  else ⟨false, .errorIndication cause (eiDiag m ies)⟩

/-- Reports ignored IEs while the procedure continues. A procedure with a
response message reports in it when the information is sufficient; otherwise
the procedure is terminated with an Error Indication. A procedure without a
response message continues and reports with an Error Indication. -/
def notifyOnly (r : Receiver) (ep : EP) (m : RxMsg) (ies : List IEDiag) : Verdict :=
  match ep.cls with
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
@[req "REQ-38413-10.3.4.2-001" "REQ-38413-10.3.4.2-002" "REQ-38413-10.3.4.2-003"
  "REQ-38413-10.3.4.2-004" "REQ-38413-10.3.4.2-005" "REQ-38413-10.3.4.2-006"
  "REQ-38413-10.3.4.2-007" "REQ-38413-10.3.4.2-008" "REQ-38413-10.3.4.2-009"
  "REQ-38413-10.3.4.2-010" "REQ-38413-10.3.4.2-011" "REQ-38413-10.3.4.2-012"
  "REQ-38413-10.3.4.2-013" "REQ-38413-10.3.4.2-014"
  "REQ-38413-10.3.5-002" "REQ-38413-10.3.5-003" "REQ-38413-10.3.5-004"
  "REQ-38413-10.3.5-005" "REQ-38413-10.3.5-006" "REQ-38413-10.3.5-007"
  "REQ-38413-10.3.5-008" "REQ-38413-10.3.5-009" "REQ-38413-10.3.5-010"
  "REQ-38413-10.3.5-011" "REQ-38413-10.3.5-012" "REQ-38413-10.3.5-013"
  "REQ-38413-10.3.5-014"
  "REQ-38413-10.3.6-001" "REQ-38413-10.3.6-002" "REQ-38413-10.3.6-003"
  "REQ-38413-10.3.6-004" "REQ-38413-10.3.6-005" "REQ-38413-10.3.6-006"
  "REQ-38413-10.5-004"]
def iesVerdict (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg) : Verdict :=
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
inductive Rx where
  /-- The PDU cannot be decoded (transfer syntax error, clause 10.2), or its
  type of message cannot be decoded (clause 10.3.4.1A). `ep` is the procedure
  when it was recognised (it matters only for the Error Indication message). -/
  | undecodable (ep : Option EP)
  | msg (m : RxMsg)
  deriving Repr, Inhabited

/-- The report is sent to the peer. -/
def Report.isSent : Report → Bool
  | .inResponse _ | .failureMsg _ _ | .errorIndication _ _ => true
  | _ => false

/-- Precedence rules of clause 10.5, applied to a verdict computed from the
other clauses: an error in an Error Indication message never triggers an Error
Indication (local error handling instead), and a report whose receiver cannot be
determined becomes local error handling. -/
@[req "REQ-38413-10.5-001" "REQ-38413-10.5-002" "REQ-38413-10.5-003"]
def applyPrecedence (r : Receiver) (isEI : Bool) (v : Verdict) : Verdict :=
  if v.report = .none then v
  else if isEI then ⟨false, .localError⟩
  else if v.report.isSent && !r.peerKnown then ⟨false, .localError⟩
  else v

/-- Transfer syntax error (clause 10.2) and undecodable type of message
(clause 10.3.4.1A): an Error Indication with a cause of the transfer syntax
group. -/
@[req "REQ-38413-10.2-001" "REQ-38413-10.3.4.1A-001"]
def undecodableVerdict (pol : Policy) : Verdict :=
  ⟨false, if pol.initiateEIOnTransferSyntax then
    .errorIndication (.protocol .transferSyntaxError) ⟨none, none, none, []⟩ else .none⟩

/-- The complete reaction of a receiver to one NGAP-PDU (clause 10). -/
def Receiver.receive (r : Receiver) (pol : Policy) : Rx → Verdict
  | .undecodable ep =>
      applyPrecedence r (ep == some .errorIndication) (undecodableVerdict pol)
  | .msg m =>
      match r.epOf m.procCode with
      | none => applyPrecedence r false (procCodeVerdict m)
      | some ep =>
          applyPrecedence r (ep == .errorIndication) (iesVerdict r pol ep m)

/-- Reception of a UE-associated message (clauses 10.5 and 10.6): an AP ID error
takes precedence over every other error handling. When the AP ID check raises an
Error Indication, the message is not executed and the Error Indication carries
the received AP IDs' cause; otherwise the usual handling applies. -/
@[req "REQ-38413-10.5-005"]
def Receiver.receiveUe (r : Receiver) (pol : Policy) (tbl : List Conn) (fresh : Nat)
    (apCause : Cause) (ap : ApMsg) (rx : Rx) : ApResult × Verdict :=
  let a := apReceive tbl fresh apCause ap
  match a.errorIndication with
  | some (_, c) => (a, ⟨false, .errorIndication c ⟨none, none, none, []⟩⟩)
  | none => (a, r.receive pol rx)

/-! ## Logical errors (clause 10.4) -/

/-- Reaction to a logical error found in a comprehended message: it depends on
the class of the procedure and on the kind of message, never on the criticality
of the IEs holding the erroneous values. `cause` is the appropriate cause
value, typically "semantic error" or "message not compatible with receiver
state". -/
@[req "REQ-38413-10.4-001" "REQ-38413-10.4-002" "REQ-38413-10.4-003"
  "REQ-38413-10.4-004" "REQ-38413-10.4-005" "REQ-38413-10.4-006"
  "REQ-38413-10.4-007"]
def logicalErrorVerdict (r : Receiver) (ep : EP) (m : RxMsg) (cause : Cause) : Verdict :=
  let v : Verdict :=
    match ep.cls, m.kind with
    | .class1, .initiating =>
        if ep.hasFailure then ⟨false, .failureMsg cause (respDiag [])⟩
        else ⟨false, .errorIndication cause (eiDiag m [])⟩
    | .class1, _ => ⟨false, .localError⟩
    | .class2, _ => ⟨false, .errorIndication cause (eiDiag m [])⟩
  applyPrecedence r (ep == .errorIndication) v

/-! ## Properties -/

/-- Every received IE gets exactly one reaction (clause 10.3.2). -/
@[req "REQ-38413-10.3.2-001"]
theorem reaction_total (specs : List IESpec) (ies : List RxIE) :
    (ies.map (reactionOf specs)).length = ies.length := by
  simp

/-- An IE is accepted exactly when it is comprehended. -/
theorem reaction_accepted_iff (specs : List IESpec) (ie : RxIE) :
    reactionOf specs ie = .accepted ↔ comprehends specs ie.id = true := by
  unfold reactionOf
  cases h : comprehends specs ie.id <;> cases hc : ie.crit <;> simp [h, hc]

/-- Without any abstract syntax error, a message is executed and nothing is
reported. -/
theorem iesVerdict_clean (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hd : diagsOf (r.spec ep m.kind) m.ies = [])
    (hs : structuralError (r.spec ep m.kind) m.ies = false) :
    iesVerdict r pol ep m = ⟨true, .none⟩ := by
  unfold iesVerdict
  simp only [hd, hs, hasReject, List.any_nil]
  cases m.kind <;> simp

/-- A message that initiates a procedure is not executed whenever a "reject"
diagnostic exists. -/
theorem iesVerdict_reject_not_executed (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true) :
    (iesVerdict r pol ep m).execute = false := by
  unfold iesVerdict
  simp only [hk, hr]
  unfold terminate
  split <;> simp_all <;> split <;> simp_all

/-- Clause 10.5, third bullet: terminating a procedure reports the cause of the
terminating error, not the one of an ignored error. -/
@[req "REQ-38413-10.5-004"]
theorem terminate_cause (r : Receiver) (ep : EP) (m : RxMsg) (c : Cause)
    (ies : List IEDiag) :
    (∃ d, (terminate r ep m c ies).report = .failureMsg c d) ∨
      (∃ d, (terminate r ep m c ies).report = .errorIndication c d) := by
  unfold terminate
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- An error in an Error Indication message never triggers an Error Indication
(clause 10.5): the report is the local error handling or nothing. -/
theorem ei_never_answers_ei (r : Receiver) (v : Verdict) :
    (applyPrecedence r true v).report = .none ∨
      (applyPrecedence r true v).report = .localError := by
  unfold applyPrecedence
  split
  · rename_i h
    exact Or.inl h
  · simp

end FiveGLean.TS38413
