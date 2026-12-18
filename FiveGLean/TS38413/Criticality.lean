/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.RanAp.Crit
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

The model itself is the application-protocol-generic `FiveGLean.RanAp.Crit`;
this module instantiates it for NGAP (`ProcInfo EP`) and re-exports every
declaration under its historical name, with the requirement links.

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

instance : RanAp.Crit.ProcInfo EP where
  cls := EP.cls
  hasFailure := EP.hasFailure
  isErrorIndication ep := ep == .errorIndication

/-! ## Receiver knowledge and received messages -/

export RanAp.Crit (IESpec RxIE RxMsg Policy IEReaction Report Verdict)

/-- What a receiving node knows and can do (NGAP instance). -/
abbrev Receiver := RanAp.Crit.Receiver EP

/-- What a node gets from its lower layer for one NGAP-PDU. -/
abbrev Rx := RanAp.Crit.Rx EP

export RanAp.Crit (comprehends notUnderstood requiredSpec specIndex strictlyIncreasing
  structuralError eiDiag respDiag diagsOf hasReject undecodableVerdict)

@[req "REQ-38413-10.3.2-001" "REQ-38413-10.3.2-002" "REQ-38413-10.3.2-003"
  "REQ-38413-10.3.1-003"]
abbrev reactionOf := RanAp.Crit.reactionOf

@[req "REQ-38413-10.3.5-001" "REQ-38413-10.3.1-001"]
abbrev missingIEs := RanAp.Crit.missingIEs

@[req "REQ-38413-10.3.6-007"]
abbrev orderedOk := RanAp.Crit.orderedOk

@[req "REQ-38413-10.3.1-002"]
abbrev erroneouslyPresent := RanAp.Crit.erroneouslyPresent

@[req "REQ-38413-10.3.4.1-001" "REQ-38413-10.3.4.1-002" "REQ-38413-10.3.4.1-003"
  "REQ-38413-10.3.4.1-004" "REQ-38413-10.3.4.1-005" "REQ-38413-10.3.2-004"]
abbrev procCodeVerdict := RanAp.Crit.procCodeVerdict

/-- Termination of a received initiating message (NGAP instance). -/
abbrev terminate (r : Receiver) (ep : EP) (m : RxMsg) (cause : Cause)
    (ies : List IEDiag) : Verdict := RanAp.Crit.terminate r ep m cause ies

/-- Reports ignored IEs while the procedure continues (NGAP instance). -/
abbrev notifyOnly (r : Receiver) (ep : EP) (m : RxMsg) (ies : List IEDiag) : Verdict :=
  RanAp.Crit.notifyOnly r ep m ies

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
abbrev iesVerdict (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg) : Verdict :=
  RanAp.Crit.iesVerdict r pol ep m

/-- Precedence rules of clause 10.5 (NGAP instance). -/
@[req "REQ-38413-10.5-001" "REQ-38413-10.5-002" "REQ-38413-10.5-003"]
abbrev applyPrecedence (r : Receiver) (isEI : Bool) (v : Verdict) : Verdict :=
  RanAp.Crit.applyPrecedence r isEI v

/-- The complete reaction of a receiver to one NGAP-PDU (clause 10). -/
def Receiver.receive (r : Receiver) (pol : Policy) (rx : Rx) : Verdict :=
  RanAp.Crit.Receiver.receive r pol rx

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

/-- Reaction to a logical error found in a comprehended message (clause 10.4). -/
@[req "REQ-38413-10.4-001" "REQ-38413-10.4-002" "REQ-38413-10.4-003"
  "REQ-38413-10.4-004" "REQ-38413-10.4-005" "REQ-38413-10.4-006"
  "REQ-38413-10.4-007"]
abbrev logicalErrorVerdict (r : Receiver) (ep : EP) (m : RxMsg) (cause : Cause) : Verdict :=
  RanAp.Crit.logicalErrorVerdict r ep m cause

/-! ## Properties -/

/-- Every received IE gets exactly one reaction (clause 10.3.2). -/
@[req "REQ-38413-10.3.2-001"]
theorem reaction_total (specs : List IESpec) (ies : List RxIE) :
    (ies.map (reactionOf specs)).length = ies.length :=
  RanAp.Crit.reaction_total specs ies

/-- An IE is accepted exactly when it is comprehended. -/
theorem reaction_accepted_iff (specs : List IESpec) (ie : RxIE) :
    reactionOf specs ie = .accepted ↔ comprehends specs ie.id = true :=
  RanAp.Crit.reaction_accepted_iff specs ie

/-- Without any abstract syntax error, a message is executed and nothing is
reported. -/
theorem iesVerdict_clean (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hd : diagsOf (r.spec ep m.kind) m.ies = [])
    (hs : structuralError (r.spec ep m.kind) m.ies = false) :
    iesVerdict r pol ep m = ⟨true, .none⟩ :=
  RanAp.Crit.iesVerdict_clean r pol ep m hd hs

/-- A message that initiates a procedure is not executed whenever a "reject"
diagnostic exists. -/
theorem iesVerdict_reject_not_executed (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true) :
    (iesVerdict r pol ep m).execute = false :=
  RanAp.Crit.iesVerdict_reject_not_executed r pol ep m hk hr

/-- Clause 10.5, third bullet: terminating a procedure reports the cause of the
terminating error, not the one of an ignored error. -/
@[req "REQ-38413-10.5-004"]
theorem terminate_cause (r : Receiver) (ep : EP) (m : RxMsg) (c : Cause)
    (ies : List IEDiag) :
    (∃ d, (terminate r ep m c ies).report = .failureMsg c d) ∨
      (∃ d, (terminate r ep m c ies).report = .errorIndication c d) :=
  RanAp.Crit.terminate_cause r ep m c ies

/-- An error in an Error Indication message never triggers an Error Indication
(clause 10.5): the report is the local error handling or nothing. -/
theorem ei_never_answers_ei (r : Receiver) (v : Verdict) :
    (applyPrecedence r true v).report = .none ∨
      (applyPrecedence r true v).report = .localError :=
  RanAp.Crit.ei_never_answers_ei r v

/-- Transfer syntax error (clause 10.2) and undecodable type of message
(clause 10.3.4.1A): the receiver initiates an Error Indication with the cause
`pol.undecodableCause` (when it does initiate one, clause 10.2 says "should").
Holds for every value of the parameter (AMB-6003). -/
@[req "REQ-38413-10.2-001" "REQ-38413-10.3.4.1A-001"]
theorem undecodable_error_indication (pol : Policy)
    (h : pol.initiateEIOnTransferSyntax = true) :
    undecodableVerdict pol =
      ⟨false, .errorIndication pol.undecodableCause ⟨none, none, none, []⟩⟩ := by
  simp [undecodableVerdict, h]

/-- With the default value of the parameter the cause is "Transfer Syntax Error", the
one clause 10.2 names. -/
@[req "REQ-38413-10.2-001"]
theorem undecodable_default_cause (pol : Policy)
    (h : pol.initiateEIOnTransferSyntax = true)
    (hc : pol.undecodableCause = .protocol .transferSyntaxError) :
    undecodableVerdict pol =
      ⟨false, .errorIndication (.protocol .transferSyntaxError) ⟨none, none, none, []⟩⟩ := by
  rw [undecodable_error_indication pol h, hc]

/-- Whatever the cause, an undecodable PDU is never executed. -/
@[req "REQ-38413-10.2-001" "REQ-38413-10.3.4.1A-001"]
theorem undecodable_not_executed (pol : Policy) : (undecodableVerdict pol).execute = false := by
  unfold undecodableVerdict; rfl

/-- A message with both a not comprehended "reject" IE and a structural error
(AMB-6001): the cause of the report is "Abstract Syntax Error (Falsely Constructed
Message)" when `falselyConstructedFirst` is set (clause 10.3.6) ... -/
@[req "REQ-38413-10.3.6-003"]
theorem iesVerdict_both_falsely (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hk : m.kind = .initiating) (hp : pol.falselyConstructedFirst = true)
    (hs : structuralError (r.spec ep m.kind) m.ies = true) :
    iesVerdict r pol ep m = terminate r ep m
      (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
      (diagsOf (r.spec ep m.kind) m.ies) := by
  rw [hk] at hs
  unfold iesVerdict RanAp.Crit.iesVerdict
  simp [hk, hs, hp]

/-- ... and "Abstract Syntax Error (Reject)" when it is not (clause 10.3.4.2). -/
@[req "REQ-38413-10.3.4.2-003"]
theorem iesVerdict_both_reject (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hk : m.kind = .initiating) (hp : pol.falselyConstructedFirst = false)
    (hs : structuralError (r.spec ep m.kind) m.ies = true)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true) :
    iesVerdict r pol ep m = terminate r ep m (.protocol .abstractSyntaxErrorReject)
      (diagsOf (r.spec ep m.kind) m.ies) := by
  rw [hk] at hs hr
  unfold iesVerdict RanAp.Crit.iesVerdict
  simp [hk, hs, hp, hr]

end FiveGLean.TS38413
