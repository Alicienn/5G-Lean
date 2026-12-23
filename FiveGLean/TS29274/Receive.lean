/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.ErrorHandling
import FiveGLean.TS29274.Msg.GenSession
import FiveGLean.TS29274.Msg.GenBearer

/-!
# Checking the information elements of a whole message (clauses 6.1.1 and 7.7)

`Table.check` applies the rules of clause 7.7 to one list of IEs. A message
needs three more things:

* a response with a rejection cause carries only the Cause, so no IE is
  missing from it;
* an Echo Request is answered whatever is wrong with its IEs;
* the members of a grouped IE are checked against the table of that grouped
  IE, with the presence requirements weakened by the presence of the group, and
  an error in a Bearer Context or PDN Connection sets the BCE or PCE bit of the
  Cause.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec

/-- Failure Indication messages: their causes are always rejections and their
other IEs follow their own presence conditions. -/
def failureIndicationTypes : List Nat := [65, 67, 69]

/-- The message level Cause is a rejection. -/
def messageRejected (ies : List Ie) : Bool :=
  ((ies.find? fun ie => ie.type == causeIeType && ie.inst == 0).bind Cause.ofIe).any
    fun c => decide (CauseValue.cls c.value = .rejection)

/-- IE level checks of a message of type `msgType`: nothing is reported for an
Echo Request, nor for IEs absent from a rejecting response. -/
@[req "REQ-29274-7.7.6-004" "REQ-29274-7.7.6-009" "REQ-29274-7.7.6-002"]
def Table.checkMessage (t : Table) (rc : Receiver) (msgType : Nat) (received : List Ie) :
    Checked :=
  let c := t.check rc received
  if msgType = echoRequestType then { c with error := none }
  else if !isRequestType msgType && !failureIndicationTypes.contains msgType &&
      messageRejected received then { c with error := none }
  else c

/-- An Echo Request never yields an error to report. -/
theorem Table.checkMessage_echo (t : Table) (rc : Receiver) (ies : List Ie) :
    (t.checkMessage rc echoRequestType ies).error = none := by
  simp [Table.checkMessage]

/-- A rejecting response is not faulted for what it leaves out. -/
theorem Table.checkMessage_rejected (t : Table) (rc : Receiver) (msgType : Nat) (ies : List Ie)
    (h : isRequestType msgType = false) (hf : failureIndicationTypes.contains msgType = false)
    (hr : messageRejected ies = true) : (t.checkMessage rc msgType ies).error = none := by
  unfold Table.checkMessage
  split
  · rfl
  · simp [h, hr, show msgType ∉ failureIndicationTypes by simpa using hf]

/-- The IEs handed to the application are those of the plain check. -/
theorem Table.checkMessage_ies (t : Table) (rc : Receiver) (msgType : Nat) (ies : List Ie) :
    (t.checkMessage rc msgType ies).ies = (t.check rc ies).ies := by
  unfold Table.checkMessage
  dsimp only
  split
  · rfl
  · split <;> rfl

/-! ## Grouped information elements (clause 6.1.1) -/

/-- The member table of one grouped IE of a message. -/
structure GroupRule where
  ieType : Nat
  inst : Nat
  members : Table
  /-- Which conditional member rows (by position) are known to be required. -/
  cond : Nat → Bool := fun _ => false

/-- The member table as seen by the receiver of a group with this presence. -/
@[req "REQ-29274-6.1.1-012" "REQ-29274-6.1.1-013" "REQ-29274-6.1.1-014"
  "REQ-29274-6.1.1-015"]
def Table.embedded (group : Presence) (t : Table) : Table :=
  t.map fun r => { r with presence := embeddedPresence group r.presence }

/-- Bearer Context IE type. -/
def bearerContextType : Nat := 93

/-- PDN Connection IE type. -/
def pdnConnectionType : Nat := 109

/-- The Cause rejecting an error found inside a grouped IE. -/
@[req "REQ-29274-8.4-007" "REQ-29274-8.4-008"]
def groupCause (groupType : Nat) (value : Nat) (offending : Offending) : Cause :=
  { value, offending := some offending,
    bce := groupType == bearerContextType, pce := groupType == pdnConnectionType }

/-- The error inside one received grouped IE, if any: members that do not fit
make the group itself of invalid length. -/
@[req "REQ-29274-6.1.1-017"]
def checkGroup (t : Table) (rc : Receiver) (rule : GroupRule) (ie : Ie) : Option Cause :=
  match t.find? fun r => r.matches ie with
  | none => none
  | some row =>
    if ie.type == rule.ieType && ie.inst == rule.inst then
      match ie.members with
      | none =>
        if row.presence = .mandatory then
          some { value := CauseValue.invalidLength, offending := some (ie.type, ie.inst) }
        else none
      | some members =>
        ((rule.members.embedded row.presence).check { rc with cond := rule.cond } members).error.map
          fun e => groupCause ie.type e.1 e.2
    else none

/-- The first error of the message: at message level, then inside its grouped
IEs in the order received. -/
def Table.checkDeep (t : Table) (rc : Receiver) (rules : List GroupRule) (msgType : Nat)
    (received : List Ie) : Option Cause :=
  match (t.checkMessage rc msgType received).rejectCause with
  | some c => some c
  | none =>
    if messageRejected received then none
    else received.findSome? fun ie => rules.findSome? fun rule => checkGroup t rc rule ie

/-- A table whose rows are all optional never reports an error. -/
theorem Table.check_all_optional (t : Table) (rc : Receiver) (ies : List Ie)
    (h : ∀ r ∈ t, r.presence = .optional) : (t.check rc ies).error = none := by
  have miss : ∀ (p : Presence), p ≠ .optional → ∀ req l, t.missing? p req l = none := by
    intro p hp req l
    unfold Table.missing?
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx
    obtain ⟨r, i⟩ := x
    simp [h r (List.fst_mem_of_mem_zipIdx hx), hp.symm]
  have report : ∀ ie, t.mustReport rc ie = false := by
    intro ie
    simp only [Table.mustReport, List.any_eq_false]
    intro x hx
    obtain ⟨r, i⟩ := x
    simp [h r (List.fst_mem_of_mem_zipIdx hx)]
  have none_reported : ∀ (f : Ie → Bool) (l : List Ie),
      (l.find? fun ie => f ie && t.mustReport rc ie) = none := by
    intro f l; simp [List.find?_eq_none, report]
  simp [Table.check, miss .mandatory (by decide), miss .conditional (by decide), none_reported]

/-- Nothing inside an optional grouped IE can make the message fail. -/
@[req "REQ-29274-6.1.1-016"]
theorem checkGroup_optional (t : Table) (rc : Receiver) (rule : GroupRule) (ie : Ie)
    (row : Row) (h : t.find? (fun r => r.matches ie) = some row) (ho : row.presence = .optional) :
    checkGroup t rc rule ie = none := by
  have all : ∀ r ∈ rule.members.embedded row.presence, r.presence = .optional := by
    intro r hr
    simp only [Table.embedded, List.mem_map] at hr
    obtain ⟨m, -, rfl⟩ := hr
    simp [ho, embeddedPresence_optional]
  simp only [checkGroup, h, ho, reduceCtorEq, ite_false]
  split
  · split
    · rfl
    · rw [← ho, Table.check_all_optional _ _ _ all]
      rfl
  · rfl

/-! ## The bearer contexts of the session and bearer messages -/

/-- Bearer contexts of a Create Session Request. -/
def createSessionRequestGroups : List GroupRule :=
  [⟨93, 0, Msg.bearerContextToBeCreatedWithinCreateSessionRequest.table, fun _ => false⟩,
   ⟨93, 1, Msg.bearerContextToBeRemovedWithinCreateSessionRequest.table, fun _ => false⟩]

/-- Bearer contexts of a Modify Bearer Request. -/
def modifyBearerRequestGroups : List GroupRule :=
  [⟨93, 0, Msg.bearerContextToBeModifiedWithinModifyBearerRequest.table, fun _ => false⟩,
   ⟨93, 1, Msg.bearerContextToBeRemovedWithinModifyBearerRequest.table, fun _ => false⟩]

/-- Bearer contexts of a Create Bearer Request. -/
def createBearerRequestGroups : List GroupRule :=
  [⟨93, 0, Msg.bearerContextWithinCreateBearerRequest.table, fun _ => false⟩]

/-- Bearer contexts of a Create Bearer Response. -/
def createBearerResponseGroups : List GroupRule :=
  [⟨93, 0, Msg.bearerContextWithinCreateBearerResponse.table, fun _ => false⟩]

/-- Check of a received Create Session Request, bearer contexts included. -/
def checkCreateSessionRequest (rc : Receiver) (ies : List Ie) : Option Cause :=
  Msg.createSessionRequest.table.checkDeep rc createSessionRequestGroups 32 ies

/-! A Create Bearer Request whose bearer context lacks its mandatory Bearer
QoS is rejected naming the Bearer QoS, with the BCE bit set. -/

private def ebiIe : Ie := { type := 73, content := [5] }

private def qosIe : Ie := { type := 80, content := List.replicate 22 0 }

private def tftIe : Ie := { type := 84, content := [0] }

private def fteidIe (inst : Nat) : Ie := { type := 87, inst, content := [0x85, 0, 0, 0, 1, 10, 0, 0, 1] }

private def bearerIn (members : List Ie) : Ie := Ie.group 93 0 members

#guard (Msg.createBearerRequest.table.checkDeep {} createBearerRequestGroups 95
  [ebiIe, bearerIn [ebiIe, tftIe, qosIe]]) == none

#guard (Msg.createBearerRequest.table.checkDeep {} createBearerRequestGroups 95
  [ebiIe, bearerIn [ebiIe, tftIe]]) ==
    some { value := CauseValue.mandatoryIeMissing, offending := some (80, 0), bce := true }

end FiveGLean.TS29274
