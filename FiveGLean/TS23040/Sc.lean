/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Codes
import FiveGLean.TS23040.Tpdu

/-!
# TS 23.040: behaviour of the service centre

Time stamps of messages for one mobile, the single outstanding delivery, replacement and
duplicate rejection, the conversion of an SMS-SUBMIT into an SMS-DELIVER, SMS-COMMAND
processing, status reports and loop prevention.
-/

namespace FiveGLean.TS23040.Sc

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec FiveGLean.TS23040

/-! ## Distinct time stamps (clause 6.2) -/

/-- The first second from `t` on that no other message to the same mobile uses. -/
@[req "REQ-23040-6.2-001" "REQ-23040-6.2-002" "REQ-23040-6.2-003"]
def stamp (used : List Nat) (t : Nat) : Nat :=
  ((List.range' t (used.foldr max 0 + 2)).find? fun n => !used.contains n).getD t

theorem le_foldr_max (l : List Nat) : ∀ n ∈ l, n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih n hn) (Nat.le_max_right _ _)

/-- The new time stamp differs from all the others, is not earlier than the arrival, and
is as close to it as possible. -/
theorem stamp_spec (used : List Nat) (t : Nat) :
    stamp used t ∉ used ∧ t ≤ stamp used t ∧ ∀ m, t ≤ m → m < stamp used t → m ∈ used := by
  have hmem : t + (used.foldr max 0 + 1) ∈ List.range' t (used.foldr max 0 + 2) := by
    rw [List.mem_range'_1]; omega
  have hfree : (!used.contains (t + (used.foldr max 0 + 1))) = true := by
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro h
    have := le_foldr_max used _ h
    omega
  cases hf : (List.range' t (used.foldr max 0 + 2)).find? fun n => !used.contains n with
  | none => exact absurd hfree (List.find?_eq_none.mp hf _ hmem)
  | some n =>
    have e : stamp used t = n := by unfold stamp; rw [hf, Option.getD_some]
    rw [List.find?_range'_eq_some] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    rw [e]
    refine ⟨by simpa using h1, ?_, fun m hm hlt => ?_⟩
    · rw [List.mem_range'_1] at h2; exact h2.1
    · simpa using h3 m hm hlt

/-! ## One outstanding delivery per mobile -/

/-- A delivery to `mobile` may start only when none to it awaits its report. -/
@[req "REQ-23040-6.2-004"]
def startDelivery (outstanding : List Nat) (mobile : Nat) : List Nat × Bool :=
  if mobile ∈ outstanding then (outstanding, false) else (mobile :: outstanding, true)

def endDelivery (outstanding : List Nat) (mobile : Nat) : List Nat :=
  outstanding.erase mobile

theorem startDelivery_nodup {l : List Nat} (h : l.Nodup) (m : Nat) :
    (startDelivery l m).1.Nodup := by
  unfold startDelivery
  split
  · exact h
  · exact List.nodup_cons.mpr ⟨by assumption, h⟩

theorem endDelivery_nodup {l : List Nat} (h : l.Nodup) (m : Nat) : (endDelivery l m).Nodup :=
  h.erase m

/-! ## The messages held -/

/-- A short message held by the SC. -/
structure Held where
  originator : Address
  submit : Submit
  deriving DecidableEq, Repr

/-- Concatenation, ports and the other header elements play no part: a segment is a short
message like any other. -/
@[req "REQ-23040-9.2.3.24.1-006" "REQ-23040-9.2.3.24.8-006"]
def accept (held : List Held) (m : Held) : List Held := held ++ [m]

/-- With TP-RD set, an SC does not accept a message while it still holds one with the same
TP-MR and TP-DA from the same originator. -/
@[req "REQ-23040-9.2.2.2-001"]
def acceptsWhileHeld (held : List Held) (originator : Address) (s : Submit) : Bool :=
  !(s.rejectDuplicates && held.any fun h =>
    h.originator == originator && h.submit.mr == s.mr && h.submit.destination == s.destination)

/-- What the SC answers to a submission. -/
inductive SubmitAnswer where
  | accepted
  /-- RP-ERROR with an SMS-SUBMIT-REPORT holding this TP-FCS. -/
  | rejected (cause : UInt8)
  /-- Discarded but acknowledged with RP-ACK. -/
  | discardedAcknowledged
  deriving DecidableEq, Repr

/-- A repetition of the previous submission of this originator (TP-RD set, same TP-MR) is
discarded, answered with "SM Rejected - Duplicate SM", or with RP-ACK by an SC configured
for older mobiles. -/
@[req "REQ-23040-9.2.3.6-007" "REQ-23040-9.2.3.6-008" "REQ-23040-9.2.3.6-009"
  "REQ-23040-3.1-007"]
def answerSubmit (previousMr : Option UInt8) (acknowledgeDuplicates : Bool) (s : Submit) :
    SubmitAnswer :=
  if s.rejectDuplicates && previousMr == some s.mr then
    if acknowledgeDuplicates then .discardedAcknowledged
    else .rejected Cause.duplicateRejected
  else .accepted

theorem answerSubmit_first (b : Bool) (s : Submit) : answerSubmit none b s = .accepted := by
  simp [answerSubmit]

/-- Device triggering messages are not accepted from mobiles. -/
@[req "REQ-23040-9.2.3.9-016"]
def discardsMobileOriginated (pid : UInt8) : Bool := pidMeaning pid == .deviceTrigger

/-- A message of a replace type overwrites the one of the same type from the same
originator. -/
@[req "REQ-23040-6.2-005"]
def acceptReplacing (held : List Held) (m : Held) : List Held :=
  match pidMeaning m.submit.pid with
  | .replace _ =>
    (held.filter fun h => !(h.originator == m.originator && h.submit.pid == m.submit.pid))
      ++ [m]
  | _ => accept held m

theorem acceptReplacing_type0 (held : List Held) (m : Held)
    (h : m.submit.pid = 0) : acceptReplacing held m = held ++ [m] := by
  simp [acceptReplacing, h, pidMeaning, accept]

/-! ## From SMS-SUBMIT to SMS-DELIVER -/

/-- The conversion changes only what it must: protocol identifier, data coding scheme,
user data header indicator and user data pass through unchanged. -/
@[req "REQ-23040-9.2.3.9-026"]
def deliverOf (h : Held) (arrival : Timestamp) (moreMessages : Bool) : Deliver :=
  { moreMessages := moreMessages
    loopPrevention := false
    statusReportIndication := h.submit.statusReportRequest
    udhi := h.submit.udhi
    replyPath := h.submit.replyPath
    originator := h.originator
    pid := h.submit.pid
    dcs := h.submit.dcs
    scts := arrival
    ud := h.submit.ud }

theorem deliverOf_transparent (h : Held) (t : Timestamp) (m : Bool) :
    (deliverOf h t m).pid = h.submit.pid ∧ (deliverOf h t m).dcs = h.submit.dcs
      ∧ (deliverOf h t m).ud = h.submit.ud ∧ (deliverOf h t m).udhi = h.submit.udhi :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Status reports -/

/-- A status report is returned only when TP-SRR was 1 in the message. -/
@[req "REQ-23040-9.2.3.4-001" "REQ-23040-9.2.3.4-002" "REQ-23040-3.2.9-001"]
def reportsStatus (s : Submit) : Bool := s.statusReportRequest

/-- The same time stamp goes in the SMS-SUBMIT-REPORT and in the status report, so that the
originator can correlate them, and TP-MR is the one of the message. -/
@[req "REQ-23040-9.2.2.2-002" "REQ-23040-9.2.2.2-003" "REQ-23040-9.2.3.6-010"
  "REQ-23040-3.2.9-002"]
def statusReport (h : Held) (arrival discharge : Timestamp) (status : UInt8) :
    StatusReport :=
  { moreMessages := false
    loopPrevention := false
    aboutCommand := false
    udhi := false
    mr := h.submit.mr
    recipient := h.submit.destination
    scts := arrival
    discharge := discharge
    status := status
    params := ⟨none, none, none⟩ }

/-- The report about an enquiry carries TP-MN, the TP-MR of the message enquired about. -/
@[req "REQ-23040-9.2.2.3-002" "REQ-23040-9.2.2.2-006" "REQ-23040-9.2.2.2-007"]
def enquiryReport (h : Held) (messageNumber : UInt8) (arrival discharge : Timestamp)
    (status : UInt8) : StatusReport :=
  { statusReport h arrival discharge status with aboutCommand := true, mr := messageNumber }

theorem enquiryReport_mr (h : Held) (mn : UInt8) (a d : Timestamp) (s : UInt8) :
    (enquiryReport h mn a d s).mr = mn ∧ (enquiryReport h mn a d s).scts = a := ⟨rfl, rfl⟩

/-- Information from the recipient has priority over what the SC adds; the latter is
truncated to what is left. -/
@[req "REQ-23040-9.2.2.3-003"]
def reportUserData (room : Nat) (fromRecipient added : Bytes) : Bytes :=
  (fromRecipient ++ added.take (room - fromRecipient.length)).take room

theorem reportUserData_keeps {room : Nat} {r a : Bytes} (h : r.length ≤ room) :
    (reportUserData room r a).take r.length = r ∧ (reportUserData room r a).length ≤ room := by
  unfold reportUserData
  constructor
  · rw [List.take_take, Nat.min_eq_left h, List.take_left]
  · simp only [List.length_take]; omega

/-! ## Commands (clause 9.2.3.19) -/

/-- The answer to an SMS-COMMAND. -/
inductive CommandAnswer where
  | rpAck
  | rpError (cause : UInt8)
  deriving DecidableEq, Repr

/-- The result of a command: the answer, the messages left and the status reports sent,
identified by the message they are about. -/
structure CommandResult where
  answer : CommandAnswer
  held : List Held
  reports : List (Held × StatusClass)

/-- The messages a command is about: same originator, TP-DA and TP-MR. -/
def concerned (held : List Held) (originator : Address) (c : Command) : List Held :=
  held.filter fun h =>
    h.originator == originator && some h.submit.destination == c.destination
      && h.submit.mr == c.messageNumber

/-- What the function selected by TP-CT does. An unsupported or reserved command and a
command that cannot be actioned are refused with a failure cause; a successful one is
acknowledged. -/
@[req "REQ-23040-9.2.3.19-001" "REQ-23040-9.2.3.19-002" "REQ-23040-9.2.3.19-003"
  "REQ-23040-9.2.3.19-004"]
def runCommand (held : List Held) (originator : Address) (c : Command) : CommandResult :=
  let found := concerned held originator c
  match commandType c.commandType with
  | .reserved => ⟨.rpError Cause.commandUnsupported, held, []⟩
  | .scSpecific => ⟨.rpError Cause.commandUnsupported, held, []⟩
  | t =>
    if found.isEmpty then ⟨.rpError Cause.commandCannotBeActioned, held, []⟩
    else
      match t with
      | .enquiry => ⟨.rpAck, held, found.map fun h => (h, .temporaryStillTrying)⟩
      | .deleteMessage =>
        ⟨.rpAck, held.filter fun h => !found.contains h,
          (found.filter fun h => reportsStatus h.submit).map fun h => (h, .permanent)⟩
      | .cancelStatusReport =>
        ⟨.rpAck, held.map fun h => if found.contains h then
          { h with submit := { h.submit with statusReportRequest := false } } else h, []⟩
      | _ =>
        ⟨.rpAck, held.map fun h => if found.contains h then
          { h with submit := { h.submit with statusReportRequest := true } } else h, []⟩

/-- A successful enquiry reports every matching message. -/
theorem runCommand_enquiry (held : List Held) (o : Address) (c : Command)
    (ht : commandType c.commandType = .enquiry) (hf : (concerned held o c).isEmpty = false) :
    (runCommand held o c).answer = .rpAck
      ∧ (runCommand held o c).reports.map (·.1) = concerned held o c := by
  simp [runCommand, ht, hf, Function.comp_def]

/-- Deleting reports the deletion only for the messages that requested a report. -/
@[req "REQ-23040-9.2.3.19-005"]
theorem runCommand_delete_reports (held : List Held) (o : Address) (c : Command)
    (ht : commandType c.commandType = .deleteMessage)
    (hf : (concerned held o c).isEmpty = false) :
    (runCommand held o c).reports.map (·.1)
      = (concerned held o c).filter fun h => reportsStatus h.submit := by
  simp [runCommand, ht, hf, Function.comp_def]

/-- The command data are whatever the selected function needs. -/
@[req "REQ-23040-9.2.3.21-001"]
def commandData (needed : CommandType → Option Bytes) (t : CommandType) : Bytes :=
  (needed t).getD []

/-! ## Loop prevention (clause 9.2.3.28) -/

/-- What a forwarding entity may do with a received SMS-DELIVER or SMS-STATUS-REPORT
whose TP-LP is `lp`: forward off net, or generate a message from it. -/
@[req "REQ-23040-9.2.3.28-004" "REQ-23040-9.2.3.28-007"]
def mayForwardOffNet (lp : Bool) : Bool := !lp

/-- On net forwarding of a marked message may also be refused when no other loop
protection exists. -/
@[req "REQ-23040-9.2.3.28-005"]
def mayForwardOnNet (lp otherProtection : Bool) : Bool := !lp || otherProtection

/-- Forwarding elsewhere and spawning both mark the message. -/
@[req "REQ-23040-9.2.3.28-003" "REQ-23040-9.2.3.28-006" "REQ-23040-9.2.3.28-002"
  "REQ-23040-9.2.3.28-001"]
def forwardMark (lp newDestination spawned : Bool) : Bool := lp || newDestination || spawned

/-- **No loops**: a message that was forwarded or spawned once cannot be spawned from or
forwarded off net again. -/
theorem forwarded_once (lp nd sp : Bool) (h : nd = true ∨ sp = true) :
    mayForwardOffNet (forwardMark lp nd sp) = false := by
  unfold mayForwardOffNet forwardMark
  rcases h with h | h <;> simp [h]

end FiveGLean.TS23040.Sc
