/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Codes
import FiveGLean.TS23040.Elements
import FiveGLean.TS23040.Lzss

/-!
# TS 23.040: behaviour of the mobile station

Retransmission with the same TP-MR, handling of an incoming message according to
TP-Protocol-Identifier, storage and compression, and the memory capacity exceeded
notification of clause 10.3.
-/

namespace FiveGLean.TS23040.Ms

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec FiveGLean.TS23040

/-! ## Message reference and automatic repetition (clause 9.2.3.6) -/

/-- The message reference is one octet, from 0 to 255. -/
@[req "REQ-23040-9.2.3.6-001"]
def nextReference (mr : UInt8) : UInt8 := mr + 1

/-- Number of automatic repeats: from 1 to 3, none when disabled. -/
@[req "REQ-23040-9.2.3.6-003" "REQ-23040-9.2.3.6-004"]
def repeatLimit (configured : Nat) (enabled : Bool) : Nat :=
  if enabled then max 1 (min 3 configured) else 0

theorem repeatLimit_le (c : Nat) (e : Bool) : repeatLimit c e ≤ 3 := by
  unfold repeatLimit; split <;> omega

/-- What came back for one transmission. -/
inductive Response where
  | ack
  /-- No answer, or an RP-ERROR whose cause permits repetition. -/
  | retry
  /-- An RP-ERROR that does not. -/
  | refused
  deriving DecidableEq, Repr

/-- Outcome of sending one message: the TP-MR of every transmission made, and whether the
message ended undelivered. -/
structure Sending where
  sent : List UInt8
  failed : Bool
  deriving DecidableEq, Repr

/-- Sends a message with reference `mr`, repeating it automatically up to `limit` times
with the same TP-MR. -/
@[req "REQ-23040-9.2.3.6-002"]
def send (mr : UInt8) : Nat → List Response → Sending
  | _, [] => ⟨[mr], true⟩
  | _, .ack :: _ => ⟨[mr], false⟩
  | _, .refused :: _ => ⟨[mr], true⟩
  | 0, .retry :: _ => ⟨[mr], true⟩
  | n + 1, .retry :: r => ⟨mr :: (send mr n r).sent, (send mr n r).failed⟩

theorem send_same_reference (mr : UInt8) (n : Nat) (r : List Response) :
    ∀ x ∈ (send mr n r).sent, x = mr := by
  induction n generalizing r with
  | zero =>
    cases r with
    | nil => simp [send]
    | cons a r => cases a <;> simp [send]
  | succ n ih =>
    cases r with
    | nil => simp [send]
    | cons a r =>
      cases a
      · simp [send]
      · simpa [send] using ih r
      · simp [send]

theorem send_count (mr : UInt8) (n : Nat) (r : List Response) :
    (send mr n r).sent.length ≤ n + 1 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | nil => simp [send]
    | cons a r => cases a <;> simp [send]
  | succ n ih =>
    cases r with
    | nil => simp [send]
    | cons a r =>
      cases a
      · simp [send]
      · simpa [send] using ih r
      · simp [send]

/-- A message kept after a failure, to be sent again by the user. -/
structure FailedMessage where
  mr : UInt8
  tpdu : Bytes
  deriving DecidableEq, Repr

/-- After all automatic attempts fail the user is told, and the message is kept with its
TP-MR so that nothing has to be typed again. -/
@[req "REQ-23040-9.2.3.6-005" "REQ-23040-9.2.3.6-006"]
def conclude (mr : UInt8) (tpdu : Bytes) (s : Sending) : Bool × Option FailedMessage :=
  if s.failed then (true, some ⟨mr, tpdu⟩) else (false, none)

theorem conclude_keeps (mr : UInt8) (t : Bytes) (s : Sending) (h : s.failed = true) :
    conclude mr t s = (true, some ⟨mr, t⟩) := by simp [conclude, h]

/-! ## Incoming messages (clause 9.2.3.9) -/

/-- What the mobile does with a received SMS-DELIVER. -/
inductive Disposition where
  /-- Acknowledge, show nothing, keep nothing. -/
  | acknowledgeAndDiscard
  | store
  | replaceStored
  | triggerApplication
  | depersonalise
  | simDownload
  | meDownload
  deriving DecidableEq, Repr

/-- Which optional features the mobile implements. -/
structure Features where
  replace : Bool
  deviceTrigger : Bool
  deriving DecidableEq, Repr

/-- The disposition chosen by TP-PID and the message class of TP-DCS. (U)SIM data
download and ANSI-136 R-DATA need message class 2 (bit coding `0x11110110` in older
mobiles), otherwise the message is handled in the normal way. -/
@[req "REQ-23040-9.2.3.9-020" "REQ-23040-9.2.3.9-021" "REQ-23040-9.2.3.9-027"
  "REQ-23040-9.2.3.9-028"]
def dispose (f : Features) (pid : UInt8) (messageClass : Option (Fin 4)) : Disposition :=
  match pidMeaning pid with
  | .type0 => .acknowledgeAndDiscard
  | .replace _ => if f.replace then .replaceStored else .store
  | .returnCall => if f.replace then .replaceStored else .store
  | .deviceTrigger => if f.deviceTrigger then .triggerApplication else .store
  | .meDepersonalisation => .depersonalise
  | .simDataDownload => if messageClass = some 2 then .simDownload else .store
  | .ansi136RData => if messageClass = some 2 then .simDownload else .store
  | .meDataDownload => .meDownload
  | _ => .store

/-- A type 0 message is accepted whatever the memory state, acknowledged, not shown and
not stored. -/
@[req "REQ-23040-9.2.3.9-003" "REQ-23040-9.2.3.9-004" "REQ-23040-9.2.3.9-005"
  "REQ-23040-9.2.3.9-006"]
def receiveType0 (_memoryFull : Bool) : Bool × Bool × Bool :=
  -- (acknowledged, indicated to the user, stored)
  (true, false, false)

theorem dispose_type0 (f : Features) (c : Option (Fin 4)) :
    dispose f 0x40 c = .acknowledgeAndDiscard := rfl

/-- A stored message. -/
structure Stored where
  pid : UInt8
  originator : Bytes
  tpdu : Bytes
  deriving DecidableEq, Repr

/-- Replaces the stored messages of the same protocol identifier and originating address;
the service centre address is not compared. Without a match the message is stored in the
normal way. -/
@[req "REQ-23040-9.2.3.9-009" "REQ-23040-9.2.3.9-010" "REQ-23040-9.2.3.9-012"
  "REQ-23040-9.2.3.9-013"]
def save (replacing : Bool) (memory : List Stored) (m : Stored) : List Stored :=
  if replacing then
    (memory.filter fun x => !(x.pid == m.pid && x.originator == m.originator)) ++ [m]
  else memory ++ [m]

theorem save_replace_unique (memory : List Stored) (m : Stored) :
    (save true memory m).filter (fun x => x.pid == m.pid && x.originator == m.originator)
      = [m] := by
  simp only [save, ite_true, List.filter_append, List.filter_filter]
  have : (memory.filter fun a => (a.pid == m.pid && a.originator == m.originator)
      && !(a.pid == m.pid && a.originator == m.originator)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _
    simp
  rw [this]
  simp

/-- The check on MT messages: a replace code calls for replacement. -/
@[req "REQ-23040-9.2.3.9-007" "REQ-23040-9.2.3.9-008"]
def isReplaceCode (pid : UInt8) : Bool :=
  match pidMeaning pid with
  | .replace _ => true
  | .returnCall => true
  | _ => false

/-- A device triggering message is passed to the application named by the port. -/
@[req "REQ-23040-9.2.3.9-014" "REQ-23040-9.2.3.9-015"]
def triggerTarget (ies : List IE) : Option Nat :=
  ((effective ies).findSome? Ports.ofIE).map (·.destination)

/-- The ME de-personalisation message is coded uncompressed, default alphabet, class 1,
is not displayed and is acknowledged with TP-User-Data. -/
@[req "REQ-23040-9.2.3.9-017" "REQ-23040-9.2.3.9-018" "REQ-23040-9.2.3.9-019"]
def depersonalisationDcs : UInt8 := 0x11

/-- ME data download: the ME processes the whole message; a class 1 message for which it
has no application may be discarded. -/
@[req "REQ-23040-9.2.3.9-023" "REQ-23040-9.2.3.9-024" "REQ-23040-9.2.3.9-025"]
def meDownloadMayDiscard (messageClass : Option (Fin 4)) (applicationExists : Bool) : Bool :=
  messageClass == some 1 && !applicationExists

/-! ## Storage and compression (clauses 3.9 and 9.2.3.24) -/

/-- Whatever part of the user data header is ignored, the TPDU is stored exactly as
received, compressed or not. -/
@[req "REQ-23040-9.2.3.24-002" "REQ-23040-3.9-006" "REQ-23040-3.9-013"]
def storedTpdu (received : Bytes) : Bytes := received

/-- Compression applies to the user data after the header, which is left as it is: the
compression header starts at the first octet after it. -/
@[req "REQ-23040-3.9-001" "REQ-23040-3.9-003" "REQ-23040-3.9-004"]
def compressUserData (compress : Bytes → Bytes) (header body : Bytes) : Bytes :=
  header ++ compress body

theorem compressUserData_header (c : Bytes → Bytes) (h b : Bytes) :
    (compressUserData c h b).take h.length = h
      ∧ (compressUserData c h b).drop h.length = c b := by
  simp [compressUserData]

/-- Either end may compress, the SC included, and a TE may hand over compressed or
uncompressed data. -/
@[req "REQ-23040-3.9-002" "REQ-23040-3.9-010" "REQ-23040-3.9-011" "REQ-23040-3.9-012"]
def compressForSending (capable configured : Bool) (compress : Bytes → Bytes)
    (body : Bytes) : Bytes × Bool :=
  if capable && configured then (compress body, true) else (body, false)

/-- The data coding scheme without the compression bit. -/
def uncompressedDcs (dcs : UInt8) : UInt8 :=
  if (dcsClass dcs).2 then dcs - 0x20 else dcs

theorem dcsClass_uncompressedDcs (dcs : UInt8) :
    dcsClass (uncompressedDcs dcs) = ((dcsClass dcs).1, false) := by
  have h : ∀ n : Fin 256, dcsClass (uncompressedDcs (UInt8.ofNat n.val))
      = ((dcsClass (UInt8.ofNat n.val)).1, false) := by
    decide +kernel
  simpa using h ⟨dcs.toNat, dcs.toNat_lt⟩

/-- Storing a decompressed copy needs new TP-DCS and TP-UDL values, and concatenation when
it no longer fits in one message. -/
@[req "REQ-23040-3.9-007" "REQ-23040-3.9-008" "REQ-23040-3.9-009"]
def decompressedForStorage (dcs : UInt8) (decompress : Bytes → Option Bytes)
    (body : Bytes) : Option (UInt8 × Nat × Bool) :=
  (decompress body).map fun b => (uncompressedDcs dcs, b.length, 140 < b.length)

/-! ## Memory capacity exceeded notification (clause 10.3) -/

/-- The flag in the (U)SIM and the number of attempts left. -/
structure Notification where
  flag : Bool
  attemptsLeft : Nat
  deriving DecidableEq, Repr

/-- The answer to the notification. -/
inductive NotificationAnswer where
  | positive
  | permanentFailure
  /-- Temporary failure, no acknowledgement, or a lower layer failure. -/
  | temporaryFailure
  deriving DecidableEq, Repr

/-- A message refused for lack of memory sets the flag. -/
@[req "REQ-23040-10.1-011" "REQ-23040-10.3-004"]
def onCapacityExceeded (retries : Nat) (_n : Notification) : Notification :=
  ⟨true, retries⟩

/-- One answer to the notification: success or a permanent failure ends the procedure and
unsets the flag; a temporary one repeats the attempt until the retries are used up. -/
@[req "REQ-23040-10.3-005" "REQ-23040-10.3-006" "REQ-23040-10.3-007"
  "REQ-23040-10.3-008"]
def onAnswer (n : Notification) : NotificationAnswer → Notification
  | .positive => { n with flag := false }
  | .permanentFailure => { n with flag := false }
  | .temporaryFailure =>
    match n.attemptsLeft with
    | 0 => { n with flag := false }
    | k + 1 => ⟨true, k⟩

/-- At power on or (U)SIM insertion the notification is sent if the flag is set and there
is memory. -/
@[req "REQ-23040-10.3-009"]
def onPowerUp (n : Notification) (memoryAvailable : Bool) : Bool :=
  n.flag && memoryAvailable

/-- Runs the answers received while the flag stays set. -/
def run (n : Notification) : List NotificationAnswer → Notification
  | [] => n
  | a :: l => if n.flag then run (onAnswer n a) l else n

/-- **The procedure ends**: after at most one more answer than the retries, the flag is
unset. -/
theorem run_terminates (n : Notification) (l : List NotificationAnswer)
    (h : n.attemptsLeft < l.length) : (run n l).flag = false := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    unfold run
    cases hf : n.flag with
    | false => simp [hf]
    | true =>
      simp only [ite_true]
      have done : ∀ m : Notification, m.flag = false → (run m l).flag = false := by
        intro m hm; cases l <;> simp [run, hm]
      cases a with
      | positive => exact done _ rfl
      | permanentFailure => exact done _ rfl
      | temporaryFailure =>
        unfold onAnswer
        cases hk : n.attemptsLeft with
        | zero => exact done _ rfl
        | succ k =>
          exact ih ⟨true, k⟩ (by simp only [List.length_cons] at h ⊢; omega)

end FiveGLean.TS23040.Ms
