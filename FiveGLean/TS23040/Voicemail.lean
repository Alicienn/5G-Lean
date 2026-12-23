/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Elements

/-!
# TS 23.040: enhanced voice mail information (clause 9.2.3.24.13)

The notification and the delete confirmation that a voice mail system sends in the user
data header (IEI `0x23`), their codecs with round-trip theorems, and the precedence
rules. Each is complete within one user data header.
-/

namespace FiveGLean.TS23040.Voicemail

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec FiveGLean.TS23040

/-! ## Common parts -/

/-- Reads `n` items in a row. -/
def repeatDecode {α : Type} (d : Decoder α) : Nat → Decoder (List α)
  | 0 => pure []
  | n + 1 => do
    let a ← d
    let l ← repeatDecode d n
    pure (a :: l)

theorem repeatDecode_flatMap {α : Type} {d : Decoder α} {enc : α → Bytes} {l : List α}
    (h : ∀ a ∈ l, ∀ rest, d (enc a ++ rest) = .ok (a, rest)) (rest : Bytes) :
    repeatDecode d l.length (l.flatMap enc ++ rest) = .ok (l, rest) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, repeatDecode, List.flatMap_cons, List.append_assoc,
      Decoder.bind_ok (h a (List.mem_cons_self ..) _),
      Decoder.bind_ok (ih fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- Extension octets: a length followed by that many octets. -/
def encodeExt : Option Bytes → Bytes
  | none => []
  | some d => UInt8.ofNat d.length :: d

/-- The additional octets are not defined in this release: a receiver reads them by their
length and keeps them. -/
@[req "REQ-23040-9.2.3.24.13.1-019" "REQ-23040-9.2.3.24.13.1-032"
  "REQ-23040-9.2.3.24.13.2-008" "REQ-23040-9.2.3.24.13.2-013"]
def decodeExt (present : Bool) : Decoder (Option Bytes) :=
  if present then do
    let n ← Decoder.byte
    let d ← Decoder.take n.toNat
    pure (some d)
  else pure none

def extWf (e : Option Bytes) : Prop := ∀ d ∈ e, d.length < 256

theorem decodeExt_encodeExt {e : Option Bytes} (h : extWf e) (rest : Bytes) :
    decodeExt e.isSome (encodeExt e ++ rest) = .ok (e, rest) := by
  cases e with
  | none => rfl
  | some d =>
    have hd : d.length < 256 := h d rfl
    have hn : (UInt8.ofNat d.length).toNat = d.length := by
      rw [UInt8.toNat_ofNat']; omega
    simp only [decodeExt, Option.isSome_some, ite_true, encodeExt, List.cons_append]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _),
      Decoder.bind_ok (Decoder.take_append_of_length hn.symm rest)]
    rfl

/-- The flags of octet 1 above the PDU type: the multiple subscriber profile (the value
is the profile number minus one), storage and mailbox state. -/
@[req "REQ-23040-9.2.3.24.13.1-004" "REQ-23040-9.2.3.24.13.1-006"
  "REQ-23040-9.2.3.24.13.1-007"]
structure Flags where
  profile : Fin 4
  /-- SM_STORAGE. -/
  store : Bool
  almostFull : Bool
  full : Bool
  deriving DecidableEq, Repr

/-- Octet 1: bit 0 the PDU type, bit 1 reserved (zero), then the flags and the status
extension indicator. -/
@[req "REQ-23040-9.2.3.24.13.1-003" "REQ-23040-9.2.3.24.13.2-003"
  "REQ-23040-9.2.3.24.13.1-009" "REQ-23040-9.2.3.24.13.2-005"]
def octet1 (delete : Bool) (f : Flags) (statusExt : Bool) : UInt8 :=
  UInt8.ofNat (delete.toNat + 4 * f.profile.val + 16 * f.store.toNat
    + 32 * f.almostFull.toNat + 64 * f.full.toNat + 128 * statusExt.toNat)

def readFlags (o : UInt8) : Bool × Flags × Bool :=
  let v := o.toNat
  (v % 2 == 1,
    ⟨⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩, v / 16 % 2 == 1, v / 32 % 2 == 1, v / 64 % 2 == 1⟩,
    128 ≤ v)

theorem readFlags_octet1 (d : Bool) (f : Flags) (x : Bool) :
    readFlags (octet1 d f x) = (d, f, x) := by
  obtain ⟨p, s, a, u⟩ := f
  revert d p s a u x
  decide

/-- The number of unread messages, 255 standing for 255 or more. -/
@[req "REQ-23040-9.2.3.24.13.1-013" "REQ-23040-9.2.3.24.13.1-014"]
def messageCount (n : Nat) : UInt8 := UInt8.ofNat (min n 255)

theorem toNat_messageCount (n : Nat) : (messageCount n).toNat = min n 255 := by
  unfold messageCount; rw [UInt8.toNat_ofNat']; omega

/-! ## Notification -/

/-- One voice mail message of a notification. -/
structure VoiceMessage where
  /-- VM_MESSAGE_ID, modulo 65536. -/
  id : Fin 65536
  /-- VM_MESSAGE_LENGTH in seconds. -/
  seconds : UInt8
  /-- VM_MESSAGE_RETENTION_DAYS. -/
  days : Fin 32
  urgent : Bool
  /-- VM_MESSAGE_CALLING_LINE_IDENTITY; an empty address when there is none. -/
  caller : Address
  /-- VM_MESSAGE_EXTENSION data, `none` in this release. -/
  extension : Option Bytes
  deriving DecidableEq, Repr

namespace VoiceMessage

/-- The length and retention saturate at their maxima of 255 seconds and 31 days; the
caller number follows the address format of clause 9.1.2.5. -/
@[req "REQ-23040-9.2.3.24.13.1-022" "REQ-23040-9.2.3.24.13.1-024"
  "REQ-23040-9.2.3.24.13.1-021" "REQ-23040-9.2.3.24.13.1-030"]
def make (id : Fin 65536) (seconds days : Nat) (urgent : Bool) (caller : Address) :
    VoiceMessage :=
  ⟨id, UInt8.ofNat (min seconds 255), ⟨min days 31, by omega⟩, urgent, caller, none⟩

theorem make_seconds (id : Fin 65536) (s d : Nat) (u : Bool) (a : Address) :
    (make id s d u a).seconds.toNat = min s 255 ∧ (make id s d u a).days.val = min d 31 := by
  refine ⟨?_, rfl⟩
  simp only [make]
  rw [UInt8.toNat_ofNat']
  omega

/-- The caller identity of a message without one has an address length of zero. -/
@[req "REQ-23040-9.2.3.24.13.1-029"]
def noCaller : Address := ⟨1, 1, .digits []⟩

theorem length_noCaller : noCaller.length = 0 := rfl

def wf (m : VoiceMessage) : Prop := m.caller.wf ∧ extWf m.extension

/-- Id, length, retention octet with the priority and extension bits, caller and
extension. -/
@[req "REQ-23040-9.2.3.24.13.1-020" "REQ-23040-9.2.3.24.13.1-023"
  "REQ-23040-9.2.3.24.13.1-025" "REQ-23040-9.2.3.24.13.1-027"]
def encode (m : VoiceMessage) : Bytes :=
  [UInt8.ofNat (m.id.val / 256), UInt8.ofNat (m.id.val % 256), m.seconds,
    UInt8.ofNat (m.days.val + 64 * m.urgent.toNat + 128 * m.extension.isSome.toNat)]
    ++ m.caller.encode ++ encodeExt m.extension

@[req "REQ-23040-9.2.3.24.13.1-026" "REQ-23040-9.2.3.24.13.1-028"
  "REQ-23040-9.2.3.24.13.1-031"]
def decode : Decoder VoiceMessage := do
  let h ← Decoder.byte
  let l ← Decoder.byte
  let seconds ← Decoder.byte
  let o ← Decoder.byte
  let caller ← Address.decode
  let ext ← decodeExt (128 ≤ o.toNat)
  pure ⟨⟨256 * h.toNat + l.toNat, by have := h.toNat_lt; have := l.toNat_lt; omega⟩,
    seconds, ⟨o.toNat % 32, Nat.mod_lt _ (by decide)⟩, o.toNat / 64 % 2 == 1, caller, ext⟩

theorem decode_encode {m : VoiceMessage} (h : m.wf) (rest : Bytes) :
    decode (m.encode ++ rest) = .ok (m, rest) := by
  obtain ⟨id, s, days, u, caller, ext⟩ := m
  obtain ⟨hc, he⟩ := h
  have hid := id.isLt
  have hd := days.isLt
  have h1 : (UInt8.ofNat (id.val / 256)).toNat = id.val / 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have h2 : (UInt8.ofNat (id.val % 256)).toNat = id.val % 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have hu : u.toNat ≤ 1 := by cases u <;> decide
  have hx : ext.isSome.toNat ≤ 1 := by cases ext.isSome <;> decide
  generalize ho : days.val + 64 * u.toNat + 128 * ext.isSome.toNat = v
  have h3 : (UInt8.ofNat v).toNat = v := by rw [UInt8.toNat_ofNat']; omega
  have e1 : decide (128 ≤ v) = ext.isSome := by
    cases hb : ext.isSome <;> simp only [hb, Bool.toNat_false, Bool.toNat_true] at ho <;>
      simp <;> omega
  have e2 : v % 32 = days.val := by omega
  have e3 : (v / 64 % 2 == 1) = u := by
    have : v / 64 % 2 = u.toNat := by omega
    rw [this]; cases u <;> rfl
  have e4 : 256 * (id.val / 256) + id.val % 256 = id.val := by omega
  simp only [encode, decode, ho, List.cons_append, List.nil_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Address.decode_encode hc _)]
  simp only [h3, e1]
  rw [Decoder.bind_ok (decodeExt_encodeExt he _)]
  simp only [Decoder.pure_apply, h1, h2, e2, e3, e4, Fin.eta]

end VoiceMessage

/-- An enhanced voice mail notification. -/
structure Notification where
  flags : Flags
  /-- VM_MAILBOX_ACCESS_ADDRESS. -/
  mailbox : Address
  /-- NUMBER_OF_VOICE_MESSAGES. -/
  unread : UInt8
  /-- VM_MAILBOX_STATUS_EXTENSION data, `none` in this release. -/
  extension : Option Bytes
  messages : List VoiceMessage
  deriving DecidableEq, Repr

namespace Notification

/-- At most 15 notifications, described in one IE. -/
def wf (n : Notification) : Prop :=
  n.mailbox.wf ∧ extWf n.extension ∧ n.messages.length ≤ 15 ∧ ∀ m ∈ n.messages, m.wf

/-- The status extension length is present only with its indicator; the reserved bits of
the count octet are zero. -/
@[req "REQ-23040-9.2.3.24.13.1-008" "REQ-23040-9.2.3.24.13.1-016"
  "REQ-23040-9.2.3.24.13.1-017" "REQ-23040-9.2.3.24.13.1-018"]
def encode (n : Notification) : Bytes :=
  octet1 false n.flags n.extension.isSome :: n.mailbox.encode
    ++ n.unread :: UInt8.ofNat n.messages.length :: encodeExt n.extension
    ++ n.messages.flatMap VoiceMessage.encode

/-- Parameters in strict order: the voice mail box number is an address field. -/
@[req "REQ-23040-9.2.3.24.13.1-010" "REQ-23040-9.2.3.24.13.1-011"]
def decode : Decoder Notification := do
  let o ← Decoder.byte
  if (readFlags o).1 then Decoder.fail (.invalid "enhanced voice mail PDU type")
  else
    let mailbox ← Address.decode
    let unread ← Decoder.byte
    let count ← Decoder.byte
    let ext ← decodeExt (readFlags o).2.2
    let messages ← repeatDecode VoiceMessage.decode (count.toNat % 32)
    pure ⟨(readFlags o).2.1, mailbox, unread, ext, messages⟩

theorem decode_encode {n : Notification} (h : n.wf) (rest : Bytes) :
    decode (n.encode ++ rest) = .ok (n, rest) := by
  obtain ⟨f, mb, u, ext, ms⟩ := n
  obtain ⟨hm, he, hl, hms⟩ := h
  have hc : (UInt8.ofNat ms.length).toNat % 32 = ms.length := by
    have : ms.length ≤ 15 := hl
    rw [UInt8.toNat_ofNat']; omega
  simp only [encode, decode, List.cons_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [readFlags_octet1, Bool.false_eq_true, ite_false]
  rw [Decoder.bind_ok (Address.decode_encode hm _)]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (decodeExt_encodeExt he _), hc,
    Decoder.bind_ok (repeatDecode_flatMap
      (fun m hm' r => VoiceMessage.decode_encode (hms m hm') r) _)]
  rfl

/-- The IE: a notification is complete within a single user data header. -/
@[req "REQ-23040-9.2.3.24.13.1-001"]
def toIE (n : Notification) : IE := ⟨0x23, n.encode⟩

/-- Whether the IE fits in one user data header. -/
def fitsOneHeader (i : IE) : Bool := i.size ≤ 139

end Notification

/-! ## Delete confirmation -/

/-- An enhanced voice mail delete confirmation. -/
structure DeleteConfirmation where
  flags : Flags
  mailbox : Address
  unread : UInt8
  extension : Option Bytes
  /-- The ids of the deleted messages, with their extension data. -/
  deleted : List (Fin 65536 × Option Bytes)
  deriving DecidableEq, Repr

namespace DeleteConfirmation

/-- At most 31 deletions: the count field has five bits. -/
def wf (d : DeleteConfirmation) : Prop :=
  d.mailbox.wf ∧ extWf d.extension ∧ d.deleted.length ≤ 31 ∧ ∀ x ∈ d.deleted, extWf x.2

/-- Message id, then an octet of reserved bits with the extension indicator. The id is
the one of the notification. -/
@[req "REQ-23040-9.2.3.24.13.2-009" "REQ-23040-9.2.3.24.13.2-010"
  "REQ-23040-9.2.3.24.13.2-011" "REQ-23040-9.2.3.24.13.2-012"]
def encodeEntry (x : Fin 65536 × Option Bytes) : Bytes :=
  [UInt8.ofNat (x.1.val / 256), UInt8.ofNat (x.1.val % 256),
    UInt8.ofNat (128 * x.2.isSome.toNat)] ++ encodeExt x.2

def decodeEntry : Decoder (Fin 65536 × Option Bytes) := do
  let h ← Decoder.byte
  let l ← Decoder.byte
  let o ← Decoder.byte
  let ext ← decodeExt (128 ≤ o.toNat)
  pure (⟨256 * h.toNat + l.toNat, by have := h.toNat_lt; have := l.toNat_lt; omega⟩, ext)

theorem decodeEntry_encodeEntry {x : Fin 65536 × Option Bytes} (h : extWf x.2)
    (rest : Bytes) : decodeEntry (encodeEntry x ++ rest) = .ok (x, rest) := by
  obtain ⟨id, ext⟩ := x
  have hid := id.isLt
  have h1 : (UInt8.ofNat (id.val / 256)).toNat = id.val / 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have h2 : (UInt8.ofNat (id.val % 256)).toNat = id.val % 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have h3 : decide (128 ≤ (UInt8.ofNat (128 * ext.isSome.toNat)).toNat) = ext.isSome := by
    cases ext.isSome <;> rfl
  have h4 : 256 * (id.val / 256) + id.val % 256 = id.val := by omega
  simp only [encodeEntry, decodeEntry, List.cons_append, List.nil_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [h3]
  rw [Decoder.bind_ok (decodeExt_encodeExt h _)]
  simp only [Decoder.pure_apply, h1, h2, h4, Fin.eta]

/-- PDU type 1; the extension indicator and length as in a notification. -/
@[req "REQ-23040-9.2.3.24.13.2-004" "REQ-23040-9.2.3.24.13.2-006"
  "REQ-23040-9.2.3.24.13.2-007"]
def encode (d : DeleteConfirmation) : Bytes :=
  octet1 true d.flags d.extension.isSome :: d.mailbox.encode
    ++ d.unread :: UInt8.ofNat d.deleted.length :: encodeExt d.extension
    ++ d.deleted.flatMap encodeEntry

def decode : Decoder DeleteConfirmation := do
  let o ← Decoder.byte
  if (readFlags o).1 then
    let mailbox ← Address.decode
    let unread ← Decoder.byte
    let count ← Decoder.byte
    let ext ← decodeExt (readFlags o).2.2
    let deleted ← repeatDecode decodeEntry (count.toNat % 32)
    pure ⟨(readFlags o).2.1, mailbox, unread, ext, deleted⟩
  else Decoder.fail (.invalid "enhanced voice mail PDU type")

theorem decode_encode {d : DeleteConfirmation} (h : d.wf) (rest : Bytes) :
    decode (d.encode ++ rest) = .ok (d, rest) := by
  obtain ⟨f, mb, u, ext, ds⟩ := d
  obtain ⟨hm, he, hl, hds⟩ := h
  have hc : (UInt8.ofNat ds.length).toNat % 32 = ds.length := by
    have : ds.length ≤ 31 := hl
    rw [UInt8.toNat_ofNat']; omega
  simp only [encode, decode, List.cons_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [readFlags_octet1, ite_true]
  rw [Decoder.bind_ok (Address.decode_encode hm _)]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (decodeExt_encodeExt he _), hc,
    Decoder.bind_ok (repeatDecode_flatMap
      (fun x hx r => decodeEntry_encodeEntry (hds x hx) r) _)]
  rfl

/-- A voice mail system may send this to report deleted messages and the new mailbox
state; it is complete within one header. -/
@[req "REQ-23040-9.2.3.24.13.2-001" "REQ-23040-9.2.3.24.13.2-002"]
def toIE (d : DeleteConfirmation) : IE := ⟨0x23, d.encode⟩

/-- The messages of a notification list that a confirmation leaves. -/
def remaining (held : List VoiceMessage) (d : DeleteConfirmation) : List VoiceMessage :=
  held.filter fun m => !(d.deleted.any fun x => x.1 == m.id)

end DeleteConfirmation

/-! ## Precedence -/

/-- The notification takes precedence over the message waiting indications of the data
coding scheme and of the special SMS message indication. -/
@[req "REQ-23040-9.2.3.24.13.1-002"]
def voiceWaiting (notification : Option Nat) (indication : Option Nat)
    (dcs : Option Bool) : Option Nat :=
  notification.orElse fun _ => indicationCount indication dcs

theorem voiceWaiting_notification (n : Nat) (i : Option Nat) (d : Option Bool) :
    voiceWaiting (some n) i d = some n := rfl

/-- The stored waiting count is the one of the notification, kept as for the special
message indication. -/
@[req "REQ-23040-9.2.3.24.13.1-015"]
def store (w : Waiting) (n : Notification) : Waiting :=
  w.update ⟨n.flags.store, n.flags.profile, 0, .voice, n.unread⟩

theorem shown_store (w : Waiting) (n : Notification) :
    (store w n).shown .voice = (n.unread != 0) :=
  Waiting.shown_update w ⟨n.flags.store, n.flags.profile, 0, .voice, n.unread⟩

/-- The mailbox number of the notification prevails over the one of the (U)SIM. -/
@[req "REQ-23040-9.2.3.24.13.1-012"]
def mailboxNumber (sim : Option Address) (notification : Option Notification) :
    Option Address :=
  (notification.map (·.mailbox)).orElse fun _ => sim

/-- A message whose SM_STORAGE flag is clear is discarded once evaluated. -/
@[req "REQ-23040-9.2.3.24.13.1-005"]
def keepMessage (f : Flags) : Bool := f.store

end FiveGLean.TS23040.Voicemail
