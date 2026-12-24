/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Codec.Tables

/-!
# TS 24.301 clause 9: the octets of the EPS NAS messages

A NAS message is a plain message, a security protected one or a SERVICE REQUEST
(clause 9.1). The body of a plain message is read with the tables of clause 8
(`Tables.lean`) by the imperative and non-imperative parts of TS 24.007, with
the EPS rule for unknown IEIs (TS 24.007 clause 11.2.4).

`Pdu.decode_encode` is the round trip: every well-formed message is read back
from its octets. The values of the information elements stay octets. The
message authentication code is carried, not computed, and the EMM TRANSPORT
message is left out.
-/

namespace FiveGLean.TS24301.Codec

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007
open FiveGLean.TS24501.Msg (MsgSpec Body)

/-! ## The body of a message -/

/-- The classification of the IEIs of a message, with the EPS rule for unknown ones. -/
def cls (s : MsgSpec) : UInt8 → IEKind := classify .eps s.knownShapes

def decodeBody (s : MsgSpec) (bs : Bytes) : Except DecodeError Body :=
  match decodeImperative s.impShapes bs with
  | .error e => .error e
  | .ok (imp, rest) =>
    match parseNonImperative (cls s) rest with
    | .error e => .error e
    | .ok ies => .ok ⟨imp, ies⟩

/-- The imperative values fit the message and every optional IE is what its IEI says. -/
def BodyOk (s : MsgSpec) (b : Body) : Prop :=
  ImpMatches s.impShapes b.imp ∧ ∀ ie ∈ b.ies, ie.Consistent (cls s)

theorem decodeBody_encode (s : MsgSpec) (b : Body) (h : BodyOk s b) :
    decodeBody s (Body.encode s b) = .ok b := by
  obtain ⟨h1, h2⟩ := h
  unfold decodeBody Body.encode
  rw [decodeImperative_encode _ _ h1]
  simp only
  rw [parseNonImperative_encode _ _ h2]

/-! ## Plain messages -/

/-- What precedes the message type: nothing but the discriminator octet in EMM, the EPS
bearer identity and the procedure transaction identity in ESM (clause 9.1). -/
inductive Header where
  | emm
  | esm (bearer : Fin 16) (pti : UInt8)
  deriving Repr, DecidableEq

def Header.isEsm : Header → Bool
  | .emm => false
  | .esm _ _ => true

/-- The description of a message, from its protocol, type and direction: the DETACH REQUEST
and the DETACH ACCEPT differ with the direction. -/
def messageOf (esm : Bool) (messageType : UInt8) (uplink : Bool) : Option MsgSpec :=
  messages.find? fun s =>
    (s.proto == .esm) == esm && s.messageType == messageType &&
      s.direction != (if uplink then .networkToUE else .ueToNetwork)

/-- A plain NAS message. -/
structure Message where
  uplink : Bool
  header : Header
  spec : MsgSpec
  body : Body

/-- The octets of a plain message. Its EMM form has the security header type 0000 and the
protocol discriminator 7, its ESM form the bearer identity and the discriminator 2. -/
@[req "REQ-24301-9.3.1-003"]
def Message.encode (m : Message) : Bytes :=
  match m.header with
  | .emm => 0x07 :: m.spec.messageType :: Body.encode m.spec m.body
  | .esm bearer pti =>
    ofNibbles bearer 2 :: pti :: m.spec.messageType :: Body.encode m.spec m.body

def Message.WellFormed (m : Message) : Prop :=
  messageOf m.header.isEsm m.spec.messageType m.uplink = some m.spec ∧ BodyOk m.spec m.body

private def finish (uplink : Bool) (header : Header) (messageType : UInt8) (bs : Bytes) :
    Except DecodeError Message :=
  match messageOf header.isEsm messageType uplink with
  | none => .error (.invalid s!"unknown message type {messageType.toNat}")
  | some spec =>
    match decodeBody spec bs with
    | .error e => .error e
    | .ok body => .ok ⟨uplink, header, spec, body⟩

/-- Read a plain message. -/
def decodePlain (uplink : Bool) : Bytes → Except DecodeError Message
  | first :: rest =>
    if first = 0x07 then
      match rest with
      | t :: body => finish uplink .emm t body
      | [] => .error (.truncated 1 0)
    else if lo first = 2 then
      match rest with
      | pti :: t :: body => finish uplink (.esm (hi first) pti) t body
      | _ => .error (.truncated 2 rest.length)
    else .error (.invalid "not a plain NAS message")
  | [] => .error (.truncated 1 0)

theorem decodePlain_encode (m : Message) (h : m.WellFormed) :
    decodePlain m.uplink m.encode = .ok m := by
  obtain ⟨hs, hb⟩ := h
  obtain ⟨uplink, header, spec, body⟩ := m
  cases header with
  | emm =>
    simp only [Header.isEsm] at hs
    simp only [Message.encode, decodePlain, ↓reduceIte, finish, Header.isEsm, hs,
      decodeBody_encode spec body hb]
  | esm bearer pti =>
    simp only [Header.isEsm] at hs
    have h2 : lo (ofNibbles bearer 2) = 2 := by simp
    have h7 : ofNibbles bearer 2 ≠ 0x07 := by
      intro e
      have := congrArg lo e
      rw [h2] at this
      exact absurd this (by decide)
    simp only [Message.encode, decodePlain, h7, h2, ↓reduceIte, finish, Header.isEsm, hs, hi_ofNibbles,
      decodeBody_encode spec body hb]

/-! ## Protected messages and SERVICE REQUEST -/

/-- A security protected NAS message (clause 8.2.23). -/
structure Protected where
  /-- Security header type, 1 to 5 (table 9.3.1). -/
  headerType : Fin 16
  mac : Bytes
  sqn : UInt8
  /-- The NAS message, ciphered or not. -/
  nas : Bytes
  deriving Repr, DecidableEq

/-- The SERVICE REQUEST message (clause 8.2.25): the first octet, the key set identifier with
the 5 bits of the sequence number, and the short MAC. -/
structure ServiceRequest where
  first : UInt8
  ksiSqn : UInt8
  mac0 : UInt8
  mac1 : UInt8
  deriving Repr, DecidableEq

/-- A NAS message as it is sent. -/
inductive Pdu where
  | plain (m : Message)
  | secured (p : Protected)
  | serviceRequest (r : ServiceRequest)

def Pdu.encode : Pdu → Bytes
  | .plain m => m.encode
  | .secured p => ofNibbles p.headerType 7 :: p.mac ++ p.sqn :: p.nas
  | .serviceRequest r => [r.first, r.ksiSqn, r.mac0, r.mac1]

def Pdu.WellFormed : Pdu → Prop
  | .plain m => m.WellFormed
  | .secured p => 1 ≤ p.headerType.val ∧ p.headerType.val ≤ 5 ∧ p.mac.length = 4
  | .serviceRequest r => lo r.first = 7 ∧ 12 ≤ (hi r.first).val

/-- Read a NAS message. The security header type 0000 is a plain message; 1100 to 1111 are a
SERVICE REQUEST. -/
@[req "REQ-24301-9.3.1-001" "REQ-24301-9.3.1-002"]
def decodePdu (uplink : Bool) (bs : Bytes) : Except DecodeError Pdu :=
  match bs with
  | first :: rest =>
    if lo first = 7 ∧ 12 ≤ (hi first).val then
      match rest with
      | [ksiSqn, mac0, mac1] => .ok (.serviceRequest ⟨first, ksiSqn, mac0, mac1⟩)
      | _ => .error (.invalid "SERVICE REQUEST of another length")
    else if lo first = 7 ∧ 1 ≤ (hi first).val ∧ (hi first).val ≤ 5 then
      match rest.drop 4 with
      | sqn :: nas => .ok (.secured ⟨hi first, rest.take 4, sqn, nas⟩)
      | [] => .error (.truncated 5 rest.length)
    else
      match decodePlain uplink bs with
      | .ok m => .ok (.plain m)
      | .error e => .error e
  | [] => .error (.truncated 1 0)

/-- The direction of a plain message is the one it is read with. -/
def Pdu.SentBy (uplink : Bool) : Pdu → Prop
  | .plain m => m.uplink = uplink
  | _ => True

theorem decodePdu_encode (uplink : Bool) (p : Pdu) (h : p.WellFormed) (hd : p.SentBy uplink) :
    decodePdu uplink p.encode = .ok p := by
  cases p with
  | plain m =>
    have hp := decodePlain_encode m h
    have hu : m.uplink = uplink := hd
    rw [hu] at hp
    -- the first octet of a plain message is 07, or ends with the discriminator 2
    obtain ⟨first, rest, he, hf⟩ : ∃ first rest, m.encode = first :: rest ∧
        (first = 0x07 ∨ lo first = 2) := by
      unfold Message.encode
      cases m.header with
      | emm => exact ⟨_, _, rfl, .inl rfl⟩
      | esm bearer pti => exact ⟨_, _, rfl, .inr (by simp)⟩
    have h1 : ¬(lo first = 7 ∧ 12 ≤ (hi first).val) := by
      rcases hf with e | e
      · subst e; decide
      · rw [e]; exact fun x => absurd x.1 (by decide)
    have h2 : ¬(lo first = 7 ∧ 1 ≤ (hi first).val ∧ (hi first).val ≤ 5) := by
      rcases hf with e | e
      · subst e; decide
      · rw [e]; exact fun x => absurd x.1 (by decide)
    simp only [Pdu.encode, he] at hp ⊢
    simp only [decodePdu, h1, h2, ↓reduceIte, hp]
  | secured s =>
    obtain ⟨headerType, mac, sqn, nas⟩ := s
    obtain ⟨h1, h5, hm⟩ := h
    have hl : lo (ofNibbles headerType 7) = 7 := by simp
    have hh : hi (ofNibbles headerType 7) = headerType := by simp
    have n12 : ¬(12 ≤ headerType.val) := by
      have h5' : headerType.val ≤ 5 := h5
      omega
    have d : (mac ++ sqn :: nas).drop 4 = sqn :: nas := by
      rw [← hm, List.drop_left]
    have t : (mac ++ sqn :: nas).take 4 = mac := by
      rw [← hm, List.take_left]
    simp only [Pdu.encode, List.cons_append, decodePdu, hl, hh, n12, and_false, ↓reduceIte]
    simp only [true_and]
    rw [ite_eq_left (show 1 ≤ headerType.val ∧ headerType.val ≤ 5 from ⟨h1, h5⟩), d, t]
  | serviceRequest r =>
    obtain ⟨first, ksiSqn, mac0, mac1⟩ := r
    obtain ⟨h1, h2⟩ := h
    have c : lo first = 7 ∧ 12 ≤ (hi first).val := ⟨h1, h2⟩
    simp only [Pdu.encode, decodePdu, c, and_self, ↓reduceIte]

/-- The sequence number of the NAS COUNT travels in the security protected message: the receiver
reads the one that the sender wrote. -/
@[req "REQ-24301-4.4.3.1-006"]
theorem sqn_exchanged (uplink : Bool) (p : Protected) (h : (Pdu.secured p).WellFormed) :
    decodePdu uplink (Pdu.secured p).encode = .ok (.secured p) ∧
      (Pdu.secured p).encode = ofNibbles p.headerType 7 :: p.mac ++ p.sqn :: p.nas :=
  ⟨decodePdu_encode uplink (.secured p) h trivial, rfl⟩

/-- The NAS message inside a protected one is a plain message: a security protected message and
a SERVICE REQUEST are refused there. -/
theorem decodePlain_refuses (uplink : Bool) (p : Pdu) (h : p.WellFormed)
    (hp : ∀ m, p ≠ .plain m) : (decodePlain uplink p.encode).isOk = false := by
  have refuse : ∀ (first : UInt8) (rest : Bytes), lo first = 7 → first ≠ 0x07 →
      (decodePlain uplink (first :: rest)).isOk = false := by
    intro first rest h7 hne
    have h2 : lo first ≠ 2 := by rw [h7]; decide
    simp only [decodePlain, hne, h2, ↓reduceIte, Except.isOk, Except.toBool]
  cases p with
  | plain m => exact absurd rfl (hp m)
  | secured s =>
    obtain ⟨headerType, mac, sqn, nas⟩ := s
    obtain ⟨h1, _, _⟩ := h
    have h1' : 1 ≤ headerType.val := h1
    refine refuse _ _ (by simp) fun e => ?_
    have := congrArg hi e
    rw [hi_ofNibbles] at this
    subst this
    exact absurd h1' (by decide)
  | serviceRequest r =>
    obtain ⟨first, ksiSqn, mac0, mac1⟩ := r
    obtain ⟨h7, h12⟩ := h
    refine refuse _ _ h7 fun e => ?_
    have h12' : 12 ≤ (hi first).val := h12
    change first = 0x07 at e
    subst e
    exact absurd h12' (by decide)

end FiveGLean.TS24301.Codec
