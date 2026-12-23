/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Bytes
import FiveGLean.TS24302.Common

/-!
# TS 24.302 annex F: the firewall traversal tunnel

Access through a firewall that only lets HTTPS out: TLS over TCP port 443, possibly through an
HTTP proxy, and IKEv2 messages and ESP packets carried in length prefixed envelopes. The three
kinds of envelope cannot be confused with one another, which the receiver relies on.
-/

namespace FiveGLean.TS24302.Ftt

open FiveGLean.Spec FiveGLean.Core

/-! ## Establishment (F.2.2.2) -/

/-- How the UE reaches the ePDG. -/
structure Setup where
  proxy : Option String
  epdg : String
  epdgIsFqdn : Bool
  deriving DecidableEq, Repr

inductive Step where
  | tcpConnect (address : String) (port : Nat)
  | httpConnect (proxy requestUri : String) (port : Nat)
  | tlsHandshake (serverName : Option String)
  deriving DecidableEq, Repr

/-- The port of the FTT. -/
def port : Nat := 443

/-- Directly over TCP, or by HTTP CONNECT through the proxy when one is configured, then TLS with
the server name when the ePDG is given as an FQDN. -/
@[req "REQ-24302-F.2.1-001" "REQ-24302-F.2.2.2.3-001" "REQ-24302-F.2.2.2.3-002"
  "REQ-24302-F.2.2.2.4-001"]
def establishment (s : Setup) : List Step :=
  let first := match s.proxy with
    | none => .tcpConnect s.epdg port
    | some p => .httpConnect p s.epdg port
  [first, .tlsHandshake (if s.epdgIsFqdn then some s.epdg else none)]

@[req "REQ-24302-F.2.2.2.2-001" "REQ-24302-F.2.2.2.2-002" "REQ-24302-F.2.2.2.4-002"]
theorem establishment_ends_with_tls (s : Setup) :
    (establishment s).getLast? =
      some (.tlsHandshake (if s.epdgIsFqdn then some s.epdg else none)) := by
  simp [establishment]

/-- The server name extension appears exactly for an FQDN. -/
@[req "REQ-24302-F.2.2.2.4-003"]
theorem serverName_iff_fqdn (s : Setup) (n : String)
    (h : Step.tlsHandshake (some n) ∈ establishment s) : s.epdgIsFqdn = true ∧ n = s.epdg := by
  cases hp : s.proxy <;> cases hf : s.epdgIsFqdn <;> simp_all [establishment]

/-- Only a successful TCP or HTTP step leads to a handshake: the UE uses the connection as the
FTT only once a valid TLS Finished arrived. -/
@[req "REQ-24302-F.2.2.2.3-003" "REQ-24302-F.2.2.2.3-004" "REQ-24302-F.2.2.2.5-002"]
def ueHasFtt (transportOk finishedValid : Bool) : Bool := transportOk && finishedValid

/-- The ePDG uses the connection once it sent its Finished. -/
@[req "REQ-24302-F.2.2.2.5-001" "REQ-24302-F.2.2.2.4-004"]
def epdgHasFtt (finishedSent : Bool) : Bool := finishedSent

/-! ## Envelopes (F.3.2) -/

inductive Envelope where
  /-- The IKEv2 message, without the non-ESP marker. -/
  | ikev2 (message : Bytes)
  /-- An ESP packet, whose first four octets are its non-zero SPI. -/
  | esp (packet : Bytes)
  | keepAlive
  deriving DecidableEq, Repr

/-- The non-ESP marker: four zero octets. -/
def marker : Bytes := [0, 0, 0, 0]

def Envelope.payload : Envelope → Bytes
  | .ikev2 m => marker ++ m
  | .esp p => p
  | .keepAlive => [255]

/-- A well formed envelope: the length (3 for a keep-alive, above 6 else) fits in two octets,
and an ESP packet starts with a non-zero SPI. -/
def Envelope.valid : Envelope → Prop
  | .ikev2 m => 1 ≤ m.length ∧ m.length + 6 < 65536
  | .esp p => 5 ≤ p.length ∧ p.length + 2 < 65536 ∧ p.take 4 ≠ marker
  | .keepAlive => True

instance (e : Envelope) : Decidable e.valid := by
  cases e <;> unfold Envelope.valid <;> infer_instance

/-- Length (the whole envelope) and payload. -/
def encode (e : Envelope) : Bytes := Bytes.beEncode 2 (e.payload.length + 2) ++ e.payload

/-- Read an envelope that makes up the whole input. -/
def decode (b : Bytes) : Option Envelope :=
  if b.length < 3 then none
  else if Bytes.beDecode (b.take 2) != b.length then none
  else
    let p := b.drop 2
    if p.length == 1 then (if p == [255] then some .keepAlive else none)
    else if p.length < 5 then none
    else if p.take 4 == marker then some (.ikev2 (p.drop 4))
    else some (.esp p)

theorem payload_length (e : Envelope) (h : e.valid) :
    1 ≤ e.payload.length ∧ e.payload.length + 2 < 65536 := by
  cases e <;> simp only [Envelope.valid, Envelope.payload, marker, List.length_append,
    List.length_cons, List.length_nil] at * <;> omega

theorem encode_length (e : Envelope) : (encode e).length = e.payload.length + 2 := by
  simp [encode]
  omega

/-- Encoding then decoding gives the envelope back, so the three kinds cannot be confused. -/
theorem decode_encode (e : Envelope) (h : e.valid) : decode (encode e) = some e := by
  have hl := payload_length e h
  have h2 : (encode e).take 2 = Bytes.beEncode 2 (e.payload.length + 2) := by
    simp [encode]
  have h3 : (encode e).drop 2 = e.payload := by simp [encode]
  have h4 : Bytes.beDecode ((encode e).take 2) = (encode e).length := by
    rw [h2, encode_length, Bytes.beDecode_beEncode_of_lt]
    exact hl.2
  unfold decode
  rw [ite_eq_right (by rw [encode_length]; omega), h4, h3]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  cases e with
  | ikev2 m =>
    simp only [Envelope.valid] at h
    have : (Envelope.ikev2 m).payload = marker ++ m := rfl
    rw [this]
    have hlen : (marker ++ m).length = m.length + 4 := by simp [marker]
    rw [hlen, ite_eq_right (by simp), ite_eq_right (by omega),
      ite_eq_left (by simp [marker])]
    simp [marker]
  | esp p =>
    simp only [Envelope.valid] at h
    have : (Envelope.esp p).payload = p := rfl
    rw [this, ite_eq_right (by simp; omega), ite_eq_right (by omega),
      ite_eq_right (by simpa using h.2.2)]
  | keepAlive => rfl

/-- The wire form of a keep-alive: length 3 and the octet 255. -/
theorem keepAlive_wire : encode .keepAlive = [0, 3, 255] := by decide

/-! ## Transport (F.2.2.3, F.2.2.4) -/

inductive Role where
  | ue | epdg
  deriving DecidableEq, Repr

/-- Each IKE SA is associated with the FTT of the latest validated packet of it; a child SA is
identified with the IKE SA that established it. -/
structure Server where
  ftt : Nat → Option Nat

/-- A validated IKEv2 packet on `conn` moves the IKE SA `sa` to that connection. -/
@[req "REQ-24302-F.2.2.3.3-001" "REQ-24302-F.2.2.3.3-002"]
def Server.onPacket (s : Server) (sa conn : Nat) (validated : Bool) : Server :=
  if validated then ⟨fun k => if k = sa then some conn else s.ftt k⟩ else s

/-- A packet that is not validated cannot move the association. -/
theorem onPacket_invalid (s : Server) (sa conn : Nat) : s.onPacket sa conn false = s := rfl

/-- Responses go back over the FTT of their request; requests of the ePDG over the FTT of the
IKE SA; ESP over the FTT of the IKE SA of its child SA. -/
@[req "REQ-24302-F.2.2.3.2-002" "REQ-24302-F.2.2.3.2-003"]
def epdgRoute (s : Server) (sa : Nat) (requestConn : Option Nat) : Option Nat :=
  requestConn.or (s.ftt sa)

@[req "REQ-24302-F.2.2.3.2-001" "REQ-24302-F.2.2.4.2-001" "REQ-24302-F.2.2.4.2-002"]
def epdgEspRoute (s : Server) (childSaOwner : Nat) : Option Nat := s.ftt childSaOwner

/-- After a validated packet, the ePDG's next requests and ESP packets use its connection. -/
@[req "REQ-24302-F.2.2.4.2-003" "REQ-24302-F.2.2.4.3-001"]
theorem follows_latest (s : Server) (sa conn : Nat) :
    epdgRoute (s.onPacket sa conn true) sa none = some conn ∧
      epdgEspRoute (s.onPacket sa conn true) sa = some conn := by
  simp [epdgRoute, epdgEspRoute, Server.onPacket]

/-- The UE sends requests and ESP over one of its FTTs, a response over that of the request. -/
def ueRoute (ftts : List Nat) (requestConn : Option Nat) : Option Nat :=
  requestConn.or ftts.head?

/-! ## Keep-alive and release (F.2.2.5 to F.2.2.7, F.2.3.1) -/

/-- The UE sends a keep-alive when nothing went over the FTT for FTT KAT seconds. -/
@[req "REQ-24302-F.2.2.5.2-001" "REQ-24302-F.2.2.5.2-002"]
def keepAliveDue (kat lastSent now : Nat) : Bool := decide (lastSent + kat ≤ now)

/-- The ePDG discards received keep-alives: nothing of it reaches IKEv2 or ESP. -/
@[req "REQ-24302-F.2.2.5.3-001"]
def epdgDeliver : Envelope → Option Envelope
  | .keepAlive => none
  | e => some e

theorem keepAlive_discarded (b : Bytes) (h : decode b = some .keepAlive) :
    (decode b).bind epdgDeliver = none := by simp [h, epdgDeliver]

/-- The FTT is released, by either end with a TLS close_notify, only once no IKE SA is left. -/
@[req "REQ-24302-F.2.2.6.2-001" "REQ-24302-F.2.2.6.3-001" "REQ-24302-F.2.2.7.2-001"
  "REQ-24302-F.2.2.7.3-001"]
def mayRelease (ikeSas : Nat) : Bool := ikeSas == 0

/-- The FTT_KAT of the reply, or a value in the default range [672, 840] seconds. -/
@[req "REQ-24302-F.2.3.1-003" "REQ-24302-F.2.3.1-004"]
def chooseKat (reply : Option Nat) (random : Nat) : Nat :=
  reply.getD (672 + random % 169)

theorem default_kat_range (r : Nat) : 672 ≤ chooseKat none r ∧ chooseKat none r ≤ 840 := by
  simp only [chooseKat, Option.getD_none]
  omega

/-- The UE asks with FTT_KAT in the CFG_REQUEST sent over an FTT, and the ePDG then answers
with it. -/
@[req "REQ-24302-F.2.3.1-001" "REQ-24302-F.2.3.1-002"]
def katReply (requested : Bool) (value : Nat) : Option Nat :=
  if requested then some value else none

theorem kat_negotiated (v r : Nat) : chooseKat (katReply true v) r = v := rfl

end FiveGLean.TS24302.Ftt
