/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Msg.Dispatch
import FiveGLean.TS24501.Msg.Typed
import FiveGLean.Interop.Crypto
import FiveGLean.Interop.Aka
import FiveGLean.Interop.Check

/-!
# Replaying the NAS signalling of a capture

`Nas.step` takes the NAS messages of one UE in capture order, as octets, and checks them
against the specification with the codec of `TS24501.Msg` and the security procedures of
`TS24501.Security`:

* every message, at every level of nesting, decodes and re-encodes to the same octets;
* AUTHENTICATION REQUEST and RESPONSE agree with 5G AKA for the subscriber's key;
* the MAC of every security protected message verifies, with a NAS COUNT accepted once,
  and the ciphered ones decipher to a message;
* the NAS message container of an initial message sent with a security context is ciphered
  (TS 24.501 4.4.6).

The expected values come from the specification and from the other implementation in the
capture, never from the model that is checked.
-/

namespace FiveGLean.Interop.Nas

open FiveGLean.Core FiveGLean.Crypto FiveGLean.TS24007 FiveGLean.TS24501
open FiveGLean.TS24501.Msg FiveGLean.TS24501.Security FiveGLean.Interop

/-- The NAS connection identifier of 3GPP access, used as BEARER (TS 33.501 6.4.3.1). -/
def bearer3gpp : Fin 32 := 1

/-- The state of the replay for one UE. -/
structure State where
  sub : Subscriber
  /-- The data in the USIM, where it differs from that of the network. -/
  ueSub : Option Subscriber := none
  /-- The last 5G AKA challenge. -/
  aka : Option Aka := none
  /-- The security context with which uplink messages are checked (the AMF's). -/
  ul : Option SecCtx := none
  /-- The security context with which downlink messages are checked (the UE's). -/
  dl : Option SecCtx := none
  /-- NAS COUNT of the last uplink message whose MAC verified. -/
  ulCount : Option NasCount := none
  checks : Array Check := #[]
  /-- The names of the messages, in order, with the protected ones opened. -/
  log : Array (Nat × String) := #[]
  /-- The octets and value of every message that was read, at every level of nesting. -/
  opened : Array (Nat × Bytes × NasPdu) := #[]

def State.check (s : State) (rule : String) (packet : Nat) (ok : Bool) (detail : String := "") :
    State :=
  { s with checks := s.checks.push ⟨rule, packet, ok, if ok then "" else detail⟩ }

def State.note (s : State) (packet : Nat) (name : String) : State :=
  { s with log := s.log.push (packet, name) }

def nameOf : NasPdu → String
  | .plain spec _ _ _ => spec.name
  | .unknown _ _ => "UNKNOWN"
  | .secured _ _ _ _ => "SECURITY PROTECTED"

/-- Decode octets as one NAS message and check that the model writes the same octets back. -/
def decodeChecked (s : State) (packet : Nat) (bytes : Bytes) : State × Option NasPdu :=
  match NasPdu.decode bytes with
  | .error _ => (s.check "nas.decode" packet false (toHex bytes), none)
  | .ok m =>
    let s := s.check "nas.decode" packet true
    let s := s.check "nas.reencode" packet (m.encode == bytes) (toHex m.encode)
    let s := { s with opened := s.opened.push (packet, bytes, m) }
    (s.check "nas.known" packet (nameOf m != "UNKNOWN") (toHex bytes), some m)

/-- The first imperative value of the body that is an octet string, at position `i`. -/
def impOctets (b : Body) (i : Nat) : Option Bytes :=
  match b.imp[i]? with
  | some (.octets v) => some v
  | _ => none

def impHalf (b : Body) (i : Nat) : Option (Fin 16) :=
  match b.imp[i]? with
  | some (.half v) => some v
  | _ => none

/-- The name of a message, with its 5GMM cause for REGISTRATION REJECT, SERVICE REJECT,
AUTHENTICATION FAILURE and 5GMM STATUS, which carry it as the first imperative value. -/
def describe (spec : MsgSpec) (b : Body) : String :=
  if spec.proto == L3Protocol.fiveGMM &&
      [0x44, 0x4D, 0x59, 0x64].contains spec.messageType then
    match impOctets b 0 with
    | some [cause] => s!"{spec.name} cause {cause.toNat}"
    | _ => spec.name
  else spec.name

/-- AUTHENTICATION REQUEST: the challenge is genuine for the subscriber's key. -/
def onAuthRequest (s : State) (packet : Nat) (b : Body) : State :=
  match impOctets b 2, getT3 0x21 b.ies, getT4 0x20 b.ies with
  | some abba, some rand, some autn =>
    let aka := Aka.compute s.sub rand autn abba
    let s := s.check "aka.autn-mac" packet aka.macOk "MAC-A of AUTN does not verify"
    let s := s.check "aka.separation-bit" packet aka.separationBit "AMF separation bit is 0"
    { s with aka := some aka }
  | _, _, _ => s.check "aka.challenge" packet false "no RAND, AUTN and ABBA"

/-- AUTHENTICATION RESPONSE: RES* is the one of TS 33.501 A.4. -/
def onAuthResponse (s : State) (packet : Nat) (b : Body) : State :=
  match s.aka, getT4 0x2D b.ies with
  | some aka, some res =>
    s.check "aka.res-star" packet (res == aka.resStar)
      s!"UE {toHex res}, expected {toHex aka.resStar}"
  | _, _ => s.check "aka.res-star" packet false "no challenge or no RES*"

/-- AUTHENTICATION FAILURE: a UE that could not verify the MAC of AUTN must answer with cause
#20 (MAC failure), and one that asks for resynchronisation (#21) must send an AUTS that the
network accepts (TS 33.501 6.1.3.3, TS 33.102 6.3.3). -/
def onAuthFailure (s : State) (packet : Nat) (b : Body) : State :=
  match s.aka, impOctets b 0 with
  | some aka, some [cause] =>
    if cause == 21 then
      match getT4 0x30 b.ies with
      | some auts =>
        s.check "aka.auts-mac" packet (autsValid s.sub aka.rand auts)
          "MAC-S of AUTS does not verify with the subscriber's key"
      | none => s.check "aka.auts-mac" packet false "synch failure without AUTS"
    else
      -- the MAC is checked by the USIM, with its key
      let macOk := (Aka.compute (s.ueSub.getD s.sub) aka.rand aka.autn [0, 0]).macOk
      s.check "aka.failure-cause" packet (cause == 20 && !macOk) s!"cause {cause}"
  | _, _ => s.check "aka.failure-cause" packet false "no challenge or no cause"

/-- SECURITY MODE COMMAND with a new security context: the context that follows from the last
authentication and the selected algorithms (TS 24.501 5.4.2.3). -/
def installContext (s : State) (packet : Nat) (b : Body) : State :=
  match s.aka, impOctets b 0, impHalf b 1 with
  | some aka, some [algs], some ksi =>
    let integrity : Fin 8 := ⟨algs.toNat % 8, Nat.mod_lt _ (by decide)⟩
    let ciphering : Fin 8 := ⟨algs.toNat / 16 % 8, Nat.mod_lt _ (by decide)⟩
    let value : Fin 7 := ⟨ksi.val % 8 % 7, Nat.mod_lt _ (by decide)⟩
    let ctx := { SecCtx.partialNative value aka.kamf with algs := some ⟨integrity, ciphering⟩ }
    let s := s.check "sec.algorithms" packet (integrity == 2)
      s!"integrity algorithm {integrity.val} is not replayed"
    { s with ul := some ctx, dl := some ctx }
  | _, _, _ => s.check "sec.smc" packet false "SECURITY MODE COMMAND without a challenge"

/-- Messages that are only handled in the plain form that they carry. -/
def onPlain (s : State) (packet : Nat) (spec : MsgSpec) (b : Body) : State :=
  if spec.proto == L3Protocol.fiveGMM then
    -- A 5GSM message that the AMF cannot forward comes back in DL NAS TRANSPORT with
    -- cause #90 or #91 (TS 24.501 5.4.5.3.2), not in a 5GMM STATUS.
    if spec.messageType == 0x64 && (impOctets b 0 == some [90] || impOctets b 0 == some [91]) then
      s.check "nas.not-forwarded" packet false "cause #90 or #91 in a 5GMM STATUS"
    else if spec.messageType == 0x56 then onAuthRequest s packet b
    else if spec.messageType == 0x57 then onAuthResponse s packet b
    else if spec.messageType == 0x59 then onAuthFailure s packet b
    else s
  else s

/-- The payload of UL or DL NAS TRANSPORT of type N1 SM information is a 5GSM message. -/
def onPayload (s : State) (packet : Nat) (spec : MsgSpec) (b : Body) : State :=
  if spec.proto == L3Protocol.fiveGMM && (spec.messageType == 0x67 || spec.messageType == 0x68) then
    match impHalf b 0, impOctets b 2 with
    | some t, some payload =>
      if t == 1 then
        let (s, m) := decodeChecked s packet payload
        match m with
        | some m => s.note packet s!"  5GSM {nameOf m}"
        | none => s
      else s
    | _, _ => s.check "nas.transport" packet false "no payload container"
  else s

/-- Whether octets read as a plain 5GMM message. -/
def readable (v : Bytes) : Bool :=
  match NasPdu.decode v with
  | .ok (.plain inner _ _ _) => decide (inner.proto = L3Protocol.fiveGMM)
  | _ => false

/-- The NAS message container (IEI 0x71). In an initial NAS message sent with a security
context its value is ciphered with the NAS COUNT of that message (TS 24.501 4.4.6); in a
SECURITY MODE COMPLETE the whole message is already ciphered. -/
def onContainer (s : State) (packet : Nat) (outer : MsgSpec) (ciphered : Bool) (count : NasCount)
    (ctx : SecCtx) (dir : Security.Direction) (b : Body) : State :=
  match getT6 0x71 b.ies with
  | none => s
  | some value =>
    -- REGISTRATION, DEREGISTRATION, SERVICE and CONTROL PLANE SERVICE REQUEST
    let initial := outer.proto == L3Protocol.fiveGMM &&
      [0x41, 0x45, 0x4C, 0x4F].contains outer.messageType
    let value' :=
      if initial && !ciphered then
        match ctx.algs with
        | some algs => applyCipher nasAlgorithms algs ctx.kamf count bearer3gpp dir value
        | none => value
      else value
    let s := if initial && !ciphered then
        s.check "sec.container-ciphered" packet (readable value' && !readable value)
          s!"container of an initial message in clear, deciphers to {toHex value'}"
      else s
    let plain := if readable value' then value' else value
    let (s, m) := decodeChecked s packet plain
    match m with
    | some m => s.note packet s!"  container: {nameOf m}"
    | none => s

/-- A security protected message: check it, open it, and replay what it carries. -/
def onProtected (s : State) (packet : Nat) (dir : Security.Direction) (sht : Fin 16) (mac : Bytes)
    (sqn : UInt8) (inner : Bytes) : State :=
  let shtKind : Sht := match sht.val with
    | 1 => .integrity
    | 2 => .integrityCiphered
    | 3 => .integrityNew
    | 4 => .integrityCipheredNew
    | _ => .plain
  -- A SECURITY MODE COMMAND with a new context is integrity protected but not ciphered: it
  -- is read first, because it names the algorithms that verify it.
  let s := if shtKind = .integrityNew then
      match NasPdu.decode inner with
      | .ok (.plain spec _ _ b) =>
        if spec.messageType == 0x5D then installContext s packet b else s
      | _ => s
    else s
  match (if dir = .uplink then s.ul else s.dl) with
  | none =>
    -- No context: only the uplink initial message protected with an older context.
    s.check "sec.context" packet false "protected message without a security context"
  | some ctx =>
    let sealedMsg : Sealed := ⟨shtKind, macOfBytes mac, ⟨sqn.toNat, sqn.toNat_lt⟩, inner⟩
    match Security.check nasAlgorithms ctx bearer3gpp dir false .higher sealedMsg with
    | .fail => s.check "sec.mac" packet false s!"MAC or NAS COUNT check failed, sqn {sqn.toNat}"
    | .ok plain count ctx' =>
      let s := s.check "sec.mac" packet true
      let s := if dir = .uplink then { s with ul := some ctx', ulCount := some count }
        else { s with dl := some ctx' }
      -- A message whose header says ciphered but that was sent in clear is discarded
      -- (TS 24.501 4.4.5).
      if shtKind.ciphered && readable inner && !readable plain then
        (s.check "sec.ciphered" packet false
          "the header says ciphered but the message is in clear").note packet
          "  sent in clear, discarded"
      else
      let s := if shtKind.ciphered then s.check "sec.ciphered" packet true else s
      let (s, m) := decodeChecked s packet plain
      match m with
      | some (.plain spec _ _ b) =>
        let s := s.note packet (describe spec b)
        let s := onPlain s packet spec b
        let s := onContainer s packet spec shtKind.ciphered count ctx' dir b
        onPayload s packet spec b
      | some m => s.note packet (nameOf m)
      | none => s

/-- One NAS message of the UE, as octets. -/
def step (s : State) (packet : Nat) (dir : Security.Direction) (bytes : Bytes) : State :=
  let (s, m) := decodeChecked s packet bytes
  match m with
  | some (.plain spec _ _ b) =>
    let s := s.note packet (describe spec b)
    let s := onPlain s packet spec b
    onPayload s packet spec b
  | some (.secured sht mac sqn inner) => onProtected s packet dir sht mac sqn inner
  | _ => s

end FiveGLean.Interop.Nas
