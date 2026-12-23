/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Aka

/-!
# TS 24.501 clause 5.4.1.2: EAP based primary authentication and key agreement

The procedure is always initiated and controlled by the network. The AUSF (or
the AAA server of the credentials holder or of the default credentials server,
through the AUSF) is the EAP server, the AMF is the EAP authenticator and the
UE is the EAP peer. The EAP-request message is carried from the AMF to the UE in
an AUTHENTICATION REQUEST message together with the ngKSI and the ABBA (EAP
message reliable transport, clause 5.4.1.2.4), the EAP-response in an
AUTHENTICATION RESPONSE. The final EAP-success or EAP-failure is carried in a
SECURITY MODE COMMAND, in an AUTHENTICATION RESULT, in an AUTHENTICATION REJECT
or in the response of the initial 5GMM procedure (EAP result message transport,
clause 5.4.1.2.5). On success both sides hold a new partial native 5G NAS
security context, which a security mode control procedure then takes into use.

The EAP method on the UE side (`Peer`) and the EAP server on the network side
(`Ausf`) are parameters of the model, as are the key derivations of TS 33.501
(`KeyDeriv`). `akaPrimePeer` and `akaPrimeServer` are reference
implementations of the rules that clause 5.4.1.2.2 gives for EAP-AKA'; their
USIM and codecs are again parameters. Decisions that the clause leaves to the
network or to the implementation ("may", "should", "up to the UE
implementation") are fields of `UeConfig` and `AmfConfig` or inputs of the
machines. The UE side (`ue`) and the AMF side (`amf`) are timed machines over
the timers of clause 10.2, composed by `system`.

The entity that runs the UE side is a UE, or a W-AGF acting on behalf of an N5GC
device (clause 5.4.1.2.3B) or a 5G-RG acting on behalf of an AUN3 device
(clause 5.4.1.2.3C), which do not use the ngKSI and the ABBA and derive no 5G
key (`PeerKind`).

Theorems (`MM/EapProofs.lean`): the AMF retransmits a request at most four
times; both sides store the same new partial native context after a successful
run; the key used for SOR verification changes only upon an EAP-success, an
EAP-failure removes the partial native context created during the exchange, and
the UE never takes a context into use by itself.
-/

namespace FiveGLean.TS24501.MM.Eap

open FiveGLean.Core FiveGLean.TS24501.Security

/-! ## Support of the procedures -/

/-- The primary authentication and key agreement procedures. -/
inductive PrimaryAuth where
  | fiveGAka
  | eap
  deriving DecidableEq, Repr

/-- The UE and the AMF support both procedures (clause 5.4.1.1). -/
@[req "REQ-24501-5.4.1.1-001"]
def supportedPrimaryAuth : List PrimaryAuth := [.fiveGAka, .eap]

/-- The AMF sets the retransmission timer of the EAP authenticator
(IETF RFC 3748 clause 4.3) to an infinite value: `none` is "never". The
retransmissions of an EAP-request are those of the AUTHENTICATION REQUEST by
T3560 (clause 5.4.1.2.4.4), which repeat the same message. -/
@[req "REQ-24501-5.4.1.2.1-001"]
def authenticatorRetransmission : Option Nat := none

/-! ## Messages -/

/-- The final EAP message. -/
inductive Outcome where
  | success
  | failure
  deriving DecidableEq, Repr

/-- The message that carries an EAP-success or an EAP-failure other than an
AUTHENTICATION REJECT: the SECURITY MODE COMMAND (for an EAP-success when the
AMF intends to initiate a security mode control procedure), an AUTHENTICATION
RESULT, or the response of the initial 5GMM procedure (for an EAP-failure). -/
inductive Carrier where
  | authResult
  | securityModeCommand
  | procedureResponse
  deriving DecidableEq, Repr

/-- Downlink messages. -/
inductive Dl where
  /-- AUTHENTICATION REQUEST: ngKSI, ABBA and an EAP-request message with its
  EAP identifier. -/
  | request (ksi : Ksi) (abba : Bytes) (eid : Nat) (body : Bytes)
  /-- EAP-success or EAP-failure with the ngKSI, the ABBA (with an
  EAP-success) and, for a 5G-RG acting on behalf of an AUN3 device, the AUN3
  device security key (clause 5.4.1.2.5.2). -/
  | final (carrier : Carrier) (ksi : Ksi) (abba : Option Bytes) (o : Outcome)
      (aun3Key : Option Bytes)
  /-- AUTHENTICATION REJECT with an EAP-failure and its ngKSI, and whether it
  was successfully integrity checked by the NAS. -/
  | reject (ksi : Ksi) (integrityChecked : Bool)
  deriving DecidableEq, Repr

/-- Uplink messages. -/
inductive Ul where
  /-- AUTHENTICATION RESPONSE with an EAP-response message. -/
  | response (eid : Nat) (body : Bytes)
  /-- AUTHENTICATION FAILURE with 5GMM cause #71 "ngKSI already in use". -/
  | ksiInUse
  deriving DecidableEq, Repr

/-- The ABBA value of this release: length 2 and contents 0000H (clause
5.4.1.2.4.2). -/
@[req "REQ-24501-5.4.1.2.4.2-004"]
def abba : Bytes := Aka.abbaThisRelease

/-- The entity that runs the UE side of the procedure. -/
inductive PeerKind where
  /-- A UE. -/
  | ue
  /-- A W-AGF acting on behalf of an N5GC device: it does not use the ngKSI and
  the ABBA and does not forward them to the device, and neither the device nor
  the AUSF derive 5G keys. -/
  | wagf
  /-- A 5G-RG acting on behalf of an AUN3 device: as the W-AGF, and it derives
  the pairwise master key from the key sent with the EAP-success. -/
  | rg
  deriving DecidableEq, Repr

/-! ## The EAP method and the key derivation (parameters) -/

/-- What the NAS layer establishes before the EAP method handles an
EAP-request: whether a USIM is present, the serving network name (SNN)
constructed from the PLMN or SNPN identity that the UE uses, and whether the
key material to generate is the MSK (instead of the EMSK). -/
structure PeerCtx where
  usimPresent : Bool
  expectedSnn : Option Bytes
  useMsk : Bool
  deriving DecidableEq, Repr

/-- The result of the EAP method for an EAP-request. -/
inductive PeerResult where
  /-- The request was handled: the EAP-response body and, when handling it
  generated key material, the EMSK or MSK (as selected by `PeerCtx.useMsk`). -/
  | ok (body : Bytes) (keyMaterial : Option Bytes)
  /-- The UE detected an error during the handling of the request (for
  EAP-AKA': SNN check failure or AUTN not accepted, synchronization failure,
  other error, no USIM; for EAP-TLS: the server certificate is not accepted;
  for other methods: the UE fails to authenticate the network): the body of
  the EAP-response that reports it. -/
  | error (body : Bytes)
  deriving DecidableEq, Repr

/-- The EAP method on the UE side: the UE may support acting as peer of
EAP-AKA', of EAP-TLS, of another method that supports mutual authentication,
or of EAP-TTLS. -/
@[req "REQ-24501-5.4.1.2.3.1-001" "REQ-24501-5.4.1.2.3A.1-001" "REQ-24501-5.4.1.2.3A.2-001"]
abbrev Peer := PeerCtx → Bytes → PeerResult

/-- The key derivations of TS 33.501: K_AUSF from the EMSK or the MSK, K_SEAF
from K_AUSF, K_AMF from the ABBA and K_SEAF, and the pairwise master key of an
AUN3 device from the master session key or K_WAGF. The SUPI used in the
derivation of K_AMF is part of the function. -/
structure KeyDeriv where
  kausf : Bytes → Bytes
  kseaf : Bytes → Bytes
  kamf : Bytes → Bytes → Bytes
  pmk : Bytes → Bytes

/-- The keys that the EAP server can provide for an AUN3 device: the Master
session key (device without 5G key hierarchy support) and K_WAGF (device with
5G key hierarchy support; clauses 5.4.1.2.3C.1 and 5.4.1.2.5.2). -/
structure Aun3Keys where
  msk : Option Bytes
  kwagf : Option Bytes
  deriving DecidableEq, Repr

/-- The key for the AUN3 device security key IE: the Master session key if the
AUN3 device does not support 5G key hierarchy, K_WAGF if it does. -/
@[req "REQ-24501-5.4.1.2.5.2-004" "REQ-24501-5.4.1.2.5.2-005" "REQ-24501-5.4.1.2.3C.1-017"
  "REQ-24501-5.4.1.2.3C.1-018"]
def aun3KeyFor (keyHierarchy : Bool) (k : Aun3Keys) : Option Bytes :=
  if keyHierarchy then k.kwagf else k.msk

/-- A reply of the EAP server to the AMF. -/
inductive AusfReply where
  /-- An EAP-request with its identifier. -/
  | request (eid : Nat) (body : Bytes)
  /-- EAP-success with K_SEAF (none when no 5G key is derived, for an N5GC or
  AUN3 device) and the keys for an AUN3 device (the Master session key and
  K_WAGF; the AMF selects one, `aun3KeyFor`). -/
  | success (kseaf : Option Bytes) (aun3 : Aun3Keys)
  | failure
  deriving DecidableEq, Repr

/-- The EAP server reached through the AMF (N12): the AUSF, or the AAA server
of the credentials holder or of the default credentials server through the
AUSF. `start` initiates the procedure for a serving network name and `respond`
handles an EAP-response. An AUSF that acts as EAP server generates the EMSK, the
K_AUSF from the EMSK and K_SEAF from K_AUSF; the AAA server generates the MSK
(clauses 5.4.1.2.2.5, 5.4.1.2.3.1, 5.4.1.2.3A.1). The AUSF may support EAP-AKA',
EAP-TLS, other methods, EAP-TTLS, and for N5GC and AUN3 devices at least one
method of TS 33.501 annex O or Z. -/
@[req "REQ-24501-5.4.1.2.3.1-002" "REQ-24501-5.4.1.2.3.1-003" "REQ-24501-5.4.1.2.3.1-009"
  "REQ-24501-5.4.1.2.3.1-010" "REQ-24501-5.4.1.2.3.1-015" "REQ-24501-5.4.1.2.3A.1-002"
  "REQ-24501-5.4.1.2.3A.1-003" "REQ-24501-5.4.1.2.3A.1-009" "REQ-24501-5.4.1.2.3A.1-010"
  "REQ-24501-5.4.1.2.3A.1-015" "REQ-24501-5.4.1.2.3A.2-002" "REQ-24501-5.4.1.2.3A.2-003"
  "REQ-24501-5.4.1.2.3B.1-001" "REQ-24501-5.4.1.2.3C.1-001"]
structure Ausf (σ : Type) where
  init : σ
  start : σ → Bytes → σ × AusfReply
  respond : σ → Nat → Bytes → σ × AusfReply

/-! ## EAP-AKA' (clause 5.4.1.2.2) -/

/-- EAP-AKA' requests as the NAS layer needs to see them. -/
inductive AkaPrimeReq where
  /-- EAP-Request/Identity. -/
  | eapIdentity
  /-- EAP-Request/AKA'-Identity, with AT_PERMANENT_REQ or not. -/
  | akaIdentity (permanentReq : Bool)
  /-- EAP-request/AKA'-challenge: AT_KDF, the network name of AT_KDF_INPUT,
  RAND, AUTN, and the presence of AT_RESULT_IND. -/
  | challenge (kdf : Nat) (networkName rand autn : Bytes) (resultInd : Bool)
  /-- EAP-request/AKA'-notification: `true` for the notification that follows
  AT_RESULT_IND (clause 5.4.1.2.2.5), `false` for the notification that implies
  failure (clause 5.4.1.2.2.9). -/
  | notification (success : Bool)
  deriving DecidableEq, Repr

/-- EAP-AKA' responses. -/
inductive AkaPrimeRsp where
  | identity (ident : Bytes)
  | challenge (res : Bytes) (resultInd : Bool)
  /-- EAP-response/AKA'-authentication-reject. -/
  | authReject
  /-- EAP-response/AKA'-synchronization-failure with AUTS. -/
  | syncFailure (auts : Bytes)
  /-- EAP-response/AKA'-client-error, with the code "unable to process
  packet" or another. -/
  | clientError (unableToProcess : Bool)
  | notification
  deriving DecidableEq, Repr

/-- The encoding of EAP-AKA' messages (IETF RFC 5448), a parameter. -/
structure AkaPrimeCodec where
  parseReq : Bytes → Option AkaPrimeReq
  encodeReq : AkaPrimeReq → Bytes
  parseRsp : Bytes → Option AkaPrimeRsp
  encodeRsp : AkaPrimeRsp → Bytes

/-- What the USIM and the ME find for a challenge. -/
inductive UsimOutcome where
  /-- RES, and the EMSK (or MSK) derived from CK' and IK'. -/
  | ok (res material : Bytes)
  /-- AUTN is not accepted (IETF RFC 5448 clause 3.2). -/
  | autnRejected
  /-- The sequence number in AUTN is not correct, with AUTS. -/
  | syncFailure (auts : Bytes)
  /-- Another error during the handling. -/
  | otherError
  deriving DecidableEq, Repr

/-- The EAP-AKA' peer: the USIM (given whether to generate the MSK, RAND, AUTN
and the network name), the identity that the UE provides (TS 33.501 clause
F.2), whether it includes AT_RESULT_IND, and the codec. -/
structure AkaPrimeUe where
  codec : AkaPrimeCodec
  usim : Bool → Bytes → Bytes → Bytes → UsimOutcome
  identity : Bytes
  resultInd : Bool

/-- The UE as EAP-AKA' peer. An EAP-request/AKA'-challenge is handled only if a
USIM is present. The only key derivation function supported is 1: for another
AT_KDF value the UE acts as for an incorrect AUTN (clause 5.4.1.2.2.12), that
is, with the authentication-reject, without calling the USIM. For AT_KDF 1 the
network name of AT_KDF_INPUT must be the SNN constructed from the PLMN or SNPN
identity (`PeerCtx.expectedSnn`).
If the SNN check fails or AUTN is not accepted the response is the
authentication-reject; with a correct SNN and a wrong sequence number it is the
synchronization-failure; with another error, or with no USIM, the client-error.
Otherwise the response is the challenge response, which includes AT_RESULT_IND
only if the request did and the UE chooses to. A notification is answered with a
notification. An EAP-Request/Identity and an EAP-Request/AKA'-Identity are
answered with the identity, except that an AT_PERMANENT_REQ is answered with the
client-error "unable to process packet". -/
@[req "REQ-24501-5.4.1.2.2.1-001" "REQ-24501-5.4.1.2.2.1-004" "REQ-24501-5.4.1.2.2.2-008"
  "REQ-24501-5.4.1.2.2.3-001" "REQ-24501-5.4.1.2.2.3-002" "REQ-24501-5.4.1.2.2.3-003"
  "REQ-24501-5.4.1.2.2.3-008" "REQ-24501-5.4.1.2.2.4-001" "REQ-24501-5.4.1.2.2.4-002"
  "REQ-24501-5.4.1.2.2.4-003" "REQ-24501-5.4.1.2.2.4-004" "REQ-24501-5.4.1.2.2.6-001"
  "REQ-24501-5.4.1.2.2.6B-001" "REQ-24501-5.4.1.2.2.6B-002" "REQ-24501-5.4.1.2.2.6B-003"
  "REQ-24501-5.4.1.2.2.6B-004" "REQ-24501-5.4.1.2.2.6B-005" "REQ-24501-5.4.1.2.2.12-001"]
def akaPrimePeer (p : AkaPrimeUe) : Peer := fun ctx body =>
  match p.codec.parseReq body with
  | none => .error (p.codec.encodeRsp (.clientError false))
  | some .eapIdentity => .ok (p.codec.encodeRsp (.identity p.identity)) none
  | some (.akaIdentity perm) =>
    if perm then .ok (p.codec.encodeRsp (.clientError true)) none
    else .ok (p.codec.encodeRsp (.identity p.identity)) none
  | some (.notification _) => .ok (p.codec.encodeRsp .notification) none
  | some (.challenge kdf nn rand autn ri) =>
    if !ctx.usimPresent then .error (p.codec.encodeRsp (.clientError false))
    else if kdf ≠ 1 then .error (p.codec.encodeRsp .authReject)
    else if ctx.expectedSnn ≠ some nn then .error (p.codec.encodeRsp .authReject)
    else
      match p.usim ctx.useMsk rand autn nn with
      | .autnRejected => .error (p.codec.encodeRsp .authReject)
      | .syncFailure auts => .error (p.codec.encodeRsp (.syncFailure auts))
      | .otherError => .error (p.codec.encodeRsp (.clientError false))
      | .ok res m => .ok (p.codec.encodeRsp (.challenge res (ri && p.resultInd))) (some m)

/-- An authentication vector for EAP-AKA': RAND, AUTN, the expected RES and the
EMSK (AUSF as EAP server) or MSK (AAA server as EAP server). -/
structure AkaPrimeVector where
  rand : Bytes
  autn : Bytes
  xres : Bytes
  material : Bytes
  deriving DecidableEq, Repr

/-- The EAP-AKA' server: the vector for a serving network name (and the AUTS of
a synchronization failure), the key derivations, whether it includes
AT_RESULT_IND in the challenge, and whether it starts with an identification
request. -/
structure AkaPrimeServer where
  codec : AkaPrimeCodec
  vector : Bytes → Option Bytes → AkaPrimeVector
  keys : KeyDeriv
  resultInd : Bool
  identification : Option AkaPrimeReq

/-- The phase of the EAP-AKA' server. -/
inductive SrvPhase where
  | idle
  | identity (snn : Bytes)
  | challenge (snn : Bytes) (v : AkaPrimeVector)
  | notification (ok : Bool) (v : AkaPrimeVector)
  | done
  deriving DecidableEq, Repr

/-- The state of the EAP-AKA' server: the phase and the next EAP identifier. -/
structure SrvSt where
  phase : SrvPhase
  next : Nat
  deriving DecidableEq, Repr

/-- EAP-success: the EMSK or MSK gives K_AUSF (for the AAA server, the AUSF
derives K_AUSF from the MSK it receives), K_SEAF is derived from K_AUSF and
provided to the AMF. -/
@[req "REQ-24501-5.4.1.2.2.5-001" "REQ-24501-5.4.1.2.2.5-002"]
def srvSuccess (c : AkaPrimeServer) (v : AkaPrimeVector) : AusfReply :=
  .success (some (c.keys.kseaf (c.keys.kausf v.material))) ⟨none, none⟩

/-- The EAP-request/AKA'-challenge: AT_KDF is 1 and AT_KDF_INPUT is the SNN. -/
@[req "REQ-24501-5.4.1.2.2.2-001" "REQ-24501-5.4.1.2.2.2-002" "REQ-24501-5.4.1.2.2.2-003"]
def srvChallenge (c : AkaPrimeServer) (snn : Bytes) (auts : Option Bytes) (st : SrvSt) :
    SrvSt × AusfReply :=
  let v := c.vector snn auts
  (⟨.challenge snn v, st.next + 1⟩,
    .request st.next (c.codec.encodeReq (.challenge 1 snn v.rand v.autn c.resultInd)))

/-- The AUSF or AAA server as EAP-AKA' server. It sends an EAP-Request/Identity
or EAP-Request/AKA'-Identity first if it decides to identify the UE, and then
the challenge. After a correct challenge response it sends an
EAP-request/AKA'-notification when AT_RESULT_IND was included in the request and
in the response, and the EAP-success otherwise. After a challenge response that
is not successful it sends a notification that implies failure (`notification
false`, clause 5.4.1.2.2.9, as opposed to the success notification that follows
AT_RESULT_IND, clause 5.4.1.2.2.5); on the answer to
a notification it sends the EAP-success if the challenge was handled
successfully and the EAP-failure otherwise. A synchronization failure restarts
the challenge with the AUTS, and an authentication-reject or client-error ends
with an EAP-failure. -/
@[req "REQ-24501-5.4.1.2.2.1-002" "REQ-24501-5.4.1.2.2.1-003" "REQ-24501-5.4.1.2.2.5-003"
  "REQ-24501-5.4.1.2.2.5-004" "REQ-24501-5.4.1.2.2.6A-001" "REQ-24501-5.4.1.2.2.7-001"
  "REQ-24501-5.4.1.2.2.9-001" "REQ-24501-5.4.1.2.2.10-001"]
def akaPrimeServer (c : AkaPrimeServer) : Ausf SrvSt where
  init := ⟨.idle, 0⟩
  start := fun st snn =>
    match c.identification with
    | some q => (⟨.identity snn, st.next + 1⟩, .request st.next (c.codec.encodeReq q))
    | none => srvChallenge c snn none st
  respond := fun st _ body =>
    let notif : Bool → SrvPhase → SrvSt × AusfReply := fun ok ph =>
      (⟨ph, st.next + 1⟩, .request st.next (c.codec.encodeReq (.notification ok)))
    match st.phase, c.codec.parseRsp body with
    | .identity snn, some (.identity _) => srvChallenge c snn none st
    | .challenge _ v, some (.challenge res ind) =>
      if res = v.xres then
        if c.resultInd && ind then notif true (.notification true v)
        else (⟨.done, st.next⟩, srvSuccess c v)
      else notif false (.notification false v)
    | .challenge snn _, some (.syncFailure auts) => srvChallenge c snn (some auts) st
    | .notification true v, some .notification => (⟨.done, st.next⟩, srvSuccess c v)
    | _, _ => (⟨.done, st.next⟩, .failure)

/-! ## UE side -/

/-- Inputs of the UE from its 5GMM layer and from the lower layers. -/
inductive UeIn where
  /-- The UE enters 5GMM-IDLE mode (lower layer failure, release of the N1 NAS
  signalling connection, inter-system change to S1 mode). -/
  | enterIdle
  /-- A SECURITY MODE COMMAND was received (clause 5.4.1.2.4.5, emergency). -/
  | securityModeCommand
  /-- Transmission failure of the AUTHENTICATION RESPONSE or FAILURE indicated
  by the lower layers, and whether the current TAI is in the TAI list. -/
  | transmissionFailure (taiInList : Bool)
  deriving DecidableEq, Repr

/-- What the UE reports to its 5GMM layer and to the lower layers. -/
inductive UeOut where
  /-- The actions of the AKA procedure that the EAP procedure shares: release
  and bar the cell, re-initiate registration, abort, handle as cause #3, SNPN
  selection, start T3247, and so on. -/
  | base (o : Aka.UeOut)
  /-- The UE considers the procedure complete, after an EAP-success or an
  EAP-failure. -/
  | complete (o : Outcome)
  /-- The UE considers itself registered for emergency services. -/
  | registeredForEmergency
  deriving DecidableEq, Repr

/-- The UE's procedure state. -/
structure UeEap where
  /-- The last EAP-request answered: its identifier, the EAP-response body, and
  whether the response reported an error (duplicate detection). -/
  last : Option (Nat × Bytes × Bool)
  /-- Number of consecutive EAP-based authentication failures. -/
  failures : Nat
  /-- The retransmission timers stopped at the first failure. -/
  suspended : List UeTimer
  /-- The key material (EMSK or MSK) of the last request that generated some. -/
  material : Option Bytes
  /-- The ngKSI of the partial native context created during the exchange. -/
  created : Option Ksi
  /-- The new K_AUSF and K_SEAF, not valid until an EAP-success. -/
  fresh : Option (Bytes × Bytes)
  /-- The valid K_AUSF and K_SEAF (annex C). -/
  valid : Option (Bytes × Bytes)
  sorCounter : Nat
  uparCounter : Nat
  /-- The pairwise master key of a 5G-RG acting on behalf of an AUN3 device. -/
  pmk : Option Bytes
  deriving DecidableEq, Repr

/-- The state at the start of the procedure, with no valid keys. -/
def UeEap.init : UeEap := ⟨none, 0, [], none, none, none, none, 0, 0, none⟩

/-- Model parameters of the UE side. -/
structure UeConfig where
  peer : Peer
  keys : KeyDeriv
  kind : PeerKind
  usimPresent : Bool
  /-- The serving network name constructed from a PLMN or SNPN identity
  (clause 9.12.1). -/
  snnOf : Bytes → Bytes
  /-- The UE operates in SNPN access operation mode. -/
  snpnMode : Bool
  /-- The default UE credentials for primary authentication (used when the UE is
  registering or registered for onboarding services in SNPN), or the
  credentials of the selected entry of the "list of subscriber data" (otherwise),
  contain an indication to use MSK for the derivation of K_AUSF. -/
  defaultCredsMsk : Bool
  entryCredsMsk : Bool
  /-- The ME generates a new K_AUSF, K_SEAF and K_AMF when it handles the
  EAP-request that results in an EMSK or MSK ("may"); otherwise it does so when
  it receives the EAP-success. -/
  generateEarly : Bool
  timers : TimerConfig UeTimer
  access : Access
  /-- The UE has an emergency PDU session established or is establishing one. -/
  emergency : Bool
  trigger : Aka.Trigger
  mobility : Aka.Mobility
  t3245Configured : Bool
  singleRegistration : Bool
  /-- The value drawn for T3247, in ticks; `t3247Ticks` constrains it to 30 to
  60 minutes. -/
  t3247 : Nat
  /-- Number of ticks in a minute. -/
  ticksPerMinute : Nat
  /-- The EAP method uses the credentials of the USIM (EAP-AKA' and EAP-TLS,
  clauses 5.4.1.2.2.11 and 5.4.1.2.3.1): the USIM is then considered invalid and
  the single-registration EMM handling applies on an AUTHENTICATION REJECT. The
  other methods (clause 5.4.1.2.3A.1) invalidate only the entry of the "list of
  subscriber data". -/
  usimCredentials : Bool
  /-- The current TAI is in the TAI list when the response is sent, and the UE
  discards the AUTHENTICATION RESPONSE when it is not (clause 5.4.1.2.4.5 item
  f, "may"). -/
  taiInList : Bool
  discardOnTaiChange : Bool
  /-- Discard an AUTHENTICATION REJECT without integrity protection unless T3520
  is running, as clause 5.4.1.3.5 does for 5G AKA. Clause 5.4.1.2.2.11 states no
  such condition: the default is `false`. -/
  guardUnprotectedReject : Bool

/-- The SNN that the EAP-AKA' network name must equal: it is constructed from
the PLMN identity (or SNPN identity of the selected SNPN) that the UE uses, which
depends on the handovers since the UE entered 5GMM-CONNECTED mode when not
operating in SNPN access operation mode (the choice of identity is that of
`Aka.servingNetworkId`: the selected PLMN until the first handover; then the
broadcast identity of a non shared cell, or the identity of the valid 5G-GUTI, or
else of the valid 4G-GUTI, in a shared cell). When operating in SNPN access
operation mode it is the identity of the selected SNPN (`UeMm.servingNet`),
whatever the handovers. -/
@[req "REQ-24501-5.4.1.2.2.2-009" "REQ-24501-5.4.1.2.2.2-010" "REQ-24501-5.4.1.2.2.2-011"
  "REQ-24501-5.4.1.2.2.2-012" "REQ-24501-5.4.1.2.2.2-013" "REQ-24501-5.4.1.2.2.2-014"]
def expectedSnn (cfg : UeConfig) (u : UeMm) : Option Bytes :=
  if cfg.snpnMode then some (cfg.snnOf u.servingNet)
  else some (cfg.snnOf (Aka.servingNetworkId cfg.mobility))

/-- The value of T3247 that the UE starts on an AUTHENTICATION REJECT without
integrity protection: the configured value, constrained to the range between 30
minutes and 60 minutes. "If the timer is not running" is checked by the receiver
of the `startT3247` output, the 5GMM layer that owns T3247 (a timer of
TS 24.008). -/
@[req "REQ-24501-5.4.1.2.2.11-016" "REQ-24501-5.4.1.2.3.1-033" "REQ-24501-5.4.1.2.3A.1-027"
  "REQ-24501-5.4.1.2.3B.1-011" "REQ-24501-5.4.1.2.3C.1-011"]
def t3247Ticks (cfg : UeConfig) : Nat :=
  max (30 * cfg.ticksPerMinute) (min (60 * cfg.ticksPerMinute) cfg.t3247)

/-- The key material to generate is the MSK if the UE operates in SNPN access
operation mode and the credentials in use (the default UE credentials for
onboarding services, otherwise those of the selected entry) contain an
indication to use MSK; otherwise it is the EMSK. -/
@[req "REQ-24501-5.4.1.2.2.3-003" "REQ-24501-5.4.1.2.2.3-004" "REQ-24501-5.4.1.2.3.1-008"
  "REQ-24501-5.4.1.2.3.1-011" "REQ-24501-5.4.1.2.3.1-053" "REQ-24501-5.4.1.2.3.1-054"
  "REQ-24501-5.4.1.2.3A.1-008" "REQ-24501-5.4.1.2.3A.1-011" "REQ-24501-5.4.1.2.3A.1-041"
  "REQ-24501-5.4.1.2.3A.1-042"]
def useMsk (cfg : UeConfig) (u : UeMm) : Bool :=
  cfg.snpnMode && match u.net with
    | .snpn true _ => cfg.defaultCredsMsk
    | _ => cfg.entryCredsMsk

/-- The context the NAS layer gives to the EAP method. -/
def peerCtx (cfg : UeConfig) (u : UeMm) : PeerCtx :=
  ⟨cfg.usimPresent, expectedSnn cfg u, useMsk cfg u⟩

/-- The new K_AUSF generated from the key material. -/
def kausfOf (cfg : UeConfig) (m : Bytes) : Bytes := cfg.keys.kausf m

/-- The new K_SEAF generated from the new K_AUSF. -/
def kseafOf (cfg : UeConfig) (m : Bytes) : Bytes := cfg.keys.kseaf (kausfOf cfg m)

/-- The K_AMF generated from the ABBA and the new K_SEAF. -/
def kamfOf (cfg : UeConfig) (ab m : Bytes) : Bytes := cfg.keys.kamf ab (kseafOf cfg m)

/-- Create a partial native 5G NAS security context identified by the ngKSI in
the volatile memory of the ME and store K_AMF in it: it becomes the non-current
context and the previous non-current context is deleted. -/
@[req "REQ-24501-5.4.1.2.2.3-005" "REQ-24501-5.4.1.2.2.3-006" "REQ-24501-5.4.1.2.3.1-012"
  "REQ-24501-5.4.1.2.3.1-013" "REQ-24501-5.4.1.2.3A.1-012" "REQ-24501-5.4.1.2.3A.1-013"]
def withContext (cfg : UeConfig) (u : UeMm) (ksi : Ksi) (kamf : Bytes) : UeMm :=
  u.modAcc cfg.access fun d => { d with store := d.store.afterAuthentication ksi.value kamf }

/-- The new K_AUSF is not used in the verification of the SOR transparent
container and of the UE parameters update transparent container until an
EAP-success is received: only the valid K_AUSF is. -/
@[req "REQ-24501-5.4.1.2.2.3-007" "REQ-24501-5.4.1.2.3.1-014" "REQ-24501-5.4.1.2.3A.1-014"]
def sorKey (a : UeEap) : Option Bytes := a.valid.map (·.1)

/-- The retransmission timers stopped at the first failure are started again
(clause 5.4.1.2.4.5 items a, e and the end of the clause). -/
@[req "REQ-24501-5.4.1.2.4.5-004" "REQ-24501-5.4.1.2.4.5-010" "REQ-24501-5.4.1.2.4.5-023"
  "REQ-24501-5.4.1.2.4.5-024" "REQ-24501-5.4.1.2.4.5-025"]
def restart (cfg : UeConfig) (l : List UeTimer) : List (TimerCmd UeTimer) :=
  l.map fun t => .start t (cfg.timers t)

/-- The UE deems that the network has failed the authentication check (item e):
local release of the RRC connection, cell barred, the suspended retransmission
timers started again. -/
@[req "REQ-24501-5.4.1.2.4.5-009" "REQ-24501-5.4.1.2.4.5-010"]
def networkFailed (cfg : UeConfig) (u : UeMm) (a : UeEap) :
    (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  ((u, { a with failures := 0, suspended := [] }), .stop .t3520 :: restart cfg a.suspended,
    [.inr (.base .releaseAndBar)])

/-- Delete the partial native context created during the exchange (the
non-current context with the ngKSI recorded in `created`, if it is still a
partial context). -/
def dropPartial (st : Store) (k : Option Ksi) : Store :=
  match k, st.nonCurrent with
  | some k, some c => if c.ksi = k ∧ c.isPartial = true then { st with nonCurrent := none } else st
  | _, _ => st

/-- An AUTHENTICATION REQUEST with an EAP-request (clauses 5.4.1.2.1, 5.4.1.2.2.3,
5.4.1.2.2.4, 5.4.1.2.4.3, 5.4.1.2.4.5). The UE stops T3520 and processes the
request. A request with the identifier of the last one answered is a duplicate:
the same EAP-response is sent without calling the EAP method (it restarts T3520
if the response reported an error). A UE answers with cause #71 if the ngKSI is
already in use by a stored context, other than the partial native context that
this exchange created itself, since every EAP message of an exchange carries the
same ngKSI (a W-AGF or a 5G-RG does not use the ngKSI).
Otherwise the EAP method handles the request. If it handles it successfully, the
EAP-response is sent, the suspended retransmission timers are started again, and,
when the ME generates a new K_AUSF at this point and the method generated key
material, K_SEAF and K_AMF are generated with the ABBA of the request and a
partial native context identified by the ngKSI of the request is created. If the
method reports an error, or in the case of cause #71, the UE sends the failure,
starts T3520, stops the running retransmission timers and counts the failure;
the third consecutive failure (T3520 running at the second and third) makes it
deem that the network failed the check, unless an emergency PDU session exists.
When the current TAI is not in the TAI list, the UE may send nothing and
initiate a registration procedure for mobility and periodic registration
update. -/
@[req "REQ-24501-5.4.1.2.1-002" "REQ-24501-5.4.1.2.2.3-006" "REQ-24501-5.4.1.2.2.4-005"
  "REQ-24501-5.4.1.2.2.4-006" "REQ-24501-5.4.1.2.2.4-007" "REQ-24501-5.4.1.2.3.1-016"
  "REQ-24501-5.4.1.2.3.1-017" "REQ-24501-5.4.1.2.3.1-018" "REQ-24501-5.4.1.2.3A.1-016"
  "REQ-24501-5.4.1.2.3A.1-017" "REQ-24501-5.4.1.2.3A.1-018" "REQ-24501-5.4.1.2.3A.2-004"
  "REQ-24501-5.4.1.2.3B.1-005" "REQ-24501-5.4.1.2.3B.1-006" "REQ-24501-5.4.1.2.3B.1-007"
  "REQ-24501-5.4.1.2.3B.1-008" "REQ-24501-5.4.1.2.3C.1-005" "REQ-24501-5.4.1.2.3C.1-006"
  "REQ-24501-5.4.1.2.3C.1-007" "REQ-24501-5.4.1.2.3C.1-008" "REQ-24501-5.4.1.2.4.3-001"
  "REQ-24501-5.4.1.2.4.3-002" "REQ-24501-5.4.1.2.4.3-003" "REQ-24501-5.4.1.2.4.5-001"
  "REQ-24501-5.4.1.2.4.5-002" "REQ-24501-5.4.1.2.4.5-003" "REQ-24501-5.4.1.2.4.5-004"
  "REQ-24501-5.4.1.2.4.5-011" "REQ-24501-5.4.1.2.4.5-013" "REQ-24501-5.4.1.2.4.5-014"
  "REQ-24501-5.4.1.2.4.5-015" "REQ-24501-5.4.1.2.4.5-016" "REQ-24501-5.4.1.2.4.5-017"]
def onRequest (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (ksi : Ksi)
    (ab : Bytes) (eid : Nat) (body : Bytes) :
    (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  match a.last with
  | some (i, resp, err) =>
    if i = eid then
      ((u, a), if err then [.start .t3520 (cfg.timers .t3520)] else [.stop .t3520], reply resp)
    else fresh
  | none => fresh
where
  reply (resp : Bytes) : List (Ul ⊕ UeOut) :=
    if !cfg.taiInList && cfg.discardOnTaiChange then [.inr (.base .mobilityRegistration)]
    else [.inl (.response eid resp)]
  failed (outs : List (Ul ⊕ UeOut)) (last : Option (Nat × Bytes × Bool)) :
      (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
    let n := if tc.timers.isRunning .t3520 then a.failures + 1 else 1
    let running := Aka.retxTimers.filter tc.timers.isRunning
    let a' : UeEap := { a with last := last, failures := n, suspended := a.suspended ++ running }
    let cmds : List (TimerCmd UeTimer) := .start .t3520 (cfg.timers .t3520) :: running.map .stop
    if 3 ≤ n ∧ !cfg.emergency then
      let r := networkFailed cfg u a'
      (r.1, cmds ++ r.2.1, outs ++ r.2.2)
    else ((u, a'), cmds, outs)
  fresh : (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
    if cfg.kind = .ue ∧ Aka.ksiInUse (dropPartial (u.acc cfg.access).store a.created) ksi then
      failed [.inl .ksiInUse] none
    else
      match cfg.peer (peerCtx cfg u) body with
      | .error resp => failed (reply resp) (some (eid, resp, true))
      | .ok resp km =>
        let early : Option Bytes := if cfg.generateEarly then km else none
        let u1 := match early with
          | some m => withContext cfg u ksi (kamfOf cfg ab m)
          | none => u
        let a1 : UeEap := match early with
          | some m => { a with created := some ksi, fresh := some (kausfOf cfg m, kseafOf cfg m) }
          | none => a
        let mat := match km with
          | some _ => km
          | none => a.material
        let a2 : UeEap := { a1 with last := some (eid, resp, false), failures := 0, suspended := [], material := mat }
        ((u1, a2), .stop .t3520 :: restart cfg a.suspended, reply resp)

/-- The UE considers the network to have passed the authentication check when it
has an emergency PDU session, T3520 is running and a SECURITY MODE COMMAND
arrives: it stops T3520, starts again the suspended retransmission timers, and
considers itself registered for emergency services. -/
@[req "REQ-24501-5.4.1.2.4.5-019" "REQ-24501-5.4.1.2.4.5-023" "REQ-24501-5.4.1.2.4.5-024"
  "REQ-24501-5.4.1.2.4.5-025" "REQ-24501-5.4.1.2.4.5-026"]
def networkPassed (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) :
    (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  if cfg.emergency ∧ tc.timers.isRunning .t3520 then
    ((u, { a with failures := 0, suspended := [] }), .stop .t3520 :: restart cfg a.suspended,
      [.inr .registeredForEmergency])
  else ((u, a), [], [])

/-- An EAP-success (clauses 5.4.1.2.2.8, 5.4.1.2.3.1, 5.4.1.2.3A.1, 5.4.1.2.3B.1,
5.4.1.2.3C.1). The ME deletes the valid K_AUSF and K_SEAF. If it has not created
a partial native context while handling the EAP-request, and key material was
generated, it generates a new K_AUSF (from the MSK or the EMSK), K_SEAF, and
K_AMF from the ABBA received with the EAP-success, and creates a partial native
context identified by the ngKSI of the message. The new K_AUSF and K_SEAF become
the valid ones, the SOR counter and the UE parameter update counter are reset to
zero, and the UE considers the procedure complete. A 5G-RG acting on behalf of an
AUN3 device derives the pairwise master key from the key of the AUTHENTICATION
RESULT. When the EAP-success arrives in a SECURITY MODE COMMAND, the emergency
rule of `networkPassed` applies. -/
@[req "REQ-24501-5.4.1.2.2.8-001" "REQ-24501-5.4.1.2.2.8-002" "REQ-24501-5.4.1.2.2.8-003"
  "REQ-24501-5.4.1.2.3.1-051" "REQ-24501-5.4.1.2.3.1-052" "REQ-24501-5.4.1.2.3.1-055"
  "REQ-24501-5.4.1.2.3A.1-039" "REQ-24501-5.4.1.2.3A.1-040" "REQ-24501-5.4.1.2.3A.1-043"
  "REQ-24501-5.4.1.2.3B.1-015" "REQ-24501-5.4.1.2.3C.1-015" "REQ-24501-5.4.1.2.3C.1-019"]
def onSuccess (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (c : Carrier)
    (ksi : Ksi) (ab : Option Bytes) (aun3 : Option Bytes) :
    (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let derive : Option (Bytes × Bytes) :=
    match a.created, ab with
    | none, some x => a.material.map fun m => (m, x)
    | _, _ => none
  let u1 := match derive with
    | some (m, x) => withContext cfg u ksi (kamfOf cfg x m)
    | none => u
  let fresh1 := match derive with
    | some (m, _) => some (kausfOf cfg m, kseafOf cfg m)
    | none => a.fresh
  let pmk1 := match cfg.kind, aun3 with
    | .rg, some k => some (cfg.keys.pmk k)
    | _, _ => a.pmk
  let a1 : UeEap := { a with valid := fresh1, fresh := none, created := none, material := none, last := none, sorCounter := 0, uparCounter := 0, pmk := pmk1 }
  let r := if c = .securityModeCommand then networkPassed cfg tc u1 a1 else ((u1, a1), [], [])
  (r.1, r.2.1, .inr (.complete .success) :: r.2.2)

/-- An EAP-failure: the UE deletes the partial native 5G NAS security context
and the new K_AUSF and K_SEAF, if any were created. The valid keys are kept. -/
@[req "REQ-24501-5.4.1.2.2.11-001" "REQ-24501-5.4.1.2.3.1-056" "REQ-24501-5.4.1.2.3A.1-044"]
def dropExchange (cfg : UeConfig) (u : UeMm) (a : UeEap) : UeMm × UeEap :=
  (u.modAcc cfg.access fun d => { d with store := dropPartial d.store a.created },
    { a with created := none, fresh := none, material := none, last := none })

/-- Keep the registration and service request attempt counters: clause
5.4.1.2.2.11 does not reset them, unlike clause 5.4.1.3.5. -/
def keepAttempts (u0 u1 : UeMm) : UeMm :=
  { u1 with registrationAttempts := u0.registrationAttempts, serviceRequestAttempts := u0.serviceRequestAttempts }

/-- The 5G AKA configuration whose reject handling applies: the reject actions
read only the access, trigger, T3247 value and single-registration mode. A W-AGF
or a 5G-RG acts for the non-3GPP access. The USIM and the mobility are not used
(`Aka.rejectAccepted`, `Aka.rejectUnprotected`, `Aka.rejectTail`). -/
def toAka (cfg : UeConfig) : Aka.UeConfig :=
  { usim := fun _ _ _ => .macFailure, timers := cfg.timers,
    access := if cfg.kind = .ue then cfg.access else .nonThreeGpp, emergency := cfg.emergency,
    trigger := cfg.trigger, mobility := cfg.mobility, t3245Configured := cfg.t3245Configured,
    singleRegistration := cfg.singleRegistration, t3247 := t3247Ticks cfg }

/-- Keep the messages to the 5GMM layer of the outputs of the AKA reject
handlers. -/
def liftOuts (l : List (Aka.Ul ⊕ Aka.UeOut)) : List (Ul ⊕ UeOut) :=
  l.filterMap fun | .inl _ => none | .inr o => some (.inr (.base o))

/-- The result of an AKA reject handler, as the EAP clauses want it: the lists of
equivalent PLMNs and SNPNs are not deleted (the EAP clauses delete only the
5G-GUTI, TAI list, last visited registered TAI and ngKSI); the common tail
stops only T3510, T3517, T3519 and T3521, not T3516 and T3520, which the AKA tail
also stops; and, for an EAP method that does not use the USIM credentials, the
USIM is not invalidated and no single-registration EMM handling is requested.
`u0` is the state before the handler. -/
@[req "REQ-24501-5.4.1.2.2.11-003" "REQ-24501-5.4.1.2.2.11-038" "REQ-24501-5.4.1.2.3.1-022"
  "REQ-24501-5.4.1.2.3.1-050" "REQ-24501-5.4.1.2.3A.1-021" "REQ-24501-5.4.1.2.3A.1-038"
  "REQ-24501-5.4.1.2.3B.1-014" "REQ-24501-5.4.1.2.3C.1-014"]
def eapRejectTail (cfg : UeConfig) (u0 : UeMm)
    (r : UeMm × List (TimerCmd UeTimer) × List (Aka.Ul ⊕ Aka.UeOut)) :
    UeMm × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let u1 : UeMm := { r.1 with ePlmns := u0.ePlmns, eSnpns := u0.eSnpns }
  let u2 : UeMm :=
    if cfg.usimCredentials then u1
    else { u1 with usimValid3gpp := u0.usimValid3gpp, usimValidNon3gpp := u0.usimValidNon3gpp, usimValidNonEps := u0.usimValidNonEps }
  let cmds := r.2.1.filter fun c => c != .stop .t3516 && c != .stop .t3520
  let outs := r.2.2.filter fun o => cfg.usimCredentials || o != .inr .emmNotAccepted
  (u2, cmds, liftOuts outs)

/-- An AUTHENTICATION REJECT with an EAP-failure (clauses 5.4.1.2.2.11,
5.4.1.2.3.1, 5.4.1.2.3A.1, 5.4.1.2.3B.1, 5.4.1.2.3C.1). The EAP-failure is
handled first (`dropExchange`). Then, as in clause 5.4.1.3.5: with integrity
protection, or with T3245 configured, `Aka.rejectAccepted` (item 1); otherwise
`Aka.rejectUnprotected`, which starts T3247 and counts the event (item 2). The
differences from 5G AKA are that the registration and service request attempt
counters are not reset (`keepAttempts`), that the unprotected reject is not
discarded for lack of a running T3520 unless `guardUnprotectedReject`, and the
adaptations of `eapRejectTail` (equivalent PLMN and SNPN lists kept, only T3510,
T3517, T3519 and T3521 stopped, USIM and single-registration handling only for
methods that use the USIM credentials). The `startT3247` output carries
`t3247Ticks`; its receiver starts T3247 only if it is not running. A W-AGF or
5G-RG always starts T3247 and handles the reject for the non-3GPP access like the
unprotected case. See AMB-0128. -/
@[req "REQ-24501-5.4.1.2.2.10-002" "REQ-24501-5.4.1.2.2.10-003" "REQ-24501-5.4.1.2.2.11-002"
  "REQ-24501-5.4.1.2.2.11-003" "REQ-24501-5.4.1.2.2.11-004" "REQ-24501-5.4.1.2.2.11-005"
  "REQ-24501-5.4.1.2.2.11-006" "REQ-24501-5.4.1.2.2.11-007" "REQ-24501-5.4.1.2.2.11-008"
  "REQ-24501-5.4.1.2.2.11-009" "REQ-24501-5.4.1.2.2.11-010" "REQ-24501-5.4.1.2.2.11-011"
  "REQ-24501-5.4.1.2.2.11-012" "REQ-24501-5.4.1.2.2.11-013" "REQ-24501-5.4.1.2.2.11-014"
  "REQ-24501-5.4.1.2.2.11-015" "REQ-24501-5.4.1.2.2.11-016" "REQ-24501-5.4.1.2.2.11-017"
  "REQ-24501-5.4.1.2.2.11-018" "REQ-24501-5.4.1.2.2.11-019" "REQ-24501-5.4.1.2.2.11-020"
  "REQ-24501-5.4.1.2.2.11-021" "REQ-24501-5.4.1.2.2.11-022" "REQ-24501-5.4.1.2.2.11-023"
  "REQ-24501-5.4.1.2.2.11-024" "REQ-24501-5.4.1.2.2.11-025" "REQ-24501-5.4.1.2.2.11-026"
  "REQ-24501-5.4.1.2.2.11-027" "REQ-24501-5.4.1.2.2.11-028" "REQ-24501-5.4.1.2.2.11-029"
  "REQ-24501-5.4.1.2.2.11-030" "REQ-24501-5.4.1.2.2.11-031" "REQ-24501-5.4.1.2.2.11-032"
  "REQ-24501-5.4.1.2.2.11-033" "REQ-24501-5.4.1.2.2.11-034" "REQ-24501-5.4.1.2.2.11-035"
  "REQ-24501-5.4.1.2.2.11-036" "REQ-24501-5.4.1.2.2.11-037" "REQ-24501-5.4.1.2.2.11-038"
  "REQ-24501-5.4.1.2.3.1-019" "REQ-24501-5.4.1.2.3.1-020" "REQ-24501-5.4.1.2.3.1-022"
  "REQ-24501-5.4.1.2.3.1-023" "REQ-24501-5.4.1.2.3.1-024" "REQ-24501-5.4.1.2.3.1-025"
  "REQ-24501-5.4.1.2.3.1-026" "REQ-24501-5.4.1.2.3.1-027" "REQ-24501-5.4.1.2.3.1-028"
  "REQ-24501-5.4.1.2.3.1-029" "REQ-24501-5.4.1.2.3.1-030" "REQ-24501-5.4.1.2.3.1-031"
  "REQ-24501-5.4.1.2.3.1-032" "REQ-24501-5.4.1.2.3.1-033" "REQ-24501-5.4.1.2.3.1-034"
  "REQ-24501-5.4.1.2.3.1-035" "REQ-24501-5.4.1.2.3.1-036" "REQ-24501-5.4.1.2.3.1-037"
  "REQ-24501-5.4.1.2.3.1-038" "REQ-24501-5.4.1.2.3.1-039" "REQ-24501-5.4.1.2.3.1-040"
  "REQ-24501-5.4.1.2.3.1-041" "REQ-24501-5.4.1.2.3.1-042" "REQ-24501-5.4.1.2.3.1-043"
  "REQ-24501-5.4.1.2.3.1-044" "REQ-24501-5.4.1.2.3.1-045" "REQ-24501-5.4.1.2.3.1-046"
  "REQ-24501-5.4.1.2.3.1-047" "REQ-24501-5.4.1.2.3.1-048" "REQ-24501-5.4.1.2.3.1-049"
  "REQ-24501-5.4.1.2.3.1-050" "REQ-24501-5.4.1.2.3.1-057" "REQ-24501-5.4.1.2.3A.1-019"
  "REQ-24501-5.4.1.2.3A.1-020" "REQ-24501-5.4.1.2.3A.1-021" "REQ-24501-5.4.1.2.3A.1-022"
  "REQ-24501-5.4.1.2.3A.1-023" "REQ-24501-5.4.1.2.3A.1-024" "REQ-24501-5.4.1.2.3A.1-025"
  "REQ-24501-5.4.1.2.3A.1-026" "REQ-24501-5.4.1.2.3A.1-027" "REQ-24501-5.4.1.2.3A.1-028"
  "REQ-24501-5.4.1.2.3A.1-029" "REQ-24501-5.4.1.2.3A.1-030" "REQ-24501-5.4.1.2.3A.1-031"
  "REQ-24501-5.4.1.2.3A.1-032" "REQ-24501-5.4.1.2.3A.1-033" "REQ-24501-5.4.1.2.3A.1-034"
  "REQ-24501-5.4.1.2.3A.1-035" "REQ-24501-5.4.1.2.3A.1-036" "REQ-24501-5.4.1.2.3A.1-037"
  "REQ-24501-5.4.1.2.3A.1-038" "REQ-24501-5.4.1.2.3A.1-045" "REQ-24501-5.4.1.2.3B.1-009"
  "REQ-24501-5.4.1.2.3B.1-010" "REQ-24501-5.4.1.2.3B.1-011" "REQ-24501-5.4.1.2.3B.1-012"
  "REQ-24501-5.4.1.2.3B.1-013" "REQ-24501-5.4.1.2.3B.1-014" "REQ-24501-5.4.1.2.3B.1-016"
  "REQ-24501-5.4.1.2.3C.1-009" "REQ-24501-5.4.1.2.3C.1-010" "REQ-24501-5.4.1.2.3C.1-011"
  "REQ-24501-5.4.1.2.3C.1-012" "REQ-24501-5.4.1.2.3C.1-013" "REQ-24501-5.4.1.2.3C.1-014"
  "REQ-24501-5.4.1.2.3C.1-020"]
def onReject (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (ic : Bool) :
    (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let d := dropExchange cfg u a
  let acfg := toAka cfg
  let discard := cfg.kind = .ue ∧ !ic ∧ !cfg.t3245Configured ∧ cfg.guardUnprotectedReject ∧
    !tc.timers.isRunning .t3520
  if discard then ((u, a), [], [])
  else
    let r :=
      if cfg.kind = .ue ∧ (ic ∨ cfg.t3245Configured) then
        let r0 := Aka.rejectAccepted acfg d.1
        (keepAttempts d.1 r0.1, r0.2.1, r0.2.2)
      else Aka.rejectUnprotected acfg tc d.1
    let r' := eapRejectTail cfg d.1 r
    ((r'.1, d.2), r'.2.1, .inr (.complete .failure) :: r'.2.2)

/-- The UE handler. An EAP-failure outside an AUTHENTICATION REJECT removes the
exchange and completes the procedure; the lower layers' indications are handled
as in 5G AKA. See AMB-0129 and AMB-0130. -/
@[req "REQ-24501-5.4.1.2.2.11-002" "REQ-24501-5.4.1.2.4.5-005" "REQ-24501-5.4.1.2.4.5-006"
  "REQ-24501-5.4.1.2.4.5-007" "REQ-24501-5.4.1.2.4.5-008" "REQ-24501-5.4.1.2.4.5-012"
  "REQ-24501-5.4.1.2.4.5-018" "REQ-24501-5.4.1.2.4.5-020" "REQ-24501-5.4.1.2.4.5-021"
  "REQ-24501-5.4.1.2.4.5-022"]
def ueHandle (cfg : UeConfig) (tc : TCtx UeTimer) (s : UeMm × UeEap) :
    TEvent (Dl ⊕ UeIn) UeTimer → (UeMm × UeEap) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut)
  | .input (.inl (.request ksi ab eid body)) => onRequest cfg tc s.1 s.2 ksi ab eid body
  | .input (.inl (.final c ksi ab .success k)) => onSuccess cfg tc s.1 s.2 c ksi ab k
  | .input (.inl (.final _ _ _ .failure _)) =>
    (dropExchange cfg s.1 s.2, [], [.inr (.complete .failure)])
  | .input (.inl (.reject _ ic)) => onReject cfg tc s.1 s.2 ic
  | .input (.inr .enterIdle) =>
    ((s.1, { s.2 with failures := 0, last := none }), [.stop .t3520], [])
  | .input (.inr .securityModeCommand) => networkPassed cfg tc s.1 s.2
  | .input (.inr (.transmissionFailure inList)) =>
    let outs : List (Ul ⊕ UeOut) :=
      match cfg.trigger with
      | .registration => [.inr (.base .reinitiateRegistration)]
      | .serviceRequest =>
        if inList then [.inr (.base .rerunTrigger)] else [.inr (.base .mobilityRegistration)]
      | .other => []
    (s, [.stop .t3520], outs)
  | .expiry .t3520 =>
    if cfg.emergency then
      ((s.1, { s.2 with failures := 0, suspended := [] }), restart cfg s.2.suspended,
        [.inr (.base .releaseNonEmergencySessions)])
    else networkFailed cfg s.1 s.2
  | .expiry _ => (s, [], [])

/-- The UE side, from its 5GMM context. -/
def ue (cfg : UeConfig) (u0 : UeMm) :
    TimedMachine (UeMm × UeEap) (Dl ⊕ UeIn) (Ul ⊕ UeOut) UeTimer :=
  { init := (u0, UeEap.init), handle := ueHandle cfg }

/-! ## Network side -/

/-- The identity the UE used in the initial NAS message. -/
inductive IdentityUsed where
  | guti
  | suci
  deriving DecidableEq, Repr

/-- How the AMF transports an EAP-failure. -/
inductive FailureRoute where
  /-- In an AUTHENTICATION RESULT, followed by an identification procedure to
  retrieve the SUCI and a restart of the procedure with it. -/
  | authResultThenIdentify
  /-- In an AUTHENTICATION RESULT. -/
  | authResult
  /-- In the response of the current 5GMM specific procedure. -/
  | procedureResponse
  /-- In an AUTHENTICATION REJECT. -/
  | reject
  deriving DecidableEq, Repr

/-- The routes that the clause recommends: if the 5G-GUTI was used, the
EAP-failure should be sent in an AUTHENTICATION RESULT, followed by the
identification to retrieve the SUCI and a restart (unless the network decides not
to initiate the identification, `identify = false`, in which case, as when the
SUCI was used, it should be sent in an AUTHENTICATION REJECT). -/
@[req "REQ-24501-5.4.1.2.2.10-002" "REQ-24501-5.4.1.2.2.10-003" "REQ-24501-5.4.1.2.3.1-019"
  "REQ-24501-5.4.1.2.3.1-020" "REQ-24501-5.4.1.2.3A.1-019" "REQ-24501-5.4.1.2.3A.1-020"
  "REQ-24501-5.4.1.2.3B.1-009" "REQ-24501-5.4.1.2.3B.1-010" "REQ-24501-5.4.1.2.3C.1-009"
  "REQ-24501-5.4.1.2.3C.1-010"]
def recommendedRoute (identify : Bool) : IdentityUsed → FailureRoute
  | .guti => if identify then .authResultThenIdentify else .reject
  | .suci => .reject

/-- Model parameters of the AMF side. -/
structure AmfConfig where
  /-- The value of T3560 in ticks. -/
  t3560 : Nat
  keys : KeyDeriv
  /-- The entity on whose behalf the UE side acts. -/
  kind : PeerKind
  /-- The AUN3 device supports 5G key hierarchy (known from its subscription data
  in the UDM): the AUN3 device security key is K_WAGF, otherwise the Master
  session key. -/
  aun3KeyHierarchy : Bool
  /-- The AMF intends to initiate a security mode control procedure after the
  procedure, which carries the EAP-success (otherwise an AUTHENTICATION RESULT
  does). -/
  smcFollows : Bool
  /-- How an EAP-failure is transported ("should", "may": see
  `recommendedRoute`). -/
  failureRoute : IdentityUsed → FailureRoute
  /-- The AUTHENTICATION REJECT is integrity protected (clause 4.4.4). -/
  rejectProtected : Bool

/-- A request in progress. -/
structure Pending where
  ksi : Ksi
  eid : Nat
  body : Bytes
  /-- Number of retransmissions made. -/
  retx : Nat
  deriving DecidableEq, Repr

/-- AMF state. -/
structure AmfEap (σ : Type) where
  store : Store
  /-- The ngKSI contained in the initial NAS message of the ongoing 5GMM
  procedure, if any. -/
  initialKsi : Option Ksi
  /-- The state of the EAP server. -/
  srv : σ
  identity : IdentityUsed
  pending : Option Pending
  /-- The request to send again with a new ngKSI after cause #71. -/
  retained : Option Pending
  /-- Cause #71 was received already. -/
  ksiInUseSeen : Bool

/-- Inputs of the AMF from its 5GMM layer (the network's decisions) and from the
lower layers. -/
inductive AmfIn where
  /-- Initiate the procedure (or re-initiate it) with the ngKSI selected by the
  network, the serving network name, and the identity used in the initial NAS
  message. -/
  | start (ksi : Ksi) (snn : Bytes) (identity : IdentityUsed)
  /-- After cause #71: send the same EAP-request again with a new ngKSI. -/
  | resendWithKsi (ksi : Ksi)
  | lowerLayerFailure
  /-- The request could not be delivered because of an intra AMF handover; the
  handover completed with the target TA in the TAI list, or failed with the N1
  NAS signalling connection kept. -/
  | retransmitAfterHandover
  deriving DecidableEq, Repr

/-- What the AMF reports to its 5GMM layer. -/
inductive AmfOut where
  /-- EAP-success sent, and the new partial native context stored (when the
  EAP server provided K_SEAF): a security mode control procedure is to be
  initiated to take it into use. -/
  | success (ksi : Ksi)
  /-- EAP-failure sent, and the way it is transported. -/
  | failed (route : FailureRoute)
  /-- Initiate an identification procedure to retrieve the SUCI and restart the
  procedure with it. -/
  | identifyAndRestart
  /-- The ngKSI proposed is the one of the initial NAS message (or the same as
  the one that failed): the procedure is not started. -/
  | ksiRefused
  /-- Cause #71 received for the first time: select a new ngKSI. -/
  | ksiInUse (ksi : Ksi)
  /-- Aborted (lower layer failure, or fifth expiry of T3560 with the release of
  the N1 NAS signalling connection, or a second cause #71). -/
  | aborted (release : Bool)
  deriving DecidableEq, Repr

/-- The ngKSI selected differs from the one of the initial NAS message. -/
@[req "REQ-24501-5.4.1.2.2.2-005" "REQ-24501-5.4.1.2.3.1-005" "REQ-24501-5.4.1.2.3A.1-005"]
def ksiAllowed {σ : Type} (s : AmfEap σ) (k : Ksi) : Bool := s.initialKsi != some k

/-- The AMF's reaction to a reply of the EAP server, for the ngKSI `k` of the
procedure. An EAP-request is sent in an AUTHENTICATION REQUEST with the ngKSI and
the ABBA, and T3560 is started. An EAP-success is sent with the ngKSI and the
ABBA, in a SECURITY MODE COMMAND if the AMF intends to initiate a security mode
control procedure and in an AUTHENTICATION RESULT otherwise; the AMF creates a
partial native context identified by the ngKSI with the K_AMF derived from the
ABBA and K_SEAF, and, for a 5G-RG acting on behalf of an AUN3 device, includes the
AUN3 device security key: the Master session key or K_WAGF according to the 5G key
hierarchy support of the AUN3 device (`aun3KeyFor`). An EAP-failure is transported by the configured route:
in an AUTHENTICATION RESULT or AUTHENTICATION REJECT, with the ngKSI. -/
@[req "REQ-24501-5.4.1.2.2.2-004" "REQ-24501-5.4.1.2.2.2-006" "REQ-24501-5.4.1.2.2.2-007"
  "REQ-24501-5.4.1.2.2.5-003" "REQ-24501-5.4.1.2.2.5-004" "REQ-24501-5.4.1.2.2.6A-002"
  "REQ-24501-5.4.1.2.2.10-004" "REQ-24501-5.4.1.2.3.1-004" "REQ-24501-5.4.1.2.3.1-006"
  "REQ-24501-5.4.1.2.3.1-007" "REQ-24501-5.4.1.2.3.1-021" "REQ-24501-5.4.1.2.3A.1-004"
  "REQ-24501-5.4.1.2.3A.1-006" "REQ-24501-5.4.1.2.3A.1-007" "REQ-24501-5.4.1.2.3B.1-002"
  "REQ-24501-5.4.1.2.3B.1-003" "REQ-24501-5.4.1.2.3B.1-004" "REQ-24501-5.4.1.2.3C.1-002"
  "REQ-24501-5.4.1.2.3C.1-003" "REQ-24501-5.4.1.2.3C.1-004" "REQ-24501-5.4.1.2.3C.1-016"
  "REQ-24501-5.4.1.2.3C.1-017" "REQ-24501-5.4.1.2.3C.1-018" "REQ-24501-5.4.1.2.4.2-001"
  "REQ-24501-5.4.1.2.4.2-002" "REQ-24501-5.4.1.2.4.2-003" "REQ-24501-5.4.1.2.4.2-004"
  "REQ-24501-5.4.1.2.4.2-005" "REQ-24501-5.4.1.2.5.2-001" "REQ-24501-5.4.1.2.5.2-002"
  "REQ-24501-5.4.1.2.5.2-003" "REQ-24501-5.4.1.2.5.2-004" "REQ-24501-5.4.1.2.5.2-005"
  "REQ-24501-5.4.1.2.5.2-006" "REQ-24501-5.4.1.2.5.2-007" "REQ-24501-5.4.1.2.5.2-008"
  "REQ-24501-8.2.3.3-001"]
def onReply {σ : Type} (cfg : AmfConfig) (s : AmfEap σ) (k : Ksi) :
    AusfReply → AmfEap σ × List (TimerCmd Aka.Timer) × List (Dl ⊕ AmfOut)
  | .request eid body =>
    ({ s with pending := some ⟨k, eid, body, 0⟩ }, [.start .t3560 cfg.t3560],
      [.inl (.request k abba eid body)])
  | .success ks ak =>
    let st := match ks with
      | some kseaf => s.store.afterAuthentication k.value (cfg.keys.kamf abba kseaf)
      | none => s.store
    let c := if cfg.smcFollows then Carrier.securityModeCommand else Carrier.authResult
    let key := if cfg.kind = .rg then aun3KeyFor cfg.aun3KeyHierarchy ak else none
    ({ s with store := st, pending := none }, [],
      [.inl (.final c k (some abba) .success key), .inr (.success k)])
  | .failure =>
    let route := cfg.failureRoute s.identity
    let outs : List (Dl ⊕ AmfOut) :=
      match route with
      | .authResultThenIdentify =>
        [.inl (.final .authResult k none .failure none), .inr .identifyAndRestart]
      | .authResult => [.inl (.final .authResult k none .failure none)]
      | .procedureResponse => [.inl (.final .procedureResponse k none .failure none)]
      | .reject => [.inl (.reject k cfg.rejectProtected)]
    ({ s with pending := none }, [], outs ++ [.inr (.failed route)])

/-- The AMF handler. On the first expiry of T3560 the AUTHENTICATION REQUEST is
retransmitted and T3560 restarted; this is repeated four times and on the fifth
expiry the procedure is aborted and the N1 NAS signalling connection released.
Upon receipt of any AUTHENTICATION RESPONSE T3560 is stopped (clause 5.4.1.2.4.3).
The text does not say what the AMF does with an EAP-response whose identifier is
not the one of the pending request (or when nothing is pending): the model drops
it, as an EAP authenticator does (IETF RFC 3748 clause 4.1), and keeps the
pending request, which is not retransmitted any more since T3560 is stopped. The
response with the identifier of the pending request goes to the EAP server (EAP
encapsulation, clause 5.4.1.2.2.6A for an identification). After a first cause #71 the AMF keeps the
request, to send it again with a new ngKSI. A request that could not be delivered
because of a handover is retransmitted. See AMB-0130. -/
@[req "REQ-24501-5.4.1.2.2.2-004" "REQ-24501-5.4.1.2.4.3-004" "REQ-24501-5.4.1.2.4.4-001"
  "REQ-24501-5.4.1.2.4.4-002" "REQ-24501-5.4.1.2.4.4-003" "REQ-24501-5.4.1.2.4.4-004"
  "REQ-24501-5.4.1.2.4.5-001"]
def amfHandle {σ : Type} (cfg : AmfConfig) (ausf : Ausf σ) (_ : TCtx Aka.Timer) (s : AmfEap σ) :
    TEvent (Ul ⊕ AmfIn) Aka.Timer → AmfEap σ × List (TimerCmd Aka.Timer) × List (Dl ⊕ AmfOut)
  | .input (.inr (.start k snn idt)) =>
    if ksiAllowed s k then
      let s1 : AmfEap σ := { s with srv := (ausf.start s.srv snn).1, identity := idt, pending := none, retained := none, ksiInUseSeen := false }
      let r := onReply cfg s1 k (ausf.start s.srv snn).2
      (r.1, .stop .t3560 :: r.2.1, r.2.2)
    else (s, [], [.inr .ksiRefused])
  | .input (.inr (.resendWithKsi k)) =>
    match s.retained with
    | some p =>
      if ksiAllowed s k && k != p.ksi then
        ({ s with pending := some { p with ksi := k, retx := 0 }, retained := none },
          [.start .t3560 cfg.t3560], [.inl (.request k abba p.eid p.body)])
      else (s, [], [.inr .ksiRefused])
    | none => (s, [], [])
  | .input (.inr .lowerLayerFailure) =>
    match s.pending with
    | some _ => ({ s with pending := none }, [.stop .t3560], [.inr (.aborted false)])
    | none => (s, [], [])
  | .input (.inr .retransmitAfterHandover) =>
    match s.pending with
    | some p => (s, [], [.inl (.request p.ksi abba p.eid p.body)])
    | none => (s, [], [])
  | .expiry .t3560 =>
    match s.pending with
    | some p =>
      if p.retx < 4 then
        ({ s with pending := some { p with retx := p.retx + 1 } }, [.start .t3560 cfg.t3560],
          [.inl (.request p.ksi abba p.eid p.body)])
      else ({ s with pending := none }, [], [.inr (.aborted true)])
    | none => (s, [], [])
  | .input (.inl (.response eid body)) =>
    match s.pending with
    | some p =>
      if p.eid = eid then
        let s1 : AmfEap σ := { s with srv := (ausf.respond s.srv eid body).1, pending := none }
        let r := onReply cfg s1 p.ksi (ausf.respond s.srv eid body).2
        (r.1, .stop .t3560 :: r.2.1, r.2.2)
      else (s, [.stop .t3560], [])
    | none => (s, [.stop .t3560], [])
  | .input (.inl .ksiInUse) =>
    match s.pending with
    | some p =>
      if s.ksiInUseSeen then
        ({ s with pending := none, retained := none }, [.stop .t3560], [.inr (.aborted false)])
      else
        ({ s with pending := none, retained := some p, ksiInUseSeen := true }, [.stop .t3560],
          [.inr (.ksiInUse p.ksi)])
    | none => (s, [], [])

/-- The AMF, from its stored contexts, the ngKSI of the initial NAS message and
the EAP server. -/
def amf {σ : Type} (cfg : AmfConfig) (ausf : Ausf σ) (st : Store) (initialKsi : Option Ksi) :
    TimedMachine (AmfEap σ) (Ul ⊕ AmfIn) (Dl ⊕ AmfOut) Aka.Timer :=
  { init := ⟨st, initialKsi, ausf.init, .suci, none, none, false⟩, handle := amfHandle cfg ausf }

/-! ## Composition -/

/-- The AMF's input from the UE or from its environment (5GMM layer, lower
layers, clock). -/
def amfInput : Ul ⊕ TInput AmfIn → TInput (Ul ⊕ AmfIn)
  | .inl m => .input (.inl m)
  | .inr (.input i) => .input (.inr i)
  | .inr .tick => .tick

/-- The UE's input from the network or from its environment. -/
def ueInput : Dl ⊕ TInput UeIn → TInput (Dl ⊕ UeIn)
  | .inl m => .input (.inl m)
  | .inr (.input i) => .input (.inr i)
  | .inr .tick => .tick

/-- The AMF (with its EAP server) and the UE connected by a reliable or lossy
link. -/
def system {σ : Type} (cfgA : AmfConfig) (ausf : Ausf σ) (cfgU : UeConfig)
    (ordA : ExpiryOrder Aka.Timer) (ordU : ExpiryOrder UeTimer) (kind : LinkKind) (st : Store)
    (initialKsi : Option Ksi) (u0 : UeMm) :=
  Machine.connect kind (((amf cfgA ausf st initialKsi).toMachine ordA).comap amfInput)
    (((ue cfgU u0).toMachine ordU).comap ueInput)

end FiveGLean.TS24501.MM.Eap
