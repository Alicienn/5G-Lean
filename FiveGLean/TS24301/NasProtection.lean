/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24301.SecurityContext
import FiveGLean.TS33401.Interworking

/-!
# TS 24.301 clauses 4.4.3 to 4.4.5: NAS COUNT, integrity protection and ciphering

Computable model of the NAS COUNT and its estimation (4.4.3), replay protection, the choice of
the messages that may be processed without protection (4.4.4) and ciphering (4.4.5). The
algorithms are TS 33.401; integrity verification is an input. Every `@[req]` declaration cites at
most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.NasProt

open FiveGLean.Spec

/-! ## 4.4.3.1 NAS COUNT -/

/-- NAS COUNT: a 16-bit overflow counter followed by an 8-bit sequence number. -/
structure Count where
  overflow : BitVec 16
  sqn : BitVec 8
  deriving DecidableEq, Repr

/-- The 24-bit internal representation. -/
@[req "REQ-24301-4.4.3.1-002"]
def Count.value (c : Count) : BitVec 24 := c.overflow ++ c.sqn

/-- The 32-bit algorithm input, padded with 8 zeros on the left. -/
@[req "REQ-24301-4.4.3.1-003"]
def Count.input (c : Count) : BitVec 32 := c.value.zeroExtend 32

/-- The two counters of a security context. -/
structure Counters where
  uplink : Nat
  downlink : Nat
  deriving DecidableEq, Repr

/-- Each EPS security context comes with its own two NAS COUNT counters, one for uplink and one
for downlink messages. -/
@[req "REQ-24301-4.4.3.1-001"]
structure CountedContext where
  context : SecCtx.Context
  counters : Counters

/-- Both counters at zero. -/
def Counters.fresh : Counters := ⟨0, 0⟩

/-- The UE sends its next message with the stored uplink count, and stores the following one: the
stored value is the one for the next message. -/
@[req "REQ-24301-4.4.3.1-004"]
def ueSends (c : Counters) : Nat × Counters := (c.uplink, { c with uplink := c.uplink + 1 })

/-- The same at the MME for the downlink count. -/
@[req "REQ-24301-4.4.3.1-005"]
def mmeSends (c : Counters) : Nat × Counters := (c.downlink, { c with downlink := c.downlink + 1 })

/-- Sequence number carried in the message. -/
def sentSqn (count : Nat) : Nat := count % 256

/-- The sender counts each outbound protected message or EMM TRANSPORT message, except an initial
message whose RRC connection establishment failed. -/
@[req "REQ-24301-4.4.3.1-007"]
def afterSending (count : Nat) (initial rrcFailed : Bool) : Nat :=
  if initial && rrcFailed then count else count + 1

/-- Increment with the carry from the sequence number into the overflow counter. -/
@[req "REQ-24301-4.4.3.1-008"]
def increment (c : Count) : Count :=
  if c.sqn + 1 = 0 then ⟨c.overflow + 1, 0⟩ else ⟨c.overflow, c.sqn + 1⟩

/-- Receiver estimate of the count of a message: the smallest value not below the expected one
whose low `bits` match the received sequence number. -/
@[req "REQ-24301-4.4.3.1-009", req "REQ-24301-4.4.3.1-010"]
def estimate (bits expected received : Nat) : Nat :=
  let base := expected / 2 ^ bits * 2 ^ bits + received % 2 ^ bits
  if base < expected then base + 2 ^ bits else base

/-- A 5-bit sequence number leaves the other 3 bits to be estimated by the receiver. -/
@[req "REQ-24301-4.4.3.1-018"]
def estimateShort (expected sn : Nat) : Nat := estimate 5 expected sn

/-- The UE counts the NAS token derived at an idle mode change to A/Gb or Iu mode. -/
@[req "REQ-24301-4.4.3.1-011"]
def afterNasToken (c : Counters) : Counters := { c with uplink := c.uplink + 1 }

/-- On a NAS token received via the SGSN the MME checks it (TS 33.401 clause 9.1.1) and takes over
the uplink count used for the successful check; a failed check changes nothing. -/
@[req "REQ-24301-4.4.3.1-012"]
def mmeOnNasToken (c : Counters) (kasme : List UInt8) (window : Nat) (received : List UInt8) :
    Counters :=
  match TS33401.mmeCheckToken kasme c.uplink window received with
  | some (used, _) => { c with uplink := used }
  | none => c

/-- How a mapped EPS security context is taken into use. -/
inductive MappedBy where
  | handoverFromUtranGeran
  | changeFromN1 (fiveG : Counters)

/-- Counters of a mapped context, set alike by the MME and the UE: zero at a handover from UTRAN
or GERAN, the 5G counters when coming from N1 mode. -/
@[req "REQ-24301-4.4.3.1-013", req "REQ-24301-4.4.3.1-014"]
def mappedCounters (how : MappedBy) : Counters :=
  match how with
  | .handoverFromUtranGeran => ⟨0, 0⟩
  | .changeFromN1 fiveG => fiveG

/-- The MME counts each NAS security transparent container it creates. -/
@[req "REQ-24301-4.4.3.1-017"]
def afterContainer (c : Counters) : Counters := { c with downlink := c.downlink + 1 }

/-! ## 4.4.3.2 to 4.4.3.4 Replay protection, integrity and ciphering -/

/-- State of the receiver: the locally stored NAS COUNT, that of the last accepted message. -/
structure Receiver where
  stored : Option Nat
  deriving DecidableEq, Repr

/-- Accept a message only if its integrity verifies and its count is above the stored one; the
receiver then stores that count, which is never accepted again. -/
@[req "REQ-24301-4.4.3.2-001", req "REQ-24301-4.4.3.2-002", req "REQ-24301-4.4.3.3-005"]
def accept (r : Receiver) (count : Nat) (integrityOk : Bool) : Option Receiver :=
  if integrityOk && r.stored.all (· < count) then some ⟨some count⟩ else none

/-- The NAS COUNT given to the integrity protection and to the ciphering algorithm. -/
structure CountInputs where
  integrity : BitVec 32
  ciphering : BitVec 32
  deriving DecidableEq, Repr

/-- The sender feeds both algorithms with its locally stored NAS COUNT. -/
@[req "REQ-24301-4.4.3.3-001", req "REQ-24301-4.4.3.4-001"]
def senderInputs (stored : Count) : CountInputs := ⟨stored.input, stored.input⟩

/-- The sequence number bits found in a received message. -/
inductive ReceivedSqn where
  | full (sqn : BitVec 8)
  | short (bits : BitVec 5)

/-- The NAS COUNT formed by the receiver from the received sequence number and its estimate of
the other bits. -/
def receivedCount (expected : Nat) : ReceivedSqn → Nat
  | .full sqn => estimate 8 expected sqn.toNat
  | .short bits => estimate 5 expected bits.toNat

/-- The receiver feeds integrity verification and deciphering with that count. -/
@[req "REQ-24301-4.4.3.3-002", req "REQ-24301-4.4.3.4-002"]
def receiverInputs (expected : Nat) (sqn : ReceivedSqn) : CountInputs :=
  ⟨BitVec.ofNat 32 (receivedCount expected sqn), BitVec.ofNat 32 (receivedCount expected sqn)⟩

/-- Octets covered by integrity protection: from octet 6 (index 5) to the end. -/
@[req "REQ-24301-4.4.3.3-003", req "REQ-24301-4.4.3.3-004"]
def integrityScope (message : List UInt8) : List UInt8 := message.drop 5

/-! ## 4.4.3.5 NAS COUNT wrap around -/

/-- What an entity does when a count is close to wrap around. -/
inductive WrapAction where
  | continueContext
  | useNonCurrent
  | newAuthentication
  deriving DecidableEq, Repr

/-- What the MME does and, for a new AKA procedure, the counts that the UE and the MME each set
when the resulting EPS security context is activated. -/
structure WrapDecision where
  action : WrapAction
  ueCountsOnActivation : Option Counters
  mmeCountsOnActivation : Option Counters
  deriving DecidableEq, Repr

/-- The MME checks both counts against a threshold close to 2^24. With EIA0 the current context
stays in use and no AKA procedure is initiated; otherwise a non-current native context with low
counts is used, or a new AKA procedure is run, after which both ends count from zero. -/
@[req "REQ-24301-4.4.3.5-001", req "REQ-24301-4.4.3.5-002", req "REQ-24301-4.4.3.5-006",
  req "REQ-24301-4.4.3.5-007"]
def onCloseToWrap (threshold : Nat) (c : Counters) (eia0 nonCurrentLow : Bool) : WrapDecision :=
  if eia0 || decide (c.uplink < threshold ∧ c.downlink < threshold) then
    ⟨.continueContext, none, none⟩
  else if nonCurrentLow then ⟨.useNonCurrent, none, none⟩
  else ⟨.newAuthentication, some Counters.fresh, some Counters.fresh⟩

/-- The next count of the current security context, for the UE and the MME alike. With EIA0 it
may wrap around and the context stays in use; otherwise a wrapped context has no next count. -/
@[req "REQ-24301-4.4.3.5-005"]
def nextInContext (eia0 : Bool) (c : Count) : Option Count :=
  if !eia0 && increment c == ⟨0, 0⟩ then none else some (increment c)

/-- The two ends of the NAS signalling connection. -/
inductive Node where
  | ue
  | mme
  deriving DecidableEq, Repr

/-- What a node does when it needs to send a NAS message. -/
structure Exhaustion where
  releaseSignalling : Bool
  eksi : Option (Fin 7)
  deriving DecidableEq, Repr

/-- A node that must send when the count would wrap and no new KASME has been established releases
the NAS signalling connection; the UE also deletes the eKSI before its next uplink message. With
EIA0 the count may wrap: neither end releases the connection and the eKSI is kept. -/
@[req "REQ-24301-4.4.3.5-003", req "REQ-24301-4.4.3.5-004", req "REQ-24301-4.4.3.5-008",
  req "REQ-24301-4.4.3.5-009"]
def onSendNearWrap (node : Node) (eia0 wouldWrap newKasme : Bool) (eksi : Option (Fin 7)) :
    Exhaustion :=
  if !eia0 && wouldWrap && !newKasme then
    { releaseSignalling := true, eksi := if node = .ue then none else eksi }
  else { releaseSignalling := false, eksi := eksi }

/-! ## 4.4.4 Integrity protection of NAS signalling messages -/

/-- The security header type is chosen as for any integrity algorithm, also with EIA0. -/
def headerIndicatesIntegrity (protectionWanted : Bool) (_eia : Fin 8) : Bool := protectionWanted

/-- With EIA0 a message whose header indicates integrity protection counts as protected. -/
@[req "REQ-24301-4.4.4.1-002"]
def regardedAsProtected (header eia0 macOk : Bool) : Bool := header && (eia0 || macOk)

/-- Downlink messages of interest to the rules of 4.4.4.2. -/
inductive Downlink where
  | identityRequest (imsi : Bool)
  | authenticationRequest
  | authenticationReject
  | attachReject (cause : Nat)
  | detachAccept (switchOff : Bool)
  | tauReject (cause : Nat)
  | serviceReject (cause : Nat)
  | other
  deriving DecidableEq, Repr

/-- Downlink messages that the UE processes before secure exchange: identification by IMSI and
authentication. -/
@[req "REQ-24301-4.4.4.2-002", req "REQ-24301-4.4.4.2-003", req "REQ-24301-4.4.4.2-004"]
def ueAuthExempt : Downlink → Bool
  | .identityRequest imsi => imsi
  | .authenticationRequest => true
  | .authenticationReject => true
  | _ => false

/-- Rejections and the detach accept that the UE processes before secure exchange. -/
@[req "REQ-24301-4.4.4.2-005", req "REQ-24301-4.4.4.2-006", req "REQ-24301-4.4.4.2-007",
  req "REQ-24301-4.4.4.2-008"]
def ueRejectExempt : Downlink → Bool
  | .attachReject c => c != 25 && c != 78
  | .detachAccept switchOff => !switchOff
  | .tauReject c => c != 25 && c != 78
  | .serviceReject c => c != 25 && c != 78
  | _ => false

/-- Whether the UE processes a downlink signalling message. -/
@[req "REQ-24301-4.4.4.2-001", req "REQ-24301-4.4.4.2-009"]
def ueProcesses (secure integrityOk : Bool) (m : Downlink) : Bool :=
  if secure then integrityOk else integrityOk || ueAuthExempt m || ueRejectExempt m

/-- Once secure exchange is established, a message that fails the check or is unprotected is
discarded by the UE. -/
@[req "REQ-24301-4.4.4.2-010", req "REQ-24301-4.4.4.2-011"]
def ueDiscards (secure isProtected integrityOk : Bool) : Bool :=
  secure && (!isProtected || !integrityOk)

/-- Uplink messages of interest to the rules of 4.4.4.3. -/
inductive Uplink where
  | attachRequest
  | identityResponse (imsi : Bool)
  | authenticationResponse
  | authenticationFailure
  | securityModeReject
  | detachRequest
  | detachAccept
  | tauRequest
  | serviceRequest
  | extendedServiceRequest
  | controlPlaneServiceRequest
  | emmTransport
  | other
  deriving DecidableEq, Repr

/-- Identification and authentication messages processed without secure exchange. -/
@[req "REQ-24301-4.4.4.3-003", req "REQ-24301-4.4.4.3-004", req "REQ-24301-4.4.4.3-005",
  req "REQ-24301-4.4.4.3-006"]
def mmeAuthExempt : Uplink → Bool
  | .identityResponse imsi => imsi
  | .authenticationResponse | .authenticationFailure | .securityModeReject => true
  | _ => false

/-- Mobility messages processed without secure exchange. -/
@[req "REQ-24301-4.4.4.3-002", req "REQ-24301-4.4.4.3-007", req "REQ-24301-4.4.4.3-008",
  req "REQ-24301-4.4.4.3-009"]
def mmeMobilityExempt : Uplink → Bool
  | .attachRequest | .detachRequest | .detachAccept | .tauRequest => true
  | _ => false

/-- The service request family and EMM TRANSPORT. -/
def mmeServiceDespiteMac : Uplink → Bool
  | .serviceRequest | .extendedServiceRequest | .controlPlaneServiceRequest
  | .emmTransport => true
  | _ => false

/-- Whether the MME processes an uplink signalling message. -/
@[req "REQ-24301-4.4.4.3-001", req "REQ-24301-4.4.4.3-010", req "REQ-24301-4.4.4.3-037"]
def mmeProcesses (secure hasContext integrityOk : Bool) (m : Uplink) : Bool :=
  if secure then integrityOk
  else
    integrityOk || mmeAuthExempt m || mmeMobilityExempt m ||
      (hasContext && mmeServiceDespiteMac m)

/-! With a current context and no secure exchange yet, the messages of the list are processed
although their MAC fails. -/

@[req "REQ-24301-4.4.4.3-012", req "REQ-24301-4.4.4.3-013", req "REQ-24301-4.4.4.3-014",
  req "REQ-24301-4.4.4.3-015"]
theorem mme_processes_auth_despite_mac :
    mmeProcesses false true false (.identityResponse true) = true ∧
      mmeProcesses false true false .authenticationResponse = true ∧
      mmeProcesses false true false .authenticationFailure = true ∧
      mmeProcesses false true false .securityModeReject = true := by decide

@[req "REQ-24301-4.4.4.3-011", req "REQ-24301-4.4.4.3-016", req "REQ-24301-4.4.4.3-017",
  req "REQ-24301-4.4.4.3-018"]
theorem mme_processes_mobility_despite_mac :
    mmeProcesses false true false .attachRequest = true ∧
      mmeProcesses false true false .detachRequest = true ∧
      mmeProcesses false true false .detachAccept = true ∧
      mmeProcesses false true false .tauRequest = true := by decide

@[req "REQ-24301-4.4.4.3-019", req "REQ-24301-4.4.4.3-020", req "REQ-24301-4.4.4.3-021",
  req "REQ-24301-4.4.4.3-022"]
theorem mme_processes_service_despite_mac :
    mmeProcesses false true false .serviceRequest = true ∧
      mmeProcesses false true false .extendedServiceRequest = true ∧
      mmeProcesses false true false .controlPlaneServiceRequest = true ∧
      mmeProcesses false true false .emmTransport = true := by decide

/-- Once secure exchange is established, the MME discards failed or unprotected messages. -/
@[req "REQ-24301-4.4.4.3-038", req "REQ-24301-4.4.4.3-039"]
def mmeDiscards (secure isProtected integrityOk : Bool) : Bool :=
  secure && (!isProtected || !integrityOk)

/-- Procedures the MME runs next for an unverified initial message. -/
inductive Next where
  | authenticate
  | securityModeControl
  | mappedSecurityModeControl
  | processDirectly
  | rejectIdentity
  | mayIgnore
  deriving DecidableEq, Repr

/-- Unverified ATTACH REQUEST: authenticate unless it is for emergency services or RLOS. -/
@[req "REQ-24301-4.4.4.3-023"]
def onUnverifiedAttach (emergency rlos : Bool) : Next :=
  if !emergency && !rlos then .authenticate else .securityModeControl

/-- With an emergency or RLOS connection the MME may skip authentication even without a
context. -/
@[req "REQ-24301-4.4.4.3-033"]
def mayProceedToModeControl (emergencyOrRlosPdn integrityOk : Bool) : Option Next :=
  if emergencyOrRlosPdn && !integrityOk then some .securityModeControl else none

/-- The HASH-MME IE of the SECURITY MODE COMMAND message: the hash of the whole plain request,
present when the MME runs a security mode control procedure for an attach or tracking area update
request that was not verified. -/
@[req "REQ-24301-4.4.4.3-024", req "REQ-24301-4.4.4.3-030"]
def commandHash (hash : List UInt8 → List UInt8) (request : List UInt8) (unverified : Bool) :
    Next → Option (List UInt8)
  | .securityModeControl | .mappedSecurityModeControl =>
    if unverified then some (hash request) else none
  | _ => none

/-- The EMM context and the EPS security context that the MME holds, if any. -/
structure HeldContexts (E : Type) where
  emm : Option E
  security : Option SecCtx.Context

/-- What the MME holds after authenticating an unverified request: an unsuccessful
authentication leaves the EMM context and the security context unchanged. -/
@[req "REQ-24301-4.4.4.3-025", req "REQ-24301-4.4.4.3-031"]
def afterAuthentication {E : Type} (held updated : HeldContexts E) (successful : Bool) :
    HeldContexts E :=
  if successful then updated else held

/-- Unverified DETACH REQUEST: authenticate if not switching off and possible; otherwise the MME
may ignore it and stay registered. -/
@[req "REQ-24301-4.4.4.3-026", req "REQ-24301-4.4.4.3-027", req "REQ-24301-4.4.4.3-028"]
def onUnverifiedDetach (switchOff canAuthenticate : Bool) : Next :=
  if !switchOff && canAuthenticate then .authenticate else .mayIgnore

/-- Unverified tracking area update. `mappingData` states that the nonce, the GPRS ciphering key
sequence number, P-TMSI and RAI are present. -/
@[req "REQ-24301-4.4.4.3-029"]
def onUnverifiedTau (mappingData onlyNonEmergencyNonRlos : Bool) : Next :=
  if mappingData then .mappedSecurityModeControl
  else if onlyNonEmergencyNonRlos then .authenticate
  else .securityModeControl

/-- A failed initial service message of a UE with only ordinary PDN connections is answered by a
SERVICE REJECT with cause #9; the MME goes on holding the same contexts. The result is the cause
and what the MME holds. -/
@[req "REQ-24301-4.4.4.3-032"]
def onFailedServiceMessage {E : Type} (held : HeldContexts E) (onlyNonEmergencyNonRlos : Bool) :
    Option (Nat × HeldContexts E) :=
  if onlyNonEmergencyNonRlos then some (9, held) else none

/-- An EPS bearer context as far as the local deactivation is concerned. -/
inductive Bearer where
  | ordinary
  | emergency
  | rlos
  deriving DecidableEq, Repr

/-- The bearers of such a UE. After successful completion of the service request procedure the
ordinary bearers are deactivated, the emergency ones are kept and the RLOS ones may be
deactivated. -/
@[req "REQ-24301-4.4.4.3-034", req "REQ-24301-4.4.4.3-035", req "REQ-24301-4.4.4.3-036"]
def bearersAfterServiceRequest (completed deactivateRlos : Bool) (bearers : List Bearer) :
    List Bearer :=
  if completed then
    bearers.filter fun b =>
      match b with
      | .ordinary => false
      | .emergency => true
      | .rlos => !deactivateRlos
  else bearers

/-! ## 4.4.5 Ciphering -/

/-- Without ciphering the MME selects EEA0 for all UEs. -/
@[req "REQ-24301-4.4.5-001"]
def selectedEea (cipheringConfigured : Bool) (preferred : Fin 8) : Fin 8 :=
  if cipheringConfigured then preferred else 0

/-- The header type is chosen as for any ciphering algorithm, also with EEA0. -/
def headerIndicatesCiphering (cipheringWanted : Bool) (_eea : Fin 8) : Bool := cipheringWanted

/-- Initial NAS messages, as far as ciphering goes. -/
inductive Initial where
  | controlPlaneServiceRequest (hasContainer : Bool)
  | emmTransport (hasData : Bool)
  | attachRequest
  | tauRequest
  | other
  deriving DecidableEq, Repr

/-- How much of a message is ciphered. -/
inductive Ciphering where
  | none
  | containerValue
  | fromOctet7
  deriving DecidableEq, Repr

/-- Ciphering of the initial message on a new connection. -/
@[req "REQ-24301-4.4.5-003"]
def initialCiphering : Initial → Ciphering
  | .controlPlaneServiceRequest true => .containerValue
  | .emmTransport true => .fromOctet7
  | _ => .none

/-- ATTACH REQUEST and TRACKING AREA UPDATE REQUEST are always unciphered. -/
@[req "REQ-24301-4.4.5-006", req "REQ-24301-4.4.5-007"]
def alwaysUnciphered : Initial → Bool
  | .attachRequest | .tauRequest => true
  | _ => false

/-- Ciphering state of a connection. -/
inductive Connection where
  | notSecure
  | secure
  | releasedOrMovedToOtherRat
  deriving DecidableEq, Repr

/-- Once secure exchange is established the UE and the MME cipher every message until release or
handover to A/Gb or Iu mode; the MME sends SECURITY MODE COMMAND unciphered. -/
@[req "REQ-24301-4.4.5-010", req "REQ-24301-4.4.5-011"]
def ciphers (c : Connection) (securityModeCommand : Bool) : Bool :=
  c = .secure && !securityModeCommand

/-- Whether the UE ciphers and deciphers a message. It starts once secure exchange is established
and stops at the release or the handover; the messages that are always unciphered stay so; a
CONTROL PLANE SERVICE REQUEST and an EMM TRANSPORT with a container are ciphered already when
they are sent to establish the connection. -/
@[req "REQ-24301-4.4.5-008", req "REQ-24301-4.4.5-009"]
def ueCiphers (c : Connection) (m : Initial) : Bool :=
  initialCiphering m != .none || (decide (c = .secure) && !alwaysUnciphered m)

/-- A message to be sent ciphered: octet 7 (index 6) and all following ones are ciphered with
`eea`, the ciphering algorithm of the current EPS security context. -/
@[req "REQ-24301-4.4.5-012"]
def cipheredMessage (eea : List UInt8 → List UInt8) (needsCiphering : Bool)
    (message : List UInt8) : List UInt8 :=
  if needsCiphering then message.take 6 ++ eea (message.drop 6) else message

/-- The CONTROL PLANE SERVICE REQUEST as the UE sends it: with a container, the value part of that
container is ciphered with the algorithm of the current EPS security context and the octets before
and after it stay in clear. -/
@[req "REQ-24301-4.4.5-004"]
def partiallyCiphered (eea : List UInt8 → List UInt8) (m : Initial)
    (before value after : List UInt8) : Option (List UInt8) :=
  match m with
  | .controlPlaneServiceRequest true => some (before ++ eea value ++ after)
  | _ => none

/-- The EMM TRANSPORT message as the UE sends it: with a Data container, ciphered from octet 7
with the algorithm of the current EPS security context. -/
@[req "REQ-24301-4.4.5-005"]
def cipheredTransport (eea : List UInt8 → List UInt8) (m : Initial) (message : List UInt8) :
    Option (List UInt8) :=
  match m with
  | .emmTransport true => some (cipheredMessage eea true message)
  | _ => none

/-- A receiver discards an unciphered message that should have been ciphered. -/
@[req "REQ-24301-4.4.5-013"]
def discardsUnciphered (started shouldBeCiphered isCiphered : Bool) : Bool :=
  started && shouldBeCiphered && !isCiphered

/-- The MME discards an initial message with a container that lacks its ciphering. -/
@[req "REQ-24301-4.4.5-014", req "REQ-24301-4.4.5-015", req "REQ-24301-4.4.5-016"]
def mmeDiscardsInitial (m : Initial) (applied : Ciphering) : Bool :=
  initialCiphering m != .none && applied != initialCiphering m

/-! ## Properties -/

/-- A count accepted once is refused afterwards. -/
theorem no_replay (r r' : Receiver) (n : Nat) (b : Bool) (h : accept r n true = some r') :
    accept r' n b = none := by
  unfold accept at h ⊢
  split at h
  · cases h
    simp
  · cases h

/-- Before secure exchange the UE never processes an attach reject with cause #25 or #78 that
failed the integrity check. -/
theorem guarded_causes : ueProcesses false false (.attachReject 25) = false ∧
    ueProcesses false false (.attachReject 78) = false := by decide

/-- The estimate is never below the expected count. -/
theorem estimate_ge (bits e r : Nat) : e ≤ estimate bits e r := by
  unfold estimate
  have h1 := Nat.div_add_mod' e (2 ^ bits)
  have h2 := Nat.mod_lt e (Nat.two_pow_pos bits)
  simp only
  split <;> omega

end FiveGLean.TS24301.NasProt
