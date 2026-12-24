/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.4.3: NAS security mode control procedure

Computable model of the initiation of the procedure by the MME (5.4.3.1 and 5.4.3.2), its
acceptance and completion by the UE (5.4.3.3), its completion by the MME (5.4.3.4), its
rejection (5.4.3.5) and the abnormal cases (5.4.3.6 and 5.4.3.7). Cryptography is out of scope:
integrity checks and hash comparisons are inputs. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Smc

open FiveGLean.Spec

/-! ## 5.4.3.1 General -/

/-- What the network wants from a further run of the procedure. -/
structure Needs where
  /-- A current EPS security context is already in use. -/
  contextInUse : Bool
  newAlgorithms : Bool := false
  /-- Another uplink NAS COUNT value than in the latest SECURITY MODE COMPLETE is wanted. -/
  newUplinkCount : Bool := false
  radioCapabilityId : Bool := false
  coarseLocation : Bool := false
  deriving DecidableEq, Repr

/-- The network may initiate the procedure to ask the UE for information. -/
@[req "REQ-24301-5.4.3.1-004", req "REQ-24301-5.4.3.1-005"]
def mayInitiateToRequest (n : Needs) : Bool := n.radioCapabilityId || n.coarseLocation

/-- The further cases in which the network may initiate the procedure: to change the algorithms
or the uplink NAS COUNT of the context in use, or to ask for information. -/
@[req "REQ-24301-5.4.3.1-001", req "REQ-24301-5.4.3.1-002", req "REQ-24301-5.4.3.1-003"]
def mayAlsoInitiate (n : Needs) : Bool :=
  (n.contextInUse && (n.newAlgorithms || n.newUplinkCount)) || mayInitiateToRequest n

/-! ## 5.4.3.2 Initiation by the network -/

/-- Reason to protect the first SECURITY MODE COMMAND with a fresh downlink NAS COUNT. -/
inductive Initiation where
  | afterAuthentication
  | tauWithGprsKsnForMappedContext
  | other
  deriving DecidableEq, Repr

/-- Downlink NAS COUNT used for the initial SECURITY MODE COMMAND. -/
@[req "REQ-24301-5.4.3.2-001", req "REQ-24301-5.4.3.2-002"]
def downlinkCountForInitialCommand (i : Initiation) (current : Nat) : Nat :=
  match i with
  | .afterAuthentication | .tauWithGprsKsnForMappedContext => 0
  | .other => current

/-- Security header types used by the procedure. -/
inductive Header where
  /-- Integrity protected with new EPS security context. -/
  | integrityNewContext
  /-- Integrity protected and ciphered with new EPS security context. -/
  | integrityCipheredNewContext
  deriving DecidableEq, Repr

/-- Protection applied to a message. -/
structure Protection where
  integrity : Bool
  ciphered : Bool
  header : Header
  deriving DecidableEq, Repr

/-- Type of security context flag. -/
inductive ContextType where
  | native
  | mapped
  deriving DecidableEq, Repr

/-- NAS key set identifier of a command. -/
structure KeySetId where
  type : ContextType
  ksi : Fin 8
  deriving DecidableEq, Repr

/-- NAS algorithms: ciphering and integrity identities. -/
structure Algorithms where
  eea : Fin 8
  eia : Fin 8
  deriving DecidableEq, Repr

/-- Protection of a SECURITY MODE COMMAND. -/
structure CommandProtection where
  ciphered : Bool
  /-- The integrity key is that of the K_ASME (native) or mapped K'_ASME named by this eKSI. -/
  integrityKey : KeySetId
  header : Header
  deriving DecidableEq, Repr

/-- The command with the given eKSI is sent unciphered, integrity protected with the key that the
eKSI indicates, with the header of a new context. -/
@[req "REQ-24301-5.4.3.2-003", req "REQ-24301-5.4.3.2-004"]
def protectCommand (eksi : KeySetId) : CommandProtection := ⟨false, eksi, .integrityNewContext⟩

/-- Ongoing procedure during which security mode control runs. -/
inductive Ongoing where
  | attach
  | tau
  | serviceRequest
  | authentication
  | none
  deriving DecidableEq, Repr

/-- Emergency and RLOS situation of the UE and the usable security contexts. -/
structure Situation where
  ongoing : Ongoing
  emergencyAttach : Bool := false
  rlosAttach : Bool := false
  emergencyPdn : Bool := false
  rlosPdn : Bool := false
  establishingEmergencyPdn : Bool := false
  establishingRlosPdn : Bool := false
  authenticationFailed : Bool := false
  /-- A shared EPS security context is available (and may be continued). -/
  sharedContext : Bool := false
  /-- A valid EPS security context is available (and may be continued). -/
  validContext : Bool := false
  deriving DecidableEq, Repr

/-- During an attach: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-006", req "REQ-24301-5.4.3.2-007"]
def localKeyOnAttach (s : Situation) : Bool :=
  (s.emergencyAttach && !s.sharedContext) || (s.rlosAttach && !s.validContext)

/-- During a tracking area update: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-008", req "REQ-24301-5.4.3.2-009"]
def localKeyOnTau (s : Situation) : Bool :=
  s.ongoing = .tau && ((s.emergencyPdn && !s.sharedContext) || (s.rlosPdn && !s.validContext))

/-- During a service request: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-010", req "REQ-24301-5.4.3.2-011"]
def localKeyOnServiceRequest (s : Situation) : Bool :=
  s.ongoing = .serviceRequest &&
    ((s.emergencyPdn && !s.sharedContext) || (s.rlosPdn && !s.validContext))

/-- After a failed authentication: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-012", req "REQ-24301-5.4.3.2-013"]
def localKeyAfterFailedAuthentication (s : Situation) : Bool :=
  s.authenticationFailed &&
    (((s.emergencyPdn || s.establishingEmergencyPdn) && !s.sharedContext) ||
      ((s.rlosPdn || s.establishingRlosPdn) && !s.validContext))

/-- A command with a locally generated KASME. -/
structure NullCommand where
  createsLocalKasme : Bool
  keySet : KeySetId
  algorithms : Algorithms
  deriving DecidableEq, Repr

/-- The MME creates a local KASME and sends KSI "000" with EIA0 and EEA0 in these cases only. -/
@[req "REQ-24301-5.4.3.2-005"]
def mmeNullCommand (s : Situation) : Option NullCommand :=
  let needed := match s.ongoing with
    | .attach => localKeyOnAttach s
    | .tau => localKeyOnTau s
    | .serviceRequest => localKeyOnServiceRequest s
    | .authentication => localKeyAfterFailedAuthentication s
    | .none => false
  if needed then some ⟨true, ⟨.native, 0⟩, ⟨0, 0⟩⟩ else none

/-- How the UE processes a command with KSI "000", EIA0 and EEA0. -/
structure NullHandling where
  /-- The UE creates a locally generated KASME. -/
  createsLocalKasme : Bool
  deriving DecidableEq, Repr

/-- During an attach for emergency bearer services or RLOS the UE processes the command and, if
it accepts it, creates a local KASME. -/
@[req "REQ-24301-5.4.3.2-015", req "REQ-24301-5.4.3.2-016"]
def ueNullOnAttach (s : Situation) (accepted : Bool) : Option NullHandling :=
  if s.ongoing = .attach && (s.emergencyAttach || s.rlosAttach) then some ⟨accepted⟩ else none

/-- The same during a tracking area update of a UE with an emergency or RLOS PDN connection. -/
@[req "REQ-24301-5.4.3.2-017", req "REQ-24301-5.4.3.2-018"]
def ueNullOnTau (s : Situation) (accepted : Bool) : Option NullHandling :=
  if s.ongoing = .tau && (s.emergencyPdn || s.rlosPdn) then some ⟨accepted⟩ else none

/-- The same during a service request of such a UE. -/
@[req "REQ-24301-5.4.3.2-019", req "REQ-24301-5.4.3.2-020"]
def ueNullOnServiceRequest (s : Situation) (accepted : Bool) : Option NullHandling :=
  if s.ongoing = .serviceRequest && (s.emergencyPdn || s.rlosPdn) then some ⟨accepted⟩ else none

/-- The same after an authentication of a UE that has or is establishing such a connection. -/
@[req "REQ-24301-5.4.3.2-021", req "REQ-24301-5.4.3.2-022"]
def ueNullAfterAuthentication (s : Situation) (accepted : Bool) : Option NullHandling :=
  if s.ongoing = .authentication && (s.emergencyPdn || s.establishingEmergencyPdn || s.rlosPdn ||
      s.establishingRlosPdn) then some ⟨accepted⟩
  else none

/-- The UE processes the command with a null context in the cases above and in no other. -/
@[req "REQ-24301-5.4.3.2-014"]
def ueNullCommand (s : Situation) (accepted : Bool) : Option NullHandling :=
  (ueNullOnAttach s accepted).or <| (ueNullOnTau s accepted).or <|
    (ueNullOnServiceRequest s accepted).or (ueNullAfterAuthentication s accepted)

/-- The key set identifiers that the MME may choose on a TRACKING AREA UPDATE REQUEST with a GPRS
ciphering key sequence number when it lacks the indicated context; `none` when this rule does not
apply. `nullAlgorithms` states that the MME selects EIA0 and EEA0. -/
@[req "REQ-24301-5.4.3.2-023", req "REQ-24301-5.4.3.2-024", req "REQ-24301-5.4.3.2-025"]
def keySetChoices (tauWithGprsKsn holdsIndicatedContext nullAlgorithms emergencyPdn : Bool)
    (sourceKsi : Fin 8) : Option (List KeySetId) :=
  if tauWithGprsKsn && !holdsIndicatedContext then
    some (⟨.mapped, sourceKsi⟩ ::
      if nullAlgorithms && emergencyPdn then [⟨.native, 0⟩] else [])
  else none

/-- Security capabilities replayed in a command. -/
structure Replay where
  capabilities : List Nat
  nonceUe : Option Nat
  additionalCapabilities : Option (List Nat)
  deriving DecidableEq, Repr

/-- What the MME replays from the message received from the UE. -/
@[req "REQ-24301-5.4.3.2-028"]
def replayFor (received : Replay) (createsMapped supportsAdditional : Bool) : Replay :=
  ⟨received.capabilities, if createsMapped then received.nonceUe else none,
    if supportsAdditional then received.additionalCapabilities else none⟩

/-- Contents of a SECURITY MODE COMMAND. -/
structure CommandContents where
  replay : Replay
  algorithms : Algorithms
  eksi : KeySetId
  deriving DecidableEq, Repr

/-- The command carries the replayed capabilities and nonce, the selected algorithms and the
eKSI. -/
@[req "REQ-24301-5.4.3.2-027"]
def commandContents (received : Replay) (selected : Algorithms) (eksi : KeySetId)
    (createsMapped supportsAdditional : Bool) : CommandContents :=
  ⟨replayFor received createsMapped supportsAdditional, selected, eksi⟩

/-- Nonces of a command: both when a mapped context is created on an inter-system change from
A/Gb or Iu mode in EMM-IDLE mode. -/
@[req "REQ-24301-5.4.3.2-029"]
def noncesFor (createsMapped fromGeranOrUtran emmIdle : Bool) (nonceMme nonceUe : Nat) :
    Option (Nat × Nat) :=
  if createsMapped && fromGeranOrUtran && emmIdle then some (nonceMme, nonceUe) else none

/-- A change of algorithms of the current context. The keys are re-derived from KASME. -/
structure AlgorithmChange where
  algorithms : Algorithms
  rederivesKeys : Bool
  protection : CommandProtection
  deriving DecidableEq, Repr

/-- The MME may initiate the procedure to change the algorithms of a context in use. -/
@[req "REQ-24301-5.4.3.2-030"]
def mayChangeAlgorithms (contextInUse : Bool) (current new : Algorithms) : Bool :=
  contextInUse && current != new

/-- The command that changes the algorithms has the header of a new context. -/
@[req "REQ-24301-5.4.3.2-031"]
def algorithmChangeCommand (new : Algorithms) (eksi : KeySetId) : AlgorithmChange :=
  ⟨new, true, protectCommand eksi⟩

/-- Whether the command carries HASH-MME. -/
@[req "REQ-24301-5.4.3.2-032"]
def includesHash (ongoing : Ongoing) (unprotected integrityFailed : Bool) : Bool :=
  (ongoing = .attach || ongoing = .tau) && (unprotected || integrityFailed)

/-- Radio access mode. -/
inductive Radio where
  | wbS1
  | nbS1Satellite
  | other
  deriving DecidableEq, Repr

/-- Inputs of the requests for information. -/
structure InfoInputs where
  ongoing : Ongoing
  radio : Radio
  networkRacs : Bool
  ueRacs : Bool
  ueCapabilityIdAvailable : Bool
  capabilityIdInContext : Bool
  networkCoarseLocation : Bool
  ueCoarseLocation : Bool
  deriving DecidableEq, Repr

/-- Whether something is required, optional or not requested. -/
inductive Ask where
  | required
  | optional
  | no
  deriving DecidableEq, Repr

/-- The MME may ask for the IMEISV, at its choice. -/
def imeisvRequested (mmeWants : Bool) : Bool := mmeWants

/-- Whether the MME asks for the UE radio capability ID. -/
@[req "REQ-24301-5.4.3.2-034", req "REQ-24301-5.4.3.2-035", req "REQ-24301-5.4.3.2-036"]
def askRadioCapabilityId (i : InfoInputs) : Ask :=
  if i.radio = .wbS1 ∧ i.networkRacs = true ∧ i.ueRacs = true ∧
      i.ueCapabilityIdAvailable = true then
    match i.ongoing with
    | .attach => .required
    | .tau => if i.capabilityIdInContext then .optional else .required
    | _ => .no
  else .no

/-- Whether the MME may ask for the coarse location information. -/
@[req "REQ-24301-5.4.3.2-037"]
def askCoarseLocation (i : InfoInputs) : Ask :=
  if (i.ongoing = .attach ∨ i.ongoing = .tau ∨ i.ongoing = .serviceRequest) ∧
      i.radio = .nbS1Satellite ∧ i.networkCoarseLocation = true ∧ i.ueCoarseLocation = true then
    .optional
  else .no

/-! ## 5.4.3.3 Completion by the UE -/

/-- A SECURITY MODE COMMAND as seen by the UE. -/
structure Command where
  keySet : KeySetId
  algorithms : Algorithms
  integrityOk : Bool
  replayMatches : Bool
  nonces : Option (Nat × Nat)
  /-- Downlink NAS COUNT with which the integrity check succeeded. -/
  downlinkCount : Nat
  imeisvRequested : Bool := false
  capabilityIdRequested : Bool := false
  locationRequested : Bool := false
  hashDiffers : Option Bool := none
  deriving DecidableEq, Repr

/-- Security state of the UE that the command acts on. -/
structure UeState where
  currentType : ContextType
  currentKsi : Fin 8
  nonCurrentNative : Option (Fin 8)
  uplinkCount : Nat
  downlinkCount : Nat
  emergencyOrRlos : Bool
  deriving DecidableEq, Repr

/-- The situations in which the UE may accept the null integrity algorithm. -/
structure NullIntegrityGrounds where
  emergencyPdnEstablished : Bool := false
  attachedForRlos : Bool := false
  establishingEmergencyPdn : Bool := false
  requestingRlosAttach : Bool := false
  deriving DecidableEq, Repr

/-- The UE accepts EIA0 only for a UE in one of these situations. -/
@[req "REQ-24301-5.4.3.3-002"]
def acceptsIntegrityAlgorithm (eia : Fin 8) (g : NullIntegrityGrounds) : Bool :=
  eia != 0 || g.emergencyPdnEstablished || g.attachedForRlos || g.establishingEmergencyPdn ||
    g.requestingRlosAttach

/-- The UE checks integrity and the replayed capabilities before it accepts the command.
`emergencyOrRlos` states that one of the `NullIntegrityGrounds` holds. -/
@[req "REQ-24301-5.4.3.3-001"]
def accepts (u : UeState) (c : Command) : Bool :=
  c.integrityOk && c.replayMatches && (c.algorithms.eia != 0 || u.emergencyOrRlos)

/-- The command selects a held non-current native context while a mapped one is current. -/
def reactivatesNative (u : UeState) (c : Command) : Bool :=
  c.keySet.type = .native && u.currentType = .mapped &&
    u.nonCurrentNative == some c.keySet.ksi

/-- The command takes the context it indicates into use. A reactivated native context replaces
the mapped one, which is deleted. -/
@[req "REQ-24301-5.4.3.3-003"]
def takeIntoUse (u : UeState) (c : Command) : UeState :=
  { u with
    currentType := c.keySet.type
    currentKsi := c.keySet.ksi
    nonCurrentNative := if reactivatesNative u c then none else u.nonCurrentNative }

/-- An accepted command takes the context that it indicates into use. -/
@[req "REQ-24301-5.4.3.3-004"]
def onCommandContext (u : UeState) (c : Command) : UeState :=
  if accepts u c then takeIntoUse u c else u

/-- After an authentication, and for a mapped context that is not the current one, the uplink NAS
COUNT is due to be reset. -/
def resetsUplink (u : UeState) (c : Command) (afterAuthentication : Bool) : Bool :=
  afterAuthentication ||
    (c.keySet.type = .mapped &&
      !(u.currentType = .mapped && c.keySet.ksi == u.currentKsi))

/-- Uplink NAS COUNT after the command: an accepted command also resets it in those cases. -/
@[req "REQ-24301-5.4.3.3-005", req "REQ-24301-5.4.3.3-006", req "REQ-24301-5.4.3.3-007"]
def uplinkCountAfterCommand (u : UeState) (c : Command) (afterAuthentication : Bool) : Nat :=
  if accepts u c && resetsUplink u c afterAuthentication then 0 else u.uplinkCount

/-- Downlink NAS COUNT after the command: set only when the command is accepted, takes a new
context into use and does not use EIA0. -/
@[req "REQ-24301-5.4.3.3-008", req "REQ-24301-5.4.3.3-009", req "REQ-24301-5.4.3.3-010"]
def downlinkCountAfterCommand (u : UeState) (c : Command)
    (newContextTaken checkedWithEstimateZero : Bool) : Nat :=
  if accepts u c && newContextTaken && c.algorithms.eia != 0 then
    if checkedWithEstimateZero then 0 else c.downlinkCount
  else u.downlinkCount

/-- Where the mapped key comes from when the command carries both nonces. -/
inductive MappedKey where
  | generate (nonceMme nonceUe : Nat)
  | keepCurrent
  deriving DecidableEq, Repr

/-- For a mapped context command with nonces, the UE generates K'ASME, or keeps it when the eKSI
is that of the current mapped context. -/
@[req "REQ-24301-5.4.3.3-012", req "REQ-24301-5.4.3.3-013", req "REQ-24301-5.4.3.3-014"]
def mappedKey (u : UeState) (c : Command) (keepsIfCurrent : Bool) : Option MappedKey :=
  match c.keySet.type, c.nonces with
  | .mapped, some (m, n) =>
    if keepsIfCurrent && u.currentType = .mapped && c.keySet.ksi == u.currentKsi then
      some .keepCurrent
    else some (.generate m n)
  | _, _ => none

/-- Protection of the SECURITY MODE COMPLETE, with the selected algorithms and the key of the
indicated eKSI. -/
structure CompleteProtection where
  protection : Protection
  algorithms : Algorithms
  keySet : KeySetId
  deriving DecidableEq, Repr

/-- Protection of the SECURITY MODE COMPLETE of a command. -/
def completeProtection (c : Command) : CompleteProtection :=
  ⟨⟨true, true, .integrityCipheredNewContext⟩, c.algorithms, c.keySet⟩

/-- An accepted command is answered with a SECURITY MODE COMPLETE that is integrity protected and
ciphered with the selected algorithms and the keys of the eKSI. -/
@[req "REQ-24301-5.4.3.3-011", req "REQ-24301-5.4.3.3-015", req "REQ-24301-5.4.3.3-016"]
def completeFor (u : UeState) (c : Command) : Option CompleteProtection :=
  if accepts u c then some (completeProtection c) else none

/-- Protection of the signalling messages that follow the procedure. -/
structure LaterProtection where
  algorithms : Algorithms
  integrity : Bool
  ciphered : Bool
  deriving DecidableEq, Repr

/-- After an accepted command the UE ciphers and integrity protects all signalling with the
selected algorithms. -/
@[req "REQ-24301-5.4.3.3-017"]
def laterProtection (u : UeState) (c : Command) : Option LaterProtection :=
  if accepts u c then some ⟨c.algorithms, true, true⟩ else none

/-- What the UE holds to answer the requests of the command. -/
structure UeInfo where
  imeisv : Nat
  networkAssignedId : Option Nat
  manufacturerAssignedId : Option Nat
  supportsCoarseLocation : Bool
  coarseLocation : Nat
  deriving DecidableEq, Repr

/-- Contents of the SECURITY MODE COMPLETE. -/
structure Complete where
  imeisv : Option Nat
  capabilityId : Option Nat
  location : Option Nat
  /-- The replayed initial NAS message is included. -/
  replayed : Bool
  deriving DecidableEq, Repr

/-- The UE radio capability ID sent: the network-assigned one, else the manufacturer-assigned
one. -/
@[req "REQ-24301-5.4.3.3-019", req "REQ-24301-5.4.3.3-020", req "REQ-24301-5.4.3.3-021"]
def capabilityId (radio : Radio) (requested : Bool) (info : UeInfo) : Option Nat :=
  if radio = .wbS1 ∧ requested = true then
    info.networkAssignedId.or info.manufacturerAssignedId
  else none

/-- During an attach or tracking area update the UE compares a received HASH-MME with its own hash
of the entire plain request that it sent; `some true` when they differ. -/
@[req "REQ-24301-5.4.3.3-023"]
def hashDiffersFor (ongoing : Ongoing) (hashMme : Option Nat) (localHash : Nat) : Option Bool :=
  if ongoing = .attach || ongoing = .tau then hashMme.map (· != localHash) else none

/-- The replayed message is included when HASH-MME differs from the hash computed by the UE. -/
@[req "REQ-24301-5.4.3.3-024"]
def includesReplayed (ongoing : Ongoing) (hashDiffers : Option Bool) : Bool :=
  (ongoing = .attach || ongoing = .tau) && hashDiffers == some true

/-- Build the SECURITY MODE COMPLETE. -/
@[req "REQ-24301-5.4.3.3-018", req "REQ-24301-5.4.3.3-022"]
def complete (ongoing : Ongoing) (radio : Radio) (c : Command) (info : UeInfo) : Complete :=
  ⟨if c.imeisvRequested then some info.imeisv else none,
    capabilityId radio c.capabilityIdRequested info,
    if radio = .nbS1Satellite ∧ info.supportsCoarseLocation = true ∧ c.locationRequested = true
    then some info.coarseLocation else none,
    includesReplayed ongoing c.hashDiffers⟩

/-! ## 5.4.3.4 and 5.4.3.5 Completion and rejection at the MME -/

/-- MME side of one run of the procedure. -/
structure MmeRun where
  t3460 : Bool
  /-- The new context protects signalling. -/
  newContextActive : Bool := false
  /-- The procedure that triggered security mode control goes on. -/
  triggerOngoing : Bool := true
  expiries : Nat := 0
  deriving DecidableEq, Repr

/-- The command is sent and T3460 starts. -/
def start : MmeRun := { t3460 := true }

/-- On SECURITY MODE COMPLETE the MME stops T3460. -/
@[req "REQ-24301-5.4.3.4-001"]
def onComplete (r : MmeRun) : MmeRun := { r with t3460 := false, newContextActive := true }

/-- Once it has the SECURITY MODE COMPLETE the MME integrity protects and enciphers all
signalling with the selected algorithms. -/
@[req "REQ-24301-5.4.3.4-002"]
def mmeProtectionAfter (completeReceived : Bool) (selected : Algorithms) :
    Option LaterProtection :=
  if completeReceived then some ⟨selected, true, true⟩ else none

/-- Message that the MME treats as the trigger of the ongoing attach or tracking area update. -/
@[req "REQ-24301-5.4.3.4-003"]
def triggeringMessage {α : Type} (received : α) (replayed : Option α) : α :=
  replayed.getD received

/-- Answer of the UE to a command. -/
inductive UeAnswer where
  | securityModeComplete
  | securityModeReject (cause : Nat)
  deriving DecidableEq, Repr

/-- The UE rejects with cause #23 on a replay mismatch and #24 otherwise. -/
@[req "REQ-24301-5.4.3.5-001"]
def answer (u : UeState) (c : Command) : UeAnswer :=
  if accepts u c then .securityModeComplete
  else .securityModeReject (if c.replayMatches then 24 else 23)

/-- On SECURITY MODE REJECT the MME stops T3460 and aborts the triggering procedure. -/
@[req "REQ-24301-5.4.3.5-002", req "REQ-24301-5.4.3.5-003"]
def onReject (r : MmeRun) : MmeRun := { r with t3460 := false, triggerOngoing := false }

/-- Both sides protect the reject and later messages with the context used before, if any. -/
def contextAfterReject {α : Type} (before : Option α) (_offered : α) : Option α := before

/-! ## 5.4.3.6 Abnormal cases in the UE -/

/-- Lower layer report about the COMPLETE or REJECT message. -/
inductive TxFailure where
  | noTaiChange
  | taiChange (stillInList : Bool)
  deriving DecidableEq, Repr

/-- What the UE does after aborting the procedure. -/
inductive Recovery where
  | reinitiateTau
  | reinitiateAttach
  | initiateTau
  | implementationChoice
  deriving DecidableEq, Repr

/-- After a transmission failure of the answer, when the procedure was triggered by a tracking
area update or an attach: `some r` aborts the security mode control procedure and then does `r`. -/
@[req "REQ-24301-5.4.3.6-001", req "REQ-24301-5.4.3.6-002"]
def recoverMobility (failure : Option TxFailure) (trigger : Ongoing) : Option Recovery :=
  match failure, trigger with
  | some _, .tau => some .reinitiateTau
  | some _, .attach => some .reinitiateAttach
  | _, _ => none

/-- The same for a procedure triggered by a service request. -/
@[req "REQ-24301-5.4.3.6-003", req "REQ-24301-5.4.3.6-004", req "REQ-24301-5.4.3.6-005"]
def recoverServiceRequest (trigger : Ongoing) (failure : TxFailure) : Option Recovery :=
  match trigger, failure with
  | .serviceRequest, .taiChange false => some .initiateTau
  | .serviceRequest, .taiChange true => some .implementationChoice
  | .serviceRequest, .noTaiChange => some .implementationChoice
  | _, _ => none

/-! ## 5.4.3.7 Abnormal cases on the network side -/

/-- What the network does next. -/
inductive NetworkAction where
  | abort
  | retransmit
  | abortAndProceed
  | progressBoth
  | wait
  deriving DecidableEq, Repr

/-- A lower layer failure while the answer is still awaited (T3460 runs) aborts the procedure. -/
@[req "REQ-24301-5.4.3.7-001"]
def onLowerLayerFailure (r : MmeRun) : Option (NetworkAction × MmeRun) :=
  if r.t3460 then some (.abort, { r with t3460 := false }) else none

/-- The first four expiries of T3460 retransmit and restart it; the fifth aborts. -/
@[req "REQ-24301-5.4.3.7-002", req "REQ-24301-5.4.3.7-003"]
def onExpiry (r : MmeRun) : NetworkAction × MmeRun :=
  if r.expiries < 4 then (.retransmit, { r with t3460 := true, expiries := r.expiries + 1 })
  else (.abort, { r with t3460 := false, expiries := r.expiries + 1 })

/-- EMM procedure that collides with security mode control. -/
inductive Colliding where
  | attach
  | serviceRequest
  | tau
  | detach (switchOff : Bool)
  | otherEmm
  deriving DecidableEq, Repr

/-- Collisions: UE-initiated mobility procedures win; everything else progresses. A switch-off
detach is not in item c of the clause and therefore falls in item d. -/
@[req "REQ-24301-5.4.3.7-004", req "REQ-24301-5.4.3.7-005"]
def onCollision : Colliding → NetworkAction
  | .attach | .serviceRequest | .tau | .detach false => .abortAndProceed
  | .detach true | .otherEmm => .progressBoth

/-- Lower layer report about an undelivered SECURITY MODE COMMAND. -/
inductive Handover where
  | completed (targetTaInList : Bool)
  | failed (s1ConnectionExists : Bool)
  deriving DecidableEq, Repr

/-- The MME retransmits after an intra-MME handover, successful or failed. -/
@[req "REQ-24301-5.4.3.7-006", req "REQ-24301-5.4.3.7-007"]
def onHandoverOutcome : Handover → NetworkAction
  | .completed inList => if inList then .retransmit else .wait
  | .failed s1 => if s1 then .retransmit else .wait

/-! ## Properties -/

/-- The UE never accepts EIA0 outside the emergency and RLOS cases. -/
theorem no_null_integrity (u : UeState) (c : Command) (h : accepts u c = true)
    (he : u.emergencyOrRlos = false) : c.algorithms.eia ≠ 0 := by
  simp [accepts, he] at h
  exact h.2

/-- A UE processes a null context command in every case in which the MME sends one during an
attach. -/
theorem attach_null_agreement (s : Situation) (a : Bool) (ha : s.ongoing = .attach)
    (h : localKeyOnAttach s = true) : (ueNullOnAttach s a).isSome = true := by
  unfold localKeyOnAttach at h
  unfold ueNullOnAttach
  cases he : s.emergencyAttach <;> simp [he, ha] at h ⊢
  exact h.1

/-- Five expiries of T3460 end the run: four retransmissions, then an abort. -/
theorem fifth_expiry_aborts :
    (onExpiry (onExpiry (onExpiry (onExpiry (onExpiry start).2).2).2).2).1 = .abort := by
  decide

end FiveGLean.TS24301.Smc
