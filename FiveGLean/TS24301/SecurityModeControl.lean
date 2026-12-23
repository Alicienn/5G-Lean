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

/-- Why the network runs the procedure. -/
inductive Purpose where
  | takeContextIntoUse
  | changeAlgorithms
  | changeUplinkCount
  | requestRadioCapabilityId
  | requestCoarseLocation
  deriving DecidableEq, Repr

/-- Purposes that act on a context which is already in use. -/
@[req "REQ-24301-5.4.3.1-001", req "REQ-24301-5.4.3.1-002", req "REQ-24301-5.4.3.1-003"]
def isAdditional : Purpose → Bool
  | .takeContextIntoUse => false
  | _ => true

/-- What the UE is asked to report by a procedure run for the given purpose. -/
@[req "REQ-24301-5.4.3.1-004", req "REQ-24301-5.4.3.1-005"]
def requestedBy : Purpose → Option Purpose
  | .requestRadioCapabilityId => some .requestRadioCapabilityId
  | .requestCoarseLocation => some .requestCoarseLocation
  | _ => none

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

/-- Protection of a SECURITY MODE COMMAND. -/
@[req "REQ-24301-5.4.3.2-003", req "REQ-24301-5.4.3.2-004"]
def commandProtection : Protection := ⟨true, false, .integrityNewContext⟩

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
@[req "REQ-24301-5.4.3.2-005", req "REQ-24301-5.4.3.2-006", req "REQ-24301-5.4.3.2-007"]
def localKeyOnAttach (s : Situation) : Bool :=
  (s.emergencyAttach && !s.sharedContext) || (s.rlosAttach && !s.validContext)

/-- During a tracking area update: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-008", req "REQ-24301-5.4.3.2-009"]
def localKeyOnTau (s : Situation) : Bool :=
  (s.emergencyPdn && !s.sharedContext) || (s.rlosPdn && !s.validContext)

/-- During a service request: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-010", req "REQ-24301-5.4.3.2-011"]
def localKeyOnServiceRequest (s : Situation) : Bool :=
  (s.emergencyPdn && !s.sharedContext) || (s.rlosPdn && !s.validContext)

/-- After a failed authentication: the MME creates a locally generated KASME. -/
@[req "REQ-24301-5.4.3.2-012", req "REQ-24301-5.4.3.2-013"]
def localKeyAfterFailedAuthentication (s : Situation) : Bool :=
  s.authenticationFailed &&
    (((s.emergencyPdn || s.establishingEmergencyPdn) && !s.sharedContext) ||
      ((s.rlosPdn || s.establishingRlosPdn) && !s.validContext))

/-- The MME sends the command with KSI "000", EIA0 and EEA0. -/
def mmeUsesNullContext (s : Situation) : Bool :=
  match s.ongoing with
  | .attach => localKeyOnAttach s
  | .tau => localKeyOnTau s
  | .serviceRequest => localKeyOnServiceRequest s
  | .authentication => localKeyAfterFailedAuthentication s
  | .none => false

/-- During an attach the UE processes a command with KSI "000", EIA0 and EEA0. -/
@[req "REQ-24301-5.4.3.2-014", req "REQ-24301-5.4.3.2-015", req "REQ-24301-5.4.3.2-016"]
def ueProcessesNullOnAttach (s : Situation) : Bool := s.emergencyAttach || s.rlosAttach

/-- During a tracking area update the UE processes such a command. -/
@[req "REQ-24301-5.4.3.2-017", req "REQ-24301-5.4.3.2-018"]
def ueProcessesNullOnTau (s : Situation) : Bool := s.emergencyPdn || s.rlosPdn

/-- During a service request the UE processes such a command. -/
@[req "REQ-24301-5.4.3.2-019", req "REQ-24301-5.4.3.2-020"]
def ueProcessesNullOnServiceRequest (s : Situation) : Bool := s.emergencyPdn || s.rlosPdn

/-- After an authentication the UE processes such a command. -/
@[req "REQ-24301-5.4.3.2-021", req "REQ-24301-5.4.3.2-022"]
def ueProcessesNullAfterAuthentication (s : Situation) : Bool :=
  s.emergencyPdn || s.establishingEmergencyPdn || s.rlosPdn || s.establishingRlosPdn

/-- The UE processes a command with KSI "000", EIA0 and EEA0 and may create a local KASME. -/
def ueProcessesNullContext (s : Situation) : Bool :=
  match s.ongoing with
  | .attach => ueProcessesNullOnAttach s
  | .tau => ueProcessesNullOnTau s
  | .serviceRequest => ueProcessesNullOnServiceRequest s
  | .authentication => ueProcessesNullAfterAuthentication s
  | .none => false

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

/-- Key set identifier for a TRACKING AREA UPDATE REQUEST carrying a GPRS ciphering key sequence
number when the MME lacks the context indicated by the UE. `nullAlgorithms` states that the MME
selects EIA0 and EEA0. -/
@[req "REQ-24301-5.4.3.2-023", req "REQ-24301-5.4.3.2-024", req "REQ-24301-5.4.3.2-025"]
def ksiWithoutContext (nullAlgorithms emergencyPdn : Bool) (sourceKsi : Fin 8) : KeySetId :=
  if nullAlgorithms && emergencyPdn then ⟨.native, 0⟩ else ⟨.mapped, sourceKsi⟩

/-- eKSI included when the MME takes a native context into use while a mapped one is current. -/
@[req "REQ-24301-5.4.3.2-026"]
def ksiForNative (nativeKsi : Fin 8) : KeySetId := ⟨.native, nativeKsi⟩

/-- Security capabilities replayed in a command. -/
structure Replay where
  capabilities : List Nat
  nonceUe : Option Nat
  additionalCapabilities : Option (List Nat)
  deriving DecidableEq, Repr

/-- What the MME replays from the message received from the UE. -/
@[req "REQ-24301-5.4.3.2-027", req "REQ-24301-5.4.3.2-028"]
def replayFor (received : Replay) (createsMapped supportsAdditional : Bool) : Replay :=
  ⟨received.capabilities, if createsMapped then received.nonceUe else none,
    if supportsAdditional then received.additionalCapabilities else none⟩

/-- Nonces of a command. -/
@[req "REQ-24301-5.4.3.2-029"]
def noncesFor (idleInterSystemChangeMapped : Bool) (nonceMme nonceUe : Nat) :
    Option (Nat × Nat) :=
  if idleInterSystemChangeMapped then some (nonceMme, nonceUe) else none

/-- NAS algorithms: ciphering and integrity identities. -/
structure Algorithms where
  eea : Fin 8
  eia : Fin 8
  deriving DecidableEq, Repr

/-- A change of algorithms of the current context. The keys are re-derived from KASME. -/
structure AlgorithmChange where
  algorithms : Algorithms
  rederivesKeys : Bool
  protection : Protection
  deriving DecidableEq, Repr

/-- The command that changes the algorithms of a current context. -/
@[req "REQ-24301-5.4.3.2-030", req "REQ-24301-5.4.3.2-031"]
def changeAlgorithms (current new : Algorithms) : Option AlgorithmChange :=
  if current = new then none else some ⟨new, true, commandProtection⟩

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
@[req "REQ-24301-5.4.3.2-033"]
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

/-- The UE checks integrity and the replayed capabilities before it accepts the command, and
accepts EIA0 only in the emergency and RLOS cases. -/
@[req "REQ-24301-5.4.3.3-001", req "REQ-24301-5.4.3.3-002"]
def accepts (u : UeState) (c : Command) : Bool :=
  c.integrityOk && c.replayMatches && (c.algorithms.eia != 0 || u.emergencyOrRlos)

/-- The command selects a held non-current native context while a mapped one is current. -/
def reactivatesNative (u : UeState) (c : Command) : Bool :=
  c.keySet.type = .native && u.currentType = .mapped &&
    u.nonCurrentNative == some c.keySet.ksi

/-- The command takes the context it indicates into use. A reactivated native context replaces
the mapped one, which is deleted. -/
@[req "REQ-24301-5.4.3.3-003", req "REQ-24301-5.4.3.3-004"]
def takeIntoUse (u : UeState) (c : Command) : UeState :=
  { u with
    currentType := c.keySet.type
    currentKsi := c.keySet.ksi
    nonCurrentNative := if reactivatesNative u c then none else u.nonCurrentNative }

/-- The uplink NAS COUNT is reset after an authentication, and for a mapped context that is not
the current one. -/
@[req "REQ-24301-5.4.3.3-005", req "REQ-24301-5.4.3.3-006", req "REQ-24301-5.4.3.3-007"]
def resetsUplink (u : UeState) (c : Command) (afterAuthentication : Bool) : Bool :=
  afterAuthentication ||
    (c.keySet.type = .mapped &&
      !(u.currentType = .mapped && c.keySet.ksi == u.currentKsi))

/-- New downlink NAS COUNT of a newly taken context that does not use EIA0. -/
@[req "REQ-24301-5.4.3.3-008", req "REQ-24301-5.4.3.3-009", req "REQ-24301-5.4.3.3-010"]
def newDownlinkCount (c : Command) (checkedWithEstimateZero : Bool) (old : Nat) : Nat :=
  if c.algorithms.eia = 0 then old
  else if checkedWithEstimateZero then 0 else c.downlinkCount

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

/-- The SECURITY MODE COMPLETE is integrity protected and ciphered. -/
@[req "REQ-24301-5.4.3.3-011", req "REQ-24301-5.4.3.3-015", req "REQ-24301-5.4.3.3-016"]
def completeProtection (c : Command) : CompleteProtection :=
  ⟨⟨true, true, .integrityCipheredNewContext⟩, c.algorithms, c.keySet⟩

/-- Protection of the signalling messages that follow. -/
@[req "REQ-24301-5.4.3.3-017"]
def laterProtection (c : Command) : Algorithms × Bool × Bool := (c.algorithms, true, true)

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

/-- The replayed message is included when HASH-MME differs from the hash computed by the UE. -/
@[req "REQ-24301-5.4.3.3-023", req "REQ-24301-5.4.3.3-024"]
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

/-- On SECURITY MODE COMPLETE the MME stops T3460 and protects all signalling. -/
@[req "REQ-24301-5.4.3.4-001", req "REQ-24301-5.4.3.4-002"]
def onComplete (r : MmeRun) : MmeRun := { r with t3460 := false, newContextActive := true }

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
@[req "REQ-24301-5.4.3.5-004"]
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

/-- Recovery for a procedure triggered by a tracking area update or an attach. -/
@[req "REQ-24301-5.4.3.6-001", req "REQ-24301-5.4.3.6-002"]
def recoverMobility : Ongoing → Option Recovery
  | .tau => some .reinitiateTau
  | .attach => some .reinitiateAttach
  | _ => none

/-- Recovery for a procedure triggered by a service request. -/
@[req "REQ-24301-5.4.3.6-003", req "REQ-24301-5.4.3.6-004", req "REQ-24301-5.4.3.6-005"]
def recoverServiceRequest : TxFailure → Recovery
  | .taiChange false => .initiateTau
  | .taiChange true => .implementationChoice
  | .noTaiChange => .implementationChoice

/-! ## 5.4.3.7 Abnormal cases on the network side -/

/-- What the network does next. -/
inductive NetworkAction where
  | abort
  | retransmit
  | abortAndProceed
  | progressBoth
  | wait
  deriving DecidableEq, Repr

/-- A lower layer failure before the answer arrives aborts the procedure. -/
@[req "REQ-24301-5.4.3.7-001"]
def onLowerLayerFailure (r : MmeRun) : NetworkAction × MmeRun :=
  (.abort, { r with t3460 := false })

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

/-- A UE that processes a null context command covers every case in which the MME sends one
during an attach. -/
theorem attach_null_agreement (s : Situation) (h : localKeyOnAttach s = true) :
    ueProcessesNullOnAttach s = true := by
  unfold localKeyOnAttach at h
  unfold ueProcessesNullOnAttach
  cases he : s.emergencyAttach <;> simp [he] at h ⊢
  exact h.1

/-- Five expiries of T3460 end the run: four retransmissions, then an abort. -/
theorem fifth_expiry_aborts :
    (onExpiry (onExpiry (onExpiry (onExpiry (onExpiry start).2).2).2).2).1 = .abort := by
  decide

end FiveGLean.TS24301.Smc
