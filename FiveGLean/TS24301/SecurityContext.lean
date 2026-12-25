/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS33501.Interworking

/-!
# TS 24.301 clause 4.4.2: handling of EPS security contexts

Computable model of the creation, deletion and storage of EPS security contexts (4.4.2.1), of the
mapped contexts created at inter-system change (4.4.2.2 and 4.4.2.5), of the establishment of
secure exchange of NAS messages (4.4.2.3) and of the change of algorithms (4.4.2.4). Key
derivation itself is TS 33.401 and is represented by symbolic keys. Every `@[req]` declaration
cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.SecCtx

open FiveGLean.Spec

/-- Type of an EPS security context. -/
inductive Kind where
  | native
  | mapped
  deriving DecidableEq, Repr

/-- An EPS security context. `ksi = none` is "no key is available". -/
structure Context where
  kind : Kind
  ksi : Option (Fin 7)
  keysValid : Bool := true
  nullAlgorithms : Bool := false
  deriving DecidableEq, Repr

/-- The contexts held by the MME or the UE. -/
structure Store where
  current : Option Context := none
  /-- Non-current full native context. -/
  nonCurrent : Option Context := none
  /-- Partial native context. -/
  partialNative : Option Context := none
  deriving DecidableEq, Repr

/-! ## 4.4.2.1 Establishment and deletion -/

/-- Deleting an eKSI also invalidates the associated keys. -/
@[req "REQ-24301-4.4.2.1-001"]
def deleteKsi (c : Context) : Context := { c with ksi := none, keysValid := false }

/-- A successful (re-)authentication creates a partial native context and deletes the
non-current one. -/
@[req "REQ-24301-4.4.2.1-002"]
def onAuthentication (s : Store) (new : Context) : Store :=
  { s with nonCurrent := none, partialNative := some new }

/-- Security mode control takes the partial native context into use. -/
@[req "REQ-24301-4.4.2.1-003"]
def takePartialIntoUse (s : Store) : Store :=
  match s.partialNative with
  | some p => { s with current := some p, partialNative := none }
  | none => s

/-- The two procedures in which a null algorithm context is created. -/
structure NullProcedure where
  attachForEmergency : Bool := false
  updatingWithEmergencyPdn : Bool := false
  deriving DecidableEq, Repr

/-- The null algorithm context of those procedures replaces the previous current context. -/
@[req "REQ-24301-4.4.2.1-004"]
def takeNullContext (p : NullProcedure) (s : Store) (ksi : Fin 7) : Store :=
  if p.attachForEmergency || p.updatingWithEmergencyPdn then
    { s with current := some ⟨.native, some ksi, true, true⟩ }
  else s

/-- Whether the current context is the null algorithm one of emergency services. -/
def currentIsNull (s : Store) : Bool := s.current.any (·.nullAlgorithms)

/-- On detach from emergency services the null algorithm context is deleted. -/
def onEmergencyDetach (s : Store) : Store :=
  if currentIsNull s then { s with current := none } else s

/-- At inter-system handover a new mapped or null context is taken into use. A previously current
native context becomes non-current and the partial one is deleted; without such a context the
partial one is kept. -/
@[req "REQ-24301-4.4.2.1-006", req "REQ-24301-4.4.2.1-007", req "REQ-24301-4.4.2.1-008"]
def takeAtHandover (s : Store) (new : Context) : Store :=
  match s.current with
  | some c =>
    if c.kind = .native ∧ c.nullAlgorithms = false then
      { current := some new, nonCurrent := some c, partialNative := none }
    else { s with current := some new }
  | none => { s with current := some new }

/-- A new mapped context deletes the current mapped one, whatever it was. -/
@[req "REQ-24301-4.4.2.1-009"]
def deriveMappedAtHandover (s : Store) (ksi : Fin 7) : Store :=
  takeAtHandover s ⟨.mapped, some ksi, true, false⟩

/-- Security mode control takes the non-current native context back into use and deletes the
current mapped context. -/
@[req "REQ-24301-4.4.2.1-010"]
def takeNonCurrentIntoUse (s : Store) : Store :=
  match s.nonCurrent with
  | some n => { s with current := some n, nonCurrent := none }
  | none => s

/-- On moving to EMM-DEREGISTERED a non-current native context replaces a current mapped one, and
mapped and partial contexts are deleted. -/
@[req "REQ-24301-4.4.2.1-011", req "REQ-24301-4.4.2.1-012"]
def onDeregistered (s : Store) : Store :=
  match s.current with
  | some c =>
    match c.kind with
    | .mapped => { current := s.nonCurrent, nonCurrent := none, partialNative := none }
    | .native => { s with partialNative := none }
  | none => { s with partialNative := none }

/-- EMM main states that matter for storage. -/
inductive MainState where
  | null
  | deregistered
  | other
  deriving DecidableEq, Repr

/-- Events that change the stored context or its validity flag. -/
inductive StorageEvent where
  | attachInitiated
  | transition (source target : MainState)
  | attachAbortedInDeregistered
  deriving DecidableEq, Repr

/-- The context on the USIM or in non-volatile memory and its validity flag. -/
structure NonVolatile where
  context : Option Context
  valid : Bool
  deriving DecidableEq, Repr

/-- Store the current native context and mark it valid; a mapped or null one is not stored. -/
def storeCurrent (s : Store) (nv : NonVolatile) : NonVolatile :=
  match s.current with
  | some c => if c.kind = .native ∧ c.nullAlgorithms = false then ⟨some c, true⟩ else nv
  | none => nv

/-- Invalid on an attach or on leaving EMM-DEREGISTERED; stored and valid only on entering it
from another state than EMM-NULL or on an attach aborted there. -/
@[req "REQ-24301-4.4.2.1-013", req "REQ-24301-4.4.2.1-014"]
def onStorageEvent (s : Store) (nv : NonVolatile) : StorageEvent → NonVolatile
  | .attachInitiated => { nv with valid := false }
  | .transition .deregistered .other => { nv with valid := false }
  | .transition .other .deregistered => storeCurrent s nv
  | .transition _ _ => nv
  | .attachAbortedInDeregistered => storeCurrent s nv

/-- The null algorithm context is never written to the USIM or non-volatile memory, and is
deleted on detach from emergency services. -/
@[req "REQ-24301-4.4.2.1-005"]
theorem null_context_not_stored_and_deleted (s : Store) (nv : NonVolatile) (e : StorageEvent)
    (h : currentIsNull s = true) :
    (onStorageEvent s nv e).context = nv.context ∧ (onEmergencyDetach s).current = none := by
  have hs : (storeCurrent s nv).context = nv.context := by
    unfold storeCurrent currentIsNull at *
    cases hc : s.current with
    | none => rfl
    | some c => simp [hc] at h; simp [h]
  refine ⟨?_, by simp [onEmergencyDetach, h]⟩
  cases e with
  | attachInitiated => rfl
  | transition a b => cases a <;> cases b <;> first | rfl | exact hs
  | attachAbortedInDeregistered => exact hs

/-! ## 4.4.2.2 Mapped context at inter-system change in connected mode -/

/-- Symbolic key K'ASME: derived from the UMTS keys CK and IK and NONCE_MME (TS 33.401 A.10),
locally generated, or made of the SRVCC keys. -/
inductive Key where
  | derived (ck ik nonce : Nat)
  | local
  | concatenated (ck ik : Nat)
  deriving DecidableEq, Repr

/-- EPS NAS keys derived from a key K'ASME. -/
structure NasKeys where
  root : Key
  deriving DecidableEq, Repr

/-- NAS security transparent container for handover to E-UTRAN. -/
structure Container where
  eea : Fin 8
  eia : Fin 8
  nonce : Nat
  ksi : Fin 7
  kind : Kind
  deriving DecidableEq, Repr

/-- A mapped context with its keys. -/
structure Mapped where
  key : Key
  nasKeys : NasKeys
  ksi : Fin 7
  deriving DecidableEq, Repr

/-- The MME creates KSI-SGSN and the nonce, derives K'ASME and the NAS keys and builds the
container with the selected algorithms. -/
@[req "REQ-24301-4.4.2.2-001", req "REQ-24301-4.4.2.2-002", req "REQ-24301-4.4.2.2-003"]
def mmeHandover (eea eia : Fin 8) (ksi : Fin 7) (ck ik nonce : Nat) : Container × Mapped :=
  (⟨eea, eia, nonce, ksi, .mapped⟩, ⟨.derived ck ik nonce, ⟨.derived ck ik nonce⟩, ksi⟩)

/-- The UE derives the same context from the container. -/
@[req "REQ-24301-4.4.2.2-004", req "REQ-24301-4.4.2.2-005"]
def ueHandover (ck ik : Nat) (c : Container) : Mapped :=
  ⟨.derived ck ik c.nonce, ⟨.derived ck ik c.nonce⟩, c.ksi⟩

/-- With an emergency PDN connection and no UMTS context the MME selects null algorithms, a local
key and KSI "000" with the mapped flag. -/
@[req "REQ-24301-4.4.2.2-006", req "REQ-24301-4.4.2.2-007", req "REQ-24301-4.4.2.2-008"]
def mmeEmergencyHandover (emergencyPdn hasUmtsContext : Bool) (nonce : Nat) :
    Option (Container × Mapped) :=
  if emergencyPdn && !hasUmtsContext then
    some (⟨0, 0, nonce, 0, .mapped⟩, ⟨.local, ⟨.local⟩, 0⟩)
  else none

/-- The UE with an emergency PDN connection creates a local key for a null algorithm container and
takes the received KSI. -/
@[req "REQ-24301-4.4.2.2-009", req "REQ-24301-4.4.2.2-010"]
def ueEmergencyHandover (emergencyPdn : Bool) (ck ik : Nat) (c : Container) : Mapped :=
  if emergencyPdn && c.eea = 0 && c.eia = 0 then ⟨.local, ⟨.local⟩, c.ksi⟩ else ueHandover ck ik c

/-- The end of an inter-system change in connected mode, with the new mapped context still pending:
it is taken into use when the change succeeded and deleted otherwise. The second component is the
pending context that is left, which is none in both cases. -/
@[req "REQ-24301-4.4.2.2-011"]
def afterInterSystemChange (s : Store) (newMapped : Context) (completed : Bool) :
    Store × Option Context :=
  if completed then (takeAtHandover s newMapped, none) else (s, none)

/-! ## 4.4.2.3 Secure exchange of NAS messages -/

/-- Protection of a NAS message and the context that protects it. -/
inductive Protection where
  | none
  | integrityOnly (kind : Kind)
  | partiallyCiphered
  | integrityCiphered
  deriving DecidableEq, Repr

/-- The access that an inter-system handover comes from. -/
inductive SourceAccess where
  | geranOrUtran
  | n1
  deriving DecidableEq, Repr

/-- The TRACKING AREA UPDATE REQUEST that follows an inter-system handover is integrity protected
with the mapped context and unciphered, from either access. -/
@[req "REQ-24301-4.4.2.3-001", req "REQ-24301-4.4.2.3-002"]
def tauRequestAfterHandover (_from : SourceAccess) (handoverCompleted : Bool) :
    Option Protection :=
  if handoverCompleted then some (.integrityOnly .mapped) else none

/-- The current 5G NAS security context. -/
structure FiveGContext where
  uplink : Nat
  downlink : Nat
  eksi : Fin 7
  deriving DecidableEq, Repr

/-- ATTACH REQUEST of a UE coming from N1 mode that protects it with the 5G context, together with
the mapped EPS security context that the UE derives. -/
structure FromN1 where
  integrityProtectedWith5g : Bool
  mapped : TS33501.MappedContext
  eksi : Fin 7
  deriving DecidableEq, Repr

/-- With "interworking without N26 interface not supported" and a valid 5G context, the UE protects
the request with that context and derives the mapped context from it (TS 33.501 clause 8.6.1), with
the NAS COUNT values of the 5G context. `kamf` is the key of the 5G context and `signalled` the EPS
algorithms signalled earlier. -/
@[req "REQ-24301-4.4.2.3-007", req "REQ-24301-4.4.2.3-008", req "REQ-24301-4.4.2.3-009"]
def attachFromN1 (noN26Indicated : Bool) (valid5g : Option FiveGContext) (kamf : List UInt8)
    (signalled : Nat × Nat) : Option FromN1 :=
  match valid5g with
  | some c =>
    if noN26Indicated then
      some ⟨true, TS33501.mapToEps .idle kamf c.eksi.val ⟨c.uplink, c.downlink⟩ signalled, c.eksi⟩
    else none
  | none => none

/-- A mapped context that the MME obtained from the source AMF. -/
structure FromAmf where
  key : Key
  uplink : Nat
  downlink : Nat
  deriving DecidableEq, Repr

/-- The MME stores it with its NAS COUNT values, after an update as after an attach. -/
@[req "REQ-24301-4.4.2.3-006", req "REQ-24301-4.4.2.3-010"]
def mmeStoreMapped (stored : List FromAmf) (obtained : FromAmf) : List FromAmf :=
  ⟨obtained.key, obtained.uplink, obtained.downlink⟩ :: stored

/-- Attach request from N1 mode in the other cases. -/
structure PlainAttach where
  protection : Protection
  eksi : Option (Fin 7)
  deriving DecidableEq, Repr

/-- The other cases of the attach from N1 mode, that is, without both the indication "interworking
without N26 interface not supported" and a valid 5G context: with a valid native context the
request is integrity protected with it, else unprotected. `none` when the case above applies. -/
@[req "REQ-24301-4.4.2.3-011", req "REQ-24301-4.4.2.3-012", req "REQ-24301-4.4.2.3-014"]
def attachOtherwise (noN26Indicated : Bool) (valid5g : Option FiveGContext)
    (native : Option (Fin 7)) : Option PlainAttach :=
  if noN26Indicated && valid5g.isSome then none
  else some (match native with
    | some k => ⟨.integrityOnly .native, some k⟩
    | none => ⟨.none, none⟩)

/-- The MME accepts an initial message when the eKSI names a context that it holds and the MAC of
the message verifies under the integrity key of that context. `known` lists the eKSIs held with
their keys, and `macOf` stands for the integrity algorithm. -/
@[req "REQ-24301-4.4.2.3-013", req "REQ-24301-4.4.2.3-018"]
def mmeVerifies (known : List (Fin 7 × Nat)) (macOf : Nat → List UInt8 → Nat) (eksi : Fin 7)
    (message : List UInt8) (mac : Nat) : Bool :=
  match known.find? (fun k => k.1 = eksi) with
  | some k => mac = macOf k.2 message
  | none => false

/-- Points at which secure exchange of NAS messages ends or goes on. -/
inductive Mobility where
  | s1ToS1
  | toGeranOrUtran
  | connectionReleased
  deriving DecidableEq, Repr

/-- Secure exchange continues after an S1 to S1 handover. -/
@[req "REQ-24301-4.4.2.3-015"]
def secureAfter (secure : Bool) : Mobility → Bool
  | .s1ToS1 => secure
  | _ => false

/-- Kinds of initial message on a new connection. -/
inductive InitialKind where
  | generic
  | serviceRequest
  | extendedServiceRequest
  | controlPlaneServiceRequest (hasContainer : Bool)
  | emmTransport (hasData : Bool)
  deriving DecidableEq, Repr

/-- Protection of the initial message with the current context of the store; `none` without one,
which is another case. -/
@[req "REQ-24301-4.4.2.3-016", req "REQ-24301-4.4.2.3-029", req "REQ-24301-4.4.2.3-030"]
def initialProtection (s : Store) (message : InitialKind) : Option Protection :=
  s.current.map fun c =>
    match message with
    | .controlPlaneServiceRequest true => .partiallyCiphered
    | .controlPlaneServiceRequest false => .integrityOnly c.kind
    | .emmTransport true => .integrityCiphered
    | _ => .integrityOnly c.kind

/-- The EMM TRANSPORT message is ciphered only when it carries the Data container. -/
@[req "REQ-24301-4.4.2.3-032", req "REQ-24301-4.4.2.3-033"]
def emmTransportProtection (hasData : Bool) (s : Store) : Option Protection :=
  initialProtection s (.emmTransport hasData)

/-- The eKSI of an initial message is that of the current context. -/
@[req "REQ-24301-4.4.2.3-017"]
def initialEksi (s : Store) : Option (Fin 7) := s.current.bind (·.ksi)

/-- Without a current context, the TRACKING AREA UPDATE REQUEST after an idle mode change from
A/Gb or Iu mode is not protected. -/
@[req "REQ-24301-4.4.2.3-025"]
def tauWithoutContext (hasCurrentContext afterIdleChangeFromGeranOrUtran : Bool) :
    Option Protection :=
  if !hasCurrentContext && afterIdleChangeFromGeranOrUtran then some .none else none

/-- Information included to create a mapped context. -/
structure MappingParameters where
  nonce : Nat
  cksn : Fin 7
  deriving DecidableEq, Repr

/-- That request carries a nonce and the GPRS ciphering key sequence number. -/
@[req "REQ-24301-4.4.2.3-026"]
def mappingParameters (hasCurrentContext afterIdleChangeFromGeranOrUtran : Bool) (nonce : Nat)
    (cksn : Fin 7) : Option MappingParameters :=
  if !hasCurrentContext && afterIdleChangeFromGeranOrUtran then some ⟨nonce, cksn⟩ else none

/-- What follows that request. -/
structure Remapped where
  ue : Store
  mme : Store
  securityModeControl : Bool
  secureExchange : Bool
  deriving DecidableEq, Repr

/-- A UE without a current EPS security context that updates its tracking area after an idle mode
change from A/Gb or Iu mode: the MME creates a fresh mapped context and takes it into use by
security mode control, after which it is current at both ends and secure exchange is
re-established. `none` in any other case. -/
@[req "REQ-24301-4.4.2.3-027", req "REQ-24301-4.4.2.3-028"]
def mapByModeControl (ue mme : Store) (afterIdleChangeFromGeranOrUtran : Bool) (ksi : Fin 7) :
    Option Remapped :=
  if ue.current.isNone && afterIdleChangeFromGeranOrUtran then
    let c : Context := ⟨.mapped, some ksi, true, false⟩
    some ⟨{ ue with current := some c }, { mme with current := some c }, true, true⟩
  else none

/-- The ways in which the MME may re-establish secure exchange. -/
inductive Reestablishment where
  | reply (protection : Protection) (context : Context)
  | securityModeControl
  deriving DecidableEq, Repr

/-- After a successful verification the MME may reply integrity protected and ciphered with the
current context, or start security mode control. -/
@[req "REQ-24301-4.4.2.3-019", req "REQ-24301-4.4.2.3-020", req "REQ-24301-4.4.2.3-022"]
def reestablishmentChoices (verified : Bool) (s : Store) : List Reestablishment :=
  match s.current with
  | some c => if verified then [.reply .integrityCiphered c, .securityModeControl] else []
  | none => []

/-- What security mode control can be used for here. -/
inductive ModeControlUse where
  | takeNonCurrentIntoUse
  | selectNewAlgorithms
  deriving DecidableEq, Repr

/-- It can take a non-current context into use, or modify the current one with new algorithms. -/
@[req "REQ-24301-4.4.2.3-023"]
def mayUseModeControl (s : Store) : ModeControlUse → Bool
  | .takeNonCurrentIntoUse => s.nonCurrent.isSome
  | .selectNewAlgorithms => s.current.isSome

/-- How secure exchange was re-established. -/
inductive ReestablishedBy where
  | protectedReply
  | serviceRequestCompleted
  deriving DecidableEq, Repr

/-- A message sent after secure exchange was re-established: clause 4.4.5 excepts SECURITY MODE
COMMAND from ciphering. -/
inductive LaterMessage where
  | securityModeCommand
  | other
  deriving DecidableEq, Repr

/-- From then on all messages are integrity protected, and ciphered except those of
clause 4.4.5. -/
@[req "REQ-24301-4.4.2.3-021", req "REQ-24301-4.4.2.3-024"]
def laterMessages (reestablished : Option ReestablishedBy) (message : LaterMessage)
    (kind : Kind) : Option Protection :=
  reestablished.map fun _ =>
    match message with
    | .securityModeCommand => .integrityOnly kind
    | .other => .integrityCiphered

/-- Signals that may re-establish secure exchange at the UE. -/
inductive UeSignal where
  | radioBearersSetUp
  | protectedCipheredMessage
  | securityModeCommand (integrityOk : Bool)
  deriving DecidableEq, Repr

/-- A UE that sent a control plane service request or an EMM TRANSPORT message: whether the
signal re-establishes secure exchange. -/
@[req "REQ-24301-4.4.2.3-031", req "REQ-24301-4.4.2.3-034"]
def ueReestablished (initial : InitialKind) (signal : UeSignal) : Bool :=
  (match initial with
    | .controlPlaneServiceRequest _ | .emmTransport _ => true
    | _ => false) &&
  match signal with
  | .radioBearersSetUp => true
  | .protectedCipheredMessage => true
  | .securityModeCommand ok => ok

/-! ## 4.4.2.4 Change of security algorithms -/

/-- A security mode exchange: the protection of the command and of the answer, and the context
that protects both. -/
structure ModeExchange where
  command : Protection
  complete : Protection
  context : Context
  deriving DecidableEq, Repr

/-- The current context stays in use until the MME starts security mode control. -/
@[req "REQ-24301-4.4.2.4-001"]
def contextInUse (old new : Context) (modeControlStarted : Bool) : Context :=
  if modeControlStarted then new else old

/-- After a re-authentication the command for the new context, which is still partial, is
integrity protected with it but unciphered, and the answer is also ciphered. -/
@[req "REQ-24301-4.4.2.4-002", req "REQ-24301-4.4.2.4-003"]
def newContextExchange (s : Store) : Option ModeExchange :=
  s.partialNative.map fun c => ⟨.integrityOnly c.kind, .integrityCiphered, c⟩

/-- The same holds when the current context is modified or a non-current one is taken into use. -/
@[req "REQ-24301-4.4.2.4-004", req "REQ-24301-4.4.2.4-005"]
def modifiedContextExchange (s : Store) (use : ModeControlUse) : Option ModeExchange :=
  let modified : Option Context :=
    match use with
    | .takeNonCurrentIntoUse => s.nonCurrent
    | .selectNewAlgorithms => s.current
  modified.map fun c => ⟨.integrityOnly c.kind, .integrityCiphered, c⟩

/-! ## 4.4.2.5 CS to PS SRVCC handover -/

/-- Keys of the CS domain given by the MSC, or derived by the ME. -/
structure CsKeys where
  ck : Nat
  ik : Nat
  ksi : Fin 7
  deriving DecidableEq, Repr

/-- The MME builds the mapped context of the PS domain from the keys received from the MSC. -/
@[req "REQ-24301-4.4.2.5-003", req "REQ-24301-4.4.2.5-004", req "REQ-24301-4.4.2.5-005",
  req "REQ-24301-4.4.2.5-007"]
def mmeSrvcc (k : CsKeys) : Mapped :=
  ⟨.concatenated k.ck k.ik, ⟨.concatenated k.ck k.ik⟩, k.ksi⟩

/-- The container of the SRVCC handover. -/
@[req "REQ-24301-4.4.2.5-006"]
def srvccContainer (eea eia : Fin 8) (nonceMme : Nat) (k : CsKeys) : Container :=
  ⟨eea, eia, nonceMme, k.ksi, .mapped⟩

/-- The keys of the CS UMTS security context. -/
structure CsContext where
  ck : Nat
  ik : Nat
  deriving DecidableEq, Repr

/-- The ME derives the mapped PS context from the CS one: CK'PS and IK'PS from the CS keys and the
MSC nonce, concatenated; the KSI is the container's and its MME nonce is ignored. -/
@[req "REQ-24301-4.4.2.5-001", req "REQ-24301-4.4.2.5-008", req "REQ-24301-4.4.2.5-009",
  req "REQ-24301-4.4.2.5-010"]
def meSrvcc (derive : Nat → Nat → Nat → Nat × Nat) (cs : CsContext) (nonceMsc : Nat)
    (c : Container) : Mapped :=
  let k := derive cs.ck cs.ik nonceMsc
  ⟨.concatenated k.1 k.2, ⟨.concatenated k.1 k.2⟩, c.ksi⟩

/-- The key is associated with the KSI received, and the NAS keys are derived from it. -/
@[req "REQ-24301-4.4.2.5-011", req "REQ-24301-4.4.2.5-012", req "REQ-24301-4.4.2.5-013"]
theorem meSrvcc_associates (derive : Nat → Nat → Nat → Nat × Nat) (cs : CsContext)
    (nonceMsc : Nat) (c : Container) :
    (meSrvcc derive cs nonceMsc c).ksi = c.ksi ∧
      (meSrvcc derive cs nonceMsc c).nasKeys.root = (meSrvcc derive cs nonceMsc c).key :=
  ⟨rfl, rfl⟩

/-- A PS domain mapped context with its counters. -/
structure PsContext where
  key : Key
  uplink : Nat
  downlink : Nat
  deriving DecidableEq, Repr

/-- State of the ME or of the network after the SRVCC handover. -/
structure SrvccState where
  mappedPs : Option PsContext
  store : Store
  deriving DecidableEq, Repr

/-- A successful handover installs the new mapped context with counters at zero, replacing any
mapped one, and a current native context becomes non-current. -/
@[req "REQ-24301-4.4.2.5-014", req "REQ-24301-4.4.2.5-015", req "REQ-24301-4.4.2.5-016",
  req "REQ-24301-4.4.2.5-017"]
def srvccSucceeded (s : SrvccState) (m : Mapped) : SrvccState :=
  { mappedPs := some ⟨m.key, 0, 0⟩,
    store :=
      match s.store.current with
      | some c =>
        { current := some ⟨.mapped, some m.ksi, true, false⟩,
          nonCurrent := if c.kind = .native then some c else s.store.nonCurrent,
          partialNative := s.store.partialNative }
      | none => { s.store with current := some ⟨.mapped, some m.ksi, true, false⟩ } }

/-- The contexts of one end while the handover is running. -/
structure Running where
  store : Store
  derivedPs : Option Mapped
  deriving DecidableEq, Repr

/-- A failed handover deletes the new context; the network also deletes an established mapped
context whose eKSI equals the new KSI. -/
@[req "REQ-24301-4.4.2.5-018", req "REQ-24301-4.4.2.5-019"]
def srvccFailed (network : Bool) (r : Running) : Running :=
  let sameKsi := r.store.current.any fun c =>
    c.kind = .mapped && r.derivedPs.any fun m => c.ksi == some m.ksi
  ⟨if network && sameKsi then { r.store with current := none } else r.store, none⟩

/-! ## Properties -/

/-- Both ends derive the same mapped context at handover. -/
theorem handover_agreement (eea eia : Fin 8) (ksi : Fin 7) (ck ik nonce : Nat) :
    ueHandover ck ik (mmeHandover eea eia ksi ck ik nonce).1 =
      (mmeHandover eea eia ksi ck ik nonce).2 := rfl

/-- After moving to EMM-DEREGISTERED no mapped context stays current if the non-current context is
native. -/
theorem deregistered_current_native (s : Store)
    (h : ∀ c, s.nonCurrent = some c → c.kind = .native) :
    ∀ c, (onDeregistered s).current = some c → c.kind = .native := by
  intro c hc
  unfold onDeregistered at hc
  split at hc
  · rename_i d hd
    split at hc
    · exact h c hc
    · rename_i hk
      simp only [hd, Option.some.injEq] at hc
      rw [← hc]
      exact hk
  · rename_i hn
    simp only [hn, reduceCtorEq] at hc

end FiveGLean.TS24301.SecCtx
