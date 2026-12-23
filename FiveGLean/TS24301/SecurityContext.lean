/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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

/-- A null algorithm context replaces the previous current context. -/
@[req "REQ-24301-4.4.2.1-004"]
def takeNullContext (s : Store) (ksi : Fin 7) : Store :=
  { s with current := some ⟨.native, some ksi, true, true⟩ }

/-- On detach from emergency services the current context is deleted and not stored. -/
@[req "REQ-24301-4.4.2.1-005"]
def onEmergencyDetach (s : Store) (nonVolatile : Option Context) : Store × Option Context :=
  ({ s with current := none }, nonVolatile)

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

/-- Events that change the validity flag of the stored context. -/
inductive StorageEvent where
  | attachInitiated
  | transition (source target : MainState)
  | attachAbortedInDeregistered
  deriving DecidableEq, Repr

/-- Validity flag of the context on the USIM or in non-volatile memory. -/
@[req "REQ-24301-4.4.2.1-013", req "REQ-24301-4.4.2.1-014"]
def storedValid (old : Bool) : StorageEvent → Bool
  | .attachInitiated => false
  | .transition .deregistered t => if t = .null ∨ t = .deregistered then old else false
  | .transition s .deregistered => if s = .null then old else true
  | .transition _ _ => old
  | .attachAbortedInDeregistered => true

/-! ## 4.4.2.2 Mapped context at inter-system change in connected mode -/

/-- Symbolic key K'ASME: derived from a nonce, locally generated, or made of the SRVCC keys. -/
inductive Key where
  | derived (nonce : Nat)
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
def mmeHandover (eea eia : Fin 8) (ksi : Fin 7) (nonce : Nat) : Container × Mapped :=
  (⟨eea, eia, nonce, ksi, .mapped⟩, ⟨.derived nonce, ⟨.derived nonce⟩, ksi⟩)

/-- The UE derives the same context from the container. -/
@[req "REQ-24301-4.4.2.2-004", req "REQ-24301-4.4.2.2-005"]
def ueHandover (c : Container) : Mapped := ⟨.derived c.nonce, ⟨.derived c.nonce⟩, c.ksi⟩

/-- With an emergency PDN connection and no UMTS context the MME selects null algorithms, a local
key and KSI "000" with the mapped flag. -/
@[req "REQ-24301-4.4.2.2-006", req "REQ-24301-4.4.2.2-007", req "REQ-24301-4.4.2.2-008"]
def mmeEmergencyHandover (nonce : Nat) : Container × Mapped :=
  (⟨0, 0, nonce, 0, .mapped⟩, ⟨.local, ⟨.local⟩, 0⟩)

/-- The UE with an emergency PDN connection creates a local key for a null algorithm container and
takes the received KSI. -/
@[req "REQ-24301-4.4.2.2-009", req "REQ-24301-4.4.2.2-010"]
def ueEmergencyHandover (emergencyPdn : Bool) (c : Container) : Mapped :=
  if emergencyPdn && c.eea = 0 && c.eia = 0 then ⟨.local, ⟨.local⟩, c.ksi⟩ else ueHandover c

/-- A failed inter-system change deletes the new mapped context. -/
@[req "REQ-24301-4.4.2.2-011"]
def afterInterSystemChange (old new : Store) (completed : Bool) : Store :=
  if completed then new else old

/-! ## 4.4.2.3 Secure exchange of NAS messages -/

/-- Protection of a NAS message and the context that protects it. -/
inductive Protection where
  | none
  | integrityOnly (kind : Kind)
  | partiallyCiphered
  | integrityCiphered
  deriving DecidableEq, Repr

/-- The TRACKING AREA UPDATE REQUEST after an inter-system handover is integrity protected with
the mapped context and unciphered, from A/Gb or Iu mode as from N1 mode. -/
@[req "REQ-24301-4.4.2.3-001", req "REQ-24301-4.4.2.3-002"]
def tauAfterHandover : Protection := .integrityOnly .mapped

/-- Initial message from a UE coming from N1 mode: protected with the 5G context, with the NAS
COUNT values and the eKSI taken from it. -/
structure FromN1 where
  uplink : Nat
  downlink : Nat
  eksi : Fin 7
  deriving DecidableEq, Repr

/-- Tracking area update from N1 idle mode. -/
@[req "REQ-24301-4.4.2.3-003", req "REQ-24301-4.4.2.3-004", req "REQ-24301-4.4.2.3-005"]
def tauFromN1 (fiveGUplink fiveGDownlink : Nat) (eksi : Fin 7) : FromN1 :=
  ⟨fiveGUplink, fiveGDownlink, eksi⟩

/-- The attach from N1 idle mode without N26 interworking, with a valid 5G context. -/
@[req "REQ-24301-4.4.2.3-007", req "REQ-24301-4.4.2.3-008", req "REQ-24301-4.4.2.3-009"]
def attachFromN1 (noN26Indicated valid5g : Bool) (up down : Nat) (eksi : Fin 7) : Option FromN1 :=
  if noN26Indicated && valid5g then some ⟨up, down, eksi⟩ else none

/-- The MME stores the mapped context with the NAS COUNT values of the context it came from. -/
@[req "REQ-24301-4.4.2.3-006", req "REQ-24301-4.4.2.3-010"]
def mmeStoredCounts (m : FromN1) : Nat × Nat := (m.uplink, m.downlink)

/-- Attach request from N1 mode in the other cases. -/
structure PlainAttach where
  protection : Protection
  eksi : Option (Fin 7)
  deriving DecidableEq, Repr

/-- With a valid native context the request is integrity protected with it, else unprotected. -/
@[req "REQ-24301-4.4.2.3-011", req "REQ-24301-4.4.2.3-012", req "REQ-24301-4.4.2.3-014"]
def attachOtherwise (native : Option (Fin 7)) : PlainAttach :=
  match native with
  | some k => ⟨.integrityOnly .native, some k⟩
  | none => ⟨.none, none⟩

/-- The MME accepts an initial message when it knows the eKSI and the MAC verifies. -/
@[req "REQ-24301-4.4.2.3-013", req "REQ-24301-4.4.2.3-018"]
def mmeVerifies (known : List (Fin 7)) (eksi : Fin 7) (macOk : Bool) : Bool :=
  known.contains eksi && macOk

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
  | tauWithoutContextFromOtherRat
  | controlPlaneServiceRequest (hasContainer : Bool)
  | emmTransport (hasData : Bool)
  deriving DecidableEq, Repr

/-- Protection of the initial message with a valid current context of the given kind. -/
@[req "REQ-24301-4.4.2.3-016", req "REQ-24301-4.4.2.3-029", req "REQ-24301-4.4.2.3-030",
  req "REQ-24301-4.4.2.3-025"]
def initialProtection (kind : Kind) : InitialKind → Protection
  | .tauWithoutContextFromOtherRat => .none
  | .controlPlaneServiceRequest true => .partiallyCiphered
  | .controlPlaneServiceRequest false => .integrityOnly kind
  | .emmTransport true => .integrityCiphered
  | _ => .integrityOnly kind

/-- The EMM TRANSPORT message is ciphered only when it carries the Data container. -/
@[req "REQ-24301-4.4.2.3-032", req "REQ-24301-4.4.2.3-033"]
def emmTransportProtection (hasData : Bool) (kind : Kind) : Protection :=
  initialProtection kind (.emmTransport hasData)

/-- The eKSI of an initial message is that of the current context. -/
@[req "REQ-24301-4.4.2.3-017"]
def initialEksi (s : Store) : Option (Fin 7) := s.current.bind (·.ksi)

/-- Information included to create a mapped context. -/
structure MappingParameters where
  nonce : Nat
  cksn : Fin 7
  deriving DecidableEq, Repr

/-- A tracking area update without current context after an idle mode change carries a nonce and
the GPRS ciphering key sequence number. -/
@[req "REQ-24301-4.4.2.3-026"]
def mappingParameters (hasContext : Bool) (nonce : Nat) (cksn : Fin 7) :
    Option MappingParameters :=
  if hasContext then none else some ⟨nonce, cksn⟩

/-- How the MME may re-establish secure exchange after a successful verification. -/
inductive Reestablishment where
  | protectedReply
  | securityModeControl
  deriving DecidableEq, Repr

/-- After verification the MME either replies protected or runs security mode control, the latter
being needed to take another context into use or change algorithms. -/
@[req "REQ-24301-4.4.2.3-019", req "REQ-24301-4.4.2.3-020", req "REQ-24301-4.4.2.3-022",
  req "REQ-24301-4.4.2.3-023"]
def reestablishment (verified changeContextOrAlgorithms : Bool) : Option Reestablishment :=
  if !verified then none
  else some (if changeContextOrAlgorithms then .securityModeControl else .protectedReply)

/-- After re-establishment all messages are ciphered and integrity protected, except those of
clause 4.4.5. -/
@[req "REQ-24301-4.4.2.3-021", req "REQ-24301-4.4.2.3-024"]
def laterMessages (exceptedByCiphering : Bool) (kind : Kind) : Protection :=
  if exceptedByCiphering then .integrityOnly kind else .integrityCiphered

/-- Fresh mapped context from the other RAT, taken into use by security mode control. -/
@[req "REQ-24301-4.4.2.3-027", req "REQ-24301-4.4.2.3-028"]
def mapByModeControl (s : Store) (ksi : Fin 7) : Store × Bool :=
  ({ s with current := some ⟨.mapped, some ksi, true, false⟩ }, true)

/-- Signals that re-establish secure exchange at a UE that sent a control plane service request
or an EMM TRANSPORT message. -/
inductive UeSignal where
  | radioBearersSetUp
  | protectedCipheredMessage
  | securityModeCommand (integrityOk : Bool)
  deriving DecidableEq, Repr

/-- Whether the signal re-establishes secure exchange at the UE. -/
@[req "REQ-24301-4.4.2.3-031", req "REQ-24301-4.4.2.3-034"]
def ueReestablished : UeSignal → Bool
  | .radioBearersSetUp => true
  | .protectedCipheredMessage => true
  | .securityModeCommand ok => ok

/-! ## 4.4.2.4 Change of security algorithms -/

/-- A security mode exchange that changes the algorithms. -/
structure ModeExchange where
  command : Protection
  complete : Protection
  deriving DecidableEq, Repr

/-- The current context stays in use until the MME starts security mode control. -/
@[req "REQ-24301-4.4.2.4-001"]
def contextInUse (old new : Context) (modeControlStarted : Bool) : Context :=
  if modeControlStarted then new else old

/-- The command for a new context is integrity protected only, the answer is also ciphered. -/
@[req "REQ-24301-4.4.2.4-002", req "REQ-24301-4.4.2.4-003"]
def newContextExchange (kind : Kind) : ModeExchange := ⟨.integrityOnly kind, .integrityCiphered⟩

/-- The same holds when the current context is modified. -/
@[req "REQ-24301-4.4.2.4-004", req "REQ-24301-4.4.2.4-005"]
def modifiedContextExchange (kind : Kind) : ModeExchange := newContextExchange kind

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

/-- The ME derives CK'PS and IK'PS with the MSC nonce, concatenates them, takes the KSI of the
container and ignores its MME nonce. -/
@[req "REQ-24301-4.4.2.5-001", req "REQ-24301-4.4.2.5-008", req "REQ-24301-4.4.2.5-009",
  req "REQ-24301-4.4.2.5-010"]
def meSrvcc (derive : Nat → Nat × Nat) (nonceMsc : Nat) (c : Container) : Mapped :=
  let k := derive nonceMsc
  ⟨.concatenated k.1 k.2, ⟨.concatenated k.1 k.2⟩, c.ksi⟩

/-- The ME associates the key with the KSI received and derives the NAS keys from it. -/
@[req "REQ-24301-4.4.2.5-011", req "REQ-24301-4.4.2.5-012", req "REQ-24301-4.4.2.5-013"]
def meSrvccAssociates (m : Mapped) (c : Container) : Bool :=
  m.ksi = c.ksi && m.nasKeys.root = m.key

/-- Ciphering may start at the handover, integrity protection always does. -/
@[req "REQ-24301-4.4.2.5-002"]
def srvccStarts (cipheringWanted : Bool) : Bool × Bool := (cipheringWanted, true)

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

/-- A failed handover deletes the new context; the network also deletes an established mapped
context whose eKSI equals the new KSI. -/
@[req "REQ-24301-4.4.2.5-018", req "REQ-24301-4.4.2.5-019"]
def srvccFailed (s : Store) (newKsi : Fin 7) (network : Bool) : Store :=
  match s.current with
  | some c =>
    if network && c.kind = .mapped && c.ksi == some newKsi then { s with current := none } else s
  | none => s

/-! ## Properties -/

/-- Both ends derive the same mapped context at handover. -/
theorem handover_agreement (eea eia : Fin 8) (ksi : Fin 7) (nonce : Nat) :
    ueHandover (mmeHandover eea eia ksi nonce).1 = (mmeHandover eea eia ksi nonce).2 := rfl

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
