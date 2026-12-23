/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 6.4.1 and 6.4.2: default and dedicated EPS bearer context activation

Computable model of the activation of default and dedicated EPS bearer contexts: the MME
messages and timer T3485, the UE's handling of the request (T3396, parameter storage, TFT errors,
identity conflicts) and the failure cases. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Activation

open FiveGLean.Spec

/-! ## ESM states and the MME -/

/-- EPS bearer context states used by the activation. -/
inductive State where
  | inactive
  | activePending
  | active
  deriving DecidableEq, Repr

/-- The MME side of an activation. -/
structure Mme where
  state : State
  t3485 : Bool
  expiries : Nat
  resources : Bool
  linked : Option Nat
  deriving DecidableEq, Repr

/-- The downlink messages of an activation. -/
inductive Downlink where
  | activateDefaultRequest
  | activateDedicatedRequest
  | attachAccept
  deriving DecidableEq, Repr

/-- The default bearer activation: the request goes with ATTACH ACCEPT and without T3485 during
attach, and alone with T3485 running for a stand-alone request. -/
@[req "REQ-24301-6.4.1.2-001", req "REQ-24301-6.4.1.2-002", req "REQ-24301-6.4.1.2-003"]
def sendDefault (inAttach : Bool) (m : Mme) : Mme × List Downlink :=
  ({ m with state := .activePending, t3485 := !inAttach, expiries := 0, resources := true },
    if inAttach then [.activateDefaultRequest, .attachAccept] else [.activateDefaultRequest])

/-- The contents of the request. -/
structure Request where
  ebi : Nat
  pti : Option Nat
  linked : Option Nat
  apnNetworkPart : String
  apnOperatorPart : String
  deriving DecidableEq, Repr

/-- The default bearer request: an EPS bearer identity, the PTI of the PDN connectivity request
and the APN with both identifier parts. -/
@[req "REQ-24301-6.4.1.2-005", req "REQ-24301-6.4.1.2-006"]
def defaultRequest (ebi pti : Nat) (network operator : String) : Request :=
  ⟨ebi, some pti, none, network, operator⟩

/-- The dedicated bearer request in WB-S1 mode: the linked default bearer, the PTI of the UE's
resource request. -/
@[req "REQ-24301-6.4.2.2-001", req "REQ-24301-6.4.2.2-002", req "REQ-24301-6.4.2.2-003"]
def sendDedicated (wbS1 : Bool) (ebi defaultEbi : Nat) (uePti : Option Nat) (m : Mme) :
    Option (Mme × Request) :=
  if wbS1 then
    some ({ m with state := .activePending, t3485 := true, resources := true },
      ⟨ebi, uePti, some defaultEbi, "", ""⟩)
  else none

/-- The accept makes the context active and stops T3485. -/
@[req "REQ-24301-6.4.1.3-020", req "REQ-24301-6.4.2.3-019"]
def onAccept (m : Mme) : Mme := { m with state := .active, t3485 := false }

/-- A reject of a dedicated activation in the pending state stops T3485, inactivates and releases
the resources. -/
@[req "REQ-24301-6.4.2.4-012"]
def onReject (m : Mme) : Mme :=
  if m.state = .activePending then
    { m with state := .inactive, t3485 := false, resources := false }
  else m

/-- A reject of a default activation inactivates the context and stops T3485. -/
@[req "REQ-24301-6.4.1.4-004"]
def onRejectDefault (m : Mme) : Mme :=
  { m with state := .inactive, t3485 := false }

/-- A T3485 expiry of a default activation: the first four resend the request and restart T3485,
the fifth releases the resources and aborts. -/
@[req "REQ-24301-6.4.1.6-001", req "REQ-24301-6.4.1.6-002"]
def onExpiryDefault (m : Mme) : Mme × Option Downlink :=
  if m.expiries < 4 then
    ({ m with expiries := m.expiries + 1, t3485 := true }, some .activateDefaultRequest)
  else
    ({ m with state := .inactive, expiries := m.expiries + 1, t3485 := false,
              resources := false }, none)

/-- The same for a dedicated activation, which ends in BEARER CONTEXT INACTIVE. -/
@[req "REQ-24301-6.4.2.6-001", req "REQ-24301-6.4.2.6-002"]
def onExpiryDedicated (m : Mme) : Mme × Option Downlink :=
  if m.expiries < 4 then
    ({ m with expiries := m.expiries + 1, t3485 := true }, some .activateDedicatedRequest)
  else
    ({ m with state := .inactive, expiries := m.expiries + 1, t3485 := false,
              resources := false }, none)

/-- The PDN CONNECTIVITY REJECT sent when an activation cannot go on. -/
structure PdnReject where
  cause : Nat
  deriving DecidableEq, Repr

/-- The HeNB rejects the default bearer of a LIPA or SIPTO at the local network connection after a
triggered handover: the context is dropped and the connectivity request rejected with #34. -/
@[req "REQ-24301-6.4.1.6-003", req "REQ-24301-6.4.1.6-004"]
def onHenbRejection (localGatewayConnection triggeredHandover : Bool) (m : Mme) :
    Mme × Option PdnReject :=
  if localGatewayConnection && triggeredHandover then
    ({ m with state := .inactive, t3485 := false, resources := false }, some ⟨34⟩)
  else (m, none)

/-- What the MME does about a PDN disconnect request that meets a dedicated activation. -/
structure DisconnectCollision where
  mme : Mme
  proceedsWithDisconnect : Bool
  deriving DecidableEq, Repr

/-- A PDN disconnect for the connection of the bearer being activated ends the activation locally,
releases its resources and goes on with the disconnect. -/
@[req "REQ-24301-6.4.2.6-003"]
def onDisconnect (m : Mme) (sameConnection : Bool) : Option DisconnectCollision :=
  if sameConnection && m.state = .activePending then
    some ⟨{ m with state := .inactive, t3485 := false, resources := false }, true⟩
  else none

/-- A low priority indication of the PDN connectivity request is kept in the default context. -/
def storeLowPriority (requestLow : Bool) : Bool := requestLow

/-! ## The UE: T3396 and the accept -/

/-- The kind of PDN connectivity request the activation answers. -/
inductive Kind where
  | normal
  | emergency
  | emergencyHandover
  deriving DecidableEq, Repr

/-- The T3396 timers: those running per APN, and the one with no APN. -/
structure T3396 where
  apns : List Nat
  noApn : Bool
  deriving DecidableEq, Repr

/-- Stop T3396 for the provided APN, or for no APN unless the request was for emergency. -/
@[req "REQ-24301-6.4.1.3-001", req "REQ-24301-6.4.1.3-002", req "REQ-24301-6.4.1.3-003"]
def stopOnDefault (t : T3396) (apn : Option Nat) (k : Kind) : T3396 :=
  match apn with
  | some a => { t with apns := t.apns.filter (· ≠ a) }
  | none => if k = .normal then { t with noApn := false } else t

/-- The dedicated bearer counterpart. -/
@[req "REQ-24301-6.4.2.3-001", req "REQ-24301-6.4.2.3-002", req "REQ-24301-6.4.2.3-003"]
def stopOnDedicated (t : T3396) (apn : Option Nat) (k : Kind) : T3396 := stopOnDefault t apn k

/-- The accept goes alone or with ATTACH COMPLETE, and the context becomes active. -/
@[req "REQ-24301-6.4.1.3-004", req "REQ-24301-6.4.1.3-005", req "REQ-24301-6.4.1.3-006"]
def acceptDefault (inAttach : Bool) : State × List String :=
  (.active, if inAttach then ["ACTIVATE DEFAULT EPS BEARER CONTEXT ACCEPT", "ATTACH COMPLETE"]
    else ["ACTIVATE DEFAULT EPS BEARER CONTEXT ACCEPT"])

/-- The uplink messages that answer a dedicated activation. -/
inductive Uplink where
  | activateDedicatedAccept
  deriving DecidableEq, Repr

/-- The ACTIVATE DEDICATED EPS BEARER CONTEXT ACCEPT and the state of the UE after sending it. -/
structure DedicatedAccept where
  message : Uplink
  ebi : Nat
  state : State
  deriving DecidableEq, Repr

/-- The UE checks the TFT first; when it passes, it sends the accept with the bearer identity and
the context is active. -/
@[req "REQ-24301-6.4.2.3-004", req "REQ-24301-6.4.2.3-005"]
def acceptDedicated (tftOk : Bool) (ebi : Nat) : Option DedicatedAccept :=
  if tftOk then some ⟨.activateDedicatedAccept, ebi, .active⟩ else none

/-- The PTI of a resource request procedure releases the traffic flow aggregate. -/
@[req "REQ-24301-6.4.2.3-006"]
def releasesAggregate (pti : Option Nat) (reserved : Nat → Bool) (associated : Bool) : Bool :=
  pti.any (fun p => !reserved p) && associated

/-- The direction of a packet filter. -/
inductive Direction where
  | downlinkOnly
  | uplinkOnly
  | bidirectional
  deriving DecidableEq, Repr

/-- A packet filter of a TFT, with its direction when one is given. -/
structure Filter where
  id : Nat
  direction : Option Direction
  precedence : Nat
  deriving DecidableEq, Repr

/-- A filter without explicit direction is bidirectional. -/
@[req "REQ-24301-6.4.2.3-008"]
def directionOf (f : Filter) : Direction := f.direction.getD .bidirectional

/-- Whether an uplink flow goes to the radio bearer of this TFT: some filter for the uplink
matches it. -/
@[req "REQ-24301-6.4.2.3-007"]
def mapsUplinkToBearer (tft : List Filter) (isMatch : Filter → Bool) : Bool :=
  tft.any fun f => directionOf f ≠ .downlinkOnly && isMatch f

/-! ## Stored parameters -/

/-- The WLAN offload acceptability values of a PDN connection. -/
structure WlanOffload where
  eutran : Bool
  utran : Bool
  deriving DecidableEq, Repr

/-- Offload, rate control and size parameters received in the activation. -/
structure Stored where
  wlanOffload : Option WlanOffload
  servingPlmnRate : Option Nat
  apnRate : Option Nat
  apnExceptionRate : Option Nat
  smallRate : Option Nat
  smallExceptionRate : Option Nat
  deriving DecidableEq, Repr

/-- A received value replaces a stored one, otherwise it stays. -/
def replace (received stored : Option Nat) : Option Nat := received.or stored

/-- What the UE keeps and decides on an offload indication. -/
structure OffloadUse where
  stored : Stored
  offloadable : Option Bool
  deriving DecidableEq, Repr

/-- A received WLAN offload indication is stored, and its E-UTRAN value decides whether the PDN
connection is offloadable to WLAN. -/
@[req "REQ-24301-6.4.1.3-007"]
def receiveOffload (s : Stored) (indication : Option WlanOffload) : OffloadUse :=
  let kept := indication.or s.wlanOffload
  ⟨{ s with wlanOffload := kept }, kept.map (·.eutran)⟩

/-- APN rate control values, normal and exception, replacing earlier ones. -/
@[req "REQ-24301-6.4.1.3-010", req "REQ-24301-6.4.1.3-012"]
def storeApnRates (s : Stored) (normal exception_ : Option Nat) : Stored :=
  { s with apnRate := replace normal s.apnRate
           apnExceptionRate := replace exception_ s.apnExceptionRate }

/-- The same for the dedicated activation. -/
@[req "REQ-24301-6.4.2.3-010", req "REQ-24301-6.4.2.3-012"]
def storeApnRatesDedicated (s : Stored) (normal exception_ : Option Nat) : Stored :=
  storeApnRates s normal exception_

/-- Small data rate control values, normal and exception, replacing earlier ones. -/
@[req "REQ-24301-6.4.2.3-014", req "REQ-24301-6.4.2.3-016"]
def storeSmallRates (s : Stored) (normal exception_ : Option Nat) : Stored :=
  { s with smallRate := replace normal s.smallRate
           smallExceptionRate := replace exception_ s.smallExceptionRate }

/-! ## Using the stored rate control values -/

/-- Whether one more uplink unit fits under a limit, `sent` counting those of the current time
unit. -/
def withinLimit (limit : Option Nat) (sent : Nat) : Bool := limit.all (sent < ·)

/-- The values kept after a reception and whether the UE may send more uplink data. -/
structure RateUse where
  stored : Stored
  uplinkAllowed : Bool
  deriving DecidableEq, Repr

/-- The serving PLMN rate is stored and bounds the uplink user data containers of the ESM DATA
TRANSPORT and EMM TRANSPORT messages of the connection. -/
@[req "REQ-24301-6.4.1.3-008"]
def useServingPlmnRate (s : Stored) (received : Option Nat) (containersSent : Nat) : RateUse :=
  let kept := { s with servingPlmnRate := replace received s.servingPlmnRate }
  ⟨kept, withinLimit kept.servingPlmnRate containersSent⟩

/-- The APN rate bounds the uplink user data of the APN, for a default or dedicated activation. -/
@[req "REQ-24301-6.4.1.3-009", req "REQ-24301-6.4.2.3-009"]
def useApnRate (s : Stored) (received : Option Nat) (sent : Nat) : RateUse :=
  let kept := storeApnRates s received none
  ⟨kept, withinLimit kept.apnRate sent⟩

/-- The additional APN rate for exception data bounds the uplink exception data of the APN. -/
@[req "REQ-24301-6.4.1.3-011", req "REQ-24301-6.4.2.3-011"]
def useApnExceptionRate (s : Stored) (received : Option Nat) (sent : Nat) : RateUse :=
  let kept := storeApnRates s none received
  ⟨kept, withinLimit kept.apnExceptionRate sent⟩

/-- The small data rate bounds the uplink user data of the PDU session once the connection has
moved from S1 mode to N1 mode. -/
@[req "REQ-24301-6.4.1.3-013", req "REQ-24301-6.4.2.3-013"]
def useSmallRate (s : Stored) (received : Option Nat) (movedToN1 : Bool) (sent : Nat) : RateUse :=
  let kept := storeSmallRates s received none
  ⟨kept, !movedToN1 || withinLimit kept.smallRate sent⟩

/-- The additional small data rate for exception data does the same for uplink exception data. -/
@[req "REQ-24301-6.4.1.3-014", req "REQ-24301-6.4.2.3-015"]
def useSmallExceptionRate (s : Stored) (received : Option Nat) (movedToN1 : Bool)
    (sent : Nat) : RateUse :=
  let kept := storeSmallRates s none received
  ⟨kept, !movedToN1 || withinLimit kept.smallExceptionRate sent⟩

/-! ## Passing information up -/

/-- MTU sizes and DNS security information go to the upper layers, which use the latter for DNS
over (D)TLS. -/
@[req "REQ-24301-6.4.1.3-015", req "REQ-24301-6.4.1.3-017", req "REQ-24301-6.4.1.3-018",
  req "REQ-24301-6.4.1.3-019"]
def toUpperLayers (mtu dns serverInfo : Option Nat) : List Nat :=
  mtu.toList ++ dns.toList ++ serverInfo.toList

/-- "Uplink data not allowed" forbids user data on the connection. -/
@[req "REQ-24301-6.4.1.3-016"]
def mayUplink (notAllowed : Bool) : Bool := !notAllowed

/-- With URSP provisioning support on both ends the UE follows with a bearer resource
modification carrying the UE STATE INDICATION. -/
@[req "REQ-24301-6.4.1.3-022"]
def sendsStateIndication (ueIndicated networkIndicated : Bool) : Bool :=
  ueIndicated && networkIndicated

/-- Offered UE policy containers are relayed in both directions. -/
def relayPolicy (received reply : Option Nat) : Option Nat × Option Nat := (received, reply)

/-! ## Procedure context and failures -/

/-- A failed attach or default activation fails the default and dedicated bearers. -/
@[req "REQ-24301-6.4.1.1-001", req "REQ-24301-6.4.2.1-003"]
def implicitlyFailed (attachFailed defaultFailed : Bool) : Bool := attachFailed || defaultFailed

/-- A TFT may be given to the default bearer at any time and changed later. -/
def assignTft (_current new : List Filter) : List Filter := new

/-- How the UE rejects a default activation: an ESM failure to EMM during attach, with the reject
message when both sides support EMM-REGISTERED without PDN connection, else alone. -/
@[req "REQ-24301-6.4.1.4-001", req "REQ-24301-6.4.1.4-002", req "REQ-24301-6.4.1.4-003"]
def rejectDefault (inAttach withoutPdn : Bool) : List String :=
  if inAttach then
    "ESM failure to EMM" ::
      (if withoutPdn then ["ACTIVATE DEFAULT EPS BEARER CONTEXT REJECT"] else [])
  else ["ACTIVATE DEFAULT EPS BEARER CONTEXT REJECT"]

/-- Lowering NB-S1 mode or N1 inter-system change deactivates the dedicated bearers and reports the
bearer context status. -/
@[req "REQ-24301-6.4.2.1-005", req "REQ-24301-6.4.2.1-006"]
def toNbS1 (dedicated : List Nat) : List Nat × Bool := ([], !dedicated.isEmpty)

/-! ## Rejecting a dedicated activation -/

/-- The errors the UE finds in the TFT. -/
inductive TftError where
  | semanticOperation
  | syntacticOperation
  | semanticFilters
  | syntacticFilters
  deriving DecidableEq, Repr

/-- The cause of each error: #41, #42, #44 and #45. -/
@[req "REQ-24301-6.4.2.4-004", req "REQ-24301-6.4.2.4-005", req "REQ-24301-6.4.2.4-006",
  req "REQ-24301-6.4.2.4-011"]
def causeOf : TftError → Nat
  | .semanticOperation => 41
  | .syntacticOperation => 42
  | .semanticFilters => 44
  | .syntacticFilters => 45

/-- The reject message. -/
structure RejectMessage where
  ebi : Nat
  cause : Nat
  deriving DecidableEq, Repr

/-- The UE may reject with the bearer identity and a cause, after checking the TFT. -/
@[req "REQ-24301-6.4.2.4-001", req "REQ-24301-6.4.2.4-002", req "REQ-24301-6.4.2.4-003"]
def reject (ebi : Nat) (error : Option TftError) : Option RejectMessage :=
  error.map fun e => ⟨ebi, causeOf e⟩

/-- Identical precedence with old packet filters. -/
inductive Conflict where
  | oldNotDefault
  | oldDefault
  deriving DecidableEq, Repr

/-- What the UE does about it. -/
inductive Step where
  | processNew
  | deleteOld
  | resourceModification
  | releaseConnection
  | detachAndReattach
  deriving DecidableEq, Repr

/-- Old filters of dedicated bearers are deleted and the network told; old filters of the
default bearer release the connection, and the last one without a PDN-less registration leads to
detach and reattach. -/
@[req "REQ-24301-6.4.2.4-007", req "REQ-24301-6.4.2.4-008", req "REQ-24301-6.4.2.4-009",
  req "REQ-24301-6.4.2.4-010"]
def onConflict (c : Conflict) (lastConnection withoutPdn : Bool) : List Step :=
  match c with
  | .oldNotDefault => [.processNew, .deleteOld, .resourceModification]
  | .oldDefault =>
    .releaseConnection :: if lastConnection && !withoutPdn then [.detachAndReattach] else []

/-! ## Identity conflicts and abnormal cases -/

/-- An existing context. -/
structure Context where
  ebi : Nat
  linked : Option Nat
  deriving DecidableEq, Repr

/-- A request reusing an identity deactivates the old context, and a reused default bearer takes
its dedicated bearers along. -/
@[req "REQ-24301-6.4.1.5-001", req "REQ-24301-6.4.1.5-002", req "REQ-24301-6.4.2.5-001",
  req "REQ-24301-6.4.2.5-002"]
def onReusedIdentity (contexts : List Context) (ebi : Nat) : List Context :=
  contexts.filter fun c => c.ebi ≠ ebi && c.linked ≠ some ebi

/-- The linked identity must be that of an active default bearer, else cause #43. -/
@[req "REQ-24301-6.4.2.5-003"]
def checkLinked (contexts : List Context) (linked : Nat) : Option Nat :=
  if contexts.any (fun c => c.ebi = linked && c.linked = none) then none else some 43

/-- At the maximum number of bearers, a new request clears the determination and proceeds. -/
@[req "REQ-24301-6.4.2.5-004"]
def onRequestAtMaximum (_determined : Bool) : Bool × Bool := (false, true)

end FiveGLean.TS24301.Activation
