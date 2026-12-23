/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerModification
import FiveGLean.TS24301.EsmInformationElements

/-!
# TS 24.301 clause 6.4.3: EPS bearer context modification

Computable model of the initiation by the network (6.4.3.1 and 6.4.3.2), of the handling in the
UE (6.4.3.3), of the rejection and the TFT error checks (6.4.3.4) and of the abnormal cases
(6.4.3.5 and 6.4.3.6). Every `@[req]` declaration cites at most four requirements, all of which
it encodes.
-/

namespace FiveGLean.TS24301.Modify

open FiveGLean.Spec
open FiveGLean.TS24301.BearerMod (TftOp)
open FiveGLean.TS24301.EsmIe (PacketFilter appliedAsUplinkByUe)

/-! ## 6.4.3.1 and 6.4.3.2 Initiation -/

/-- State of the MME side of the procedure. -/
inductive MmeState where
  | pending
  | active
  deriving DecidableEq, Repr

/-- The MODIFY EPS BEARER CONTEXT REQUEST and what goes with it. -/
structure Request where
  ebi : Nat
  pti : Option Nat
  headerCompression : Option Nat
  deriving DecidableEq, Repr

/-- The MME side. -/
structure Mme where
  state : MmeState
  t3486 : Bool
  expiries : Nat := 0
  deriving DecidableEq, Repr

/-- What makes the MME start the procedure: the network itself, or a UE requested bearer resource
procedure with its procedure transaction identity. -/
inductive Trigger where
  | network
  | bearerResourceAllocation (pti : Nat)
  | bearerResourceModification (pti : Nat)
  deriving DecidableEq, Repr

/-- The PTI the request has to carry. -/
def Trigger.pti : Trigger → Option Nat
  | .network => none
  | .bearerResourceAllocation p => some p
  | .bearerResourceModification p => some p

/-- The MME sends the request for the identified bearer, starts T3486 and waits. -/
@[req "REQ-24301-6.4.3.1-001", req "REQ-24301-6.4.3.2-001", req "REQ-24301-6.4.3.2-002",
  req "REQ-24301-6.4.3.2-003"]
def initiate (ebi : Nat) (t : Trigger) : Request × Mme :=
  (⟨ebi, t.pti, none⟩, ⟨.pending, true, 0⟩)

/-- The network may use the procedure to send the URSP provisioning in EPS support indicator once
a BEARER RESOURCE MODIFICATION REQUEST from the UE carried it. -/
@[req "REQ-24301-6.4.3.1-008"]
def mayInitiateForUrsp (requestIndicator : Option Bool) : Bool := requestIndicator == some true

/-- The header compression configuration may be renegotiated when both sides support it. -/
@[req "REQ-24301-6.4.3.2-004"]
def withHeaderCompression (r : Request) (ueCpCiot ueHc mmeCpCiot mmeHc wanted : Bool)
    (config : Nat) : Request :=
  if ueCpCiot && ueHc && mmeCpCiot && mmeHc && wanted then
    { r with headerCompression := some config } else r

/-! ## 6.4.3.3 Handling in the UE -/

/-- Which T3396 the UE stops upon the request. -/
inductive T3396Stop where
  | forApn
  | forNoApn
  | nothing
  deriving DecidableEq, Repr

/-- The UE stops T3396 of its APN, or the one without APN, but not for an emergency
connection. -/
@[req "REQ-24301-6.4.3.3-001", req "REQ-24301-6.4.3.3-002", req "REQ-24301-6.4.3.3-003"]
def stopsT3396 (apnProvided emergency : Bool) : T3396Stop :=
  if apnProvided then .forApn else if emergency then .nothing else .forNoApn

/-- Bit rates of a bearer: uplink and downlink GBR and MBR. -/
structure Rates where
  gbrUl : Nat
  gbrDl : Nat
  mbrUl : Nat
  mbrDl : Nat
  deriving DecidableEq, Repr

/-- A GBR bearer keeps its previous rates when the request has none. -/
@[req "REQ-24301-6.4.3.3-006"]
def ratesAfter (gbrBearer : Bool) (old : Rates) (received : Option Rates) : Rates :=
  if gbrBearer then received.getD old else old

/-- What follows the check of a received TFT. -/
inductive TftVerdict where
  | acceptAndUse
  | reject (cause : Nat)
  deriving DecidableEq, Repr

/-- The UE checks the TFT before taking it into use, and accepts the modification when the check
finds no error. -/
@[req "REQ-24301-6.4.3.3-004"]
def afterTftCheck (checkError : Option Nat) : TftVerdict :=
  checkError.elim .acceptAndUse .reject

/-- The traffic flow aggregate description released for a PTI other than "no procedure transaction
identity assigned" and "reserved" that belongs to a UE requested bearer resource procedure. -/
@[req "REQ-24301-6.4.3.3-005"]
def releasedAggregate (pti : Nat) (ptiFromUeProcedure : Bool) : Option Nat :=
  if pti ≠ 0 ∧ pti ≠ 255 ∧ ptiFromUeProcedure = true then some pti else none

/-- The filters of a received TFT that map uplink flows to the radio bearer, if there are any. -/
@[req "REQ-24301-6.4.3.3-007"]
def uplinkMapping (tft : List PacketFilter) : Option (List PacketFilter) :=
  if tft.any appliedAsUplinkByUe then some (tft.filter appliedAsUplinkByUe) else none

/-- "Uplink data allowed" lets the UE start uplink data on the connection. -/
@[req "REQ-24301-6.4.3.3-017"]
def allowUplink (allowed received : Bool) : Bool := allowed || received

/-- A service-level-AA response: whether its result is "successful". -/
structure SlaResponse where
  successful : Bool
  value : Nat := 0
  deriving DecidableEq, Repr

/-- Service level AA content received from the network. -/
structure ServiceAa where
  contents : Nat
  response : Option SlaResponse := none
  caaLevelUavId : Option Nat := none
  uuaaPayload : Option Nat := none
  deriving DecidableEq, Repr

/-- What the upper layers learn once UUAA is successful. -/
structure UuaaSuccess where
  response : Option SlaResponse
  uavId : Option Nat
  payload : Option Nat
  deriving DecidableEq, Repr

/-- What the UE gives to the upper layers for a UAS connection. -/
structure ToUpper where
  forwarded : Nat
  uuaa : Option UuaaSuccess
  deriving DecidableEq, Repr

/-- A UE supporting UAS services forwards the container, and when its response says successful it
takes UUAA as completed and provides the response, the CAA-level UAV ID and the UUAA payload. -/
@[req "REQ-24301-6.4.3.3-018", req "REQ-24301-6.4.3.3-019", req "REQ-24301-6.4.3.3-020",
  req "REQ-24301-6.4.3.3-021"]
def forwardServiceAa (uasConnection ueSupportsUas : Bool) (c : ServiceAa) : Option ToUpper :=
  if uasConnection && ueSupportsUas then
    some { forwarded := c.contents
           uuaa := if c.response.any (·.successful) then
             some ⟨c.response, c.caaLevelUavId, c.uuaaPayload⟩ else none }
  else none

/-- A service-level-AA payload handed down by the upper layers, with its type. -/
structure UpperPayload where
  payload : Nat
  kind : Nat
  deriving DecidableEq, Repr

/-- Service level AA container that goes into the ACCEPT. -/
structure AaContainer where
  payload : Nat
  payloadType : Nat
  deriving DecidableEq, Repr

/-- A UE supporting UAS services returns the upper layer payload, with its type, in the extended
protocol configuration options of the ACCEPT. -/
@[req "REQ-24301-6.4.3.3-022", req "REQ-24301-6.4.3.3-023", req "REQ-24301-6.4.3.3-025",
  req "REQ-24301-6.4.3.3-026"]
def acceptServiceAa (ueSupportsUas : Bool) (fromUpper : Option UpperPayload) :
    Option AaContainer :=
  if ueSupportsUas then fromUpper.map fun p => { payload := p.payload, payloadType := p.kind }
  else none

/-- What goes to the upper layers and what goes into the ACCEPT. -/
structure Exchange where
  toUpper : Option Nat
  inAccept : Option Nat
  deriving DecidableEq, Repr

/-- A UE supporting secondary DN authentication over EPC forwards a received SDNAEPC EAP message
up, and returns the upper layer answer in the ACCEPT when it received such a message. -/
@[req "REQ-24301-6.4.3.3-027", req "REQ-24301-6.4.3.3-028"]
def sdnaepc (ueSupports : Bool) (received fromUpper : Option Nat) : Exchange :=
  let up := if ueSupports then received else none
  { toUpper := up, inAccept := if up.isSome then fromUpper else none }

/-- ECS configuration information. -/
structure EcsConfig where
  /-- ECS IPv4 and IPv6 addresses and FQDNs. -/
  addresses : List Nat
  ecspIds : List Nat
  spatialValidity : Option Nat := none
  deriving DecidableEq, Repr

/-- A UE supporting ECS provisioning passes up information with at least one address or FQDN and
one ECSP identifier, with the spatial validity conditions when present. -/
@[req "REQ-24301-6.4.3.3-029"]
def forwardEcs (ueSupports : Bool) (c : EcsConfig) : Option EcsConfig :=
  if ueSupports && !c.addresses.isEmpty && !c.ecspIds.isEmpty then some c else none

/-- A UE policy container is exchanged with the UE policy delivery service when the UE sent the
URSP provisioning in EPS support indicator for the connection or its default bearer is
associated with it. -/
@[req "REQ-24301-6.4.3.3-030", req "REQ-24301-6.4.3.3-031"]
def uePolicy (indicatedByUe associated : Bool) (received fromService : Option Nat) : Exchange :=
  if (indicatedByUe || associated) && received.isSome then
    { toUpper := received, inAccept := fromService }
  else { toUpper := none, inAccept := none }

/-- The URSP indicator in the request makes the UE ask for the policy, only when the UE had sent
the indicator in a bearer resource modification. -/
@[req "REQ-24301-6.4.3.3-032"]
def requestsUeState (ueSentIndicator networkSentIndicator : Bool) : Bool :=
  ueSentIndicator && networkSentIndicator

/-- The ACCEPT stops T3486 and the context becomes active. -/
@[req "REQ-24301-6.4.3.3-033"]
def onAccept (m : Mme) : Mme := { m with state := .active, t3486 := false }

/-! ## 6.4.3.4 Rejection and TFT errors -/

/-- A MODIFY EPS BEARER CONTEXT REJECT. -/
structure Reject where
  ebi : Nat
  cause : Nat
  deriving DecidableEq, Repr

/-- The UE may reject with the bearer identity and a cause. -/
@[req "REQ-24301-6.4.3.4-001", req "REQ-24301-6.4.3.4-002"]
def rejectRequest (refuses : Bool) (ebi cause : Nat) : Option Reject :=
  if refuses then some ⟨ebi, cause⟩ else none

/-- Semantic errors in TFT operations. -/
inductive OpError where
  /-- Create a TFT although one exists. -/
  | createExisting
  /-- Operate on the missing TFT of the default bearer. -/
  | defaultWithoutTft
  /-- A deletion of filters that would empty the TFT. -/
  | deleteWouldEmpty
  /-- Delete the whole TFT of a dedicated bearer. -/
  | deleteDedicated
  deriving DecidableEq, Repr

/-- Classify the semantic error of a TFT operation, if any. -/
@[req "REQ-24301-6.4.3.4-004", req "REQ-24301-6.4.3.4-005",
  req "REQ-24301-6.4.3.4-006"]
def classify (op : TftOp) (hasTft isDefault wouldEmpty : Bool) : Option OpError :=
  if op = .createNew ∧ hasTft = true then some .createExisting
  else if op ≠ .createNew ∧ op ≠ .noOp ∧ isDefault = true ∧ hasTft = false then
    some .defaultWithoutTft
  else if op = .delete ∧ wouldEmpty = true then some .deleteWouldEmpty
  else if op = .deleteExisting ∧ isDefault = false then some .deleteDedicated
  else none

/-- What the UE does about a TFT. -/
inductive Resolution where
  | reject (cause : Nat)
  /-- Process the request; delete the old TFT if processing succeeds. -/
  | createAndDeleteOld
  | tftDeleted
  | asCreation
  /-- Process the deletion and then reject with the cause. -/
  | processThenReject (cause : Nat)
  /-- Delete the existing TFT of the default bearer: it uses match-all. -/
  | matchAll
  /-- Include the received packet filters in the existing TFT. -/
  | includeFilters
  /-- Consider the packet filter to delete as deleted. -/
  | filterDeleted
  deriving DecidableEq, Repr

/-- Deleting a dedicated TFT is rejected with #41; creating over a TFT replaces it. -/
@[req "REQ-24301-6.4.3.4-007", req "REQ-24301-6.4.3.4-009"]
def resolveFirst : OpError → Option Resolution
  | .deleteDedicated => some (.reject 41)
  | .createExisting => some .createAndDeleteOld
  | _ => none

/-- With no TFT on the default bearer a deletion counts as done, unless another error is found, and
an add or replace is processed as a creation. -/
@[req "REQ-24301-6.4.3.4-011", req "REQ-24301-6.4.3.4-012"]
def resolveNoTft (e : OpError) (op : TftOp) (otherError : Bool) : Option Resolution :=
  match e, op with
  | .defaultWithoutTft, .delete | .defaultWithoutTft, .deleteExisting =>
    if otherError then none else some .tftDeleted
  | .defaultWithoutTft, .add | .defaultWithoutTft, .replace => some .asCreation
  | _, _ => none

/-- A deletion that empties the TFT: after processing without other error, rejected with #41 for a
dedicated bearer, the TFT deleted for the default one. -/
@[req "REQ-24301-6.4.3.4-013", req "REQ-24301-6.4.3.4-014"]
def resolveEmptying (e : OpError) (isDefault otherError : Bool) : Option Resolution :=
  match e with
  | .deleteWouldEmpty =>
    if otherError then none else some (if isDefault then .matchAll else .processThenReject 41)
  | _ => none

/-- Syntactical errors in TFT operations. -/
inductive OpSyntaxError where
  | emptyList
  | filtersNotAllowed
  | replaceMissing
  | deleteMissing
  | otherCoding
  deriving DecidableEq, Repr

/-- A missing filter to replace is included, a missing one to delete counts as deleted, when the
packet filters have no error; the other syntactical errors give #42. -/
@[req "REQ-24301-6.4.3.4-015", req "REQ-24301-6.4.3.4-016", req "REQ-24301-6.4.3.4-017"]
def resolveSyntax (e : OpSyntaxError) (filterError : Bool) : Option Resolution :=
  match e with
  | .replaceMissing => if filterError then none else some .includeFilters
  | .deleteMissing => if filterError then none else some .filterDeleted
  | _ => some (.reject 42)

/-- Errors in the packet filters themselves. -/
inductive FilterError where
  | semantic
  | duplicateIdInRequest
  | duplicateIdWithOld
  | duplicatePrecedenceDedicated
  | duplicatePrecedenceDefault
  | otherCoding
  deriving DecidableEq, Repr

/-- What happens to filters and connections. -/
structure FilterResolution where
  cause : Option Nat := none
  deletesOld : Bool := false
  asksNetworkDeletion : Bool := false
  releasesConnection : Bool := false
  deriving DecidableEq, Repr

/-- Causes #44 and #45, and the replacement of old filters with the same identifier. -/
@[req "REQ-24301-6.4.3.4-018", req "REQ-24301-6.4.3.4-019", req "REQ-24301-6.4.3.4-020",
  req "REQ-24301-6.4.3.4-025"]
def resolveFilter (e : FilterError) (processedOk : Bool) : FilterResolution :=
  match e with
  | .semantic => { cause := some 44 }
  | .duplicateIdInRequest => { cause := some 45 }
  | .duplicateIdWithOld => { deletesOld := processedOk }
  | .otherCoding => { cause := some 45 }
  | _ => {}

/-- Duplicate precedence values: old filters of dedicated bearers are deleted and the network is
asked to delete them; filters of the default bearer release the connection. -/
@[req "REQ-24301-6.4.3.4-021", req "REQ-24301-6.4.3.4-022", req "REQ-24301-6.4.3.4-023"]
def resolvePrecedence (e : FilterError) (processedOk : Bool) : FilterResolution :=
  match e with
  | .duplicatePrecedenceDedicated =>
    { deletesOld := processedOk, asksNetworkDeletion := processedOk }
  | .duplicatePrecedenceDefault => { releasesConnection := true }
  | _ => {}

/-- Releasing the last connection without EMM-REGISTERED without PDN connection detaches and
re-attaches. -/
@[req "REQ-24301-6.4.3.4-024"]
def detachAndReattach (lastConnection emmRegisteredWithoutPdn : Bool) : Bool :=
  lastConnection && !emmRegisteredWithoutPdn

/-- Effect of a REJECT at the MME. -/
inductive MmeOutcome where
  | aborted (m : Mme)
  | deactivateLocally
  deriving DecidableEq, Repr

/-- A REJECT with #43 deactivates locally; any other cause in BEARER CONTEXT MODIFY PENDING stops
T3486, makes the context active and aborts the procedure. -/
@[req "REQ-24301-6.4.3.4-026"]
def onRejectMme (m : Mme) (cause : Nat) : Option MmeOutcome :=
  if cause = 43 then some .deactivateLocally
  else if m.state = .pending then some (.aborted { m with state := .active, t3486 := false })
  else none

/-! ## 6.4.3.5 Abnormal cases in the UE -/

/-- UE answer to the collision with its own bearer resource modification. -/
structure Collision where
  abortsOwnProcedure : Bool
  deactivatesLocally : Bool
  maySendTau : Bool
  entersActive : Bool
  deriving DecidableEq, Repr

/-- A request without PTI for the bearer the UE asked to modify aborts the UE procedure. When the
UE had asked to release all traffic flows and still needs the release, it may proceed with the
modification, deactivate locally and send a TRACKING AREA UPDATE REQUEST with the bearer context
status; otherwise it enters BEARER CONTEXT ACTIVE and proceeds. -/
@[req "REQ-24301-6.4.3.5-001", req "REQ-24301-6.4.3.5-002", req "REQ-24301-6.4.3.5-003",
  req "REQ-24301-6.4.3.5-004"]
def onCollisionUe (pti : Nat) (sameBearer releasedAll stillNeedsRelease : Bool) :
    Option Collision :=
  if pti = 0 ∧ sameBearer = true then
    let release := releasedAll && stillNeedsRelease
    some { abortsOwnProcedure := true, deactivatesLocally := release, maySendTau := release,
           entersActive := !release }
  else none

/-! ## 6.4.3.6 Abnormal cases on the network side -/

/-- What the MME does on expiry. -/
inductive Expiry where
  | retransmit
  | abort
  deriving DecidableEq, Repr

/-- Four retransmissions, then an abort with the context active. -/
@[req "REQ-24301-6.4.3.6-001", req "REQ-24301-6.4.3.6-002"]
def onExpiry (m : Mme) : Expiry × Mme :=
  if m.expiries < 4 then (.retransmit, { m with t3486 := true, expiries := m.expiries + 1 })
  else (.abort, ⟨.active, false, m.expiries + 1⟩)

/-- What the MME may do after giving up the procedure. -/
inductive AfterAbort where
  | keepPrevious
  | deactivateBearer
  deriving DecidableEq, Repr

/-- After the abort the MME may keep the previous configuration or start a deactivation. -/
@[req "REQ-24301-6.4.3.6-003"]
def afterAbortChoices : List AfterAbort := [.keepPrevious, .deactivateBearer]

/-- What the MME does about a PDN disconnect request that meets the modification. -/
structure DisconnectCollision where
  mme : Mme
  releasesResources : Bool
  proceedsWithDisconnect : Bool
  deriving DecidableEq, Repr

/-- A PDN disconnect for the connection of the bearer being modified ends the modification locally,
releases its resources and goes on with the disconnect. -/
@[req "REQ-24301-6.4.3.6-004"]
def onDisconnect (m : Mme) (sameConnection : Bool) : Option DisconnectCollision :=
  if sameConnection && m.state = .pending then
    some { mme := { m with state := .active, t3486 := false }, releasesResources := true,
           proceedsWithDisconnect := true }
  else none

/-- How the MME takes a BEARER RESOURCE MODIFICATION REQUEST. -/
structure ModificationHandling where
  ignored : Bool
  mme : Mme
  deriving DecidableEq, Repr

/-- A bearer resource modification request for the bearer being modified is ignored, and the
procedure goes on unchanged. -/
@[req "REQ-24301-6.4.3.6-005", req "REQ-24301-6.4.3.6-006"]
def onModificationRequest (m : Mme) (sameBearer : Bool) : ModificationHandling :=
  { ignored := sameBearer && m.state = .pending, mme := m }

/-! ## Properties -/

/-- The fifth expiry of T3486 ends the procedure. -/
theorem fifth_expiry_aborts :
    (onExpiry (onExpiry (onExpiry (onExpiry (onExpiry (initiate 5 .network).2).2).2).2).2).1
      = .abort := by decide

end FiveGLean.TS24301.Modify
