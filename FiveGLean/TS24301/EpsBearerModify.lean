/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerModification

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

/-! ## 6.4.3.1 and 6.4.3.2 Initiation -/

/-- Why the network modifies an EPS bearer context. -/
inductive Reason where
  | ueRequest
  | updateApnAmbr
  | updateWlanOffload
  | updateInterworking
  | withServiceRequest
  | uuaaSm
  | uePolicyTransport
  | urspIndicator
  deriving DecidableEq, Repr

/-- Reasons for which the network may start the procedure by itself or for a UE request. -/
@[req "REQ-24301-6.4.3.1-001", req "REQ-24301-6.4.3.1-002", req "REQ-24301-6.4.3.1-003",
  req "REQ-24301-6.4.3.1-004"]
def isUpdateReason : Reason → Bool
  | .ueRequest | .updateApnAmbr | .updateWlanOffload | .updateInterworking => true
  | _ => false

/-- Further reasons, for the services that need the EPS bearer context modification. -/
@[req "REQ-24301-6.4.3.1-005", req "REQ-24301-6.4.3.1-006", req "REQ-24301-6.4.3.1-007",
  req "REQ-24301-6.4.3.1-008"]
def isServiceReason : Reason → Bool
  | .withServiceRequest | .uuaaSm | .uePolicyTransport | .urspIndicator => true
  | _ => false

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

/-- The MME sends the request for the identified bearer, starts T3486 and waits. -/
@[req "REQ-24301-6.4.3.2-001", req "REQ-24301-6.4.3.2-002", req "REQ-24301-6.4.3.2-003"]
def initiate (ebi : Nat) (uePti : Option Nat) : Request × Mme :=
  (⟨ebi, uePti, none⟩, ⟨.pending, true, 0⟩)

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

/-- What the UE does with the TFT and the PTI of a request. -/
structure TftHandling where
  checked : Bool
  accept : Bool
  releasedAggregate : Option Nat
  uplinkMapping : Bool
  deriving DecidableEq, Repr

/-- The UE checks the TFT before use, accepts, releases the traffic flow aggregate of a UE
initiated PTI (other than "no PTI" and "reserved") and uses uplink filters for mapping. -/
@[req "REQ-24301-6.4.3.3-004", req "REQ-24301-6.4.3.3-005", req "REQ-24301-6.4.3.3-007"]
def handleTft (pti : Nat) (ptiFromUeProcedure hasUplinkFilter : Bool) : TftHandling :=
  ⟨true, true,
    if pti ≠ 0 ∧ pti ≠ 255 ∧ ptiFromUeProcedure = true then some pti else none,
    hasUplinkFilter⟩

/-- Values stored for the PDN connection. -/
structure PdnStore where
  wlanOffload : Option (Nat × Bool) := none
  apnRate : Option Nat := none
  apnRateException : Option Nat := none
  smallDataRate : Option Nat := none
  smallDataRateException : Option Nat := none
  uplinkAllowed : Bool := false
  deriving DecidableEq, Repr

/-- The WLAN offload values are stored and the E-UTRAN one decides offloadability. -/
@[req "REQ-24301-6.4.3.3-008"]
def storeOffload (s : PdnStore) (ie : Option (Nat × Bool)) : PdnStore :=
  match ie with
  | some v => { s with wlanOffload := some v }
  | none => s

/-- Whether the connection is offloadable, from the stored E-UTRAN acceptability. -/
def offloadable (s : PdnStore) : Option Bool := s.wlanOffload.map (·.2)

/-- A received value replaces the stored one; an absent one keeps it. -/
def replaceStored (old received : Option Nat) : Option Nat := received.or old

/-- APN rate control and its exception data variant. -/
@[req "REQ-24301-6.4.3.3-009", req "REQ-24301-6.4.3.3-010", req "REQ-24301-6.4.3.3-011",
  req "REQ-24301-6.4.3.3-012"]
def storeApnRates (s : PdnStore) (rate exception : Option Nat) : PdnStore :=
  { s with
    apnRate := replaceStored s.apnRate rate
    apnRateException := replaceStored s.apnRateException exception }

/-- Small data rate control and its exception data variant. -/
@[req "REQ-24301-6.4.3.3-013", req "REQ-24301-6.4.3.3-014", req "REQ-24301-6.4.3.3-015",
  req "REQ-24301-6.4.3.3-016"]
def storeSmallDataRates (s : PdnStore) (rate exception : Option Nat) : PdnStore :=
  { s with
    smallDataRate := replaceStored s.smallDataRate rate
    smallDataRateException := replaceStored s.smallDataRateException exception }

/-- "Uplink data allowed" lets the UE start uplink data on the connection. -/
@[req "REQ-24301-6.4.3.3-017"]
def allowUplink (s : PdnStore) (received : Bool) : PdnStore :=
  { s with uplinkAllowed := s.uplinkAllowed || received }

/-- Service level AA content received from the network. -/
structure ServiceAa where
  contents : Nat
  response : Option Nat := none
  caaLevelUavId : Option Nat := none
  uuaaPayload : Option Nat := none
  deriving DecidableEq, Repr

/-- What the UE gives to the upper layers for a UAS connection. -/
structure ToUpper where
  forwarded : Nat
  uuaaSucceeded : Bool
  response : Option Nat
  uavId : Option Nat
  payload : Option Nat
  deriving DecidableEq, Repr

/-- A UAS capable UE forwards the container and its parameters and regards UUAA as successful. -/
@[req "REQ-24301-6.4.3.3-018", req "REQ-24301-6.4.3.3-019", req "REQ-24301-6.4.3.3-020",
  req "REQ-24301-6.4.3.3-021"]
def forwardServiceAa (uasConnection ueSupportsUas : Bool) (c : ServiceAa) : Option ToUpper :=
  if uasConnection && ueSupportsUas then
    some ⟨c.contents, true, c.response, c.caaLevelUavId, c.uuaaPayload⟩
  else none

/-- Service level AA container that goes into the ACCEPT. -/
structure AaContainer where
  payload : Nat
  payloadType : Nat
  deriving DecidableEq, Repr

/-- A payload from the upper layers is returned in the EPCO of the ACCEPT, with its type. -/
@[req "REQ-24301-6.4.3.3-022", req "REQ-24301-6.4.3.3-023", req "REQ-24301-6.4.3.3-024",
  req "REQ-24301-6.4.3.3-025"]
def acceptServiceAa (fromUpper : Option (Nat × Nat)) : Option AaContainer :=
  fromUpper.map fun p => ⟨p.1, p.2⟩

/-- The payload type parameter is that of the payload. -/
@[req "REQ-24301-6.4.3.3-026"]
def payloadTypeOf (c : AaContainer) : Nat := c.payloadType

/-- The SDNAEPC EAP message is forwarded up, and the answer goes into the ACCEPT when one was
received from the network. -/
@[req "REQ-24301-6.4.3.3-027", req "REQ-24301-6.4.3.3-028"]
def sdnaepc (ueSupports : Bool) (received : Option Nat) (answer : Option Nat) :
    Option Nat × Option Nat :=
  let up := if ueSupports then received else none
  (up, if up.isSome then answer else none)

/-- ECS configuration information goes to the upper layers. -/
@[req "REQ-24301-6.4.3.3-029"]
def forwardEcs (ueSupports : Bool) (ecs : List Nat) : List Nat := if ueSupports then ecs else []

/-- The UE policy container goes to the policy delivery service, whose answer goes into the
ACCEPT, when URSP provisioning in EPS applies. -/
@[req "REQ-24301-6.4.3.3-030", req "REQ-24301-6.4.3.3-031"]
def uePolicy (indicatedByUe associated : Bool) (container reply : Option Nat) :
    Option Nat × Option Nat :=
  if (indicatedByUe || associated) && container.isSome then (container, reply) else (none, none)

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
@[req "REQ-24301-6.4.3.4-003", req "REQ-24301-6.4.3.4-004", req "REQ-24301-6.4.3.4-005",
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
  /-- Process the deletion and then reject with #41. -/
  | processThenReject
  /-- Delete the existing TFT of the default bearer: it uses match-all. -/
  | matchAll
  deriving DecidableEq, Repr

/-- Deleting a dedicated TFT is rejected with #41; creating over a TFT replaces it. -/
@[req "REQ-24301-6.4.3.4-007", req "REQ-24301-6.4.3.4-008", req "REQ-24301-6.4.3.4-009"]
def resolveFirst : OpError → Option Resolution
  | .deleteDedicated => some (.reject 41)
  | .createExisting => some .createAndDeleteOld
  | _ => none

/-- With no TFT on the default bearer a deletion counts as done and an add or replace as a
creation. -/
@[req "REQ-24301-6.4.3.4-010", req "REQ-24301-6.4.3.4-011", req "REQ-24301-6.4.3.4-012"]
def resolveNoTft (op : TftOp) (otherError : Bool) : Option Resolution :=
  match op with
  | .delete | .deleteExisting => if otherError then none else some .tftDeleted
  | .add | .replace => some .asCreation
  | _ => none

/-- A deletion that empties the TFT: rejected with #41 for a dedicated bearer, match-all for the
default one. -/
@[req "REQ-24301-6.4.3.4-013", req "REQ-24301-6.4.3.4-014"]
def resolveEmptying (isDefault otherError : Bool) : Option Resolution :=
  if otherError then none else some (if isDefault then .matchAll else .processThenReject)

/-- Syntactical errors in TFT operations. -/
inductive OpSyntaxError where
  | emptyList
  | filtersNotAllowed
  | replaceMissing
  | deleteMissing
  | otherCoding
  deriving DecidableEq, Repr

/-- A missing filter to replace is added, a missing one to delete counts as deleted; the other
syntactical errors give #42. -/
@[req "REQ-24301-6.4.3.4-015", req "REQ-24301-6.4.3.4-016", req "REQ-24301-6.4.3.4-017"]
def resolveSyntax : OpSyntaxError → Resolution
  | .replaceMissing => .asCreation
  | .deleteMissing => .tftDeleted
  | _ => .reject 42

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

/-- A REJECT other than #43 aborts the procedure; a misalignment should be repaired. -/
@[req "REQ-24301-6.4.3.4-026", req "REQ-24301-6.4.3.4-027"]
def onRejectMme (m : Mme) (cause : Nat) (misaligned : Bool) : MmeOutcome × Bool :=
  (if cause = 43 then .deactivateLocally
    else .aborted { m with state := .active, t3486 := false }, misaligned)

/-! ## 6.4.3.5 Abnormal cases in the UE -/

/-- UE answer to the collision with its own bearer resource modification. -/
structure Collision where
  abortsOwnProcedure : Bool
  deactivatesLocally : Bool
  maySendTau : Bool
  entersActive : Bool
  deriving DecidableEq, Repr

/-- A network modification without PTI of the same bearer wins. A UE that wanted all flows gone
may deactivate the bearer itself and synchronize by a tracking area update. -/
@[req "REQ-24301-6.4.3.5-001", req "REQ-24301-6.4.3.5-002", req "REQ-24301-6.4.3.5-003",
  req "REQ-24301-6.4.3.5-004"]
def onCollisionUe (pti : Nat) (sameBearer wantsRelease : Bool) : Option Collision :=
  if pti = 0 ∧ sameBearer = true then
    some ⟨true, wantsRelease, wantsRelease, !wantsRelease⟩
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

/-- After the abort the MME may keep the old configuration or deactivate the bearer. -/
@[req "REQ-24301-6.4.3.6-003"]
def afterAbort (keepOld : Bool) : Bool × Bool := (keepOld, !keepOld)

/-- A PDN disconnect of the same connection ends the modification locally. -/
@[req "REQ-24301-6.4.3.6-004"]
def onDisconnect (m : Mme) (sameConnection : Bool) : Mme :=
  if sameConnection then { m with state := .active, t3486 := false } else m

/-- A bearer resource modification request for the bearer being modified is ignored. -/
@[req "REQ-24301-6.4.3.6-005", req "REQ-24301-6.4.3.6-006"]
def onModificationRequest (m : Mme) (sameBearer : Bool) : Bool × Mme :=
  (sameBearer && m.state = .pending, m)

/-! ## Properties -/

/-- The fifth expiry of T3486 ends the procedure. -/
theorem fifth_expiry_aborts :
    (onExpiry (onExpiry (onExpiry (onExpiry (onExpiry (initiate 5 none).2).2).2).2).2).1
      = .abort := by decide

end FiveGLean.TS24301.Modify
