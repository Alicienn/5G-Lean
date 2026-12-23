/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.CreateSession

/-!
# TS 29.274 clause 7.2.7: when the elements of a Modify Bearer Request are sent

Each rule takes the facts its condition cell names and returns whether the
element is sent, or what is sent, on the given interface. The Indication flags
are in `ModifyBearerFlags`.
-/

namespace FiveGLean.TS29274.ModifyBearer

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.CreateSession (LocationPart)
open FiveGLean.TS29274.Transport (Interface)

/-- The procedure that leads to a Modify Bearer Request. -/
inductive Trigger where
  | eutranAttach
  | tau
  | rau
  | handover
  | x2Handover
  | s1Handover
  | iratHandover
  | handoverNon3gppToEutran
  | handoverNon3gppToUtran
  | serviceRequest
  | connectionResume
  | erabModification
  | cellUpdate
  | ciotData
  | other
  deriving DecidableEq, Repr

/-- TAU, RAU and the handovers between 3GPP nodes. -/
def isMobility (t : Trigger) : Bool :=
  [Trigger.tau, .rau, .handover, .x2Handover, .s1Handover, .iratHandover].contains t

/-- TAU or RAU. -/
def isUpdate (t : Trigger) : Bool := t == .tau || t == .rau

/-- The handovers. -/
def isHandover (t : Trigger) : Bool :=
  [Trigger.handover, .x2Handover, .s1Handover, .iratHandover].contains t

/-! ## ME Identity and IMSI -/

/-- The SGW passes on an ME Identity received in a TAU, RAU or handover. -/
@[req "REQ-29274-7.2.7-069"]
def sgwMobilityMei (t : Trigger) (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i && isMobility t then received else none

/-- The MME or SGSN should send the ME Identity when it has no IMSI. -/
@[req "REQ-29274-7.2.7-070"]
def coreMei (imsiAvailable : Bool) (i : Interface) : Presence :=
  if fromCore i && !imsiAvailable then .should else .none

/-- The SGW forwards an ME Identity it received. -/
@[req "REQ-29274-7.2.7-071"]
def sgwMei (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- The IMSI should be sent when available. -/
@[req "REQ-29274-7.2.7-197"]
def coreImsi (available : Option Nat) (i : Interface) : Presence :=
  if fromCore i && available.isSome then .should else .none

/-! ## User location -/

/-- At a TAU, RAU or handover, when the PGW or PCRF asked for location reporting
and the node supports it. -/
@[req "REQ-29274-7.2.7-072"]
def mobilityLocation (t : Trigger) (requested supported : Bool) (i : Interface) : Bool :=
  fromCore i && isMobility t && requested && supported

/-- At a Service Request or Connection Resume, when reporting was requested and
the location has changed. -/
@[req "REQ-29274-7.2.7-073"]
def resumeLocation (t : Trigger) (requested supported changed : Bool) (i : Interface) : Bool :=
  fromCore i && (t == .serviceRequest || t == .connectionResume) && requested && supported &&
    changed

/-- With ISR active, at a Service Request when reporting was requested. -/
@[req "REQ-29274-7.2.7-076"]
def isrServiceLocation (t : Trigger) (isr requested supported : Bool) (i : Interface) : Bool :=
  fromCore i && isr && t == .serviceRequest && requested && supported

/-- What the reported location may consist of, depending on the Change Reporting
Action given to the node. -/
@[req "REQ-29274-7.2.7-074" "REQ-29274-7.2.7-075"]
def reportedParts (sgsn : Bool) (parts : List LocationPart) : Bool :=
  if sgsn then
    [[LocationPart.cgi], [.sai], [.rai], [.cgi, .rai], [.sai, .rai]].contains parts
  else
    [[LocationPart.ecgi], [.tai], [.ecgi, .tai], [.tai, .macroENodeBId],
      [.macroENodeBId]].contains parts

/-- At a TAU, RAU or handover that changes the MME or SGSN and keeps the SGW,
when the level of reporting support changes. -/
@[req "REQ-29274-7.2.7-077"]
def nodeChangeLocation (t : Trigger) (nodeChange sgwChange levelChanges : Bool)
    (i : Interface) : Bool :=
  fromCore i && isMobility t && nodeChange && !sgwChange && levelChanges

/-- At a handover with SGW change, when the level changes or cannot be derived for
a Gn/Gp source. -/
@[req "REQ-29274-7.2.7-079"]
def sgwChangeLocation (t : Trigger) (sgwChange levelChanges sourceLevelUnknown : Bool)
    (i : Interface) : Bool :=
  fromCore i && isHandover t && sgwChange && (levelChanges || sourceLevelUnknown)

/-- What these two locations may consist of. -/
@[req "REQ-29274-7.2.7-078" "REQ-29274-7.2.7-080"]
def supportChangeParts (sgsn : Bool) (parts : List LocationPart) : Bool :=
  if sgsn then
    [[LocationPart.cgi], [.sai], [.rai], [.cgi, .rai], [.sai, .rai]].contains parts
  else [[LocationPart.ecgi], [.tai], [.ecgi, .tai]].contains parts

/-- A change of location whose report was deferred until a user plane exists:
sent at a Service Request, at a TAU or RAU asking for radio bearers, or on an
uplink LLC frame from GERAN with an S4-U tunnel. -/
@[req "REQ-29274-7.2.7-081"]
def deferredLocation (configured changedBefore reported bearersRequested geranFrame : Bool)
    (t : Trigger) (i : Interface) : Bool :=
  fromCore i && configured && changedBefore && !reported &&
    (t == .serviceRequest || (isUpdate t && bearersRequested) || (i == .s4 && geranFrame))

/-- Between an MME and an S4-SGSN: ECGI and TAI from the MME, the RAI and any CGI
or SAI from the SGSN. -/
@[req "REQ-29274-7.2.7-082" "REQ-29274-7.2.7-083" "REQ-29274-7.2.7-084"]
def interSystemLocation (t : Trigger) (otherSystem supported : Bool)
    (areaCode : Option LocationPart) (i : Interface) : Option (List LocationPart) :=
  if !(otherSystem && supported) then none
  else if i == .s11 && (t == .tau || isHandover t) then some [.ecgi, .tai]
  else if i == .s4 && (t == .rau || isHandover t) then some (areaCode.toList ++ [.rai])
  else none

/-- The SGW passes the location on: always without ISR, and with ISR when the RAT
type has changed or the CLII flag is set. -/
@[req "REQ-29274-7.2.7-085" "REQ-29274-7.2.7-086"]
def sgwLocation (isr ratChanged clii : Bool) (received : Option (List LocationPart))
    (i : Interface) : Option (List LocationPart) :=
  if toPgw i && (!isr || ratChanged || clii) then received else none

/-- The MME reports the location when a connection that requires user plane
integrity protection moves to an E-UTRAN without it. -/
@[req "REQ-29274-7.2.7-087"]
def integrityLocation (mmeSupports required targetSupports : Bool) (i : Interface) : Bool :=
  i == .s11 && mmeSupports && required && !targetSupports

/-! ## Serving Network and RAT Type -/

/-- The five procedures for which the Serving Network is sent on S11 and S4. -/
@[req "REQ-29274-7.2.7-088"]
def servingNetwork (t : Trigger) (changed israu isr changedBefore reported restoration : Bool)
    (i : Interface) : Bool :=
  fromCore i &&
    ((isMobility t && changed) || (isUpdate t && israu) || (t == .serviceRequest && isr) ||
      (t == .serviceRequest && !isr && changedBefore && !reported) ||
      (isUpdate t && restoration && isr))

/-- And with a node change when the source asked for it with the SNCR bit. -/
@[req "REQ-29274-7.2.7-089"]
def requestedServingNetwork (t : Trigger) (nodeChange sncr : Bool) (i : Interface) : Bool :=
  fromCore i && isMobility t && nodeChange && sncr

/-- The SGW passes it on: without ISR, or with ISR when the request has to go to
the PGW. -/
@[req "REQ-29274-7.2.7-090" "REQ-29274-7.2.7-091"]
def sgwServingNetwork (isr mustReachPgw : Bool) (received : Option Nat) (i : Interface) :
    Option Nat :=
  if toPgw i && (!isr || mustReachPgw) then received else none

/-- RAT Type on S11. -/
@[req "REQ-29274-7.2.7-092"]
def mmeRatPresent (t : Trigger) (ratChanged : Bool) (i : Interface) : Bool :=
  i == .s11 && ((t == .tau && ratChanged) || t == .serviceRequest || t == .iratHandover)

/-- RAT Type on S4. -/
@[req "REQ-29274-7.2.7-093"]
def sgsnRatPresent (t : Trigger) (mmeInteraction sgsnChange : Bool) (i : Interface) : Bool :=
  i == .s4 &&
    ((t == .rau && (mmeInteraction || sgsnChange)) || t == .serviceRequest ||
      t == .iratHandover)

/-- RAT Type on S5 and S8 when the RAT changes. -/
@[req "REQ-29274-7.2.7-094"]
def pgwRatPresent (ratChanged : Bool) (i : Interface) : Bool := toPgw i && ratChanged

/-- The SGW forwards the RAT Type at a TAU, RAU or handover with SGW change. -/
@[req "REQ-29274-7.2.7-095"]
def sgwRelocationRat (t : Trigger) (sgwChange : Bool) (received : Option CreateSession.Rat)
    (i : Interface) : Option CreateSession.Rat :=
  if toPgw i && isMobility t && sgwChange then received else none

/-- What the SGW signals for LTE-M and satellite access when it sends a RAT Type:
each only with its reporting flag. -/
@[req "REQ-29274-7.2.7-096"]
def signalledRat (received : CreateSession.Rat) (satellite lteMFlag satelliteFlag : Bool) : CreateSession.Rat × Bool :=
  (if received = .lteM then (if lteMFlag then .lteM else .wbEutran) else received,
    satellite && satelliteFlag)

/-- With ISR: at an inter node TAU or RAU, or at network triggered service
restoration. -/
@[req "REQ-29274-7.2.7-097"]
def isrRatPresent (t : Trigger) (nodeChange israu restoration : Bool) (i : Interface) : Bool :=
  fromCore i && isUpdate t && ((nodeChange && israu) || restoration)

/-- With ISR, also at the S1-U tunnel set up of a TAU that keeps MME and SGW. -/
@[req "REQ-29274-7.2.7-098"]
def isrTunnelRatPresent (t : Trigger) (isr tunnelSetup nodeChange sgwChange : Bool)
    (i : Interface) : Bool :=
  i == .s11 && isr && tunnelSetup && t == .tau && !nodeChange && !sgwChange

/-- The MME reports LTE-M once the eNodeB has indicated it. -/
@[req "REQ-29274-7.2.7-099"]
def mmeLteM (indicated alreadyReported : Bool) : Option CreateSession.Rat :=
  if indicated && !alreadyReported then some .lteM else none

/-- And LTE-M over satellite access likewise. -/
@[req "REQ-29274-7.2.7-100"]
def mmeLteMSatellite (indicated satellite alreadyReported : Bool) : Option (CreateSession.Rat × Bool) :=
  if indicated && satellite && !alreadyReported then some (.lteM, true) else none

/-! ## Sender F-TEID, AMBR and delay -/

/-- The new MME or SGSN sends its F-TEID when the SGW stays. -/
@[req "REQ-29274-7.2.7-138"]
def newNodeFteid (t : Trigger) (nodeChange sgwChange : Bool) (i : Interface) : Bool :=
  fromCore i && isMobility t && nodeChange && !sgwChange

/-- The new SGW sends its F-TEID to the PGW. -/
@[req "REQ-29274-7.2.7-140"]
def newSgwFteid (t : Trigger) (sgwChange : Bool) (i : Interface) : Bool :=
  toPgw i && isMobility t && sgwChange

/-- The receiver takes an F-TEID equal to the earlier one to mean that its peer
has not changed. -/
@[req "REQ-29274-7.2.7-139" "REQ-29274-7.2.7-141"]
def peerUnchanged (earlier : Option Nat) (received : Nat) : Bool := earlier == some received

/-- The APN-AMBR goes with a TAU, RAU or handover from a Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.7-142"]
def apnAmbrPresent (t : Trigger) (fromGnGp : Bool) : Bool := isMobility t && fromGnGp

/-- The delay the MME asks the SGW to apply before notifying downlink data, sent
on S11 at a Service Request or Connection Resume. -/
@[req "REQ-29274-7.2.7-143" "REQ-29274-7.2.7-144"]
def mmeDownlinkDelay (t : Trigger) (delayForItsUes : Nat) (i : Interface) : Option Nat :=
  if i == .s11 && (t == .serviceRequest || t == .connectionResume) then some delayForItsUes
  else none

/-- The same from the SGSN on S4 at a Service Request. -/
@[req "REQ-29274-7.2.7-145" "REQ-29274-7.2.7-146"]
def sgsnDownlinkDelay (t : Trigger) (delayForItsUes : Nat) (i : Interface) : Option Nat :=
  if i == .s4 && t == .serviceRequest then some delayForItsUes else none

/-! ## Bearer lists -/

/-- The bearers to modify are sent on S4 and S11, and on S5 and S8 only in a
procedure with SGW change that is not a resumption or a charging pause. -/
@[req "REQ-29274-7.2.7-147"]
def bearersToModifySent (t : Trigger) (sgwChange pauseRequest : Bool) (i : Interface) : Bool :=
  fromCore i ||
    (toPgw i && sgwChange && !pauseRequest && t != .serviceRequest && t != .connectionResume)

/-- With the Handover Indication the PGW ignores them. -/
@[req "REQ-29274-7.2.7-148"]
def pgwReadsBearers (handoverIndication : Bool) (bearers : List Nat) : List Nat :=
  if handoverIndication then [] else bearers

/-- At an E-RAB modification each PDN connection with a changed bearer is sent
with all of its bearers. A connection lists each bearer with whether it changed. -/
@[req "REQ-29274-7.2.7-150"]
def erabRequests (connections : List (List (Nat × Bool))) : List (List Nat) :=
  (connections.filter (·.any (·.2))).map (·.map (·.1))

/-- A connection with nothing changed is not sent. -/
theorem erabRequests_unchanged (b : Nat) : erabRequests [[(b, false)]] = [] := rfl

/-- Bearers that the procedure will deactivate are listed for removal. -/
@[req "REQ-29274-7.2.7-151" "REQ-29274-7.2.7-152"]
def removedBearers (t : Trigger) (existing : List Nat) (deactivated : Nat → Bool)
    (i : Interface) : List Nat :=
  if fromCore i && (isMobility t || t == .connectionResume || t == .serviceRequest) then
    existing.filter deactivated
  else []

/-! ## Recovery, time zone, restart identifiers and CSG -/

/-- Recovery at the first contact with the peer. -/
@[req "REQ-29274-7.2.7-153"]
def recoveryPresent (firstContact : Bool) : Bool := firstContact

/-- The time zone when it changed in a TAU, RAU, handover or Service Request. -/
@[req "REQ-29274-7.2.7-154"]
def timeZone (t : Trigger) (changed : Bool) (i : Interface) : Bool :=
  fromCore i && changed && (isMobility t || t == .serviceRequest)

/-- And with a node change when the source set the TZCR bit. -/
@[req "REQ-29274-7.2.7-155"]
def requestedTimeZone (t : Trigger) (nodeChange tzcr : Bool) (i : Interface) : Bool :=
  fromCore i && isMobility t && nodeChange && tzcr

/-- The SGW passes it on. -/
@[req "REQ-29274-7.2.7-156"]
def sgwTimeZone (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- The MME's FQ-CSID, forwarded by the SGW. -/
@[req "REQ-29274-7.2.7-157"]
def mmeFqCsid (applies : Bool) (mme : Option Nat) (i : Interface) : Option Nat :=
  if applies && (i == .s11 || toPgw i) then mme else none

/-- The SGW's own FQ-CSID. -/
@[req "REQ-29274-7.2.7-158"]
def sgwFqCsid (applies : Bool) (sgw : Nat) (i : Interface) : Option Nat :=
  if applies && toPgw i then some sgw else none

/-- User CSG Information at a handover, Connection Resume or Service Request,
when requested, supported and changed. -/
@[req "REQ-29274-7.2.7-159"]
def csgPresent (t : Trigger) (requested supported changed : Bool) (i : Interface) : Bool :=
  fromCore i && (isHandover t || t == .connectionResume || t == .serviceRequest) && requested &&
    supported && changed

/-- And at a TAU or RAU keeping the SGW, when the UE asks to keep its bearers
up. -/
@[req "REQ-29274-7.2.7-160"]
def updateCsgPresent (t : Trigger) (sgwChange requested supported changed bearersKept : Bool)
    (i : Interface) : Bool :=
  fromCore i && isUpdate t && !sgwChange && requested && supported && changed && bearersKept

/-- The SGW passes it on. -/
@[req "REQ-29274-7.2.7-161"]
def sgwCsg (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-! ## Local addresses, H(e)NB and node identifiers -/

/-- The ePDG sends a changed local address of the UE, as its policy for fixed
broadband interworking says. -/
@[req "REQ-29274-7.2.7-162"]
def epdgLocalAddress (changed policy : Bool) (i : Interface) : Bool :=
  i == .s2b && changed && policy

/-- And the UDP port behind a NAT, with the local address. -/
@[req "REQ-29274-7.2.7-163"]
def epdgUdpPort (nat addressPresent interworking : Bool) (i : Interface) : Bool :=
  i == .s2b && nat && addressPresent && interworking

/-- The MME or SGSN sends the H(e)NB address and port it received when the PGW
asked for them. -/
@[req "REQ-29274-7.2.7-164" "REQ-29274-7.2.7-166"]
def henbElement (requested : Bool) (fromHenb : Option Nat) (i : Interface) : Option Nat :=
  if fromCore i && requested then fromHenb else none

/-- The SGW forwards them when the request has to reach the PGW or the MME set
the flag to propagate a change. -/
@[req "REQ-29274-7.2.7-165" "REQ-29274-7.2.7-167"]
def sgwHenbElement (mustReachPgw propagateFlag : Bool) (received : Option Nat)
    (i : Interface) : Option Nat :=
  if toPgw i && (mustReachPgw || propagateFlag) then received else none

/-- The node identifier for PGW triggered SGW restoration, forwarded on S5. -/
@[req "REQ-29274-7.2.7-168"]
def restorationNodeIdentifier (supported : Bool) (coreNode : Nat) (i : Interface) :
    Option Nat :=
  if (fromCore i || i == .s5) && supported then some coreNode else none

/-- With overload control, at a mobility that changes the MME or SGSN. -/
@[req "REQ-29274-7.2.7-169"]
def overloadNodeIdentifier (t : Trigger) (supported activated nodeChange : Bool)
    (coreNode : Nat) (i : Interface) : Option Nat :=
  if fromCore i && supported && activated && isMobility t && nodeChange then some coreNode
  else none

/-- A SGW with overload control sends the PGW the last identifier the serving
node gave, in this message or an earlier one. -/
@[req "REQ-29274-7.2.7-170"]
def sgwNodeIdentifier (supported : Bool) (provided : List Nat) (i : Interface) : Option Nat :=
  if toPgw i && supported then provided.getLast? else none

/-- In a shared network the SGSN says who selected the serving network, at a RAU
that carries the Serving Network or changes that choice. -/
@[req "REQ-29274-7.2.7-171"]
def operatorSelection (t : Trigger) (shared available servingNetworkPresent changed : Bool)
    (i : Interface) : Bool :=
  i == .s4 && t == .rau && shared && available && (servingNetworkPresent || changed)

/-- The SGW passes it on. -/
@[req "REQ-29274-7.2.7-172"]
def sgwOperatorSelection (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-! ## Presence reporting areas -/

open FiveGLean.TS29274.CreateSession (AreaState)

/-- When reporting has just been started or modified, one element for each such
area with where the UE is. -/
@[req "REQ-29274-7.2.7-173" "REQ-29274-7.2.7-174" "REQ-29274-7.2.7-176"]
def startedAreas (supported : Bool) (started : List Nat) (state : Nat → AreaState) :
    List (Nat × AreaState) :=
  if supported then started.map (fun a => (a, state a)) else []

/-- Whether a new MME or SGSN, or a new SGW at an S1 handover, has to be told
about all active areas. -/
def reportsAllAreas (t : Trigger) (nodeChange sgwChange : Bool) : Bool :=
  (isMobility t && !sgwChange && nodeChange) || (t == .s1Handover && sgwChange)

/-- All active areas with their state at those mobilities. -/
@[req "REQ-29274-7.2.7-177" "REQ-29274-7.2.7-178"]
def activeAreas (t : Trigger) (nodeChange sgwChange requested supported : Bool)
    (active : List (Nat × AreaState)) : List (Nat × AreaState) :=
  if requested && supported && reportsAllAreas t nodeChange sgwChange then active else []

/-- Without a node change, or at a resumption, only the areas entered or left. A
Service Request with ISR active also reports. -/
@[req "REQ-29274-7.2.7-181"]
def crossedAreas (t : Trigger) (nodeChange requested supported : Bool)
    (active : List (Nat × AreaState)) (before : Nat → AreaState) : List (Nat × AreaState) :=
  if requested && supported && !nodeChange &&
      (isMobility t || [Trigger.cellUpdate, .connectionResume, .serviceRequest].contains t) then
    active.filter fun a => a.2 != .inactive && a.2 != before a.1
  else []

/-- Without ISR the SGW passes the report on. -/
@[req "REQ-29274-7.2.7-182"]
def sgwAreas (received : List (Nat × AreaState)) (i : Interface) : List (Nat × AreaState) :=
  if toPgw i then received else []

/-- With ISR, only when the RAT type changed or CPRAI is set. -/
@[req "REQ-29274-7.2.7-183"]
def sgwIsrAreas (ratChanged cprai : Bool) (received : List (Nat × AreaState))
    (i : Interface) : List (Nat × AreaState) :=
  if toPgw i && (ratChanged || cprai) then received else []

/-! ## Overload, rate control and counters -/

/-- A SGW that supports overload control forwards that of the MME or SGSN. -/
@[req "REQ-29274-7.2.7-186"]
def sgwOverload (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i && supports then received else none

/-- The MME sends a changed Serving PLMN Rate. -/
@[req "REQ-29274-7.2.7-191"]
def changedRateControl (changed : Bool) (rate : Nat) (i : Interface) : Option Nat :=
  if i == .s11 && changed then some rate else none

/-- A target MME sends it when its configured value differs from that of the old
MME. -/
@[req "REQ-29274-7.2.7-192"]
def targetRateControl (configured : Option Nat) (fromOldMme : Option Nat) (i : Interface) :
    Option Nat :=
  if i == .s11 && configured != fromOldMme then configured else none

/-- The SGW passes on what the MME sent it, in a Create Session or Modify Bearer
Request. -/
@[req "REQ-29274-7.2.7-193"]
def sgwRateControl (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- At an inter MME mobility keeping the SGW, a target MME that supports only the
control plane optimisation does not send it when the source had not set Control
Plane Only. -/
@[req "REQ-29274-7.2.7-211"]
def targetMayIncludeRateControl (sourceSetControlPlaneOnly targetControlPlaneOnly : Bool) :
    Bool :=
  !(!sourceSetControlPlaneOnly && targetControlPlaneOnly)

/-- The MO Exception Data Counter: its value and when it left zero. -/
structure MoCounter where
  value : Nat
  leftZeroAt : Nat
  deriving DecidableEq, Repr

/-- Counts one exception at time `now`. -/
@[req "REQ-29274-7.2.7-195"]
def MoCounter.count (c : MoCounter) (now : Nat) : MoCounter :=
  if c.value = 0 then ⟨1, now⟩ else { c with value := c.value + 1 }

/-- The time stamp stays that of the first exception. -/
theorem MoCounter.count_count (t u : Nat) : ((MoCounter.mk 0 0).count t |>.count u).leftZeroAt = t :=
  rfl

/-- The MME sends a non zero counter. -/
@[req "REQ-29274-7.2.7-194"]
def mmeMoCounter (c : MoCounter) (i : Interface) : Option MoCounter :=
  if i == .s11 && c.value != 0 then some c else none

/-- The SGW passes it on. -/
@[req "REQ-29274-7.2.7-196"]
def sgwMoCounter (received : Option MoCounter) (i : Interface) : Option MoCounter :=
  if toPgw i then received else none

/-- The ePDG sends the WLAN location and its timestamp when the UE updates its
IPsec tunnel. -/
@[req "REQ-29274-7.2.7-200" "REQ-29274-7.2.7-201"]
def epdgWlanElement (tunnelUpdate : Bool) (available : Option Nat) (i : Interface) :
    Option Nat :=
  if i == .s2b && tunnelUpdate then available else none

/-! ## Secondary RAT usage -/

/-- A report from the eNodeB at an X2 handover keeping the SGW, an S1 handover
keeping MME and SGW, or an E-RAB modification. -/
@[req "REQ-29274-7.2.7-202"]
def usageReport (configured received : Bool) (t : Trigger) (mmeChange sgwChange : Bool)
    (i : Interface) : Bool :=
  i == .s11 && configured && received &&
    ((t == .x2Handover && !sgwChange) || (t == .s1Handover && !mmeChange && !sgwChange) ||
      t == .erabModification)

/-- A report received from the source MME at an S1 handover with MME
relocation. -/
@[req "REQ-29274-7.2.7-203"]
def relocatedUsageReport (receivedFromSource : Bool) (t : Trigger) (mmeChange : Bool)
    (i : Interface) : Bool :=
  i == .s11 && receivedFromSource && t == .s1Handover && mmeChange

/-- With SGW relocation the report is for the source SGW: IRSGW is 0. -/
@[req "REQ-29274-7.2.7-204"]
def usageIrsgw (t : Trigger) (sgwChange : Bool) : Option Bool :=
  if t == .s1Handover && sgwChange then some false else none

/-! ## Bearer context endpoints -/

/-- The eNodeB S1-U endpoint on S11: the procedures that set up or keep an S1-U
tunnel. -/
@[req "REQ-29274-7.2.7-212"]
def enodebEndpoint (s1uUsed tunnelSetup connected : Bool) (t : Trigger) (i : Interface) : Bool :=
  i == .s11 && s1uUsed &&
    ([Trigger.eutranAttach, .handoverNon3gppToEutran, .serviceRequest,
        .connectionResume].contains t ||
      ((t == .tau || isHandover t) && tunnelSetup) || connected ||
      (t == .ciotData && tunnelSetup))

/-- A node that knows its access node has both IP versions sends both
addresses. -/
@[req "REQ-29274-7.2.7-213" "REQ-29274-7.2.7-217" "REQ-29274-7.2.7-220"]
def endpointAddresses (supportsBoth : Bool) (ipv4 ipv6 chosen : Nat) : List Nat :=
  if supportsBoth then [ipv4, ipv6] else [chosen]

/-- With one address the SGW assumes the other version is not supported: whether
IPv4 and IPv6 are. -/
@[req "REQ-29274-7.2.7-214" "REQ-29274-7.2.7-218" "REQ-29274-7.2.7-221"]
def peerSupports (ipv4 ipv6 : Option Nat) : Bool × Bool := (ipv4.isSome, ipv6.isSome)

/-- The SGW's S5/S8 user plane endpoint at a handover, TAU or RAU with SGW
change. -/
@[req "REQ-29274-7.2.7-215"]
def sgwUserEndpoint (t : Trigger) (sgwChange : Bool) (i : Interface) : Bool :=
  toPgw i && isMobility t && sgwChange

/-- The RNC's S12 or the SGSN's S4-U endpoint on S4, when that interface is used
and the endpoint is available. -/
@[req "REQ-29274-7.2.7-216" "REQ-29274-7.2.7-219"]
def sgsnSideEndpoint (used : Bool) (available : Option Nat) (i : Interface) : Option Nat :=
  if i == .s4 && used then available else none

/-- The MME's S11-U endpoint when S11-U is used: for CIoT data, for any procedure
on an established tunnel, and at a TAU or RAU with SGW change that forwards
buffered data of a Control Plane Only connection. -/
@[req "REQ-29274-7.2.7-222"]
def s11uEndpoint (s11uUsed established sgwChange forwardsBuffered controlPlaneOnly : Bool)
    (t : Trigger) (i : Interface) : Bool :=
  i == .s11 && s11uUsed &&
    (t == .ciotData || established ||
      (isUpdate t && sgwChange && forwardsBuffered && controlPlaneOnly))

/-- It may also be sent at a TAU keeping the SGW when the MME needs the
tunnel. -/
@[req "REQ-29274-7.2.7-223"]
def tauS11uEndpoint (s11uUsed needed sgwChange : Bool) (t : Trigger) (i : Interface) :
    Presence :=
  if i == .s11 && s11uUsed && needed && t == .tau && !sgwChange then .may else .none

end FiveGLean.TS29274.ModifyBearer
