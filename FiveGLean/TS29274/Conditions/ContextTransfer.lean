/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.CreateSessionResponse
import FiveGLean.TS29274.MobilityRules

/-!
# TS 29.274 clauses 7.3.5 to 7.3.7: what a context transfer carries

The new node asks the old one for the context of the UE with a Context Request,
the old node answers with a Context Response and the new node acknowledges it.
Each rule takes the facts its condition names and returns what is sent. The nodes
are those of `MobilityRules`.
-/

namespace FiveGLean.TS29274.ContextTransfer

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.MobilityRules (Node)
open FiveGLean.TS29274.Transport (Interface)

/-- The sender is an MME or an SGSN. -/
def eps (n : Node) : Bool := n == .mme || n == .sgsn

/-! ## Context Request: identity of the UE -/

/-- The identity elements a new node puts in the request. -/
inductive Element where
  | guti | completeTauRequest | rai | ptmsi | ptmsiSignature
  deriving DecidableEq, Repr

/-- What the new node includes: an MME follows the node type the UE's identity
points to, an SGSN sends RAI and P-TMSI, and an AMF that got a mapped GUTI sends
the GUTI and the request message. -/
@[req "REQ-29274-7.3.5-004" "REQ-29274-7.3.5-009"]
def requestElements (sender : Node) (oldIsMme : Bool) : List Element :=
  match sender with
  | .mme => if oldIsMme then [.guti, .completeTauRequest]
      else [.rai, .ptmsi, .ptmsiSignature]
  | .sgsn => [.rai, .ptmsi, .ptmsiSignature]
  | .amf => if oldIsMme then [.guti, .completeTauRequest] else []
  | _ => []

/-- An old AMF builds the 5G-GUTI from the GUTI and looks the context up by it. -/
@[req "REQ-29274-7.3.5-010" "REQ-29274-7.3.8-014"]
def findByGuti {α : Type} (toFiveG : Nat → Nat) (contexts : List (Nat × α)) (guti : Nat) :
    Option α :=
  (contexts.find? fun c => c.1 == toFiveG guti).map (·.2)

/-- The IMSI of a UE that was authenticated. -/
@[req "REQ-29274-7.3.5-014"]
def requestImsi (authenticated : Bool) (imsi : Nat) : Option Nat :=
  if authenticated then some imsi else none

/-- The GUTI from a new MME or AMF on S10 and N26 when there is no IMSI, and on
S10 during SRVCC when available. -/
@[req "REQ-29274-7.3.5-015" "REQ-29274-7.3.5-016"]
def requestGuti (sender : Node) (i : Interface) (imsiPresent srvcc : Bool)
    (guti : Option Nat) : Option Nat :=
  if (sender == .mme || sender == .amf) && (i == .s10 || i == .n26) && !imsiPresent then guti
  else if i == .s10 && srvcc then guti
  else none

/-- The RAI on S3 and S16 when the identity points to an old SGSN, and during
SRVCC when available. -/
@[req "REQ-29274-7.3.5-017" "REQ-29274-7.3.5-018"]
def requestRai (i : Interface) (oldIsSgsn srvcc : Bool) (rai : Option Nat) : Option Nat :=
  if (i == .s3 || i == .s16) && (oldIsSgsn || srvcc) then rai else none

/-- The P-TMSI on S3 and S16 when there is no IMSI, and during SRVCC when
available. -/
@[req "REQ-29274-7.3.5-019" "REQ-29274-7.3.5-020"]
def requestPtmsi (i : Interface) (imsiPresent srvcc : Bool) (ptmsi : Option Nat) : Option Nat :=
  if (i == .s3 || i == .s16) && (!imsiPresent || srvcc) then ptmsi else none

/-- The P-TMSI Signature the UE sent, on S3 and S16 when there is no IMSI, and
during SRVCC when available. -/
@[req "REQ-29274-7.3.5-021" "REQ-29274-7.3.5-022"]
def requestSignature (i : Interface) (imsiPresent srvcc : Bool) (fromUe : Option Nat) :
    Option Nat :=
  if (i == .s3 || i == .s16) && (!imsiPresent || srvcc) then fromUe else none

/-- The Complete TAU Request Message a new MME or AMF has, which the old one may
use to check integrity. -/
@[req "REQ-29274-7.3.5-023"]
def completeTauRequest (sender : Node) (message : Option (List UInt8)) :
    Option (List UInt8) :=
  if sender == .mme || sender == .amf then message else none

/-! ## Context Request: relaying inside an SGSN pool -/

/-- The fields of a request that a pool of SGSNs handles. -/
structure Relayed where
  address : Nat
  udpPort : Option Nat
  hopCounter : Option Nat
  deriving DecidableEq, Repr

/-- The relaying SGSN leaves the address, which is the source address of the
first packet, adds the source port if there is none, and counts the hop: it
decrements a counter, or may start one at one below the maximum. -/
@[req "REQ-29274-7.3.5-024" "REQ-29274-7.3.5-025" "REQ-29274-7.3.5-028"]
def relay (maximum sourcePort : Nat) (addCounter : Bool) (m : Relayed) : Relayed :=
  { address := m.address
    udpPort := some (m.udpPort.getD sourcePort)
    hopCounter := match m.hopCounter with
      | some n => some (n - 1)
      | none => if addCounter then some (maximum - 1) else none }

/-- The old SGSN answers to the relayed source port. -/
@[req "REQ-29274-7.3.5-026" "REQ-29274-7.3.1-091" "REQ-29274-7.3.8-022"]
def responsePort (relayedPort : Option Nat) (usual : Nat) : Nat := relayedPort.getD usual

/-! ## Indication element of the three messages -/

/-- The Indication element is sent when one of its flags is set. -/
@[req "REQ-29274-7.3.5-027" "REQ-29274-7.3.6-016" "REQ-29274-7.3.6-085"
  "REQ-29274-7.3.7-003"]
def indicationPresent (flags : List Bool) : Bool := flags.any id

/-- An MME or SGSN names itself on S3 when both it and its SGW support ISR. -/
@[req "REQ-29274-7.3.5-030" "REQ-29274-7.3.5-031" "REQ-29274-7.3.6-041"
  "REQ-29274-7.3.6-042"]
def isrNodeName (sender : Node) (supportsIsr sgwSupportsIsr : Bool) (i : Interface) : Bool :=
  i == .s3 && eps sender && supportsIsr && sgwSupportsIsr

/-- How a target node may identify itself for location services. -/
inductive LcsElement where
  | sgsnNumber | mmeIdentifier
  deriving DecidableEq, Repr

/-- A target S4-SGSN may send its SGSN Number, a target MME its identifier. -/
@[req "REQ-29274-7.3.5-032" "REQ-29274-7.3.5-033" "REQ-29274-7.3.5-034"]
def lcsElement : Node → Option LcsElement
  | .sgsn => some .sgsnNumber
  | .mme => some .mmeIdentifier
  | _ => none

/-- The CIoT optimizations a node says it supports. -/
structure Ciot where
  awopdn : Bool
  sgnipdn : Bool
  scnipdn : Bool
  ihcsi : Bool
  deriving DecidableEq, Repr

/-- A new MME or SGSN sends what it supports when that is something; a new AMF on
N26 always sends AWOPDN, and SGNIPDN with Unstructured or Ethernet sessions. -/
@[req "REQ-29274-7.3.5-035" "REQ-29274-7.3.5-036"]
def ciotSupportSent (sender : Node) (own : Ciot) (nonIpSessions : Bool) (i : Interface) :
    Option Ciot :=
  if sender == .amf && i == .n26 then
    some { awopdn := true, sgnipdn := nonIpSessions, scnipdn := false, ihcsi := false }
  else if eps sender && (i == .s10 || i == .s3 || i == .s16 || i == .n26) &&
      (own.awopdn || own.sgnipdn || own.scnipdn || own.ihcsi) then some own
  else none

/-! ## Context Response: rejection for CIoT reasons -/

/-- The connections the UE has at the old node: those through SGW and PGW (or PDU
sessions at an AMF) by type, and SCEF connections. -/
structure Connections where
  ip : Bool
  nonIp : Bool
  ethernet : Bool
  scef : Bool
  deriving DecidableEq, Repr

/-- The cause "Request Rejected" when the old node supports CIoT optimizations,
the target MME cannot keep a UE without a PDN connection, and none of the UE's
connections can move there. -/
@[req "REQ-29274-7.3.6-003"]
def ciotRejection (source : Node) (sourceCiot targetIsMme : Bool) (target : Ciot)
    (c : Connections) : Option Nat :=
  let nonIpOnly := !c.ip && !c.ethernet && c.nonIp
  let viaSgw := c.ip || c.nonIp || c.ethernet
  let stranded :=
    if source == .amf then
      !viaSgw || (!c.ip && !target.sgnipdn)
    else
      (!viaSgw && !c.scef) || (nonIpOnly && !c.scef && !target.sgnipdn) ||
        (!viaSgw && c.scef && !target.scnipdn) ||
        (nonIpOnly && c.scef && !target.sgnipdn && !target.scnipdn)
  if sourceCiot && targetIsMme && !target.awopdn && stranded then
    some CauseValue.requestRejected
  else none

/-- A UE with only Ethernet connections is rejected by the old MME when the
target is an SGSN, or an MME without Ethernet support. -/
@[req "REQ-29274-7.3.6-004"]
def ethernetRejection (source : Node) (targetIsSgsn targetEthpdn : Bool) (c : Connections) :
    Option Nat :=
  if source == .mme && (targetIsSgsn || !targetEthpdn) && c.ethernet && !c.ip && !c.nonIp &&
      !c.scef then some CauseValue.requestRejected
  else none

/-! ## Context Response: the UE -/

/-- How the IMSI of the response is to be used. -/
inductive ImsiUse where
  | absent | identifier | notIdentifier
  deriving DecidableEq, Repr

/-- The IMSI is left out for a UICC-less emergency or RLOS UE, and is not an
identifier when such a UE's IMSI was not authenticated. -/
@[req "REQ-29274-7.3.6-005" "REQ-29274-7.3.6-006" "REQ-29274-7.3.1-015" "REQ-29274-7.3.1-016"]
def responseImsi (emergencyOrRlos uiccless authenticated : Bool) : ImsiUse :=
  if emergencyOrRlos && uiccless then .absent
  else if emergencyOrRlos && !authenticated then .notIdentifier
  else .identifier

/-- The MM Context and the old node's F-TEID go with an accepting cause. -/
@[req "REQ-29274-7.3.6-007" "REQ-29274-7.3.6-011" "REQ-29274-7.3.2-004" "REQ-29274-7.3.9-004"]
def sentOnAcceptance (cause : Nat) : Bool := cause == CauseValue.requestAccepted

/-- PDN Connections are included when the UE has one through SGW and PGW at an
MME or SGSN, or a PDU session at an AMF. -/
@[req "REQ-29274-7.3.6-008"]
def pdnConnectionsPresent (sender : Node) (viaSgw pduSession : Bool) : Bool :=
  if sender == .amf then pduSession else eps sender && viaSgw

/-- A PDN type of a transferred connection. -/
inductive PdnType where
  | ip | nonIp | ethernet
  deriving DecidableEq, Repr

/-- To a target without SGi non-IP support only IP connections are sent. -/
@[req "REQ-29274-7.3.6-009" "REQ-29274-7.3.1-018"]
def transferredConnections {α : Type} (targetSgnipdn : Bool) (cs : List (PdnType × α)) :
    List (PdnType × α) :=
  if targetSgnipdn then cs else cs.filter (·.1 == .ip)

/-- The SGW's F-TEID and node name go when the old MME or SGSN uses a SGW, except
with a pending triggered SGW restoration, on S16 without an active PDP context,
and on S10 or N26 without a connection through SGW and PGW. An old AMF never
sends them. -/
@[req "REQ-29274-7.3.6-012" "REQ-29274-7.3.6-013" "REQ-29274-7.3.6-014"
  "REQ-29274-7.3.6-015"]
def sgwIdentified (sender : Node) (sgwUsed restorationPending activePdp viaSgw : Bool)
    (i : Interface) : Bool :=
  eps sender && sgwUsed && !restorationPending && !(i == .s16 && !activePdp) &&
    !((i == .s10 || i == .n26) && !viaSgw)

/-! ## Context Response: indication flags about the UE -/

/-- ISR capability with an accepting cause (ISRSI). -/
@[req "REQ-29274-7.3.6-017"]
def isrSupportedFlag (cause : Nat) (isrCapability : Bool) : Bool :=
  cause == CauseValue.requestAccepted && isrCapability

/-- An unauthenticated IMSI of an emergency or RLOS attached UE. -/
@[req "REQ-29274-7.3.6-018" "REQ-29274-7.3.1-028"]
def unauthenticatedImsiFlag (authenticated emergencyOrRlos : Bool) : Bool :=
  !authenticated && emergencyOrRlos

/-- The source MME or SGSN supports location and CSG change reporting. -/
@[req "REQ-29274-7.3.6-019" "REQ-29274-7.3.6-020" "REQ-29274-7.3.1-029" "REQ-29274-7.3.1-030"]
def reportingSupportFlags (sender : Node) (location csg : Bool) : Bool × Bool :=
  (eps sender && location, eps sender && csg)

/-- ISR was activated before the UE moved, on S10 and S16. -/
@[req "REQ-29274-7.3.6-021"]
def isrActivatedFlag (isrActivated : Bool) (i : Interface) : Bool :=
  (i == .s10 || i == .s16) && isrActivated

/-- MDT is allowed, in an inter MME TAU over S10. -/
@[req "REQ-29274-7.3.6-022" "REQ-29274-7.3.1-031"]
def mdtAllowedFlag (interMmeTau mdtAllowed : Bool) (i : Interface) : Bool :=
  i == .s10 && interMmeTau && mdtAllowed

/-- Both ends support the triggered SGW restoration and the SGW was not yet
relocated after it failed. -/
@[req "REQ-29274-7.3.6-023"]
def sgwRestorationFlag (sourceSupports targetSupports relocated : Bool) : Bool :=
  sourceSupports && targetSupports && !relocated

/-- The UE was recently subject to CSFB, or the handover is due to it, and the
MME is configured to bring the UE back to the last used PLMN. -/
@[req "REQ-29274-7.3.6-024" "REQ-29274-7.3.1-032"]
def csfbReturnFlag (configured csfbRelated : Bool) (i : Interface) : Bool :=
  i == .s3 && configured && csfbRelated

/-- Downlink data buffered in the old SGW or SMF must be forwarded: in a TAU or
RAU, or an idle mode move between 5GS and EPS with forwarding, while the
buffering time has not expired. -/
@[req "REQ-29274-7.3.6-025"]
def bufferedDataFlag (tauRau idleInterSystemForwarding expired : Bool) (i : Interface) : Bool :=
  (i == .s3 || i == .s10 || i == .s16 || i == .n26) && (tauRau || idleInterSystemForwarding) &&
    !expired

/-- A mobile terminated short message is pending at the SMS-GMSC. -/
@[req "REQ-29274-7.3.6-026" "REQ-29274-7.3.1-033"]
def pendingSmsFlag (pending : Bool) (i : Interface) : Bool :=
  (i == .s10 || i == .s16 || i == .s3) && pending

/-- The UE is known to be an LTE-M UE, or an LTE-M satellite UE. -/
@[req "REQ-29274-7.3.6-027" "REQ-29274-7.3.6-029" "REQ-29274-7.3.1-034" "REQ-29274-7.3.1-039"]
def lteMFlags (sender : Node) (lteM satellite : Bool) : Bool × Bool :=
  let knows := sender == .mme || sender == .amf
  (knows && lteM, knows && satellite)

/-- On N26 an MME or AMF may ask for a later return to the last used PLMN. -/
@[req "REQ-29274-7.3.6-028" "REQ-29274-7.3.1-035"]
def preferredReturn (sender : Node) (i : Interface) : Presence :=
  if i == .n26 && (sender == .mme || sender == .amf) then .may else .none

/-- The UE is attached in EPS, and for the Disaster Roaming service. -/
@[req "REQ-29274-7.3.6-030" "REQ-29274-7.3.1-040"]
def disasterRoamingFlag (attachedInEps forDisasterRoaming : Bool) : Bool :=
  attachedInEps && forDisasterRoaming

/-! ## Context Response: tracing -/

/-- The two trace elements. -/
inductive TraceElement where
  | trace | extendedTrace
  deriving DecidableEq, Repr

/-- With an active session trace: Trace Information on S10, S16 and S3, Extended
Trace Information on N26. -/
@[req "REQ-29274-7.3.6-031" "REQ-29274-7.3.6-059" "REQ-29274-7.3.1-057" "REQ-29274-7.3.1-093"]
def traceElement (active : Bool) (i : Interface) : Option TraceElement :=
  if !active then none
  else if i == .s10 || i == .s16 || i == .s3 then some .trace
  else if i == .n26 then some .extendedTrace
  else none

/-- The Trace Collection Entity URI that may accompany a trace element, with the
consumer URI for streaming reports. -/
@[req "REQ-29274-7.3.6-066" "REQ-29274-7.3.6-067" "REQ-29274-7.3.1-100" "REQ-29274-7.3.1-101"]
def traceUri (active traceIncluded : Bool) (consumer : Option (List UInt8)) (i : Interface) :
    Option (List UInt8) :=
  if active && traceIncluded && (i == .s10 || i == .s16 || i == .s3 || i == .n26) then consumer
  else none

/-- A receiver that streams ignores the collection entity's address when a URI
came. -/
@[req "REQ-29274-7.3.6-068" "REQ-29274-7.3.1-102" "REQ-29274-7.3.9-017"]
def collectionAddress (supportsStreaming uriPresent : Bool) (address : Nat) : Option Nat :=
  if supportsStreaming && uriPresent then none else some address

/-! ## Context Response: registrations, subscription data and reports -/

/-- The S101 and S102 addresses, only after the respective pre-registration at
the old MME. -/
@[req "REQ-29274-7.3.6-032" "REQ-29274-7.3.6-033" "REQ-29274-7.3.1-049" "REQ-29274-7.3.1-050"]
def preRegistrationAddresses (hrpd oneXrtt : Bool) (s101 s102 : Nat) : Option Nat × Option Nat :=
  (if hrpd then some s101 else none, if oneXrtt then some s102 else none)

/-- An MME, SGSN or AMF sends the subscribed RFSP index when it received one,
and the index in use when it supports the feature. -/
@[req "REQ-29274-7.3.6-034" "REQ-29274-7.3.6-035" "REQ-29274-7.3.1-058" "REQ-29274-7.3.1-059"]
def rfspIndices (sender : Node) (subscribed : Option Nat) (supports : Bool) (inUse : Nat) :
    Option Nat × Option Nat :=
  if eps sender || sender == .amf then (subscribed, if supports then some inUse else none)
  else (none, none)

/-- The remaining validity of the RFSP index in use, from a 5GS to EPS move and
the MME moves after it, while it has not expired. -/
@[req "REQ-29274-7.3.6-036" "REQ-29274-7.3.6-037" "REQ-29274-7.3.1-060" "REQ-29274-7.3.1-061"]
def rfspValidity (sender : Node) (fromFiveGs : Bool) (remaining : Nat) : Option (Presence × Nat) :=
  if (sender == .mme || sender == .amf) && fromFiveGs && remaining != 0 then
    some (.may, remaining)
  else none

/-- An AMF ignores that time when an MME sends it. -/
@[req "REQ-29274-7.3.6-038" "REQ-29274-7.3.1-062"]
def rfspValidityRead (sender receiver : Node) (remaining : Nat) : Option Nat :=
  if sender == .mme && receiver == .amf then none else some remaining

/-- The UE Time Zone when the old node has it. -/
@[req "REQ-29274-7.3.6-039" "REQ-29274-7.3.6-074" "REQ-29274-7.3.1-065" "REQ-29274-7.3.1-109"]
def ueTimeZone (sender : Node) (zone : Option Nat) : Option Nat :=
  if eps sender || sender == .amf then zone else none

/-- The APN Restriction, when available, from a source MME or SGSN. -/
@[req "REQ-29274-7.3.6-073" "REQ-29274-7.3.1-108"]
def apnRestriction (sender : Node) (value : Option Nat) : Option Nat :=
  if eps sender then value else none

/-- The MDT configuration on S10 in an inter MME TAU or S1 based handover: the LTE one for immediate
MDT, and the NR one when there is one. -/
@[req "REQ-29274-7.3.6-040" "REQ-29274-7.3.6-065" "REQ-29274-7.3.1-074" "REQ-29274-7.3.1-099"]
def mdtConfigurations (interMmeMobility immediate nrAvailable : Bool) (i : Interface) : Bool × Bool :=
  let moving := i == .s10 && interMmeMobility
  (moving && immediate, moving && nrAvailable)

/-- The last User CSG Information reported to the PGW, on S3, S10 and S16. -/
@[req "REQ-29274-7.3.6-043" "REQ-29274-7.3.6-044" "REQ-29274-7.3.1-077" "REQ-29274-7.3.1-078"]
def userCsgInfo (lastReported : Option Nat) (i : Interface) : Option Nat :=
  if i == .s3 || i == .s10 || i == .s16 then lastReported else none

/-- Monitoring events and their extensions that continue at the target. -/
@[req "REQ-29274-7.3.6-045" "REQ-29274-7.3.6-047" "REQ-29274-7.3.1-079" "REQ-29274-7.3.1-081"]
def monitoring (events extensions : List Nat) (i : Interface) : List Nat × List Nat :=
  if i == .s3 || i == .s10 || i == .s16 then (events, extensions) else ([], [])

/-- The UE Usage Type: from an MME or SGSN with Dedicated Core Networks on S3,
S10 and S16, or from an AMF on N26. The inner value is missing, and the length 0,
when the old node has none. -/
@[req "REQ-29274-7.3.6-049" "REQ-29274-7.3.6-050" "REQ-29274-7.3.6-051"]
def usageType (sender : Node) (dedicatedCore : Bool) (subscribed : Option Nat) (i : Interface) :
    Option (Option Nat) :=
  if eps sender && dedicatedCore && (i == .s3 || i == .s10 || i == .s16) then some subscribed
  else if sender == .amf && i == .n26 then some subscribed
  else none

/-- SCEF connections to a target that supports them: one that set SCNIPDN, or is
known to. -/
@[req "REQ-29274-7.3.6-052" "REQ-29274-7.3.1-086"]
def scefConnections (targetSupportsScef : Bool) (connections : List Nat) : List Nat :=
  if targetSupportsScef then connections else []

/-- The RAT the UE was camping on. -/
@[req "REQ-29274-7.3.6-054"]
def oldRat (sender : Node) (rat : Nat) (i : Interface) : Option Nat :=
  if (eps sender || sender == .amf) && (i == .s10 || i == .s16 || i == .s3 || i == .n26) then
    some rat
  else none

/-- Serving PLMN Rate Control from an old MME on S10 when it was enabled and
there is a connection of the kind the message names: Control Plane Only in a
Context Response, SCEF in a Forward Relocation Request. -/
@[req "REQ-29274-7.3.6-055" "REQ-29274-7.3.1-092"]
def servingPlmnRateControl (enabled hasSuchConnection : Bool) (i : Interface) : Bool :=
  i == .s10 && enabled && hasSuchConnection

/-- The MO Exception Data Counter not yet reported to the PGW. -/
structure ExceptionCounter where
  value : Nat
  firstIncrease : Nat
  deriving DecidableEq, Repr

/-- It goes on S10 while unreported and non zero, with the time it left 0. -/
@[req "REQ-29274-7.3.6-056" "REQ-29274-7.3.6-057"]
def exceptionCounter (unreported : ExceptionCounter) (i : Interface) : Option (Nat × Nat) :=
  if i == .s10 && unreported.value != 0 then
    some (unreported.value, unreported.firstIncrease)
  else none

/-- The rest of a running Service Gap Timer, on S10. -/
@[req "REQ-29274-7.3.6-058"]
def serviceGap (remaining : Nat) (i : Interface) : Option Nat :=
  if i == .s10 && remaining != 0 then some remaining else none

/-- The additional RRM policy indices on S10: the subscribed one if the HSS gave
it, the one in use if the MME supports the feature. -/
@[req "REQ-29274-7.3.6-060" "REQ-29274-7.3.6-061" "REQ-29274-7.3.1-094" "REQ-29274-7.3.1-095"]
def additionalRrm (subscribed : Option Nat) (supports : Bool) (inUse : Nat) (i : Interface) :
    Option Nat × Option Nat :=
  if i == .s10 then (subscribed, if supports then some inUse else none) else (none, none)

/-- The IWK-SCEF chosen for Monitoring Events, on S3 and S10. -/
@[req "REQ-29274-7.3.6-062" "REQ-29274-7.3.1-097"]
def iwkScef (selected : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if i == .s3 || i == .s10 then selected else none

/-- A stored Alternative IMSI, from an old MME on S10. -/
@[req "REQ-29274-7.3.6-063" "REQ-29274-7.3.1-098"]
def alternativeImsi (stored : Option Nat) (i : Interface) : Option Nat :=
  if i == .s10 then stored else none

/-- The MSISDN on S10 and N26. -/
@[req "REQ-29274-7.3.6-064" "REQ-29274-7.3.1-089"]
def msisdn (available : Option Nat) (i : Interface) : Option Nat :=
  if i == .s10 || i == .n26 then available else none

/-- The PLMN of a UE that faced a disaster, with the Disaster Roaming
indication. -/
@[req "REQ-29274-7.3.6-069" "REQ-29274-7.3.6-070" "REQ-29274-7.3.1-103" "REQ-29274-7.3.1-104"]
def disasterPlmn (indication : Bool) (uePlmn : Nat) : Option Nat :=
  if indication then some uePlmn else none

/-- Where a PLMN identity is carried towards the PGW. -/
inductive PlmnField where
  | ecgi | sai | cgi | tai | rai | uci | servingNetwork
  deriving DecidableEq, Repr

/-- In a shared network whose MME or SGSN and PGW are in the same PLMN, ECGI has
the Primary PLMN ID and SAI and CGI the Common one. TAI, RAI, UCI and Serving
Network have the Core Network Operator the UE is served by. -/
@[req "REQ-29274-7.3.6-071" "REQ-29274-7.3.6-072" "REQ-29274-7.3.1-105" "REQ-29274-7.3.1-106"]
def plmnIn (samePlmn : Bool) (primary common coreOperator : Nat) : PlmnField → Option Nat
  | .ecgi => if samePlmn then some primary else none
  | .sai | .cgi => if samePlmn then some common else none
  | .tai | .rai | .uci | .servingNetwork => some coreOperator

/-! ## Context Response: a PDN connection -/

/-- An IP address is left out when none of that version was assigned. -/
@[req "REQ-29274-7.3.6-075" "REQ-29274-7.3.6-076" "REQ-29274-7.3.1-110" "REQ-29274-7.3.1-111"]
def addresses (ipv4 ipv6 : Option Nat) : List Nat := ipv4.toList ++ ipv6.toList

/-- The PGW node name: from a source MME on N26, and otherwise whenever the
source node has the PGW FQDN. -/
@[req "REQ-29274-7.3.6-078" "REQ-29274-7.3.6-079" "REQ-29274-7.3.1-113" "REQ-29274-7.3.1-114"]
def pgwNodeName (sender : Node) (hasName : Bool) (i : Interface) : Presence :=
  if sender == .mme && i == .n26 then .shall
  else if (eps sender || sender == .amf) && hasName then .shall
  else .none

/-- Charging characteristics that came with the subscription: from the HSS at an
MME or SGSN, from the UDM through the SMF at an AMF. -/
@[req "REQ-29274-7.3.6-081" "REQ-29274-7.3.1-116"]
def chargingCharacteristics (sender : Node) (fromHss fromUdm : Option Nat) : Option Nat :=
  if eps sender then fromHss else if sender == .amf then fromUdm else none

/-- The Change, CSG and H(e)NB reporting actions the source MME or SGSN has. -/
@[req "REQ-29274-7.3.6-082" "REQ-29274-7.3.6-083" "REQ-29274-7.3.6-084"]
def reportingActions (sender : Node) (change csg henb : Option Nat) :
    Option Nat × Option Nat × Option Nat :=
  if eps sender then (change, csg, henb) else (none, none, none)

/-- The subscribed QoS changed while the UE was idle with ISR active. -/
@[req "REQ-29274-7.3.6-086"]
def qosChangedFlag (changed idle isrActivated : Bool) : Bool := changed && idle && isrActivated

/-- Location and CSG change reporting that the source both supports and told the
PGW about. -/
@[req "REQ-29274-7.3.6-087" "REQ-29274-7.3.6-088" "REQ-29274-7.3.1-121" "REQ-29274-7.3.1-122"]
def reportingToldFlags (location locationTold csg csgTold : Bool) : Bool × Bool :=
  (location && locationTold, csg && csgTold)

/-- The HSS changed the subscribed QoS and the report to the PGW waits for the UE
to be reachable. -/
@[req "REQ-29274-7.3.6-089"]
def pendingSubscriptionFlag (received reported reachable : Bool) : Bool :=
  received && !reported && !reachable

/-- Network initiated signalling is pending, and the PGW marked the connection
delay tolerant. -/
@[req "REQ-29274-7.3.6-090" "REQ-29274-7.3.6-091"]
def connectionFlags (sender : Node) (pending delayTolerant : Bool) : Bool × Bool :=
  (eps sender && pending, eps sender && delayTolerant)

/-- Extended PCO: on S10 and N26 when the UE and the source MME support it, and
on N26 in an idle mode move or handover from 5GS to EPS. -/
@[req "REQ-29274-7.3.6-092" "REQ-29274-7.3.6-093" "REQ-29274-7.3.1-124" "REQ-29274-7.3.1-125"]
def extendedPcoFlag (ue mme fromFiveGs : Bool) (i : Interface) : Bool :=
  ((i == .s10 || i == .n26) && ue && mme) || (i == .n26 && fromFiveGs)

/-- The connection is Control Plane Only, or on S10 cannot be moved to 5GS over
N26. -/
@[req "REQ-29274-7.3.6-094" "REQ-29274-7.3.6-095" "REQ-29274-7.3.1-126"]
def connectionLimitFlags (controlPlaneOnly movableOverN26 : Bool) (i : Interface) :
    Bool × Bool :=
  (controlPlaneOnly, i == .s10 && !movableOverN26)

/-- A PDN connection restoration left to the target: a MME on S10, an AMF on N26
in an EPS to 5GS move. -/
@[req "REQ-29274-7.3.6-096" "REQ-29274-7.3.6-097" "REQ-29274-7.3.1-127" "REQ-29274-7.3.1-128"]
def restorationPendingFlag (targetRestores : Bool) (i : Interface) : Bool :=
  targetRestores && (i == .s10 || i == .n26)

/-- Signalling Priority when the UE asked for low access priority. -/
@[req "REQ-29274-7.3.6-098" "REQ-29274-7.3.1-129"]
def signallingPriority (sender : Node) (lowAccessPriority : Bool) (priority : Nat) : Option Nat :=
  if eps sender && lowAccessPriority then some priority else none

/-- Serving Network and Time Zone changes seen in a TAU or RAU without a node
change and not yet reported, as the two flags of Change to Report Flags. -/
structure Changes where
  servingNetwork : Bool
  timeZone : Bool
  deriving DecidableEq, Repr

/-- The element is sent when a flag applies. -/
@[req "REQ-29274-7.3.6-099" "REQ-29274-7.3.6-100" "REQ-29274-7.3.6-101"]
def changeToReport (sender : Node) (unreported : Changes) : Option Changes :=
  if eps sender && (unreported.servingNetwork || unreported.timeZone) then some unreported
  else none

/-- The Local Home Network ID while SIPTO at the Local Network with a stand-alone
gateway is active. -/
@[req "REQ-29274-7.3.6-102" "REQ-29274-7.3.1-133"]
def localHomeNetwork (sipto : Bool) (id : Nat) (i : Interface) : Option Nat :=
  if (i == .s3 || i == .s10 || i == .s16) && sipto then some id else none

/-- One Presence Reporting Area the PGW asked about: its identifier and the
elements the PGW gave. -/
structure ReportingArea where
  identifier : Nat
  elements : Option (List Nat)
  deriving DecidableEq

/-- One element per area the PGW asked the source to report on. -/
@[req "REQ-29274-7.3.6-103" "REQ-29274-7.3.6-104" "REQ-29274-7.3.6-106"]
def presenceAreas (pgwRequested : Bool) (areas : List ReportingArea) :
    List (Nat × Option (List Nat)) :=
  if pgwRequested then areas.map fun a => (a.identifier, a.elements) else []

/-- WLAN Offloadability when the source supports RAN rules and the UE may offload
for some RAT. -/
@[req "REQ-29274-7.3.6-107" "REQ-29274-7.3.1-138"]
def wlanOffloadability (supportsRanRules : Bool) (authorizedRats : List Nat) (i : Interface) :
    Bool :=
  (i == .s3 || i == .s10 || i == .s16) && supportsRanRules && !authorizedRats.isEmpty

/-- Remote UE contexts from a source MME on S10. -/
@[req "REQ-29274-7.3.6-108" "REQ-29274-7.3.1-139"]
def remoteUeContexts (contexts : List Nat) (i : Interface) : List Nat :=
  if i == .s10 then contexts else []

/-- The PDN Type of a non-IP or Ethernet connection that the new node can take
over SGi. -/
@[req "REQ-29274-7.3.6-110" "REQ-29274-7.3.1-141"]
def pdnType (t : PdnType) (newSupports : Bool) (i : Interface) : Option PdnType :=
  if (i == .s10 || i == .s3 || i == .s16 || i == .n26) && t != .ip && newSupports then some t
  else none

/-- Header compression negotiated with the UE, to a target that set IHCSI. -/
@[req "REQ-29274-7.3.6-111"]
def headerCompression (negotiated : Bool) (target : Ciot) (i : Interface) : Bool :=
  i == .s10 && negotiated && target.ihcsi

/-- PGW Change Info: to a target MME from a source AMF or MME, and to a target
AMF that must restore the connection at another PGW-C/SMF. -/
@[req "REQ-29274-7.3.6-112" "REQ-29274-7.3.6-113" "REQ-29274-7.3.1-143" "REQ-29274-7.3.1-144"]
def pgwChangeInfo (sender target : Node) (amfMustRestore : Bool) (info : Option Nat)
    (i : Interface) : Option Nat :=
  if target == .mme && (sender == .amf || sender == .mme) && (i == .s10 || i == .n26) then info
  else if sender == .mme && target == .amf && i == .n26 && amfMustRestore then info
  else none

/-- With a pending restoration, the new PGW-C/SMF address and node name. -/
@[req "REQ-29274-7.3.6-114" "REQ-29274-7.3.6-115" "REQ-29274-7.3.1-145" "REQ-29274-7.3.1-146"]
def newPgw (restorationPending : Bool) (address : Option Nat) (name : Option (List UInt8)) :
    Option Nat × Option (List UInt8) :=
  if restorationPending then (address, name) else (none, none)

/-- The UP Security Policy an old MME has on S10, or an old AMF on N26. -/
@[req "REQ-29274-7.3.6-116" "REQ-29274-7.3.6-117" "REQ-29274-7.3.1-147" "REQ-29274-7.3.1-148"]
def upSecurityPolicy (sender : Node)
    (policy : Option CreateSessionResponse.IntegrityPolicy) (i : Interface) :
    Option CreateSessionResponse.IntegrityPolicy :=
  if (sender == .mme && i == .s10) || (sender == .amf && i == .n26) then policy else none

/-! ## Context Response: the set of the PGW-C/SMF -/

open FiveGLean.TS29274.CreateSessionResponse (PgwSet changeInfo)

/-- From a source MME, the set FQDN and the alternative addresses of its other
members. -/
@[req "REQ-29274-7.3.6-131" "REQ-29274-7.3.6-132" "REQ-29274-7.3.6-133"
  "REQ-29274-7.3.6-134"]
def setNameAndAddresses (sender : Node) (sets : List PgwSet) (own : Nat) :
    Option (List UInt8 × List Nat) :=
  if sender == .mme then (changeInfo sets own).map fun s => (s.1, s.2.1) else none

/-- From a source MME, the alternative FQDNs of the set and the Group Id of the
connection. -/
@[req "REQ-29274-7.3.6-136" "REQ-29274-7.3.6-137" "REQ-29274-7.3.6-139"
  "REQ-29274-7.3.6-140"]
def setNamesAndGroup (sender : Node) (sets : List PgwSet) (own : Nat) (group : Option Nat) :
    Option (List (List UInt8)) × Option Nat :=
  if sender == .mme then ((changeInfo sets own).map (·.2.2), group) else (none, none)

/-! ## Context Response: a bearer context -/

/-- A bearer has a TFT when packet filters are defined for it. -/
@[req "REQ-29274-7.3.6-119" "REQ-29274-7.3.1-150"]
def bearerTft (filters : List (List UInt8)) : Option (List (List UInt8)) :=
  if filters.isEmpty then none else some filters

/-- The SGW's user plane F-TEID, left out while a triggered SGW restoration is
pending. Over N26 the SMF puts a reserved TEID and address, all zero. -/
@[req "REQ-29274-7.3.6-120" "REQ-29274-7.3.6-121" "REQ-29274-7.3.1-151" "REQ-29274-7.3.1-152"]
def sgwUserFteid (restorationPending : Bool) (teid address : Nat) (i : Interface) :
    Option (Nat × Nat) :=
  if restorationPending then none
  else if i == .n26 then some (0, 0)
  else some (teid, address)

/-- The PGW's user plane F-TEID with GTP on S5/S8. -/
@[req "REQ-29274-7.3.6-122" "REQ-29274-7.3.1-153"]
def pgwUserFteid (gtp : Bool) (fteid : Nat × Nat) : Option (Nat × Nat) :=
  if gtp then some fteid else none

/-- With PMIP, the PGW's alternate user plane address and uplink GRE key when it
differs from the control plane address. -/
@[req "REQ-29274-7.3.6-123" "REQ-29274-7.3.6-124" "REQ-29274-7.3.1-154" "REQ-29274-7.3.1-155"]
def pmipUserFteid (controlAddress : Nat) (alternate : Option Nat) (uplinkGreKey : Nat) :
    Option (Nat × Nat) :=
  (alternate.filter (· != controlAddress)).map (·, uplinkGreKey)

/-- The BSS container: its type, 2, and what is available of Packet Flow Id,
Radio Priority, SAPI and PS handover XID parameters. -/
@[req "REQ-29274-7.3.6-125" "REQ-29274-7.3.6-126" "REQ-29274-7.3.1-156" "REQ-29274-7.3.1-157"]
def bssContainer (packetFlow radioPriority sapi xid : Option Nat) : Nat × List Nat :=
  (2, packetFlow.toList ++ radioPriority.toList ++ sapi.toList ++ xid.toList)

/-- The Transaction Identifier: on S3, S10 and S16 for a UE with GERAN or UTRAN
modes, and over N26 it should go when one is stored. -/
@[req "REQ-29274-7.3.6-127" "REQ-29274-7.3.6-128" "REQ-29274-7.3.6-129" "REQ-29274-7.3.1-158"]
def transactionIdentifier (geranUtran stored : Bool) (i : Interface) : Presence :=
  if (i == .s3 || i == .s10 || i == .s16) && geranUtran then .shall
  else if i == .n26 && stored then .should
  else .none

/-! ## Context Acknowledge -/

/-- SGW Change Indication: a new SGW was chosen, on S3, S10 and S16, and in an
idle mode move between 5GS and EPS on N26. -/
@[req "REQ-29274-7.3.7-004" "REQ-29274-7.3.7-005"]
def sgwChangeFlag (newSgw idleInterSystem : Bool) (i : Interface) : Bool :=
  ((i == .s3 || i == .s10 || i == .s16) && newSgw) || (i == .n26 && idleInterSystem)

/-- The ISR activation flag on S3 with an accepting cause and ISR activated. -/
@[req "REQ-29274-7.3.7-007"]
def isrActivationFlag (cause : Nat) (isrActivated : Bool) (i : Interface) : Bool :=
  i == .s3 && cause == CauseValue.requestAccepted && isrActivated

/-- With that flag the old system keeps the UE's contexts. -/
@[req "REQ-29274-7.3.7-006"]
def oldContexts (israi : Bool) (contexts : List Nat) : List Nat :=
  if israi then contexts else []

/-- The same IWK-SCEF was chosen by the target MME or SGSN. -/
@[req "REQ-29274-7.3.7-008" "REQ-29274-7.3.3-006"]
def sameIwkScefFlag (sourceScef : Option (List UInt8)) (targetScef : List UInt8) : Bool :=
  sourceScef == some targetScef

/-- Where the forwarding F-TEID goes. -/
inductive ForwardingPlace where
  | message | bearerContexts
  deriving DecidableEq, Repr

/-- When buffered downlink data is to be forwarded: in the message for one
transferred bearer, in bearer contexts for several. -/
@[req "REQ-29274-7.3.7-009" "REQ-29274-7.3.7-011"]
def forwardingPlace (bdwi sgwChangeWithForwarding idleInterSystem : Bool) (bearers : Nat) :
    Option ForwardingPlace :=
  if bdwi && (sgwChangeWithForwarding || idleInterSystem) then
    if bearers == 1 then some .message else if bearers > 1 then some .bearerContexts else none
  else none

/-- The interface types the forwarding F-TEID should have. -/
@[req "REQ-29274-7.3.7-010" "REQ-29274-7.3.7-017"]
def recommendedForwardingType (interfaceType : Nat) : Bool := [23, 0, 3, 15].contains interfaceType

/-- With a pending short message a target SGSN gives its SGSN number on S16 and
S3, and a target MME its MME number on S10 and S3. -/
@[req "REQ-29274-7.3.7-013" "REQ-29274-7.3.7-014" "REQ-29274-7.3.2-030" "REQ-29274-7.3.2-033"]
def smsNodeNumber (pmtsmi : Bool) (target : Node) (i : Interface) : Bool :=
  pmtsmi &&
    ((target == .sgsn && (i == .s16 || i == .s3)) || (target == .mme && (i == .s10 || i == .s3)))

/-- And its identifier when it supports Gdd (an S4-SGSN on S16 and S3) or SGd (a
MME on S10 and S3). -/
@[req "REQ-29274-7.3.7-015" "REQ-29274-7.3.7-016" "REQ-29274-7.3.2-034" "REQ-29274-7.3.2-035"]
def smsNodeIdentifier (pmtsmi : Bool) (target : Node) (supportsDirect : Bool) (i : Interface) :
    Bool :=
  pmtsmi && supportsDirect &&
    ((target == .sgsn && (i == .s16 || i == .s3)) || (target == .mme && (i == .s10 || i == .s3)))

end FiveGLean.TS29274.ContextTransfer
