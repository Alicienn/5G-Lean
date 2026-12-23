/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.CreateBearer
import FiveGLean.TS29274.Conditions.MobilityNotices
import FiveGLean.TS29274.SessionResponse

/-!
# TS 29.274 clauses 7.2.4, 7.2.8 and 7.2.10.1: the bearer and session responses

The conditions of Create Bearer Response, Modify Bearer Response and Delete
Session Response. Rules identical to those of another message are linked at that
rule; the declarations here are the ones these responses add.
-/

namespace FiveGLean.TS29274.BearerResponses

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.CreateSession (AreaState)
open FiveGLean.TS29274.MobilityRules (Node)
open FiveGLean.TS29274.Transport (Interface)

/-! ## Delete Session Response -/

/-- The PGW's options on S5 and S8 when it has them: PCO without ePCO support of
both the UE and the network, ePCO with it. -/
@[req "REQ-29274-7.2.10.1-019" "REQ-29274-7.2.10.1-038"]
def pgwOptions (ueEpco networkEpco : Bool) (options : List UInt8) (i : Interface) :
    Option (List UInt8) × Option (List UInt8) :=
  if !toPgw i then (none, none)
  else if ueEpco && networkEpco then (none, some options)
  else (some options, none)

/-- A trusted WLAN in multiple-connection mode may be sent options for the UE. -/
@[req "REQ-29274-7.2.10.1-021"]
def twanDeletePco (m : CreateSession.WlanMode) (i : Interface) : Presence :=
  if i == .s2a && m == .multiple then .may else .none

/-- The Indication element is sent when a flag applies. -/
@[req "REQ-29274-7.2.10.1-022"]
def deleteIndication (flags : List Bool) : Bool := ContextTransfer.indicationPresent flags

/-- The APN Rate Control Status the PGW has, on S5 and S8, and as received by the
SGW on S11 and S4. -/
@[req "REQ-29274-7.2.10.1-040" "REQ-29274-7.2.10.1-041"]
def apnRateControlStatus (status : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if toPgw i || fromCore i then status else none

/-! ## Modify Bearer Response -/

/-- The MSISDN stored by the PGW, in a TAU, RAU or handover with SGW relocation. -/
@[req "REQ-29274-7.2.8-004"]
def msisdn (stored : Option Nat) (sgwRelocation : Bool) (i : Interface) : Option Nat :=
  if toPgw i && sgwRelocation then stored else none

/-- The default bearer the PGW chose, when the UE comes from a Gn/Gp SGSN: from
the PGW on S5 and S8, and in a handover also from the SGW on S11 and S4. -/
@[req "REQ-29274-7.2.8-005" "REQ-29274-7.2.8-006"]
def chosenDefaultBearer (fromGnGp handover : Bool) (bearer : Nat) (i : Interface) :
    Option Nat :=
  if fromGnGp && (toPgw i || (handover && fromCore i)) then some bearer else none

/-- APN Restriction on S5, S8, S11 and S4 coming from a Gn/Gp SGSN or from 5GS. -/
@[req "REQ-29274-7.2.8-007"]
def apnRestriction (fromGnGp fromFiveGs : Bool) (i : Interface) : Bool :=
  (toPgw i || fromCore i) && (fromGnGp || fromFiveGs)

/-- The SGW forwards the PGW's options in an inter RAT handover from UTRAN or
GERAN to E-UTRAN. -/
@[req "REQ-29274-7.2.8-008"]
def sgwPcoToEutran (fromUtranOrGeranToEutran : Bool) (received : Option (List UInt8))
    (i : Interface) : Option (List UInt8) :=
  if fromCore i && fromUtranOrGeranToEutran then received else none

/-- The reporting actions, as in the Create Bearer Request. -/
@[req "REQ-29274-7.2.8-011" "REQ-29274-7.2.8-012" "REQ-29274-7.2.8-013"]
def modifyReportingAction (startOrStop : Option Nat) (i : Interface) : Option Nat :=
  CreateBearer.reportingAction startOrStop i

/-- The charging gateway's name and address on S5, when one is configured, at an
SGW relocation or a move from a Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.8-014" "REQ-29274-7.2.8-015"]
def chargingGatewayAtRelocation (configured : Option Nat) (sgwRelocation fromGnGp : Bool)
    (i : Interface) : Option Nat :=
  if i == .s5 && (sgwRelocation || fromGnGp) then configured else none

/-- The FQ-CSIDs: the PGW's on S5 and S8, forwarded by the SGW on S11, where the
SGW adds its own. -/
@[req "REQ-29274-7.2.8-016" "REQ-29274-7.2.8-017"]
def modifyCsids (pgw sgw : Option Nat) (i : Interface) : List Nat :=
  if i == .s11 then pgw.toList ++ sgw.toList
  else if toPgw i then pgw.toList
  else []

/-- The static address flags on S5 and S8 at an SGW change. -/
@[req "REQ-29274-7.2.8-020" "REQ-29274-7.2.8-021"]
def staticAddressFlags (sgwChange staticIpv4 staticIpv6 : Bool) (i : Interface) : Bool × Bool :=
  (toPgw i && sgwChange && staticIpv4, toPgw i && sgwChange && staticIpv6)

/-- PDN Pause Support and Enable on S5 and S8 at an SGW relocation. -/
@[req "REQ-29274-7.2.8-022" "REQ-29274-7.2.8-023"]
def pauseFlagsAtRelocation (sgwRelocation supports enables : Bool) (i : Interface) :
    Bool × Bool :=
  (toPgw i && sgwRelocation && supports, toPgw i && sgwRelocation && enables)

/-- The overload information is tied to the node identity: the PGW's on S5, S8,
S2a and S2b, the SGW's on S11 and S4. -/
@[req "REQ-29274-7.2.8-024" "REQ-29274-7.2.8-026"]
def ociAssociation (included associate : Bool) (node : Node) (i : Interface) : Bool :=
  included && associate &&
    ((node == .pgw && (toPgw i || fromAccess i)) || (node == .sgw && fromCore i))

/-- Delay Tolerant Connection at an SGW relocation or a move from a Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.8-027"]
def delayTolerantAtRelocation (delayTolerant sgwRelocation fromGnGp : Bool) (i : Interface) :
    Bool :=
  toPgw i && delayTolerant && (sgwRelocation || fromGnGp)

/-- Notify Start Pause of Charging via user plane, at an SGW relocation with PDN
Pause Enable set and support in the PGW's control and user planes. -/
@[req "REQ-29274-7.2.8-028"]
def notifyStartPauseFlag (sgwRelocation pauseEnable supports : Bool) (i : Interface) : Bool :=
  toPgw i && sgwRelocation && pauseEnable && supports

/-- The PDN connection Charging ID at an SGW relocation, when one was allocated
at the attach or connection establishment. -/
@[req "REQ-29274-7.2.8-043"]
def connectionChargingId (sgwRelocation : Bool) (allocated : Option Nat) (i : Interface) :
    Option Nat :=
  if toPgw i && sgwRelocation then allocated else none

/-- The PGW Change Info: required from a PGW that supports restoration after a
PGW-C change when this request says the peer does, allowed to change it when an
earlier request did, and forwarded by the SGW on S11. -/
@[req "REQ-29274-7.2.8-044" "REQ-29274-7.2.8-045" "REQ-29274-7.2.8-046"]
def changeInfo (supports requestFlag earlierFlag changes received : Bool) (i : Interface) :
    Presence :=
  if toPgw i && supports && requestFlag then .shall
  else if (toPgw i || i == .s2b) && earlierFlag && changes then .may
  else if i == .s11 && received then .shall
  else .none

/-- The SGW user plane endpoints the response has. -/
inductive SgwEndpoint where
  | s1u | s12 | s4u | s11u
  deriving DecidableEq, Repr

/-- S1-U on S11 without the S11-U Tunnel flag and S11-U with it; S12 and S4-U on
S4 when used. -/
@[req "REQ-29274-7.2.8-048" "REQ-29274-7.2.8-051" "REQ-29274-7.2.8-054"
  "REQ-29274-7.2.8-060"]
def sgwEndpoints (s11uTunnel s12Used s4uUsed : Bool) (i : Interface) : List SgwEndpoint :=
  (if i == .s11 then [if s11uTunnel then .s11u else .s1u] else []) ++
    (if i == .s4 && s12Used then [.s12] else []) ++
    (if i == .s4 && s4uUsed then [.s4u] else [])

/-- The value of an SGW F-TEID: a new one when the request supports the change
and the SGW needs it, otherwise the allocated one. Here for S1-U and S12. -/
@[req "REQ-29274-7.2.8-049" "REQ-29274-7.2.8-050" "REQ-29274-7.2.8-052"
  "REQ-29274-7.2.8-053"]
def endpointValue (changeSupported needsChange : Bool) (allocated new : Nat) : Nat :=
  if changeSupported && needsChange then new else allocated

/-- The same for S4-U and S11-U. -/
@[req "REQ-29274-7.2.8-055" "REQ-29274-7.2.8-056" "REQ-29274-7.2.8-061"
  "REQ-29274-7.2.8-062"]
def laterEndpointValue (changeSupported needsChange : Bool) (allocated new : Nat) : Nat :=
  endpointValue changeSupported needsChange allocated new

/-- The bearer Charging ID on S5 and S8 at an SGW relocation or a move from a
Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.8-057"]
def chargingIdAtRelocation (sgwRelocation fromGnGp : Bool) (i : Interface) : Bool :=
  toPgw i && (sgwRelocation || fromGnGp)

/-- The inter SGSN procedures of a move. -/
inductive InterSgsn where
  | rau | handover | srnsRelocation
  deriving DecidableEq, Repr

/-- With GTP on S5/S8 the Charging ID may be on S4 for CAMEL charging: in any
inter SGSN move without SGW change, and with SGW change in a handover or SRNS
relocation. -/
@[req "REQ-29274-7.2.8-058"]
def sgsnChargingId (gtp sgwChange : Bool) (procedure : InterSgsn) (i : Interface) : Presence :=
  if i == .s4 && gtp && (!sgwChange || procedure != .rau) then .may else .none

/-- The Prohibit Payload Compression flag is sent on S5, S8 and S4 at an S4-SGSN
relocation. -/
@[req "REQ-29274-7.2.8-059"]
def payloadCompressionAtRelocation (sgsnRelocation prohibit : Bool) (i : Interface) :
    Option Bool :=
  if (toPgw i || i == .s4) && sgsnRelocation then some prohibit else none

/-- What the response says of the PGW-C/SMF set: its FQDN and the other members'
addresses and FQDNs. -/
@[req "REQ-29274-7.2.8-072" "REQ-29274-7.2.8-073" "REQ-29274-7.2.8-075"]
def setInformation (sets : List CreateSessionResponse.PgwSet) (own : Nat) :
    Option (List UInt8 × List Nat × List (List UInt8)) :=
  CreateSessionResponse.changeInfo sets own

/-- The Group Id is that of the group the PDN connection belongs to. -/
@[req "REQ-29274-7.2.8-077"]
def groupOfConnection (groups : List (Nat × List Nat)) (connection : Nat) : Option Nat :=
  (groups.find? fun g => g.2.contains connection).map (·.1)

/-- The Period of Validity of an overload report in these responses. -/
@[req "REQ-29274-7.2.8-068" "REQ-29274-7.2.8-069" "REQ-29274-7.2.4-075"
  "REQ-29274-7.2.4-076"]
def periodOfValidity (metric validity : Nat) : Nat × Option Nat :=
  CreateBearer.periodOfValidity metric validity

/-- The SGW forwards the PGW's node and APN level load information. -/
@[req "REQ-29274-7.2.8-032" "REQ-29274-7.2.8-035"]
def loadForwarded (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  CreateSessionResponse.sgwLoad supports received i

/-! ## Create Bearer Response: the message -/

/-- A response has each bearer of the request, with its cause. -/
@[req "REQ-29274-7.2.4-005" "REQ-29274-7.2.4-006"]
def responseBearers (requested : List Nat) (causeOf : Nat → Nat) : List (Nat × Nat) :=
  requested.map fun b => (b, causeOf b)

/-- The FQ-CSIDs towards the PGW: the MME's on S11, forwarded by the SGW on S5
and S8 where it adds its own, the ePDG's on S2b and the TWAN's on S2a. -/
@[req "REQ-29274-7.2.4-008" "REQ-29274-7.2.4-009" "REQ-29274-7.2.4-010"
  "REQ-29274-7.2.4-011"]
def responseCsids (mme sgw epdg twan : Option Nat) (i : Interface) : List Nat :=
  if i == .s11 then mme.toList
  else if toPgw i then mme.toList ++ sgw.toList
  else if i == .s2b then epdg.toList
  else if i == .s2a then twan.toList
  else []

/-- The MME or SGSN copies the UE's protocol options unchanged, in the message
and in a bearer context. -/
@[req "REQ-29274-7.2.4-012" "REQ-29274-7.2.4-064"]
def ueOptions (sender : Node) (fromUe : Option (List UInt8)) : Option (List UInt8) :=
  if sender == .mme || sender == .sgsn then fromUe else none

/-- The MME copies the UE's extended protocol options unchanged. -/
@[req "REQ-29274-7.2.4-073"]
def ueExtendedOptions (sender : Node) (fromUe : Option (List UInt8)) : Option (List UInt8) :=
  if sender == .mme then fromUe else none

/-- The SGW forwards to the PGW the protocol options and the NBIFOM container it
received. -/
@[req "REQ-29274-7.2.4-013" "REQ-29274-7.2.4-065" "REQ-29274-7.2.4-074"
  "REQ-29274-7.2.4-039"]
def sgwForwardsOptions (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if toPgw i then received else none

/-- And the time zone, the location, the reporting area information and the
failure causes. -/
@[req "REQ-29274-7.2.4-014" "REQ-29274-7.2.4-018" "REQ-29274-7.2.4-027"
  "REQ-29274-7.2.4-068"]
def sgwForwardsReports (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  sgwForwardsOptions received i

/-- The SGW forwards overload information when it supports the feature. -/
@[req "REQ-29274-7.2.4-022"]
def sgwForwardsOverload (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i && supports then received else none

/-- The UE time zone and TWAN identifier a TWAN reports on S2a. -/
@[req "REQ-29274-7.2.4-015" "REQ-29274-7.2.4-019"]
def twanElements (timeZone identifier : Nat) (i : Interface) : Option (Nat × Nat) :=
  if i == .s2a then some (timeZone, identifier) else none

/-- The location parts of the response. -/
inductive Location where
  | cgiSai | ecgi
  deriving DecidableEq, Repr

/-- The location from an MME on S11 (ECGI) or an SGSN on S4 (CGI or SAI). -/
@[req "REQ-29274-7.2.4-016" "REQ-29274-7.2.4-017"]
def location (sender : Node) (i : Interface) : Option Location :=
  if sender == .mme && i == .s11 then some .ecgi
  else if sender == .sgsn && i == .s4 then some .cgiSai
  else none

/-- For each Presence Reporting Area the request started or changed, when the MME
or SGSN supports the reporting, whether the UE is inside, outside, or the area is
inactive, on S11 and S4. -/
@[req "REQ-29274-7.2.4-025" "REQ-29274-7.2.4-026" "REQ-29274-7.2.4-029"]
def presenceInformation (supports : Bool) (requested : List Nat) (state : Nat → AreaState)
    (i : Interface) : List (Nat × AreaState) :=
  if supports && fromCore i then requested.map fun a => (a, state a) else []

/-- The MME or SGSN gives its identifier when overload control applies and the
PGW does not yet know which node serves the UE after a move inside the same
SGW. -/
@[req "REQ-29274-7.2.4-030"]
def servingNodeIdentifier (supports activated pgwInformed : Bool) (i : Interface) : Bool :=
  fromCore i && supports && activated && !pgwInformed

/-! ## Create Bearer Response: what the ePDG, TWAN and MME report -/

/-- The WLAN location, its timestamp and the UE's local address from an ePDG on
S2b, the first two when available. -/
@[req "REQ-29274-7.2.4-033" "REQ-29274-7.2.4-034" "REQ-29274-7.2.4-035"]
def epdgLocation (wlanLocation timestamp : Option Nat) (localAddress : Nat) (i : Interface) :
    Option (Option Nat × Option Nat × Nat) :=
  if i == .s2b then some (wlanLocation, timestamp, localAddress) else none

/-- How IKEv2 traffic is carried through a NAT. -/
inductive Encapsulation where
  | udp | tcp
  deriving DecidableEq, Repr

/-- The ePDG reports the UE's port, in the UDP or TCP port element, when a NAT was
detected and that encapsulation is used. -/
@[req "REQ-29274-7.2.4-036" "REQ-29274-7.2.4-040"]
def encapsulationPort (natDetected : Bool) (used : Option Encapsulation) (port : Nat)
    (i : Interface) : Option (Encapsulation × Nat) :=
  if i == .s2b && natDetected then used.map (·, port) else none

/-- The NBIFOM container from the UE, of container type 4. -/
@[req "REQ-29274-7.2.4-037" "REQ-29274-7.2.4-038"]
def nbifom (fromUe : Option (List UInt8)) (i : Interface) : Option (Nat × List UInt8) :=
  if fromCore i || fromAccess i then fromUe.map (4, ·) else none

/-- The PSCell ID the MME got from the eNodeB, on S11. -/
@[req "REQ-29274-7.2.4-041"]
def psCell (fromEnodeb : Option Nat) (i : Interface) : Option Nat :=
  if i == .s11 then fromEnodeb else none

/-! ## Create Bearer Response: bearer contexts -/

/-- The endpoints the responder adds for itself or for its radio side. -/
inductive OwnEndpoint where
  | s1uEnodeb | s5Sgw | s12Rnc | s4uSgsn | s2bEpdg | s2aTwan
  deriving DecidableEq, Repr

/-- The eNodeB's endpoint on S11 when S1-U is used, the SGW's on S5 and S8, and
on S4 the RNC's when S12 is used or the SGSN's when S4-U is used. -/
@[req "REQ-29274-7.2.4-046" "REQ-29274-7.2.4-049" "REQ-29274-7.2.4-052"
  "REQ-29274-7.2.4-055"]
def ownEndpoints (s1uUsed s12Used s4uUsed : Bool) (i : Interface) : List OwnEndpoint :=
  (if i == .s11 && s1uUsed then [.s1uEnodeb] else []) ++
    (if toPgw i then [.s5Sgw] else []) ++
    (if i == .s4 && s12Used then [.s12Rnc] else []) ++
    (if i == .s4 && s4uUsed then [.s4uSgsn] else [])

/-- The ePDG's endpoint on S2b and the TWAN's on S2a. -/
@[req "REQ-29274-7.2.4-058" "REQ-29274-7.2.4-061"]
def accessEndpoints (i : Interface) : List OwnEndpoint :=
  (if i == .s2b then [.s2bEpdg] else []) ++ (if i == .s2a then [.s2aTwan] else [])

/-- The endpoints of the Create Bearer Request's sender that a response
repeats. -/
inductive Repeated where
  | s1uSgw | s5Pgw | s12Sgw | s4uSgw | s2bPgw | s2aPgw
  deriving DecidableEq, Repr

/-- The interface a repeated endpoint belongs to. -/
def Repeated.on : Repeated → Interface → Bool
  | .s1uSgw, i => i == .s11
  | .s5Pgw, i => toPgw i
  | .s12Sgw, i => i == .s4
  | .s4uSgw, i => i == .s4
  | .s2bPgw, i => i == .s2b
  | .s2aPgw, i => i == .s2a

/-- The SGW's S1-U endpoint on S11, the PGW's on S5 and S8, and the SGW's S12 or
S4-U endpoint on S4, as the request had them. -/
@[req "REQ-29274-7.2.4-047" "REQ-29274-7.2.4-050" "REQ-29274-7.2.4-053"
  "REQ-29274-7.2.4-056"]
def repeatedEndpoints (requested : List Repeated) (i : Interface) : List Repeated :=
  requested.filter (·.on i)

/-- The same for the PGW's endpoints on S2b and S2a. -/
@[req "REQ-29274-7.2.4-059" "REQ-29274-7.2.4-062"]
def repeatedAccessEndpoints (requested : List Repeated) (i : Interface) : List Repeated :=
  repeatedEndpoints requested i

/-- The bearer of the request that had the F-TEID a response context repeats. -/
@[req "REQ-29274-7.2.4-048" "REQ-29274-7.2.4-051" "REQ-29274-7.2.4-054"
  "REQ-29274-7.2.4-057"]
def correlate (request : List (Nat × Nat)) (repeated : Nat) : Option Nat :=
  (request.find? fun b => b.2 == repeated).map (·.1)

/-- The same correlation with the endpoints towards the ePDG and TWAN. -/
@[req "REQ-29274-7.2.4-060" "REQ-29274-7.2.4-063"]
def correlateAccess (request : List (Nat × Nat)) (repeated : Nat) : Option Nat :=
  correlate request repeated

/-! ## Create Bearer Response: failure causes -/

/-- The RAN and NAS causes of a failed creation, on S11 from the MME, when the
operator permits telling the PGW. -/
@[req "REQ-29274-7.2.4-066" "REQ-29274-7.2.4-067"]
def mmeFailureCauses (failed permitted : Bool) (causes : List Nat) (i : Interface) : List Nat :=
  if i == .s11 && failed && permitted then causes else []

/-- The cause of a failed creation from a TWAN on S2a or an ePDG on S2b. -/
@[req "REQ-29274-7.2.4-069" "REQ-29274-7.2.4-071"]
def accessFailureCause (failed permitted : Bool) (cause : Option Nat) (i : Interface) :
    Option Nat :=
  if fromAccess i && failed && permitted then cause else none

/-- A TWAN encodes it as a Diameter or ESM cause, an ePDG as Diameter or IKEv2. -/
@[req "REQ-29274-7.2.4-070" "REQ-29274-7.2.4-072"]
def causeEncodingAllowed (i : Interface) (protocol : Ie.RanNasProtocol) : Bool :=
  match i with
  | .s2a => protocol == .diameter || protocol == .esm
  | .s2b => protocol == .diameter || protocol == .ikev2
  | _ => false

end FiveGLean.TS29274.BearerResponses
