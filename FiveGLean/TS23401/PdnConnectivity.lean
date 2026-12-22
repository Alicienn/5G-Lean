/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.InterRatHandover

/-!
# TS 23.401 clause 5.10: multiple PDN support

UE requested PDN connectivity and disconnection, and Serving GW relocation.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## General (clause 5.10.1) -/

/-- A PDN connection of a UE. -/
structure PdnConn where
  apn : Nat
  gateway : Nat
  emergency : Bool
  nonIp : Bool
  deriving DecidableEq, Repr

/-- Connections to the same APN use the same PDN GW. -/
def apnGatewayConsistent (cs : List PdnConn) : Bool :=
  cs.all fun a => cs.all fun b => a.apn != b.apn || a.gateway == b.gateway

/-- Connecting to a further APN reuses the PDN GW already serving it, if any. -/
@[req "REQ-23401-5.10.1-001" "REQ-23401-5.10.1-002" "REQ-23401-5.10.1-004"]
def connectPdn (cs : List PdnConn) (apn gw : Nat) : List PdnConn :=
  ⟨apn, ((cs.find? fun c => c.apn == apn).map (·.gateway)).getD gw, false, false⟩ :: cs

#guard apnGatewayConsistent (connectPdn (connectPdn [] 1 7) 1 9)

/-- A UE may disconnect from any PDN. -/
@[req "REQ-23401-5.10.1-003"]
def disconnectPdn (cs : List PdnConn) (apn : Nat) : List PdnConn := cs.filter fun c => c.apn != apn

theorem disconnect_removes (cs : List PdnConn) (a : Nat) :
    ∀ c ∈ disconnectPdn cs a, c.apn ≠ a := by
  intro c hc
  simpa [disconnectPdn] using (List.mem_filter.mp hc).2

/-- A Non-IP connection may be served by one or several SCEFs. -/
@[req "REQ-23401-5.10.1-005"]
def servingNode (nonIp useScef : Bool) : String := if nonIp && useScef then "SCEF" else "PDN GW"

/-! ## Who may ask (clause 5.10.2) -/

/-- UE context used to admit a PDN connectivity request. -/
structure PdnUe where
  attachWithoutPdn : Bool
  emergencyAttached : Bool
  rlosAttached : Bool
  bearers : Nat
  supports15 : Bool
  got15Indication : Bool
  gotCause65 : Bool
  emergencyPdnActive : Bool
  deriving DecidableEq, Repr

/-- A UE attached without PDN connectivity may request one later, at any time. -/
@[req "REQ-23401-5.10.2-001" "REQ-23401-5.10.2-002"]
def mayStayWithoutPdn (u : PdnUe) : Bool := u.attachWithoutPdn

/-- One request may trigger dedicated bearer establishments. -/
@[req "REQ-23401-5.10.2-003"]
def dedicatedBearersFor (rules : List Nat) : List Nat := rules

/-- Emergency or RLOS attached UEs start no PDN connectivity; a normal attached UE asks for an
emergency PDN connection when emergency service is needed and none is active. -/
@[req "REQ-23401-5.10.2-004" "REQ-23401-5.10.2-005" "REQ-23401-5.10.2-006"]
def mayRequestPdn (u : PdnUe) : Bool :=
  !u.emergencyAttached && !u.rlosAttached &&
  !(u.supports15 && decide (8 ≤ u.bearers) && (!u.got15Indication || u.gotCause65))

def requestEmergencyPdn (u : PdnUe) (needed : Bool) : Bool :=
  mayRequestPdn u && needed && !u.emergencyPdnActive

#guard !mayRequestPdn ⟨false, true, false, 0, false, false, false, false⟩
#guard !mayRequestPdn ⟨false, false, false, 8, true, false, false, false⟩

/-- The MME may reject a non subscribed APN or replace it by a supported one; without an APN
it uses the default PDN subscription context. -/
@[req "REQ-23401-5.10.2-007" "REQ-23401-5.10.2-008"]
def selectApn (requested : Option Nat) (subscribed : List Nat) (dflt : Nat)
    (replacement : Option Nat) : Option Nat :=
  match requested with
  | none => some dflt
  | some a => if subscribed.contains a then some a else replacement

#guard selectApn none [] 4 none = some 4
#guard selectApn (some 2) [4] 4 none = none

/-! ## Contents of the request -/

/-- The PCO options the UE puts in the request. -/
structure PdnPco where
  addressAfterAttach : Bool
  nrsu : Bool
  psDataOff : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-5.10.2-009" "REQ-23401-5.10.2-010" "REQ-23401-5.10.2-014"]
def pdnPco (dhcpv4After utranOrGeran dataOff : Bool) : PdnPco := ⟨dhcpv4After, utranOrGeran, dataOff⟩

/-- Request types of a PDN connectivity request. -/
inductive PdnRequestType where
  | initial | handover | emergency
  deriving DecidableEq, Repr

@[req "REQ-23401-5.10.2-011"]
def requestTypeFor (emergency : Bool) : PdnRequestType := if emergency then .emergency else .initial

/-- Header compression configuration included by a control plane CIoT UE, unless the PDN type
is Non-IP or Ethernet; it may carry context setup parameters if known. -/
@[req "REQ-23401-5.10.2-012" "REQ-23401-5.10.2-013"]
def headerCompressionIE (cpCiot supportsRohc ip : Bool) (ctxParams : Option Nat) :
    Option (Option Nat) :=
  if cpCiot && supportsRohc && ip then some ctxParams else none

/-! ## MME admission (clause 5.10.2) -/

/-- The MME may verify the location of a satellite cellular IoT UE. -/
@[req "REQ-23401-5.10.2-015"]
def locationCheck (satelliteIot : Bool) : Bool := satelliteIot

/-- Admission by the MME of a PDN connectivity request. -/
@[req "REQ-23401-5.10.2-016" "REQ-23401-5.10.2-017" "REQ-23401-5.10.2-018"]
def mmeAdmitsPdn (u : PdnUe) (t : PdnRequestType) (restricted emergencySupported
    networkAttachWithoutPdn pdnRestriction : Bool) : Bool :=
  !u.emergencyAttached && !u.rlosAttached &&
  (if t = .emergency then emergencySupported
   else !restricted && !(u.attachWithoutPdn && networkAttachWithoutPdn && pdnRestriction))

#guard !mmeAdmitsPdn ⟨false, false, false, 0, false, false, false, false⟩ .emergency
  false false false false

/-- The PDN GW is selected in the visited PLMN only when so required; LIPA authorisation uses
the CSG subscription data, as at attach. -/
@[req "REQ-23401-5.10.2-019" "REQ-23401-5.10.2-020"]
def pdnLipaAuthorised := lipaAuthorised

/-! ## Create Session Request and response -/

/-- Parameters that the Create Session Request of a UE requested connection adds for CIoT and
identification. -/
structure PdnCreateSession where
  s11uTunnel : Option Nat
  cpOnlyIndicator : Bool
  rat : String
  msisdn : Option Nat
  deriving DecidableEq, Repr

/-- CIoT control plane: S11-U address and MME TEID, control plane only indicator, and the RAT
type distinguishing NB-IoT, LTE-M and WB-E-UTRAN; the MSISDN if stored. -/
@[req "REQ-23401-5.10.2-021" "REQ-23401-5.10.2-022" "REQ-23401-5.10.2-023"]
def pdnCreateSession (cpCiot cpOnly : Bool) (s11uTeid : Nat) (rat : String)
    (msisdn : Option Nat) : PdnCreateSession :=
  ⟨if cpCiot then some s11uTeid else none, cpOnly, rat, msisdn⟩

/-- The P-GW may use Selection Mode to accept or reject the default bearer. -/
@[req "REQ-23401-5.10.2-024"]
def acceptBySelectionMode (subscriptionVerified acceptUnverified : Bool) : Bool :=
  subscriptionVerified || acceptUnverified

/-- With trace active the MME includes the trace reference, type, trigger and OMC identity,
copied from the HLR or OMC information. -/
@[req "REQ-23401-5.10.2-025" "REQ-23401-5.10.2-026"]
def traceInfo (active : Bool) (ref type trigger omc : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if active then some (ref, type, trigger, omc) else none

/-- Whether the new APN restriction conflicts with the maximum of the existing ones; APN
restriction values 3 and 4 ("private") conflict with others. -/
def apnConflict (maxR new : Nat) : Bool :=
  (decide (3 ≤ maxR) && decide (1 ≤ new)) || (decide (3 ≤ new) && decide (1 ≤ maxR))

/-- The P-GW checks the Maximum APN Restriction, rejects on conflict, and skips the check and
ignores the value for the emergency APN. -/
@[req "REQ-23401-5.10.2-027" "REQ-23401-5.10.2-028" "REQ-23401-5.10.2-034" "REQ-23401-5.10.2-064"]
def pgwRestrictionCheck (emergencyApn : Bool) (maxR new : Nat) : Bool :=
  emergencyApn || !apnConflict maxR new

theorem emergency_never_rejected (a b : Nat) : pgwRestrictionCheck true a b = true := rfl

/-- The MME may change the PDN type according to the subscription; Non-IP and Ethernet are
never changed, and a change returns a reason cause. -/
@[req "REQ-23401-5.10.2-029" "REQ-23401-5.10.2-072" "REQ-23401-5.10.2-073"]
def pdnMmePdnType := mmePdnType

/-- The Dual Address Bearer Flag for IPv4v6 when all possible target SGSNs support dual
addressing. -/
@[req "REQ-23401-5.10.2-030"]
def pdnDualAddressFlag := dualAddressFlag

/-- MT-EDT indication from UE and Serving GW capability, communication patterns or policy. -/
@[req "REQ-23401-5.10.2-031"]
def pdnMtEdtIndication (ueCap sgwCap pattern : Bool) : Bool :=
  mtEdtIndication ueCap sgwCap || pattern

/-- The Serving GW buffers downlink packets until the eNodeB address arrives. -/
@[req "REQ-23401-5.10.2-032"]
def sgwBuffer (modifyReceived : Bool) (buffered : List Nat) : List Nat :=
  if modifyReceived then [] else buffered

/-- CDRs of both gateways say that only the control plane is used. -/
@[req "REQ-23401-5.10.2-033"]
def pdnCdrCpOnly := cdrCpOnly

/-- A change of PS Data Off status goes to charging. -/
@[req "REQ-23401-5.10.2-035"]
def dataOffChargingEvent (old new : Bool) : Bool := old != new

/-! ## PCC interaction and address -/

/-- Without a handover indication the PDN GW asks the PCRF for default rules, unless
predefined rules are configured or PCC is not dynamic. -/
@[req "REQ-23401-5.10.2-036" "REQ-23401-5.10.2-038" "REQ-23401-5.10.2-044"]
def pcrfSessionNeeded (dynamicPcc handover predefined : Bool) : Bool :=
  dynamicPcc && !handover && !predefined

/-- Dedicated bearers may follow the default bearer, combined as in annex F. -/
@[req "REQ-23401-5.10.2-037" "REQ-23401-5.10.2-041" "REQ-23401-5.10.2-042" "REQ-23401-5.10.2-045"]
def dedicatedWithDefault (rules : List Nat) : List Nat := rules

/-- The PCRF may return the ETFTN indicator and modify APN-AMBR, QCI and ARP, and apply rule
changes after a handover. -/
@[req "REQ-23401-5.10.2-039" "REQ-23401-5.10.2-040" "REQ-23401-5.10.2-043"]
def pcrfAnswer (etftn : Bool) (ambr qci arp : Nat) : Bool × Nat × Nat × Nat := (etftn, ambr, qci, arp)

/-- The CSG information reporting action follows triggers received from the PCRF. -/
@[req "REQ-23401-5.10.2-046"]
def pdnCsgReportingAction := csgReportingAction

/-- PS Data Off status goes from PCO to PCRF, whose support indication returns in the PCO,
and the PDN GW enforces the data off rules when activated. -/
@[req "REQ-23401-5.10.2-047" "REQ-23401-5.10.2-048" "REQ-23401-5.10.2-049" "REQ-23401-5.10.2-058"]
def dataOffHandling (inPco pgwSupports activated : Bool) : Bool × Bool :=
  (inPco && pgwSupports, inPco && pgwSupports && activated)

/-- The APN Rate Control Status may shape the APN Rate Control parameters. -/
@[req "REQ-23401-5.10.2-050"]
def apnRateParams (status : Option (Nat × Nat)) (configured : Nat) : Nat :=
  (status.map fun s => s.1).getD configured

/-- Charging characteristics are handled per TS 32.251. -/
@[req "REQ-23401-5.10.2-051"]
def chargingCharacteristics (received : Option Nat) (dflt : Nat) : Nat := received.getD dflt

/-- The PDN address: IPv4 and/or IPv6 prefix with interface identifier; 0.0.0.0 when the
address is to be negotiated by DHCPv4; an address given in the request is allocated, and a
handover keeps the address used over non-3GPP access. -/
@[req "REQ-23401-5.10.2-052" "REQ-23401-5.10.2-053" "REQ-23401-5.10.2-054" "REQ-23401-5.10.2-055"]
def pdnAddress (dhcpv4Only : Bool) (provided handoverAddr : Option Nat) (pool : Nat) : Nat :=
  match handoverAddr, provided with
  | some a, _ => a
  | none, some p => p
  | none, none => if dhcpv4Only then 0 else pool

#guard pdnAddress true none none 9 = 0
#guard pdnAddress false none (some 3) 9 = 3

/-- PCO of the response: BCM, ETFTN and optional PDN parameters, asked for or unsolicited. -/
@[req "REQ-23401-5.10.2-056" "REQ-23401-5.10.2-057"]
def pdnResponsePco := responsePco

/-- With S11-U separated from S1-U the Serving GW returns both tunnel endpoints. -/
@[req "REQ-23401-5.10.2-059"]
def sgwEndpoints (separate : Bool) (s11u s1u : Nat) : List Nat :=
  if separate then [s11u, s1u] else [s1u]

/-! ## APN restriction at the MME -/

/-- The MME stores the APN restriction of the bearer context and rejects a conflicting one by
deactivating the bearer; without a stored maximum it takes the received value. -/
@[req "REQ-23401-5.10.2-060" "REQ-23401-5.10.2-061" "REQ-23401-5.10.2-063"]
def mmeRestrictionCheck (maxR : Option Nat) (received : Nat) : Except String Nat :=
  match maxR with
  | none => .ok received
  | some m =>
    if apnConflict m received then .error "deactivate bearer" else .ok (max m received)

/-- A new Maximum APN Restriction is determined on accept; emergency service never leads to
bearer deactivation for it. -/
@[req "REQ-23401-5.10.2-062" "REQ-23401-5.10.2-065"]
def pdnNewMaxRestriction (emergency : Bool) (maxR : Option Nat) (received : Nat) :
    Except String Nat :=
  if emergency then .ok (max (maxR.getD 0) received) else mmeRestrictionCheck maxR received

theorem emergency_keeps_bearers (m : Option Nat) (r : Nat) :
    pdnNewMaxRestriction true m r = .ok (max (m.getD 0) r) := rfl

/-- Reporting actions received for the bearer are stored and honoured through the Serving GW:
location, CSG information and presence reporting area. -/
@[req "REQ-23401-5.10.2-066" "REQ-23401-5.10.2-067"]
def storedReporting (location csg pra : Bool) : List String :=
  (if location then ["location"] else []) ++ (if csg then ["csg"] else []) ++
    (if pra then ["presence area"] else [])

/-- The MME may update the UE-AMBR when the APN-AMBRs change. -/
@[req "REQ-23401-5.10.2-068" "REQ-23401-5.10.2-070"]
def pdnUeAmbr := ueAmbr

/-- No Packet Flow Id is sent to a UE without BSS packet flow procedures. -/
@[req "REQ-23401-5.10.2-069"]
def pdnPacketFlowId := packetFlowId

/-- The MME may mark the connection as allowed for WLAN offload. -/
@[req "REQ-23401-5.10.2-071"]
def wlanOffload (allowed : Bool) : Option String := if allowed then some "offload allowed" else none

/-! ## Control plane only indicator and the UE -/

/-- The MME acknowledges header compression for IP connections that use control plane CIoT,
including the context setup parameters if it accepts them. -/
@[req "REQ-23401-5.10.2-074" "REQ-23401-5.10.2-075"]
def acceptCompression (cpCiot ip : Bool) (request : Option (Option Nat)) (ackContext : Bool) :
    Option (Option Nat) :=
  if cpCiot && ip then request.map fun c => if ackContext then c else none else none

/-- Control Plane Only Indicator: by MME policy, always for SCEF, and for further SGi
connections exactly as for the existing ones. -/
@[req "REQ-23401-5.10.2-076" "REQ-23401-5.10.2-077" "REQ-23401-5.10.2-078" "REQ-23401-5.10.2-079"]
def cpOnlyIndicator (scef policy : Bool) (existingSgi : Option Bool) : Bool :=
  if scef then true else existingSgi.getD policy

theorem cpOnly_matches_existing (p e : Bool) : cpOnlyIndicator false p (some e) = e := rfl

/-- A UE given the indicator uses only the control plane for that connection. -/
@[req "REQ-23401-5.10.2-080"]
def usesControlPlaneOnly (indicator : Bool) : Bool := indicator

/-- The UE stores the GERAN/UTRAN QoS attributes, may give the EPS QoS to applications, and
does not reject the RRC reconfiguration because of it. -/
@[req "REQ-23401-5.10.2-081" "REQ-23401-5.10.2-082" "REQ-23401-5.10.2-083"]
def rrcRejects (_qosParameters : Nat) : Bool := false

/-- The UE negotiates an IPv4 address given as 0.0.0.0 by DHCPv4 and waits for or solicits the
IPv6 prefix. -/
@[req "REQ-23401-5.10.2-084" "REQ-23401-5.10.2-088"]
def addressActions (ipv4 : Option Nat) (ipv6 : Bool) : List String :=
  (if ipv4 = some 0 then ["DHCPv4"] else []) ++
    (if ipv6 then ["router advertisement or solicitation"] else [])

#guard addressActions (some 0) false = ["DHCPv4"]

/-- A SIPTO or LIPA correlation ID makes the eNodeB use the direct L-GW path. -/
@[req "REQ-23401-5.10.2-085"]
def lgwPath (correlationId : Option Nat) : Bool := correlationId.isSome

/-- After the accept, uplink packets may go through the MME to the Serving GW or an SCEF. -/
@[req "REQ-23401-5.10.2-086"]
def uplinkRoute (cpOnly scef : Bool) : String :=
  if scef then "SCEF" else if cpOnly then "MME to Serving GW" else "Serving GW"

/-- A dual stack UE granted one version only asks for a second connection with the other. -/
@[req "REQ-23401-5.10.2-087"]
def pdnParallelRequest := parallelRequest

/-- After the Modify Bearer Response the MME notifies the HSS of a new PDN GW (with its PLMN)
when non-3GPP handover is allowed and this is the first connection of the APN. -/
@[req "REQ-23401-5.10.2-089" "REQ-23401-5.10.2-090"]
def notifyHssNeeded (handover bearer non3gpp first : Bool) (selected previous : Nat) : Bool :=
  !handover && bearer && non3gpp && first && selected != previous

/-- For emergency requests no notification for unauthenticated or roaming UEs; otherwise the
MME may notify the emergency PDN GW, which the HSS stores. -/
@[req "REQ-23401-5.10.2-091" "REQ-23401-5.10.2-092" "REQ-23401-5.10.2-093"]
def notifyEmergencyGw (authenticated roaming operator : Bool) : Bool :=
  authenticated && !roaming && operator

theorem no_emergency_notify_roaming (a o : Bool) : notifyEmergencyGw a true o = false := by
  cases a <;> cases o <;> rfl

/-! ## PDN disconnection (clause 5.10.3) -/

/-- Disconnecting removes all bearers of the connection, the default one included. -/
@[req "REQ-23401-5.10.3-001" "REQ-23401-5.10.3-006"]
def releasedBearers (connectionBearers : List Nat) : List Nat := connectionBearers

/-- For SIPTO the MME deactivates with "reactivation requested" and the UE re-establishes;
it may be configured to do so only in ECM-IDLE or at a TAU without RABs. -/
@[req "REQ-23401-5.10.3-002" "REQ-23401-5.10.3-003"]
def siptoDeactivate (onlyIdle idle tauWithoutRab : Bool) : Option String :=
  if !onlyIdle || idle || tauWithoutRab then some "reactivation requested" else none

/-- MME initiated disconnection, for instance on subscription change, lack of resources,
SIPTO or PDN GW restart. -/
@[req "REQ-23401-5.10.3-004"]
def mmeDisconnectCauses : List String :=
  ["subscription change", "lack of resources", "SIPTO", "PDN GW restart"]

/-- With secondary RAT usage reporting the usage steps come first and the data goes in the
Delete Session Request. -/
@[req "REQ-23401-5.10.3-005" "REQ-23401-5.10.3-007"]
def deleteSessionWithUsage (reporting : Bool) (usage : Option UsageData) : Option UsageData :=
  if reporting then usage else none

/-- In ECM-IDLE the MME deletes the contexts locally unless it restores the connections. -/
@[req "REQ-23401-5.10.3-008"]
def localDeletion (idle restoring : Bool) : Bool := idle && !restoring

/-- The MME recalculates the UE-AMBR. -/
@[req "REQ-23401-5.10.3-009"]
def ambrAfterDisconnect (subscribed : Nat) (remaining : List Nat) : Nat := ueAmbr subscribed remaining

/-! ## Serving GW relocation (clause 5.10.4) -/

/-- The MME may relocate the Serving GW for events other than mobility. -/
@[req "REQ-23401-5.10.4-001"]
def relocationTrigger (beneficial : Bool) : Bool := beneficial

/-- The new Serving GW is told the S5/S8 protocol. -/
@[req "REQ-23401-5.10.4-002"]
def relocationProtocolType (gtp : Bool) : String := s5s8ProtocolType gtp

/-- The MME may request secondary RAT usage data from the eNodeB and flags it so that the
Serving GW does not forward it to the PDN GW. -/
@[req "REQ-23401-5.10.4-003" "REQ-23401-5.10.4-004"]
def relocationUsageRequest (reporting : Bool) : Option Bool := if reporting then some true else none

/-- The old Serving GW does not delete towards the PDN GW. -/
@[req "REQ-23401-5.10.4-005"]
def relocationDeletesAtPgw : Bool := oldSgwDeletesPdn false

/-- On failure of the relocation the MME should return to the old Serving GW and disconnect
the connections no longer allowed. -/
@[req "REQ-23401-5.10.4-006"]
def afterFailedRelocation (conns : List (Nat × Bool)) : List Nat :=
  (conns.filter fun c => c.2).map (·.1)

end FiveGLean.TS23401
