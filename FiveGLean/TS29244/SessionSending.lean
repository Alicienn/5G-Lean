/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionCoherence
import FiveGLean.TS29244.Session.Rules
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.Ie.Part3
import FiveGLean.TS29244.Ie.Part5
import FiveGLean.TS29244.Ie.Part6
import FiveGLean.TS29244.Ie.Part7
import FiveGLean.TS29244.Ie.Part8
import FiveGLean.TS29244.Ie.Part9
import FiveGLean.TS29244.MediaHandling

/-!
# TS 29.244 clause 7.5: session messages and IEs as the CP function fills them

The establishment of a session over a reference point, the flags of the PFCPSEReq-Flags and
PFCPSMReq-Flags IEs, the CHOOSE bits of the UE IP Address IE, the UE IP address Pool Identity
IEs, the SDF filters of an Ethernet Packet Filter, the parameters of duplicated packets, the
flags of the URR, QER and MAR IEs, the addresses of a response, the Created PDR IE and the
FAR marking IEs.
-/

namespace FiveGLean.TS29244.SessionSending

open FiveGLean.Spec
open FiveGLean.TS29244

/-! ## Session Establishment (clause 7.5.2.1) -/

/-- A Session Establishment Request is put on a reference point by the CP function only, and
on the reference points of its message type; the UP function then creates the session. -/
@[req "REQ-29244-7.5.2.1-001"]
def establishOver (iface : Session.Iface) (sender : Session.PfcpRole) (p : N4Pair)
    (rules : List PfcpRule) (valid : PfcpRule → Bool) : N4Pair :=
  if sender == Session.establishmentRequest.sender && Session.establishmentRequest.appl.on iface
  then establishStep p rules valid
  else p

/-! ## Flags (clauses 7.5.2.1 and 7.5.4.1) -/

/-- The single value octet of a flag bitmap, from the flags and whether each is to be set. -/
def flagOctet (bits : List (Ie.Flag × Bool)) : UInt8 :=
  bits.foldl (fun acc b => if b.2 then acc ||| UInt8.ofNat (2 ^ (b.1.bit - 1)) else acc) 0

/-- A flags IE is included when at least one of its flags is set. -/
def flagsIe (type : Nat) (bits : List (Ie.Flag × Bool)) : Option IE :=
  if flagOctet bits == 0 then none else some { kind := type, content := [flagOctet bits] }

/-- What a CP function knows when it fills the PFCPSEReq-Flags. -/
structure EstablishmentFacts where
  reestablishing : Bool := false
  upAllocatesFTeid : Bool := false
  upAllocatesUeIp : Bool := false
  vSmfSupportsHrSbo : Bool := false
  pduSessionInHrSbo : Bool := false
  peerIsVplmnLocalPsa : Bool := false
  smfSset : Bool := false
  upfSset : Bool := false
  smfMpas : Bool := false
  upfMpas : Bool := false
  excludeFromRestoration : Bool := false

/-- The PFCPSEReq-Flags IE of a Session Establishment Request: RESTI on a re-establishment in
which the UP function allocates the F-TEID or the UE address, HRSBOM towards the V-UPF local
PSA of a session in HR-SBO mode, EPRI when both functions support SSET or MPAS and the
session is to be left out of the restoration. -/
@[req "REQ-29244-7.5.2.1-034" "REQ-29244-7.5.2.1-036" "REQ-29244-7.5.2.1-037"]
def establishmentFlags (f : EstablishmentFacts) : Option IE :=
  flagsIe Ie.pfcpseReqFlags.type
    [(Ie.PfcpseReqFlags.resti, f.reestablishing && (f.upAllocatesFTeid || f.upAllocatesUeIp)),
     (Ie.PfcpseReqFlags.hrsbom,
      f.vSmfSupportsHrSbo && f.pduSessionInHrSbo && f.peerIsVplmnLocalPsa),
     (Ie.PfcpseReqFlags.epri,
      (f.smfSset && f.upfSset || f.smfMpas && f.upfMpas) && f.excludeFromRestoration)]

/-- What a CP function knows when it fills the PFCPSMReq-Flags. -/
structure ModificationFacts where
  dropBuffered : Bool := false
  queryAllUrrs : Bool := false
  pauseCharging : Bool := false
  resumeCharging : Bool := false
  vSmfSupportsHrSbo : Bool := false
  pduSessionInHrSbo : Bool := false
  peerIsVplmnLocalPsa : Bool := false

/-- The PFCPSMReq-Flags IE of a Session Modification Request. -/
@[req "REQ-29244-7.5.4.1-047"]
def modificationFlags (f : ModificationFacts) : Option IE :=
  flagsIe Ie.pfcpsmReqFlags.type
    [(Ie.PfcpsmReqFlags.drobu, f.dropBuffered),
     (Ie.PfcpsmReqFlags.qaurr, f.queryAllUrrs),
     (Ie.PfcpsmReqFlags.sumpc, f.pauseCharging),
     (Ie.PfcpsmReqFlags.rumuc, f.resumeCharging),
     (Ie.PfcpsmReqFlags.hrsbom,
      f.vSmfSupportsHrSbo && f.pduSessionInHrSbo && f.peerIsVplmnLocalPsa)]

/-! ## UE IP address requests (clauses 7.5.2.2 and 7.5.2.7) -/

/-- The UE IP Address IE with which the CP function asks the UP function to assign an IPv4
address (CHV4, bit 5) or an IPv6 address or prefix (CHV6, bit 6). -/
@[req "REQ-29244-7.5.2.2-045" "REQ-29244-7.5.2.7-009"]
def chooseUeIpAddress (upSupportsAllocation wantIpv4 wantIpv6 : Bool) : Option IE :=
  flagsIe Ie.ueIpAddress.type
    [(⟨0, 5⟩, upSupportsAllocation && wantIpv4), (⟨0, 6⟩, upSupportsAllocation && wantIpv6)]

/-! ## UE IP address pools (clause 7.5.2.2) -/

/-- The UE IP address Pool Identity IEs for the pool of the IPv4 address and that of the IPv6
address, when each is requested: two IEs when the identities differ, the IPv4 one first. -/
@[req "REQ-29244-7.5.2.2-028"]
def poolIdentityIes (ipv4Pool ipv6Pool : Option (List UInt8)) : List IE :=
  let encode := fun p => Ie.ueIpAddressPoolIdentity.encode [some (.bytes p)]
  if ipv4Pool == ipv6Pool then ipv4Pool.toList.map encode
  else ipv4Pool.toList.map encode ++ ipv6Pool.toList.map encode

/-! ## Ethernet packet filters (clause 7.5.2.2) -/

/-- Ethertypes of an IPv4 and of an IPv6 payload. -/
def ipEthertypes : List Nat := [0x0800, 0x86DD]

/-- The SDF Filter IEs of an Ethernet Packet Filter: when packet filtering is required and the
Ethertype indicates an IP payload, they describe the IP Packet Filter Set, one IE per
filter. -/
@[req "REQ-29244-7.5.2.2-104"]
def ethernetSdfFilters (filteringRequired : Bool) (ethertype : Nat)
    (ipFilterSet : List Ie.Env) : List IE :=
  if filteringRequired && ipEthertypes.contains ethertype then
    ipFilterSet.map Ie.sdfFilter.encode
  else []

/-! ## Duplicated traffic (clause 7.5.2.3) -/

/-- The parameters applied to the duplicated packets: those of the Redundant Transmission
Parameters IE and, for every other IE type, those of the Forwarding Parameters IE. -/
@[req "REQ-29244-7.5.2.3-015"]
def duplicateParameters (forwarding redundant : List IE) : List IE :=
  redundant ++ forwarding.filter (fun f => !redundant.any (·.kind == f.kind))

/-! ## Usage measurement flags (clauses 7.5.2.4 and 7.5.4.4) -/

/-- What the CP function wants of a usage measurement. -/
structure MeasurementRequests where
  usageBeforeQos : Bool := false
  paused : Bool := false
  timeBased : Bool := false
  startTimeAtOnce : Bool := false
  volumeBased : Bool := false
  packetCounts : Bool := false
  startPauseIndication : Bool := false
  applicableForStartPause : Bool := false
  stopOrResumeAspoc : Bool := false

/-- The Measurement Information IE of a Create URR or Update URR IE: MBQE for a measurement
before QoS enforcement, INAM for a paused one, ISTM for a time measurement starting at once,
MNOP for packet counts with a volume measurement, SSPOC for a Start Pause of Charging
indication at the Dropped DL Traffic Threshold, and CIAM to stop or resume an applicable
URR. -/
@[req "REQ-29244-7.5.2.4-043" "REQ-29244-7.5.2.4-044" "REQ-29244-7.5.2.4-047"
  "REQ-29244-7.5.2.4-048" "REQ-29244-7.5.2.4-049" "REQ-29244-7.5.2.4-051"
  "REQ-29244-7.5.4.4-046" "REQ-29244-7.5.4.4-049" "REQ-29244-7.5.4.4-050"
  "REQ-29244-7.5.4.4-052"]
def measurementInformationIe (r : MeasurementRequests) : Option IE :=
  flagsIe Ie.measurementInformation.type
    [(Ie.MeasurementInformation.mbqe, r.usageBeforeQos),
     (Ie.MeasurementInformation.inam, r.paused),
     (Ie.MeasurementInformation.istm, r.timeBased && r.startTimeAtOnce),
     (Ie.MeasurementInformation.mnop, r.volumeBased && r.packetCounts),
     (Ie.MeasurementInformation.sspoc, r.startPauseIndication),
     (Ie.MeasurementInformation.aspoc, r.applicableForStartPause),
     (Ie.MeasurementInformation.ciam, r.stopOrResumeAspoc && r.applicableForStartPause)]

/-! ## QoS enforcement flags (clauses 7.5.2.5 and 7.5.4.5) -/

/-- The QER Control Indications IE: RCSR asks for the rate control status at the release of
the PFCP session. -/
@[req "REQ-29244-7.5.2.5-025" "REQ-29244-7.5.4.5-020"]
def qerControlIndicationsIe (reportRateStatusAtRelease : Bool) : Option IE :=
  flagsIe Ie.qerControlIndications.type [(Ie.QerControlFlags.rcsr, reportRateStatusAtRelease)]

/-- What the CP function asks of the user plane function for the PDRs of a QER. -/
structure QerRequests where
  ecnMarkingForL4s : Bool := false
  pduSetMarking : Bool := false
  timeToNextBurst : Bool := false

/-- The QER Indications IE: EML4S for ECN marking for L4S, PDUSM for PDU Set marking and
TNBMI for the Time to Next Burst. -/
@[req "REQ-29244-7.5.2.5-029" "REQ-29244-7.5.2.5-030" "REQ-29244-7.5.2.5-032"
  "REQ-29244-7.5.4.5-025" "REQ-29244-7.5.4.5-027" "REQ-29244-7.5.4.5-031"]
def qerIndicationsIe (r : QerRequests) : Option IE :=
  flagsIe Ie.qerIndications.type
    [(Ie.QerIndication.eml4s, r.ecnMarkingForL4s),
     (Ie.QerIndication.pdusm, r.pduSetMarking),
     (Ie.QerIndication.tnbmi, r.timeToNextBurst)]

/-- The information of a downlink PDU of no PDU set: its importance is the value received
for N6-unmarked PDUs, and the preconfigured one without it. -/
@[req "REQ-29244-7.5.2.5-035" "REQ-29244-7.5.4.5-035"]
def unmarkedPduInfo (qfi pssn psn : Nat) (pduSizes : List Nat) (received : Option Nat)
    (preconfigured : Nat) : MediaHandling.PduSetInfo :=
  MediaHandling.pduSetInfo qfi pssn psn pduSizes none
    (some (Session.pduSetImportance received preconfigured))

/-! ## Load balancing and periodicity flags (clauses 7.5.2.8 and 7.5.2.9) -/

/-- The help that the SMF allows with load balancing. -/
inductive LoadBalancingHelp where
  | autonomous
  | ueAssisted
  deriving DecidableEq, Repr

/-- The Steering Mode Indicator IE: with the Load-Balancing steering mode, ALBI when the SMF
allows autonomous balancing and UEAI when it allows UE assistance. -/
@[req "REQ-29244-7.5.2.8-014" "REQ-29244-7.5.2.8-015" "REQ-29244-7.5.4.16-015"
  "REQ-29244-7.5.4.16-016"]
def steeringModeIndicatorIe (loadBalancing : Bool) (allowed : Option LoadBalancingHelp) :
    Option IE :=
  flagsIe Ie.steeringModeIndicator.type
    [(⟨0, 1⟩, loadBalancing && allowed == some .autonomous),
     (⟨0, 2⟩, loadBalancing && allowed == some .ueAssisted)]

/-- The Traffic Parameter Measurement Indication IE for the DL Periodicity: DLPMI when the
PCF did not give the periodicity to the SMF. -/
@[req "REQ-29244-7.5.2.9-048"]
def dlPeriodicityMeasurementIe (periodicityFromPcf : Option Nat) : Option IE :=
  flagsIe Ie.trafficParameterMeasurementIndication.type
    [(Ie.TrafficMeasurementFlag.dlpmi, periodicityFromPcf.isNone)]

/-- The Traffic Parameter Threshold IE of an N6 jitter measurement: it carries the downlink
jitter threshold beyond which the UP function reports. -/
@[req "REQ-29244-7.5.2.9-055"]
def jitterThresholdIe (jitterRequested : Bool) (dlThresholdMs : Option Nat) : Option IE :=
  if jitterRequested then
    dlThresholdMs.map fun t => Ie.trafficParameterThreshold.encode [some (.num 1), some (.num t)]
  else none

/-! ## Event notifications (clause 7.5.2.9) -/

/-- Where the UP function sends an event notification. -/
inductive NotificationDestination where
  | smfOverN4
  | uri (uri : List UInt8)
  deriving DecidableEq, Repr

/-- The destinations of an event notification of an SRR with an Event Notification URI: with
DUPL both N4 and the URI, and without it the URI only. -/
@[req "REQ-29244-7.5.2.9-042"]
def notificationDestinations (flags : Option IE) (uri : List UInt8) :
    List NotificationDestination :=
  if flags.any (fun ie => Ie.ReportingFlag.dupl.inBytes ie.content) then [.smfOverN4, .uri uri]
  else [.uri uri]

/-! ## Session Establishment Response (clauses 7.5.3.1 and 7.5.3.2) -/

/-- A Session Establishment Response answers a request, from the UP function and on the
reference points of its message type. It carries the Load Control Information only when the
UP function supports load control and the feature is activated in the network. -/
@[req "REQ-29244-7.5.3.1-001" "REQ-29244-7.5.3.1-010"]
def replyEstablishmentOver (iface : Session.Iface) (sender : Session.PfcpRole)
    (supportsLoadControl loadControlActivated : Bool) (lci : LoadControlInfo)
    (up : SessionProcState) (valid : PfcpRule → Bool) (req : SessionEstReqMsg) :
    Option (SessionProcState × SessionEstRespMsg × Option LoadControlInfo) :=
  if sender == Session.establishmentResponse.sender &&
      Session.establishmentResponse.appl.on iface then
    let answer := handleUpSessionEstReq up valid req
    some (answer.1, answer.2,
      if supportsLoadControl && loadControlActivated then some lci else none)
  else none

/-- The primary address IE followed by the secondary one. -/
def primaryThenSecondary (d : Ie.IeDef) (primary : List UInt8)
    (secondary : Option (List UInt8)) : List IE :=
  d.encode [some (.bytes primary)] :: secondary.toList.map fun a => d.encode [some (.bytes a)]

/-- The DNS Server Address IEs, the primary one first. -/
@[req "REQ-29244-7.5.3.1-035"]
def dnsServerAddressIes (primary : List UInt8) (secondary : Option (List UInt8)) : List IE :=
  primaryThenSecondary Ie.dnsServerAddress primary secondary

/-- The NBNS Server Address IEs, the primary one first. -/
@[req "REQ-29244-7.5.3.1-038"]
def nbnsServerAddressIes (primary : List UInt8) (secondary : Option (List UInt8)) : List IE :=
  primaryThenSecondary Ie.nbnsServerAddress primary secondary

/-- What the UP function allocated for a PDR. -/
structure PdrAllocation where
  fTeid : Option Ie.Env := none
  ueIpAddress : Option Ie.Env := none
  mappedN6 : Option Ie.Env := none
  ingressTunnel : Option Ie.Env := none

/-- The IEs of a Created PDR IE: the PDR ID, then each allocation with the value the UP
function assigned. -/
@[req "REQ-29244-7.5.3.2-002" "REQ-29244-7.5.3.2-004" "REQ-29244-7.5.3.2-006"
  "REQ-29244-7.5.3.2-007"]
def createdPdrIes (pdrId : Nat) (a : PdrAllocation) : List IE :=
  Ie.pdrId.encode [some (.num pdrId)] ::
    ((a.fTeid.map Ie.fTeid.encode).toList ++ (a.ueIpAddress.map Ie.ueIpAddress.encode).toList ++
      (a.mappedN6.map Ie.mappedN6IpAddress.encode).toList ++
      (a.ingressTunnel.map Ie.localIngressTunnel.encode).toList)

/-! ## FAR marking (clause 7.5.2.3) -/

/-- The marking IEs of a FAR: the Extended Transport Level Marking IE excludes the Transport
Level Marking IE. -/
@[req "REQ-29244-7.5.2.3-028"]
def markingIes (extended basic : Option IE) : List IE :=
  match extended with
  | some ie => [ie]
  | none => basic.toList

end FiveGLean.TS29244.SessionSending
