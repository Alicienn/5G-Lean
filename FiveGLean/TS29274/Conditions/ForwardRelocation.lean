/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.ContextTransfer

/-!
# TS 29.274 clauses 7.3.1 to 7.3.4: what a handover between core nodes carries

The source node sends a Forward Relocation Request, the target answers with a
Forward Relocation Response, later reports completion and gets an
acknowledgement. Rules identical to those of the context transfer are linked in
`ContextTransfer`; the declarations here hold the ids that no longer fit there.
-/

namespace FiveGLean.TS29274.ForwardRelocation

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.ContextTransfer
open FiveGLean.TS29274.MobilityRules (Node)
open FiveGLean.TS29274.Transport (Interface)

/-- The handover procedures the conditions name. -/
inductive Handover where
  | s1Based | utranGeranToEutran | sgsnToMmeCombined | fiveGsToEps | epsToFiveGs
  | psToUtranIu | srnsRelocation | eutranToUtran | psToGeranAGb | eutranToGeranAGb
  | geranUtranToGeranAGb | fiveGSrvcc
  deriving DecidableEq, Repr

/-! ## Request: connections and core endpoints -/

/-- A source that found a more suitable node in the target pool forwards the
request with the source port it received it from. -/
@[req "REQ-29274-7.3.1-008" "REQ-29274-7.3.1-090"]
def forwardedSourcePort (moreSuitable : Bool) (receivedPort : Nat) : Option Nat :=
  if moreSuitable then some receivedPort else none

/-- The PDN Connections are left out on S16 without an active PDP context when
both SGSNs can relocate without one, and on N26 in a 5G-SRVCC handover. -/
@[req "REQ-29274-7.3.1-017"]
def connectionsPresent (noActivePdp bothSupport fiveGSrvcc : Bool) (i : Interface) : Bool :=
  !(i == .s16 && noActivePdp && bothSupport) && !(i == .n26 && fiveGSrvcc)

/-- SGi non-IP and SCEF bearer contexts are transferred only to a target node
known to support the respective connections. -/
@[req "REQ-29274-7.3.1-010"]
def nonIpTransferred (targetSupportsSgi targetSupportsScef : Bool) (sgi scef : List Nat) :
    List Nat × List Nat :=
  (if targetSupportsSgi then sgi else [], if targetSupportsScef then scef else [])

/-- No Ethernet connection goes to an SGSN or to an MME known not to support it. -/
@[req "REQ-29274-7.3.1-019"]
def withoutEthernet {α : Type} (targetIsSgsn targetEthernet : Bool) (cs : List (PdnType × α)) :
    List (PdnType × α) :=
  if targetIsSgsn || !targetEthernet then cs.filter (·.1 != .ethernet) else cs

/-- The SGW's control plane F-TEID, with the S16 exception. A source AMF puts a
reserved TEID and an all zero address on N26. -/
@[req "REQ-29274-7.3.1-021" "REQ-29274-7.3.1-022"]
def sgwEndpoint (noActivePdp bothSupport : Bool) (sender : Node) (teid address : Nat)
    (i : Interface) : Option (Nat × Nat) :=
  if i == .s16 && noActivePdp && bothSupport then none
  else if sender == .amf && i == .n26 then some (0, 0)
  else some (teid, address)

/-- The SGW node name from a source MME or S4-SGSN, with the same exception. -/
@[req "REQ-29274-7.3.1-023"]
def sgwNodeName (noActivePdp bothSupport : Bool) (sender : Node) (name : List UInt8)
    (i : Interface) : Option (List UInt8) :=
  if eps sender && !(i == .s16 && noActivePdp && bothSupport) then some name else none

/-! ## Indication elements of the four messages -/

/-- The Indication element is sent when a flag is set. -/
@[req "REQ-29274-7.3.1-024" "REQ-29274-7.3.1-120" "REQ-29274-7.3.2-005"
  "REQ-29274-7.3.3-002"]
def indicationElement (flags : List Bool) : Bool := indicationPresent flags

/-- Direct forwarding is flagged in an S1 based handover or a handover between
5GS and EPS that supports it, and in no other handover. -/
@[req "REQ-29274-7.3.1-025" "REQ-29274-7.3.1-026"]
def directForwardingFlag (supported : Bool) (h : Handover) : Bool :=
  supported && [Handover.s1Based, .fiveGsToEps, .epsToFiveGs].contains h

/-- The source MME or SGSN and its SGW can establish ISR for the UE. -/
@[req "REQ-29274-7.3.1-027"]
def isrSupportedFlag (sender : Node) (nodeCapable sgwCapable : Bool) : Bool :=
  eps sender && nodeCapable && sgwCapable

/-- On N26 an AMF may mark a 5G-SRVCC handover, and then also an emergency PDU
session. -/
@[req "REQ-29274-7.3.1-036" "REQ-29274-7.3.1-037" "REQ-29274-7.3.1-038"]
def fiveGSrvccFlags (sender : Node) (srvcc emergencySession : Bool) (i : Interface) :
    Bool × Bool :=
  let ho := sender == .amf && i == .n26 && srvcc
  (ho, ho && emergencySession)

/-! ## Request: containers, identification and causes -/

/-- The transparent containers of the source side. -/
inductive Container where
  | eutran | utran | bss
  deriving DecidableEq, Repr

/-- Which container the request has for each handover. -/
@[req "REQ-29274-7.3.1-041" "REQ-29274-7.3.1-043" "REQ-29274-7.3.1-045"]
def sourceContainer : Handover → Option Container
  | .utranGeranToEutran | .s1Based | .sgsnToMmeCombined | .fiveGsToEps | .epsToFiveGs =>
      some .eutran
  | .psToUtranIu | .srnsRelocation | .eutranToUtran => some .utran
  | .psToGeranAGb | .eutranToGeranAGb => some .bss
  | _ => none

/-- Target Identification in relocations towards UTRAN or E-UTRAN, between 5GS
and EPS and in 5G-SRVCC, and on S3 from E-UTRAN to GERAN A/Gb. -/
@[req "REQ-29274-7.3.1-047" "REQ-29274-7.3.1-048"]
def targetIdentification (h : Handover) (i : Interface) : Bool :=
  [Handover.srnsRelocation, .eutranToUtran, .psToUtranIu, .utranGeranToEutran,
    .sgsnToMmeCombined, .s1Based, .fiveGsToEps, .epsToFiveGs, .fiveGSrvcc].contains h || (i == .s3 && h == .eutranToGeranAGb)

/-- The kind of radio cause the source passes on. -/
inductive CauseKind where
  | s1ap | ranap
  deriving DecidableEq, Repr

/-- An MME or AMF sends an S1AP cause, an SGSN a RANAP cause. -/
@[req "REQ-29274-7.3.1-051" "REQ-29274-7.3.1-052" "REQ-29274-7.3.1-053"]
def sourceCause : Node → Option CauseKind
  | .mme | .amf => some .s1ap
  | .sgsn => some .ranap
  | _ => none

/-- Source Identification on S16 in a PS handover from GERAN or UTRAN to GERAN
A/Gb. -/
@[req "REQ-29274-7.3.1-054"]
def sourceIdentification (h : Handover) (i : Interface) : Bool :=
  i == .s16 && h == .geranUtranToGeranAGb

/-- The selected PLMN identity, when the old node has it. -/
@[req "REQ-29274-7.3.1-055"]
def selectedPlmn (sender : Node) (selected : Option Nat) : Option Nat :=
  if eps sender || sender == .amf then selected else none

/-- Recovery at the first contact with the peer. -/
@[req "REQ-29274-7.3.1-056"]
def recovery (firstContact : Bool) (restartCounter : Nat) : Option Nat :=
  if firstContact then some restartCounter else none

/-- The CSG ID the source received from its eNodeB or RNC. -/
@[req "REQ-29274-7.3.1-063"]
def csgId (fromRadio : Option Nat) (i : Interface) : Option Nat :=
  if i == .s3 || i == .s10 || i == .s16 then fromRadio else none

/-- The CSG Membership Indication: the received access mode says hybrid cell, or
the UE has emergency bearers and the target is a CSG cell. -/
@[req "REQ-29274-7.3.1-064"]
def csgMembership (receivedHybrid emergencyBearers targetCsg : Bool) (i : Interface) : Bool :=
  (i == .s3 || i == .s10 || i == .s16) && (receivedHybrid || (emergencyBearers && targetCsg))

/-- The Local Distinguished Name may be given at the first contact. -/
@[req "REQ-29274-7.3.1-067" "REQ-29274-7.3.2-026"]
def distinguishedName (firstContact : Bool) (i : Interface) : Presence :=
  if (i == .s3 || i == .s10 || i == .s16) && firstContact then .may else .none

/-! ## Request: SRVCC -/

/-- The MM context for SRVCC: from an MME or S4-SGSN with both classmarks and the
codec, or on N26 from an AMF with classmark 2 and the codec. -/
@[req "REQ-29274-7.3.1-068"]
def srvccMmContext (sender : Node) (classmark2 classmark3 codec : Bool) (i : Interface) : Bool :=
  (eps sender && (i == .s3 || i == .s10 || i == .s16) && classmark2 && classmark3 && codec) ||
    (sender == .amf && i == .n26 && classmark2 && codec)

/-- The SRVCC flags that are forwarded: ICS on S3, S10 and S16, vSRVCC on S10.
The element goes when one of them is there. -/
@[req "REQ-29274-7.3.1-069" "REQ-29274-7.3.1-070" "REQ-29274-7.3.1-071"]
def srvccFlags (sender : Node) (ics vsrvcc : Option Bool) (i : Interface) :
    Option (Option Bool × Option Bool) :=
  let icsSent := if eps sender && (i == .s3 || i == .s10 || i == .s16) then ics else none
  let vsrvccSent := if sender == .mme && i == .s10 then vsrvcc else none
  if icsSent.isSome || vsrvccSent.isSome then some (icsSent, vsrvccSent) else none

/-- STN-SR and C-MSISDN: from an MME or S4-SGSN that has them, or from an AMF on
N26. -/
@[req "REQ-29274-7.3.1-072" "REQ-29274-7.3.1-073"]
def srvccNumber (sender : Node) (available : Option Nat) (i : Interface) : Option Nat :=
  if (eps sender && (i == .s3 || i == .s10 || i == .s16)) || (sender == .amf && i == .n26) then
    available
  else none

/-! ## Request: subscription data and security -/

/-- The MSISDN on S3 and S16 when SCEF connections are sent. -/
@[req "REQ-29274-7.3.1-088"]
def msisdnForScef (msisdn : Option Nat) (scefConnectionsSent : Nat) (i : Interface) :
    Option Nat :=
  if (i == .s3 || i == .s16) && 0 < scefConnectionsSent then msisdn else none

/-- V2X information from an old MME or AMF that supports V2X, on N26. -/
@[req "REQ-29274-7.3.1-096"]
def v2xInformation (supportsV2x : Bool) (available : Option Nat) (i : Interface) : Option Nat :=
  if i == .n26 && supportsV2x then available else none

/-- The LTE and NR sidelink authorization, and the LTE sidelink aggregate bit
rate of a UE authorized for LTE V2X. -/
@[req "REQ-29274-7.3.1-165" "REQ-29274-7.3.1-166" "REQ-29274-7.3.1-167"]
def sidelinkAuthorization (lte nr : Bool) (lteRate : Nat) : (Bool × Bool) × Option Nat :=
  ((lte, nr), if lte then some lteRate else none)

/-- The NR sidelink aggregate bit rate of a UE authorized for NR V2X. -/
@[req "REQ-29274-7.3.1-168" "REQ-29274-7.3.1-169"]
def nrSidelinkRate (authorized : Bool) (rate : Nat) : Option Nat :=
  if authorized then some rate else none

/-- PC5 link aggregated bit rates may be given for non GBR PC5 QoS flows. -/
@[req "REQ-29274-7.3.1-171"]
def pc5Rates (nonGbrFlows : Bool) : Presence := if nonGbrFlows then .may else .none

/-! ## Request: flags and elements that have their own condition here -/

/-- The connection was marked delay tolerant by the PGW. -/
@[req "REQ-29274-7.3.1-123"]
def delayTolerantFlag (sender : Node) (pgwIndicated : Bool) (i : Interface) : Bool :=
  eps sender && (i == .s3 || i == .s10 || i == .s16) && pgwIndicated

/-- Changes seen by a source SGSN in a RAU without SGSN change and not yet
reported to the PGW. -/
@[req "REQ-29274-7.3.1-130" "REQ-29274-7.3.1-131" "REQ-29274-7.3.1-132"]
def sgsnChangeToReport (sender : Node) (unreported : Changes) : Option Changes :=
  if sender == .sgsn && (unreported.servingNetwork || unreported.timeZone) then some unreported
  else none

/-- Header compression on S10 when negotiated and the target supports CIoT
optimisations. -/
@[req "REQ-29274-7.3.1-142"]
def headerCompression (negotiated targetCiot : Bool) (i : Interface) : Bool :=
  i == .s10 && negotiated && targetCiot

/-- The vSRVCC indicator from a source MME on S10, and the Activity Status
Indicator of a source S4-SGSN on S16 for a bearer kept without a RAB. -/
@[req "REQ-29274-7.3.1-160" "REQ-29274-7.3.1-161"]
def bearerFlags (sender : Node) (vsrvcc : Option Bool) (keptWithoutRab : Bool) (i : Interface) :
    Option Bool × Bool :=
  (if sender == .mme && i == .s10 then vsrvcc else none,
    sender == .sgsn && i == .s16 && keptWithoutRab)

/-! ## Request: the same rules as for a context transfer -/

/-- The UE Usage Type, as in the Context Response. -/
@[req "REQ-29274-7.3.1-083" "REQ-29274-7.3.1-084" "REQ-29274-7.3.1-085"]
def relocationUsageType (sender : Node) (dedicatedCore : Bool) (subscribed : Option Nat)
    (i : Interface) : Option (Option Nat) :=
  usageType sender dedicatedCore subscribed i

/-- The reporting actions of a PDN connection, as in the Context Response. -/
@[req "REQ-29274-7.3.1-117" "REQ-29274-7.3.1-118" "REQ-29274-7.3.1-119"]
def relocationReportingActions (sender : Node) (change csg henb : Option Nat) :
    Option Nat × Option Nat × Option Nat :=
  reportingActions sender change csg henb

/-- The Presence Reporting Areas, as in the Context Response. -/
@[req "REQ-29274-7.3.1-134" "REQ-29274-7.3.1-135" "REQ-29274-7.3.1-137"]
def relocationPresenceAreas (pgwRequested : Bool) (areas : List ReportingArea) :
    List (Nat × Option (List Nat)) :=
  presenceAreas pgwRequested areas

/-- The Transaction Identifier over N26, as in the Context Response. -/
@[req "REQ-29274-7.3.1-159"]
def relocationTransactionIdentifier (geranUtran stored : Bool) (i : Interface) : Presence :=
  transactionIdentifier geranUtran stored i

/-- The PGW-C/SMF set, as in the Context Response. -/
@[req "REQ-29274-7.3.1-172" "REQ-29274-7.3.1-173" "REQ-29274-7.3.1-174"
  "REQ-29274-7.3.1-175"]
def relocationSetAddresses (sender : Node) (sets : List CreateSessionResponse.PgwSet)
    (own : Nat) : Option (List UInt8 × List Nat) :=
  setNameAndAddresses sender sets own

/-- And its other FQDNs and the Group Id. -/
@[req "REQ-29274-7.3.1-177" "REQ-29274-7.3.1-178" "REQ-29274-7.3.1-180"
  "REQ-29274-7.3.1-181"]
def relocationSetNames (sender : Node) (sets : List CreateSessionResponse.PgwSet) (own : Nat)
    (group : Option Nat) : Option (List (List UInt8)) × Option Nat :=
  setNamesAndGroup sender sets own group

/-- Node names on S3 with ISR support, of the source in the request and of the
target in the response. -/
@[req "REQ-29274-7.3.1-075" "REQ-29274-7.3.1-076" "REQ-29274-7.3.2-027"
  "REQ-29274-7.3.2-028"]
def relocationNodeName (sender : Node) (supportsIsr sgwSupportsIsr : Bool) (i : Interface) :
    Bool :=
  isrNodeName sender supportsIsr sgwSupportsIsr i

/-- How a target identifies itself for location services. -/
@[req "REQ-29274-7.3.2-029" "REQ-29274-7.3.2-031" "REQ-29274-7.3.2-032"]
def relocationLcsElement (target : Node) : Option LcsElement := lcsElement target

/-! ## Response -/

/-- A change of SGW: chosen by the target MME or SGSN, or flagged by a target AMF
in an EPS to 5GS handover on N26. -/
@[req "REQ-29274-7.3.2-006" "REQ-29274-7.3.2-007"]
def responseSgwChange (target : Node) (newSgw : Bool) (h : Handover) (i : Interface) : Bool :=
  (eps target && newSgw) || (target == .amf && i == .n26 && h == .epsToFiveGs)

/-- The lists of the response name what was successfully allocated: bearers,
RABs, Packet Flows and SCEF bearers. -/
@[req "REQ-29274-7.3.2-008" "REQ-29274-7.3.2-011" "REQ-29274-7.3.2-014"
  "REQ-29274-7.3.2-036"]
def allocated (requested : List (Nat × Bool)) : List Nat :=
  (requested.filter (·.2)).map (·.1)

/-- The access of a side of the handover. -/
inductive Access where
  | eutran | ngran | utran | geran
  deriving DecidableEq, Repr

/-- Set-up Bearers with an accepting cause between E-UTRAN and NG-RAN accesses. -/
@[req "REQ-29274-7.3.2-009"]
def setUpBearersPresent (source target : Access) (cause : Nat) : Bool :=
  (source == .eutran || source == .ngran) && (target == .eutran || target == .ngran) &&
    cause == CauseValue.requestAccepted

/-- Set-up RABs with an accepting cause, from UTRAN to E-UTRAN or UTRAN and from
E-UTRAN to UTRAN, except on S16 when the request had no PDN Connections. -/
@[req "REQ-29274-7.3.2-012"]
def setUpRabsPresent (source target : Access) (cause : Nat) (requestHadConnections : Bool)
    (i : Interface) : Bool :=
  cause == CauseValue.requestAccepted &&
    ((source == .utran && (target == .eutran || target == .utran)) ||
      (source == .eutran && target == .utran)) &&
    !(i == .s16 && !requestHadConnections)

/-- Set-up PFCs may be given with an accepting cause, in handovers to or from
GERAN. -/
@[req "REQ-29274-7.3.2-015"]
def setUpPfcs (source target : Access) (cause : Nat) : Presence :=
  if cause == CauseValue.requestAccepted && (source == .geran || target == .geran) then .may
  else .none

/-- The radio causes of the target: S1AP (also derived from NGAP), RANAP, and in
a handover to GERAN the cause of the target BSC. -/
@[req "REQ-29274-7.3.2-017" "REQ-29274-7.3.2-018" "REQ-29274-7.3.2-019"]
def targetCauses (s1apOrNgap ranap bssgp : Option Nat) (target : Access) :
    Option Nat × Option Nat × Option Nat :=
  (s1apOrNgap, ranap, if target == .geran then bssgp else none)

/-- The target to source container towards E-UTRAN, between 5GS and EPS (type 3)
and towards UTRAN (type 1), with an accepting cause. -/
@[req "REQ-29274-7.3.2-020" "REQ-29274-7.3.2-021" "REQ-29274-7.3.2-022"
  "REQ-29274-7.3.2-023"]
def targetContainerType (h : Handover) (target : Access) (cause : Nat) : Option Nat :=
  if cause != CauseValue.requestAccepted then none
  else if target == .eutran || h == .fiveGsToEps || h == .epsToFiveGs then some 3
  else if target == .utran then some 1
  else none

/-- The Target BSS to Source BSS container towards GERAN, with an accepting
cause. -/
@[req "REQ-29274-7.3.2-024"]
def bssContainerPresent (target : Access) (cause : Nat) : Bool :=
  target == .geran && cause == CauseValue.requestAccepted

/-- The rejected (v)SRVCC cause of the MSC Server, sent unchanged by the
MME_SRVCC on N26. -/
@[req "REQ-29274-7.3.2-038" "REQ-29274-7.3.2-039"]
def srvccRejected (fromMsc : Option Nat) (i : Interface) : Option Nat :=
  if i == .n26 then fromMsc else none

/-- The MME_SRVCC may give the AMF the number of the MSC Server it chose. -/
@[req "REQ-29274-7.3.2-040" "REQ-29274-7.3.2-041"]
def mscNumber (selected : Nat) (i : Interface) : Option (Presence × Nat) :=
  if i == .n26 then some (.may, selected) else none

/-- A target AMF may identify itself to the source MME. -/
@[req "REQ-29274-7.3.2-042"]
def amfIdentifier (sender receiver : Node) : Presence :=
  if sender == .amf && receiver == .mme then .may else .none

/-! ## Response: bearer contexts for data forwarding -/

/-- The bearer's EPS Bearer ID in S1 based, inter system and Iu mode handovers,
its Packet Flow ID in A/Gb mode ones. -/
@[req "REQ-29274-7.3.2-044" "REQ-29274-7.3.2-045" "REQ-29274-7.3.2-046"]
def bearerNames (h : Handover) : Bool × Bool :=
  ([Handover.s1Based, .fiveGsToEps, .epsToFiveGs, .srnsRelocation, .psToUtranIu,
      .eutranToUtran, .utranGeranToEutran, .sgsnToMmeCombined].contains h,
    [Handover.psToGeranAGb, .eutranToGeranAGb, .geranUtranToGeranAGb].contains h)

/-- The eNodeB or gNodeB downlink forwarding F-TEID: from a target MME with
direct forwarding or indirect forwarding without SGW change, and from a target
AMF in 4G to 5G with direct forwarding, when the radio node gave one. -/
@[req "REQ-29274-7.3.2-047" "REQ-29274-7.3.2-048"]
def dlForwarding (sender : Node) (direct indirectSameSgw : Bool) (admitted : Option Nat) :
    Option Nat :=
  if sender == .mme && (direct || indirectSameSgw) then admitted
  else if sender == .amf && direct then admitted
  else none

/-- The uplink forwarding F-TEID a target MME may include in an intra E-UTRAN
handover. -/
@[req "REQ-29274-7.3.2-049"]
def ulForwarding (intraEutran direct indirectSameSgw : Bool) (admitted : Option Nat) :
    Option Nat :=
  if intraEutran && (direct || indirectSameSgw) then admitted else none

/-- The SGW or UPF downlink forwarding F-TEID with indirect forwarding, when the
SGW changes or the handover is between EPS and 5GS. -/
@[req "REQ-29274-7.3.2-050" "REQ-29274-7.3.2-051"]
def sgwDlForwarding (indirect sgwChange : Bool) (h : Handover) : Bool :=
  indirect && (sgwChange || h == .fiveGsToEps || h == .epsToFiveGs)

/-- Where an SGSN target takes forwarded data. -/
inductive SgsnForwarding where
  | rnc | sgsn
  deriving DecidableEq, Repr

/-- An SGSN sends the RNC or its own F-TEID as the target decided. -/
@[req "REQ-29274-7.3.2-052" "REQ-29274-7.3.2-053"]
def sgsnForwardingFteid (sender : Node) (decision : SgsnForwarding) (rncFteid sgsnFteid : Nat) :
    Option Nat :=
  if sender == .sgsn then
    some (match decision with
      | .rnc => rncFteid
      | .sgsn => sgsnFteid)
  else none

/-- The SGW uplink forwarding F-TEID may be given when available, with indirect
forwarding and SGW change in an intra E-UTRAN handover. -/
@[req "REQ-29274-7.3.2-054"]
def sgwUlForwarding (intraEutran indirect sgwChange : Bool) (available : Option Nat) :
    Option Nat :=
  if intraEutran && indirect && sgwChange then available else none

/-! ## Completion and acknowledgement -/

/-- ISR activation after an inter RAT handover of an ISR capable UE: the flag,
and with it whether the source keeps the context and activates ISR. -/
@[req "REQ-29274-7.3.3-003" "REQ-29274-7.3.3-004"]
def completionIsr (interRat isrCapable : Bool) : Bool × Bool × Bool :=
  let israi := interRat && isrCapable
  (israi, israi, israi)

/-- Notify Source eNB, when the target eNodeB asked in the Handover Notify. -/
@[req "REQ-29274-7.3.3-005"]
def notifySourceEnbFlag (target : Node) (inHandoverNotify : Bool) : Bool :=
  target == .mme && inHandoverNotify

/-- An MME reports secondary RAT usage on S10 when the PLMN configured reporting
and the eNodeB gave data. -/
@[req "REQ-29274-7.3.4-002"]
def mmeSecondaryRatUsage (configured : Bool) (fromRadio : List Nat) (i : Interface) : List Nat :=
  if configured && i == .s10 then fromRadio else []

/-- A source AMF passes on what the source NG-RAN reported after the Handover
Command, naming any bearer of the PDU session. -/
@[req "REQ-29274-7.3.4-004" "REQ-29274-7.3.4-005"]
def amfSecondaryRatUsage (reportsAfterCommand : List Nat) (sessionBearer : Nat) :
    List (Nat × Nat) :=
  reportsAfterCommand.map fun report => (sessionBearer, report)

end FiveGLean.TS29274.ForwardRelocation
