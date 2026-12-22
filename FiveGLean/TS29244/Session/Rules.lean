/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Session.Table

/-!
# TS 29.244 clause 7.5: rules stated in the table rows

The sender and receiver behaviour that the condition cells of the clause 7.5
tables state beyond presence and multiplicity: flag setting, allocation
answers, permitted inclusions and UP function actions. Inputs that depend on
context outside the message are Boolean arguments.
-/

namespace FiveGLean.TS29244.Session

open FiveGLean.TS29244

/-! ## Message types and directions (Table 7.3-1) -/

/-- Who sends a session message. -/
inductive PfcpRole where
  | cp | up
  deriving DecidableEq, Repr

/-- Type, sender and interfaces of a session message. -/
structure MessageInfo where
  msgType : Nat
  sender : PfcpRole
  appl : Appl
  deriving DecidableEq, Repr

/-- Session Establishment Request. -/
@[req "REQ-29244-7.5.2.1-001"]
def establishmentRequest : MessageInfo := ⟨50, .cp, ⟨true, true, true, true, true⟩⟩

/-- Session Establishment Response. -/
@[req "REQ-29244-7.5.3.1-001"]
def establishmentResponse : MessageInfo := ⟨51, .up, ⟨true, true, true, true, false⟩⟩

/-- Session Modification Response. -/
@[req "REQ-29244-7.5.5.1-001"]
def modificationResponse : MessageInfo := ⟨53, .up, ⟨true, true, true, true, false⟩⟩

/-- Session Deletion Request. -/
@[req "REQ-29244-7.5.6-001"]
def deletionRequest : MessageInfo := ⟨54, .cp, ⟨true, true, true, true, false⟩⟩

/-- Session Deletion Response. -/
@[req "REQ-29244-7.5.7.1-001"]
def deletionResponse : MessageInfo := ⟨55, .up, ⟨true, true, true, true, false⟩⟩

/-- Session Report Request. -/
@[req "REQ-29244-7.5.8.1-001"]
def reportRequest : MessageInfo := ⟨56, .up, ⟨true, true, true, true, true⟩⟩

/-- Session Report Response. -/
@[req "REQ-29244-7.5.9.1-001"]
def reportResponse : MessageInfo := ⟨57, .cp, ⟨true, true, true, true, true⟩⟩

/-- Session messages identify the session with the F-SEID in the header. -/
@[req "REQ-29244-7.5.6-002"]
def sessionHeaderValid (seid : Option Nat) : Bool := seid.isSome

/-! ## Flags set by the sender -/

/-- RESTI is set when re-establishing with UP allocated F-TEID or address. -/
@[req "REQ-29244-7.5.2.1-034"]
def restiFlag (reestablishing upAllocatesFTeidOrAddress : Bool) : Bool := reestablishing && upAllocatesFTeidOrAddress

/-- SUMPC is set to stop the measurement of charging URRs (ASPOC set). -/
@[req "REQ-29244-7.5.2.1-035" "REQ-29244-7.5.4.1-044"]
def sumpcFlag (stopChargingUsage : Bool) : Bool := stopChargingUsage

/-- RUMUC is set to resume the measurement of charging URRs. -/
@[req "REQ-29244-7.5.4.1-045"]
def rumucFlag (resumeChargingUsage : Bool) : Bool := resumeChargingUsage

/-- HRSBOM is set by a V-SMF towards the local PSA. -/
@[req "REQ-29244-7.5.2.1-036" "REQ-29244-7.5.4.1-047"]
def hrsbomFlag (vSmfSupportsHrSbo pduSessionInHrSbo : Bool) : Bool := vSmfSupportsHrSbo && pduSessionInHrSbo

/-- EPRI excludes the session from restoration after an SMF failure. -/
@[req "REQ-29244-7.5.2.1-037"]
def epriFlag (ssetOrMpasSupported excludeFromRestoration : Bool) : Bool := ssetOrMpasSupported && excludeFromRestoration

/-- PLLSSM asks the MB-UPF for a lower layer SSM and C-TEID. -/
@[req "REQ-29244-7.5.2.1-080"]
def pllssmFlag (multicastOnN3mbOrN19mb : Bool) : Bool := multicastOnN3mbOrN19mb

/-- JMBSSM asks the MB-UPF to join the source specific multicast tree. -/
@[req "REQ-29244-7.5.2.1-081"]
def jmbssmFlag (multicastOnN6mb : Bool) : Bool := multicastOnN6mb

/-- MBS RESTI is set on re-establishment. -/
@[req "REQ-29244-7.5.2.1-082"]
def mbsRestiFlag (reestablishing : Bool) : Bool := reestablishing

/-- DROBU asks the UP function to drop buffered packets. -/
@[req "REQ-29244-7.5.4.1-042" "REQ-29244-7.5.9.1-007"]
def drobuFlag (dropBuffered : Bool) : Bool := dropBuffered

/-- QAURR requests immediate reports of all URRs. -/
@[req "REQ-29244-7.5.4.1-043"]
def qaurrFlag (queryAll : Bool) : Bool := queryAll

/-- DETEID deletes all N3mb and N19mb downlink F-TEIDs on a change to buffering. -/
@[req "REQ-29244-7.5.4.1-046"]
def deteidFlag (deleteAll fromForwardToBuffer : Bool) : Bool := deleteAll && fromForwardToBuffer

/-- TLMIP derives the outer DSCP from the incoming packets. -/
@[req "REQ-29244-7.5.2.3-032" "REQ-29244-7.5.4.3-022"]
def tlmipFlag (copyIncomingMarking : Bool) : Bool := copyIncomingMarking

/-- OTRI requests a single report per data flow. -/
@[req "REQ-29244-7.5.2.3-101"]
def otriFlag (reportFirstOccurrenceOnly : Bool) : Bool := reportFirstOccurrenceOnly

/-- NN19DT reports a new N19mb downlink TEID. -/
@[req "REQ-29244-7.5.3.1-045"]
def nn19dtFlag (allocatedNewN19mbTeid : Bool) : Bool := allocatedNewN19mbTeid

/-- JMTI reports the joined multicast tree. -/
@[req "REQ-29244-7.5.3.1-046"]
def jmtiFlag (joinedMulticastTree : Bool) : Bool := joinedMulticastTree

/-- N19DTR reports the removal of the N19mb tunnel. -/
@[req "REQ-29244-7.5.3.1-047"]
def n19dtrFlag (removingN19mbTunnel : Bool) : Bool := removingN19mbTunnel

/-- PURU reports unacknowledged usage reports. -/
@[req "REQ-29244-7.5.7.1-014"]
def puruFlag (unacknowledgedReportsPending : Bool) : Bool := unacknowledgedReportsPending

/-- The UP function may ask to delete the session when both support EPFAR. -/
@[req "REQ-29244-7.5.8.1-013"]
def psdbuMaySet (bothSupportEpfar upNeedsDeletion : Bool) : Bool := bothSupportEpfar && upNeedsDeletion

/-- The flag is also set on the last report after a deletion request. -/
@[req "REQ-29244-7.5.8.1-014"]
def lastReportAfterDeletion (lastReport deletionRequestReceived : Bool) : Bool := lastReport && deletionRequestReceived

/-- PPPCP reports pending uplink payload for the new SMF. -/
@[req "REQ-29244-7.5.8.1-015"]
def pppcpFlag (reportTypeUisr uplinkPayloadPending : Bool) : Bool := reportTypeUisr && uplinkPayloadPending

/-- DQFI marks the flow of the default QoS rule. -/
@[req "REQ-29244-7.5.2.9-030"]
def dqfiFlag (defaultQosRule : Bool) : Bool := defaultQosRule

/-- ULPMI requests UL periodicity measurement when the PCF gave none. -/
@[req "REQ-29244-7.5.2.9-047"]
def ulpmiFlag (ulPeriodicityFromPcf : Bool) : Bool := !ulPeriodicityFromPcf

/-- DLPMI requests DL periodicity measurement when the PCF gave none. -/
@[req "REQ-29244-7.5.2.9-048"]
def dlpmiFlag (dlPeriodicityFromPcf : Bool) : Bool := !dlPeriodicityFromPcf

/-- N6JMI requests N6 jitter measurement. -/
@[req "REQ-29244-7.5.2.9-049"]
def n6jmiFlag (measureN6Jitter : Bool) : Bool := measureN6Jitter

/-- DUPL: notifications go over N4 as well as directly; otherwise only directly. -/
@[req "REQ-29244-7.5.2.9-041" "REQ-29244-7.5.2.9-042"]
def notificationTargets (dupl : Bool) : Bool × Bool := (dupl, true)

/-- ALBI allows autonomous load balancing. -/
@[req "REQ-29244-7.5.2.8-014" "REQ-29244-7.5.4.16-015"]
def albiFlag (smfAllows loadBalancing : Bool) : Bool := smfAllows && loadBalancing

/-- UEAI allows UE assisted load balancing. -/
@[req "REQ-29244-7.5.2.8-015" "REQ-29244-7.5.4.16-016"]
def ueaiFlag (smfAllows loadBalancing : Bool) : Bool := smfAllows && loadBalancing

/-! ## CHOOSE bits -/

/-- CH asks the UP function to assign a local F-TEID. -/
@[req "REQ-29244-7.5.2.2-035" "REQ-29244-7.5.2.2-112" "REQ-29244-7.5.2.7-004" "REQ-29244-7.5.4.13-004"]
def chooseFTeidFlag (cpWantsUpToAllocate : Bool) : Bool := cpWantsUpToAllocate

/-- CH asks the UP function to assign a local ingress tunnel. -/
@[req "REQ-29244-7.5.2.2-038" "REQ-29244-7.5.2.7-033"]
def chooseIngressTunnelFlag (cpWantsUpToAllocate : Bool) : Bool := cpWantsUpToAllocate

/-- CHV4/CHV6 ask the UP function to assign the UE address or prefix. -/
@[req "REQ-29244-7.5.2.2-045" "REQ-29244-7.5.2.7-009"]
def chooseUeIpFlag (upSupportsAllocation cpWantsUpToAllocate : Bool) : Bool := upSupportsAllocation && cpWantsUpToAllocate

/-! ## Permitted and conditional inclusions -/

/-- The UE IP Address IE may carry the CP function address, to match signalling towards it. -/
@[req "REQ-29244-7.5.2.2-046" "REQ-29244-7.5.2.7-010"]
def cpAddressAsDestinationAllowed (matchesCpSignalling : Bool) : Bool := matchesCpSignalling

/-- The IE may also be sent when UP function features need it. -/
@[req "REQ-29244-7.5.2.2-076" "REQ-29244-7.5.2.3-047" "REQ-29244-7.5.2.7-030"]
def interfaceTypeAllowedOtherwise (neededByUpFunction : Bool) : Bool := neededByUpFunction

/-- Unencrypted traffic: the IE may describe protocol, header extensions and payload. -/
@[req "REQ-29244-7.5.2.2-088"]
def protocolDescriptionAllowed (endToEndEncrypted : Bool) : Bool := !endToEndEncrypted

/-- Encrypted traffic: the IE may say how to retrieve media related information. -/
@[req "REQ-29244-7.5.2.2-089"]
def protocolDescriptionRetrievalAllowed (endToEndEncrypted : Bool) : Bool := endToEndEncrypted

/-- The IE is present when a bidirectional Ethernet filter is required. -/
@[req "REQ-29244-7.5.2.2-096"]
def bidirectionalFilterRequired (bidirectionalEthernetFilter : Bool) : Bool := bidirectionalEthernetFilter

/-- For IPv4 or IPv6 Ethertypes the IE describes the IP packet filter set. -/
@[req "REQ-29244-7.5.2.2-104"]
def ipFilterSetInEthernetFilter (filteringRequired ipPayload : Bool) : Bool := filteringRequired && ipPayload

/-- The IE may be present in the latter steering case. -/
@[req "REQ-29244-7.5.2.8-006" "REQ-29244-7.5.2.8-008"]
def steeringModeExtraAllowed (latterCase : Bool) : Bool := latterCase

/-- Redundant steering takes a maximum RTT or a maximum loss rate, not both. -/
@[req "REQ-29244-7.5.2.8-012"]
def redundantThresholdsValid (rtt lossRate : Option Nat) : Bool := !(rtt.isSome && lossRate.isSome)

/-- In all other cases the IE is absent. -/
@[req "REQ-29244-7.5.2.8-017"]
def steeringExtraAbsent (applicable present : Bool) : Bool := applicable || !present

/-- The DL Flow Level Marking related values may be taken from the listed sources; any provided value is used. -/
@[req "REQ-29244-7.5.2.5-007" "REQ-29244-7.5.2.5-008" "REQ-29244-7.5.2.5-011" "REQ-29244-7.5.2.5-014"]
def markingValueChoice (provided : Option Nat) (preconfigured : Nat) : Nat := provided.getD preconfigured

/-- Same choice of marking values on modification. -/
@[req "REQ-29244-7.5.4.5-008" "REQ-29244-7.5.4.5-009" "REQ-29244-7.5.4.5-012"]
def markingValueUpdate (provided : Option Nat) (stored : Nat) : Nat := provided.getD stored

/-- The IE is set when the UP function marks packets for QoS. -/
@[req "REQ-29244-7.5.2.5-018"]
def qosMarkingRequired (upMustMark : Bool) : Bool := upMustMark

/-- The IE is set when the DL Flow Level Marking changes. -/
@[req "REQ-29244-7.5.4.5-014"]
def flowLevelMarkingUpdateRequired (markingNeedsChange : Bool) : Bool := markingNeedsChange

/-- A RAT change is reported for non MA PDU sessions. -/
@[req "REQ-29244-7.5.4.1-092"]
def ratTypeRequired (ratChanged cpInforms maPduSession : Bool) : Bool := ratChanged && cpInforms && !maPduSession

/-- SNDEM accompanies a downstream F-TEID change that needs End Markers. -/
@[req "REQ-29244-7.5.4.3-028"]
def sndemRequired (fteidModified endMarkersRequested : Bool) : Bool := fteidModified && endMarkersRequested

/-- The IE is provided over N16a when changed. -/
@[req "REQ-29244-7.5.4.3-032"]
def provideOverN16aWhenChanged (changed : Bool) : Bool := changed

/-- The Header Handling Control Rule is provided when changed or added. -/
@[req "REQ-29244-7.5.4.3-035"]
def headerHandlingProvided (ruleChanged ruleAdded : Bool) : Bool := ruleChanged || ruleAdded

/-- The IE is also present under the listed additional conditions. -/
@[req "REQ-29244-7.5.5.1-010"]
def createdPdrAlsoRequired (additionalCondition : Bool) : Bool := additionalCondition

/-- The SMF may set the IE for sessions controlled by several SMFs of a set. -/
@[req "REQ-29244-7.5.9.1-008" "REQ-29244-7.5.9.1-010" "REQ-29244-7.5.9.1-012"]
def newCpFSeidAllowed (upSupportsSmfSet acceptedOrRedirect : Bool) : Bool := upSupportsSmfSet && acceptedOrRedirect

/-- For 5GC the QFI of the downlink packet is included over N4 when available. -/
@[req "REQ-29244-7.5.8.2-006"]
def qfiIncludedOverN4 (fiveGc qfiAvailable : Bool) : Bool := fiveGc && qfiAvailable

/-! ## Allocation results in responses -/

/-- Every allocation the CP function asked for is answered in the Created PDR IE. -/
@[req "REQ-29244-7.5.3.2-002" "REQ-29244-7.5.3.2-004" "REQ-29244-7.5.3.2-006" "REQ-29244-7.5.3.2-007"]
def allocationsAnswered (askFTeid askUeIp askMappedN6 askIngress : Bool)
    (hasFTeid hasUeIp hasMappedN6 hasIngress : Bool) : Bool :=
  (!askFTeid || hasFTeid) && (!askUeIp || hasUeIp) && (!askMappedN6 || hasMappedN6) &&
    (!askIngress || hasIngress)

/-- Same rule for the Created Traffic Endpoint IE. -/
@[req "REQ-29244-7.5.3.5-003" "REQ-29244-7.5.3.5-005" "REQ-29244-7.5.3.5-007" "REQ-29244-7.5.3.5-008"]
def endpointAllocationsAnswered (askFTeid askUeIp askMappedN6 askIngress : Bool)
    (hasFTeid hasUeIp hasMappedN6 hasIngress : Bool) : Bool :=
  allocationsAnswered askFTeid askUeIp askMappedN6 askIngress hasFTeid hasUeIp hasMappedN6 hasIngress

/-- An Updated PDR IE carries the F-TEID the UP function allocated. -/
@[req "REQ-29244-7.5.5.5-004"]
def updatedPdrFTeidAnswered (allocated hasFTeid : Bool) : Bool := !allocated || hasFTeid

/-- BII or RII requests the port number and the user plane node ID. -/
@[req "REQ-29244-7.5.3.6-002" "REQ-29244-7.5.3.6-003"]
def bridgeInfoAnswered (requested hasPort hasNodeId : Bool) : Bool := !requested || (hasPort && hasNodeId)

/-- With distinct pool identities the IPv4 one precedes the IPv6 one. -/
@[req "REQ-29244-7.5.2.2-028"]
def poolIdentities (v4 v6 : List UInt8) : List (List UInt8) := [v4, v6]

/-- The order of the address IEs gives the priority: primary first, then secondary. -/
@[req "REQ-29244-7.5.3.1-035" "REQ-29244-7.5.3.1-038"]
def primarySecondary {α : Type} (ies : List α) : Option α × Option α := (ies[0]?, ies[1]?)

/-- The Tunnel Preference orders the L2TP attempts (lowest first). -/
@[req "REQ-29244-7.5.2.1-071"]
def l2tpAttemptOrder {α : Type} (tunnels : List (Nat × α)) : List (Nat × α) := tunnels.mergeSort (·.1 ≤ ·.1)

/-! ## Values taken from the MBS session -/

/-- On N4mb the multicast filter takes the addresses of the MBS session SSM. -/
@[req "REQ-29244-7.5.2.2-107" "REQ-29244-7.5.2.2-110"]
def ssmFilterAddresses (ssmSource ssmDestination : List UInt8) : List UInt8 × List UInt8 := (ssmSource, ssmDestination)

/-- The outer header uses the lower layer SSM and C-TEID of the MBS session. -/
@[req "REQ-29244-7.5.2.3-071"]
def mbsOuterHeader (llSsm : List UInt8) (cTeid : Nat) : List UInt8 × Nat := (llSsm, cTeid)

/-- The new multicast transport information is carried when it changes. -/
@[req "REQ-29244-7.5.4.1-096"]
def multicastTransportInfoRequired (transportChanged : Bool) : Bool := transportChanged

/-! ## UP function behaviour -/

/-- Streaming reporting: a Trace Collection Entity URI overrides the IP address. -/
@[req "REQ-29244-7.5.2.1-063" "REQ-29244-7.5.4.1-104"]
def traceDestination (supportsStreaming : Bool) (uri : Option (List UInt8)) (ip : List UInt8) : List UInt8 :=
  if supportsStreaming then uri.getD ip else ip

/-- A Trace Information of null length deactivates the trace. -/
@[req "REQ-29244-7.5.4.1-059"]
def traceDeactivated (info : List UInt8) : Bool := info.isEmpty

/-- Trace and UE level measurement set the Trace Information per clause 5.15A.2. -/
@[req "REQ-29244-7.5.4.1-060"]
def traceWithMeasurement (trace ueMeasurement : Bool) : Bool := trace && ueMeasurement

/-- Duplicated packets use the forwarding parameters except for the redundant transmission ones. -/
@[req "REQ-29244-7.5.2.3-015"]
def duplicateParameters {α : Type} (forwarding : α) (redundant : Option α) : α := redundant.getD forwarding

/-- With the TLMIP marking the Transport Level Marking IE is absent. -/
@[req "REQ-29244-7.5.2.3-028"]
def markingExclusive (tlmip hasTransportLevelMarking : Bool) : Bool := !(tlmip && hasTransportLevelMarking)

/-- Packet Rate rules are enforced only after the stated event. -/
@[req "REQ-29244-7.5.2.5-017"]
def enforcePacketRate (eventOccurred : Bool) (allowed sent : Nat) : Bool := !eventOccurred || decide (sent < allowed)

/-- Packets beyond the suggested buffering limit are discarded. -/
@[req "REQ-29244-7.5.2.6-007" "REQ-29244-7.5.4.11-007" "REQ-29244-7.5.9.2-011"]
def bufferPacket {α : Type} (limit : Nat) (buffer : List α) (p : α) : List α :=
  if buffer.length < limit then buffer ++ [p] else buffer

/-- A buffer within its limit never exceeds it. -/
theorem bufferPacket_length {α : Type} (limit : Nat) (buffer : List α) (p : α)
    (h : buffer.length ≤ limit) : (bufferPacket limit buffer p).length ≤ limit := by
  unfold bufferPacket
  split
  · rw [List.length_append, List.length_singleton]; omega
  · exact h

/-- A received PDU Set Importance overrides the preconfigured one. -/
@[req "REQ-29244-7.5.2.5-035" "REQ-29244-7.5.4.5-035"]
def pduSetImportance (received : Option Nat) (preconfigured : Nat) : Nat := received.getD preconfigured

/-- Later messages use the new CP F-SEID. -/
@[req "REQ-29244-7.5.4.1-002"]
def currentCpFSeid (stored : Nat) (new : Option Nat) : Nat := new.getD stored

/-- Removing a Traffic Endpoint deletes the PDRs that refer to it. -/
@[req "REQ-29244-7.5.4.1-013"]
def removeTrafficEndpoint (pdrs : List (Nat × Option Nat)) (endpoint : Nat) : List (Nat × Option Nat) :=
  pdrs.filter fun p => p.2 != some endpoint

/-- No remaining PDR refers to the removed Traffic Endpoint. -/
theorem removeTrafficEndpoint_clean (pdrs : List (Nat × Option Nat)) (e : Nat)
    (p : Nat × Option Nat) (h : p ∈ removeTrafficEndpoint pdrs e) : p.2 ≠ some e := by
  simp [removeTrafficEndpoint, List.mem_filter] at h
  exact h.2

/-- PDRs referring to a Traffic Endpoint use its updated information. -/
@[req "REQ-29244-7.5.4.1-039"]
def endpointOf {α : Type} (endpoints : Nat → α) (pdrEndpoint : Nat) : α := endpoints pdrEndpoint

/-- Which directions QoS monitoring covers. -/
@[req "REQ-29244-7.5.2.9-016" "REQ-29244-7.5.2.9-017" "REQ-29244-7.5.2.9-018" "REQ-29244-7.5.2.9-019"]
structure MonitoredDirections where
  uplink : Bool
  downlink : Bool
  roundTrip : Bool := false
  gtpuPathBased : Bool := false
  deriving DecidableEq, Repr

/-- The N6 jitter report is triggered when the measured jitter exceeds the provisioned threshold. -/
@[req "REQ-29244-7.5.2.9-053" "REQ-29244-7.5.2.9-055"]
def n6JitterReport (measureJitter : Bool) (threshold : Option Nat) (jitter : Nat) : Bool :=
  measureJitter && threshold.any (decide <| · < jitter)

/-- Volume is measured before QoS enforcement when the flag is set. -/
@[req "REQ-29244-7.5.2.4-043"]
def measuredVolume (beforeQos : Bool) (received forwarded : Nat) : Nat := if beforeQos then received else forwarded

/-- Measurement runs unless the Inactive Measurement Flag is set. -/
@[req "REQ-29244-7.5.2.4-044" "REQ-29244-7.5.2.4-045" "REQ-29244-7.5.4.4-046" "REQ-29244-7.5.4.4-047"]
def measurementActive (inactiveFlag : Option Bool) : Bool := inactiveFlag != some true

/-- Reduced reporting keeps only the Application ID in application detection reports. -/
@[req "REQ-29244-7.5.2.4-046" "REQ-29244-7.5.4.4-048"]
def applicationReport (reduced : Bool) (appId : List UInt8) (details : List (List UInt8)) : List UInt8 × List (List UInt8) :=
  (appId, if reduced then [] else details)

/-- Time metering starts at once when requested, else at the first packet. -/
@[req "REQ-29244-7.5.2.4-047" "REQ-29244-7.5.4.4-049"]
def immediateTimeMetering (timeBased flag firstPacketSeen : Bool) : Bool := firstPacketSeen || (timeBased && flag)

/-- Packet counts accompany volume measurements on request. -/
@[req "REQ-29244-7.5.2.4-048" "REQ-29244-7.5.4.4-050"]
def numberOfPacketsReported (volumeBased flag : Bool) : Bool := volumeBased && flag

/-- Start Pause of Charging is sent upstream when the dropped traffic threshold is reached. -/
@[req "REQ-29244-7.5.2.4-049" "REQ-29244-7.5.4.4-050"]
def sendStartPause (requested thresholdReached : Bool) : Bool := requested && thresholdReached

/-- An applicable URR stops measuring on Start Pause of Charging. -/
@[req "REQ-29244-7.5.2.4-050" "REQ-29244-7.5.4.4-051"]
def stopOnStartPause (applicable startPauseReceived : Bool) : Bool := applicable && startPauseReceived

/-- The control flag makes the Inactive Measurement Flag apply to the ASPOC URRs. -/
@[req "REQ-29244-7.5.2.4-051" "REQ-29244-7.5.4.4-052"]
def applyInactiveControl (control aspoc : Bool) (current inactive : Bool) : Bool :=
  if control && aspoc then !inactive else current

/-- RCSR requests a rate control status report at release. -/
@[req "REQ-29244-7.5.2.5-025" "REQ-29244-7.5.4.5-020"]
def reportRateStatusAtRelease (rcsr released : Bool) : Bool := rcsr && released

/-- IQFISN asks to insert the DL MBS QFI sequence number. -/
@[req "REQ-29244-7.5.2.5-027"]
def insertMbsSequenceNumber (iqfisn : Bool) : Bool := iqfisn

/-- EDBMI marks the last PDU of each data burst. -/
@[req "REQ-29244-7.5.2.5-028" "REQ-29244-7.5.4.5-023"]
def markEndOfDataBurst (edbmi lastPduOfBurst : Bool) : Bool := edbmi && lastPduOfBurst

/-- EML4S asks for L4S ECN marking. -/
@[req "REQ-29244-7.5.2.5-029" "REQ-29244-7.5.4.5-025"]
def ecnMarkingL4s (eml4s congested : Bool) : Bool := eml4s && congested

/-- PDUSM asks for PDU Set marking on downlink. -/
@[req "REQ-29244-7.5.2.5-030" "REQ-29244-7.5.4.5-027"]
def pduSetMarking (pdusm downlink : Bool) : Bool := pdusm && downlink

/-- DBSMI inserts the data burst size in the first PDUs. -/
@[req "REQ-29244-7.5.2.5-031" "REQ-29244-7.5.4.5-029"]
def insertDataBurstSize (dbsmi firstPdusOfBurst : Bool) : Bool := dbsmi && firstPdusOfBurst

/-- TNBMI inserts the time to next burst. -/
@[req "REQ-29244-7.5.2.5-032" "REQ-29244-7.5.4.5-031"]
def insertTimeToNextBurst (tnbmi downlink : Bool) : Bool := tnbmi && downlink

/-- An indication set earlier is stopped by sending it with value 0. -/
@[req "REQ-29244-7.5.4.5-024" "REQ-29244-7.5.4.5-026" "REQ-29244-7.5.4.5-028" "REQ-29244-7.5.4.5-030"]
def updateIndication (stored : Bool) (received : Option Bool) : Bool := received.getD stored

/-- Time to Next Burst marking stops the same way. -/
@[req "REQ-29244-7.5.4.5-032"]
def updateTnbmi (stored : Bool) (received : Option Bool) : Bool := updateIndication stored received

/-- An IE of null length removes the stored value. -/
@[req "REQ-29244-7.5.4.16-007" "REQ-29244-7.5.4.16-010"]
def updateOrRemove (stored : Option (List UInt8)) (received : Option (List UInt8)) : Option (List UInt8) :=
  match received with
  | none => stored
  | some b => if b.isEmpty then none else some b

/-- Rules that a Session Modification Request may create. -/
@[req "REQ-29244-7.5.4.17-001"]
def modificationCreatableIeTypes : List Nat := [1, 3, 6, 7, 85, 165]

/-- A PMIC travels with its NW-TT port number. -/
@[req "REQ-29244-7.5.4.18-004" "REQ-29244-7.5.5.3-004" "REQ-29244-7.5.8.5-004"]
def nwttPortRequired (pmicPresent portPresent : Bool) : Bool := !pmicPresent || portPresent

/-- The Paging Policy Indication copies the DSCP of the triggering packet. -/
@[req "REQ-29244-7.5.8.2-005"]
def pagingPolicyIndication (tosOrTrafficClass : UInt8) : Nat := tosOrTrafficClass.toNat / 4

/-- MT-SDT: the sum of downlink packet sizes per QFI. -/
@[req "REQ-29244-7.5.8.2-007"]
def downlinkSizePerQfi (packets : List (Nat × Nat)) (qfi : Nat) : Nat :=
  ((packets.filter (·.1 == qfi)).map (·.2)).sum

/-- One Downlink Data Service Information per reported PDR ID, in the same order. -/
@[req "REQ-29244-7.5.8.2-008" "REQ-29244-7.5.8.2-009"]
def serviceInfoPerPdr {α : Type} (pdrIds : List Nat) (info : Nat → α) : List α := pdrIds.map info

/-- As many service information IEs as PDR IDs. -/
theorem serviceInfoPerPdr_length {α : Type} (ids : List Nat) (f : Nat → α) :
    (serviceInfoPerPdr ids f).length = ids.length := List.length_map ..

/-- The N6 jitter measurement carries the DL periodicity. -/
@[req "REQ-29244-7.5.8.6-022"]
def n6JitterMeasurement (jitter dlPeriodicity : Nat) : Nat × Nat := (jitter, dlPeriodicity)

end FiveGLean.TS29244.Session
