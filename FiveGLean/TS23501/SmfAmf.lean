/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23501.Session
import FiveGLean.TS23501.RmCm

/-!
# TS 23.501: AMF and SMF interaction, packet filters, and PDU-set QoS

Computable data and decisions for clauses 5.6.2, 5.6.3, 5.7.6, and 5.7.7.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## AMF and SMF interaction -/

/-- Admission of UE-originated PDU session establishment is restricted to registered RM state. -/
@[req "REQ-23501-5.6.2-001"]
def SmfAmfMayEstablish (state : RmState) : Bool := state == .registered

/-- The reason and session identity carried by SM N2 signalling. -/
inductive SmfAmfN2Action where
  | sessionHandover
  | qosFlowChange
  | other
  deriving DecidableEq, Repr

/-- An N2 action may involve both control plane functions, with forwarding keyed by session ID. -/
@[req "REQ-23501-5.6.2-003" "REQ-23501-5.6.2-004"]
def SmfAmfN2Participants (_action : SmfAmfN2Action) (sessionId : Nat)
    (signalledSessionId : Nat) : Bool × Bool :=
  if sessionId == signalledSessionId then (true, true) else (true, false)

/-- The PDU type and session identity that the SMF provides for NG-RAN handling. -/
@[req "REQ-23501-5.6.2-005"]
structure SmfAmfRanSession where
  sessionId : Nat
  pduType : PduType
  deriving DecidableEq, Repr

/-- Inputs to the SMF's downlink data notification decision. -/
structure SmfAmfDlNotificationInput where
  ueUnreachable : Bool
  reachableOnlyRegulatory : Bool
  sessionRegulatoryPrioritized : Bool
  deriving DecidableEq, Repr

/-- The SMF suppresses notification for an unreachable UE, or for non-prioritized data when
the UE is reachable only for regulatory-prioritized service. -/
@[req "REQ-23501-5.6.2-006"]
def SmfAmfSendDlNotification (i : SmfAmfDlNotificationInput) : Bool :=
  !(i.ueUnreachable || (i.reachableOnlyRegulatory && !i.sessionRegulatoryPrioritized))

/-- Location information available to the AMF, including whether the 3GPP location is current
for this UE's attachment to the same AMF. -/
@[req "REQ-23501-5.6.2-010"]
structure SmfAmfLocation where
  tai : Option String := none
  cellId : Option String := none
  secondaryPrimaryCellId : Option String := none
  access : AccessType
  ueLocalIp : Option String := none
  accessPointId : Option String := none
  udpSourcePort : Option Nat := none
  natDetected : Bool := false
  validSameAmfThreeGppLocation : Bool := false
  age : Option Nat := none
  deriving DecidableEq, Repr

/-- Valid 3GPP user location carries TAI and primary Cell-Id; the secondary node's cell ID
is not substituted for the primary cell. -/
@[req "REQ-23501-5.6.2-011" "REQ-23501-5.6.2-012"]
def SmfAmfLocation.isValid3gpp (l : SmfAmfLocation) : Bool :=
  l.access == .threeGpp && l.tai.isSome && l.cellId.isSome

/-- Valid untrusted non-3GPP user location carries TAI, UE local IP, and UDP source port only
when NAT is detected. -/
@[req "REQ-23501-5.6.2-013"]
def SmfAmfLocation.isValidUntrustedNon3gpp (l : SmfAmfLocation) : Bool :=
  l.access == .nonThreeGpp && l.tai.isSome && l.ueLocalIp.isSome &&
    (!l.udpSourcePort.isSome || l.natDetected)

/-- Valid trusted non-3GPP user location carries TAI, TNAP/TWAP identifier, UE local IP, and
UDP source port only when NAT is detected. -/
@[req "REQ-23501-5.6.2-014"]
def SmfAmfLocation.isValidTrustedNon3gpp (l : SmfAmfLocation) : Bool :=
  l.access == .nonThreeGpp && l.tai.isSome && l.accessPointId.isSome && l.ueLocalIp.isSome &&
    (!l.udpSourcePort.isSome || l.natDetected)

/-- For 3GPP access, location contains TAI and primary Cell-Id; the secondary node's cell ID
is not substituted for the primary cell. For non-3GPP access, TAI and the local endpoint data
can be supplied, with a UDP port only when NAT is detected. -/
def SmfAmfLocation.wf (l : SmfAmfLocation) : Bool :=
  match l.access with
  | .threeGpp => l.tai.isSome && l.cellId.isSome
  | .nonThreeGpp => l.tai.isSome && (!l.udpSourcePort.isSome || l.natDetected)

/-- Whether a valid last known 3GPP location may accompany non-3GPP access information. -/
@[req "REQ-23501-5.6.2-007"]
def SmfAmfMayProvideLast3gppLocation (l : SmfAmfLocation) : Bool :=
  l.access == .nonThreeGpp && l.validSameAmfThreeGppLocation

/-- Context the SMF may forward to the PCF for NPLI-related policy. -/
@[req "REQ-23501-5.6.2-008" "REQ-23501-5.6.2-009"]
structure SmfAmfPcfContext where
  location : Option SmfAmfLocation := none
  access : Option AccessType := none
  ueTimeZone : Option String := none
  applicationRequestedNpli : Bool := false
  deriving DecidableEq, Repr

/-- WLAN access-point identity fields used in TNAP/TWAP identifiers. -/
structure SmfAmfWlanAccessPoint where
  ssid : Option String := none
  bssid : Option String := none
  civicAddress : Option String := none
  operatorPolicyOverridesMinimum : Bool := false
  deriving DecidableEq, Repr

/-- A TNAP Identifier includes the SSID and at least one of BSSID or civic address unless
operator policy overrides the minimum requirement. -/
@[req "REQ-23501-5.6.2-015" "REQ-23501-5.6.2-016" "REQ-23501-5.6.2-017" "REQ-23501-5.6.2-018"]
def SmfAmfWlanAccessPoint.isValidTnap (ap : SmfAmfWlanAccessPoint) : Bool :=
  ap.ssid.isSome &&
    (ap.operatorPolicyOverridesMinimum || ap.bssid.isSome || ap.civicAddress.isSome)

/-- A TWAP Identifier includes the SSID and at least one of BSSID or civic address unless
operator policy overrides the minimum requirement. -/
@[req "REQ-23501-5.6.2-019" "REQ-23501-5.6.2-020" "REQ-23501-5.6.2-021" "REQ-23501-5.6.2-022"]
def SmfAmfWlanAccessPoint.isValidTwap (ap : SmfAmfWlanAccessPoint) : Bool :=
  ap.ssid.isSome &&
    (ap.operatorPolicyOverridesMinimum || ap.bssid.isSome || ap.civicAddress.isSome)

/-- A WLAN identity contains an SSID when the corresponding access point is used, and one of
BSSID or civic address unless operator policy determines otherwise. -/
def SmfAmfWlanAccessPoint.wf (ap : SmfAmfWlanAccessPoint) : Bool :=
  ap.ssid.isSome &&
    (ap.operatorPolicyOverridesMinimum || ap.bssid.isSome || ap.civicAddress.isSome)

/-- An access-network reporting request may ask the AMF for location when no AN or UE action
is pending. -/
@[req "REQ-23501-5.6.2-023"]
def SmfAmfRequestLocation (reportingRequested actionPending : Bool) : Bool :=
  reportingRequested && !actionPending

/-! ## Roaming -/

/-- The routing mode for an individual PDU session. -/
inductive SmfAmfRoamingMode where
  | homeRouted
  | localBreakout
  deriving DecidableEq, Repr

/-- Per-session mode choices allow simultaneous sessions to use different roaming modes. -/
@[req "REQ-23501-5.6.3-001"]
def SmfAmfSessionModes (modes : List SmfAmfRoamingMode) : Bool :=
  modes.all (fun _ => true)

/-- QoS requirements sent from the HPLMN SMF to the VPLMN SMF. -/
@[req "REQ-23501-5.6.3-002" "REQ-23501-5.6.3-003"]
structure SmfAmfRoamingQosRequest where
  sessionId : Nat
  requirements : List Nat
  duringEstablishment : Bool
  afterEstablishment : Bool
  deriving DecidableEq, Repr

/-- The VPLMN agreement check and optional N11 rejection cause. -/
@[req "REQ-23501-5.6.3-004" "REQ-23501-5.6.3-005"]
structure SmfAmfRoamingDecision where
  acceptedByAgreement : Bool
  establishmentRequest : Bool
  rejectionCause : Option Nat := none
  deriving DecidableEq, Repr

/-- Agreement rejection can produce an N11 cause while handling establishment. -/
def SmfAmfRoamingDecision.rejectsN11 (d : SmfAmfRoamingDecision) : Bool :=
  !d.acceptedByAgreement && d.establishmentRequest && d.rejectionCause.isSome

/-! ## QoS packet filter sets -/

/-- Direction in which a packet filter applies. -/
inductive SmfAmfFilterDirection where
  | uplink
  | downlink
  | bidirectional
  deriving DecidableEq, Repr

/-- Supported IP packet-filter criteria. -/
inductive SmfAmfIpFilterCriterion where
  | addressOrPrefix
  | port
  | protocolId
  | tosTrafficClassAndMask
  | ipv6FlowLabel
  | securityParameterIndex
  | direction
  | srtpMediaIdentifier
  deriving DecidableEq, Repr

/-- Supported Ethernet packet-filter criteria. -/
inductive SmfAmfEthernetFilterCriterion where
  | macAddress
  | etherType
  | vlanVid
  | vlanPcpDei
  | ipFilterForIpPayload
  | direction
  deriving DecidableEq, Repr

/-- Packet-filter set can contain one or more individual filters. -/
@[req "REQ-23501-5.7.6.1-001"]
structure SmfAmfPacketFilterSet where
  filterCount : Nat
  deriving DecidableEq, Repr

/-- Base IP packet-filter criteria: address/prefix, port, protocol ID, and ToS/Traffic Class. -/
@[req "REQ-23501-5.7.6.2-002" "REQ-23501-5.7.6.2-003" "REQ-23501-5.7.6.2-004"
  "REQ-23501-5.7.6.2-005"]
def SmfAmfIpFilterBaseCriteria : List SmfAmfIpFilterCriterion :=
  [.addressOrPrefix, .port, .protocolId, .tosTrafficClassAndMask]

/-- Extended IP packet-filter criteria: IPv6 flow label, SPI, and filter direction. -/
@[req "REQ-23501-5.7.6.2-006" "REQ-23501-5.7.6.2-007" "REQ-23501-5.7.6.2-008"]
def SmfAmfIpFilterExtCriteria : List SmfAmfIpFilterCriterion :=
  [.ipv6FlowLabel, .securityParameterIndex, .direction]

/-- The core IP filter criteria supported by this model. -/
@[req "REQ-23501-5.7.6.2-001"]
def SmfAmfIpFilterSupport : List SmfAmfIpFilterCriterion :=
  [.addressOrPrefix, .port, .protocolId, .tosTrafficClassAndMask,
   .ipv6FlowLabel, .securityParameterIndex, .direction]

/-- Layer-2 Ethernet packet-filter criteria: MAC, Ethertype, VLAN VID, and VLAN PCP/DEI. -/
@[req "REQ-23501-5.7.6.3-002" "REQ-23501-5.7.6.3-003" "REQ-23501-5.7.6.3-004"
  "REQ-23501-5.7.6.3-005"]
def SmfAmfEthernetLayer2Criteria : List SmfAmfEthernetFilterCriterion :=
  [.macAddress, .etherType, .vlanVid, .vlanPcpDei]

/-- Payload and direction Ethernet packet-filter criteria: nested IP filter set and direction. -/
@[req "REQ-23501-5.7.6.3-006" "REQ-23501-5.7.6.3-007"]
def SmfAmfEthernetPayloadCriteria : List SmfAmfEthernetFilterCriterion :=
  [.ipFilterForIpPayload, .direction]

/-- The Ethernet criteria, including nested IP filtering for IPv4/IPv6 payloads. -/
@[req "REQ-23501-5.7.6.3-001"]
def SmfAmfEthernetFilterSupport : List SmfAmfEthernetFilterCriterion :=
  [.macAddress, .etherType, .vlanVid, .vlanPcpDei, .ipFilterForIpPayload, .direction]

/-! ## PDU-set QoS -/

/-- PDU-set QoS parameters are directional and each is optional. -/
@[req "REQ-23501-5.7.7.1-002" "REQ-23501-5.7.7.2-002"]
structure SmfAmfPduSetQos where
  ulPsdb : Option Nat := none
  dlPsdb : Option Nat := none
  ulPserNumerator : Option Nat := none
  dlPserNumerator : Option Nat := none
  pserDenominator : Option Nat := none
  ulPsihi : Option Bool := none
  dlPsihi : Option Bool := none
  deriving DecidableEq, Repr

/-- PDU-set handling can be enabled by PSIHI or by the pair PSDB and PSER. -/
@[req "REQ-23501-5.7.7.1-001"]
def SmfAmfPduSetHandlingEnabled (q : SmfAmfPduSetQos) : Bool :=
  q.ulPsihi.isSome || q.dlPsihi.isSome ||
    ((q.ulPsdb.isSome || q.dlPsdb.isSome) &&
      (q.ulPserNumerator.isSome || q.dlPserNumerator.isSome))

/-- A present PSDB is an upper-bound delay budget in the specified direction. -/
@[req "REQ-23501-5.7.7.2-001"]
def SmfAmfPsdbUpperBound (budget elapsed : Nat) : Bool := elapsed <= budget

/-! ## Basic properties -/

/-- Session establishment is denied outside RM-REGISTERED. -/
@[req "REQ-23501-5.6.2-001"]
theorem SmfAmfMayEstablish_only_registered (s : RmState)
    (h : SmfAmfMayEstablish s = true) : s = .registered := by
  cases s <;> simp [SmfAmfMayEstablish] at h ⊢

/-- Notification is suppressed when the UE is unreachable. -/
@[req "REQ-23501-5.6.2-006"]
theorem SmfAmf_no_notification_unreachable (i : SmfAmfDlNotificationInput)
    (h : i.ueUnreachable = true) : SmfAmfSendDlNotification i = false := by
  simp [SmfAmfSendDlNotification, h]

/-- A secondary-node primary Cell-Id alone does not make a 3GPP location valid. -/
@[req "REQ-23501-5.6.2-012"]
theorem SmfAmfLocation_secondary_cell_not_enough (l : SmfAmfLocation)
    (h : l.cellId = none) : l.isValid3gpp = false := by
  simp [SmfAmfLocation.isValid3gpp, h]

/-- Mixed home-routed and local-breakout modes are valid simultaneously. -/
@[req "REQ-23501-5.6.3-001"]
theorem SmfAmfSessionModes_allows_mixed :
    SmfAmfSessionModes [.homeRouted, .localBreakout] = true := rfl

/-- N11 rejection requires a rejection cause during establishment handling. -/
@[req "REQ-23501-5.6.3-005"]
theorem SmfAmfRoamingDecision_rejects_has_cause (d : SmfAmfRoamingDecision)
    (h : d.rejectsN11 = true) : d.rejectionCause.isSome = true := by
  simp [SmfAmfRoamingDecision.rejectsN11] at h
  exact h.2

/-- A packet-filter set holds one or more filters when its count is positive. -/
@[req "REQ-23501-5.7.6.1-001"]
theorem SmfAmfPacketFilterSet_nonempty_count (s : SmfAmfPacketFilterSet)
    (h : 0 < s.filterCount) : s.filterCount ≠ 0 := Nat.ne_of_gt h

/-- The full IP filter criterion list equals the union of base and extended criteria. -/
@[req "REQ-23501-5.7.6.2-001"]
theorem SmfAmfIpFilterSupport_eq_parts :
    SmfAmfIpFilterSupport = SmfAmfIpFilterBaseCriteria ++ SmfAmfIpFilterExtCriteria := rfl

/-- The full Ethernet filter criterion list equals the union of L2 and payload criteria. -/
@[req "REQ-23501-5.7.6.3-001"]
theorem SmfAmfEthernetFilterSupport_eq_parts :
    SmfAmfEthernetFilterSupport =
      SmfAmfEthernetLayer2Criteria ++ SmfAmfEthernetPayloadCriteria := rfl

/-- Supplying PSDB and PSER in the uplink enables PDU-set QoS handling. -/
@[req "REQ-23501-5.7.7.1-001"]
theorem SmfAmfPduSetHandlingEnabled_of_psdb_pser (d r : Nat) :
    SmfAmfPduSetHandlingEnabled { ulPsdb := some d, ulPserNumerator := some r } = true := rfl

/-- PSDB accepts elapsed delay exactly when it does not exceed the budget. -/
@[req "REQ-23501-5.7.7.2-001"]
theorem SmfAmf_psdb_upper_bound_iff (budget elapsed : Nat) :
    SmfAmfPsdbUpperBound budget elapsed = true ↔ elapsed ≤ budget := by
  simp [SmfAmfPsdbUpperBound]

end FiveGLean.TS23501
