/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# UE TNLA binding, UE radio capability, secondary RAT data usage and RIM
(TS 38.413 clauses 8.13 to 8.16)
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-! ## UE TNLA Binding Release (8.13) -/

/-- Handling of a UE TNLA BINDING RELEASE REQUEST by the NG-RAN node: the UE TNLA
binding is released; the NG-U connectivity and the UE context (`NodeState.kept`)
are not touched. -/
@[req "REQ-38413-8.13.1.2-001" "REQ-38413-8.13.1.2-002"]
def tnlaRx (st : NodeState) (m : NgMsg) : R :=
  match m.ranUeId with
  | some r => ({ st with bound := st.bound.filter (· != r) }, effs [.releaseBinding r])
  | none => (st, effs [.ignored m .logicalError])

/-- The UE context and NG-U exist for the UE and so does its UE TNLA binding. -/
def ueContextEnv (st : NodeState) (r : Nat) : NodeState :=
  { st with bound := if st.bound.contains r then st.bound else st.bound ++ [r],
            kept := if st.kept.contains r then st.kept else st.kept ++ [r] }

/-! ## UE radio capability (8.14) -/

/-- UE RADIO CAPABILITY INFO INDICATION; the paging specific capability is
optional. -/
@[req "REQ-38413-8.14.1.2-001"]
def mkCapInfo (amfUe ranUe : Nat) (cap : Val) (paging eutraFormat xr : Option Val) : NgMsg :=
  mkMsg .ueRadioCapabilityInfoIndication .initiating
    ([(idUERadioCapability, cap)] ++
      (match paging with | some v => [(idUERadioCapabilityForPaging, v)] | none => []) ++
      (match eutraFormat with | some v => [(idUERadioCapabilityEUTRAFormat, v)] | none => []) ++
      (match xr with | some v => [(idXrDeviceWith2Rx, v)] | none => []))
    (some amfUe) (some ranUe)

/-- Whether the paging capability carries both the NR and the E-UTRA parts. -/
def pagingBoth (v : Val) : Bool := (V.field? v 0).isSome && (V.field? v 1).isSome

/-- The IEs of UE RADIO CAPABILITY INFO INDICATION, besides the UE Radio Capability, that the
AMF stores for the UE (replacing the stored ones) when it supports them. -/
def capOtherIEs : List Nat :=
  [idUERadioCapabilityForPaging, idUERadioCapabilityEUTRAFormat, idXrDeviceWith2Rx]

/-- Stored capability information of UE `a` after the message: the IEs present and supported
replace the stored ones. -/
def storeOther (cfg : Cfg) (m : NgMsg) (a : Nat) (old : List ((Nat × Nat) × Val)) :
    List ((Nat × Nat) × Val) :=
  let new := capOtherIEs.filterMap fun i =>
    if cfg.supported i then (m.find? i).map fun v => ((a, i), v) else none
  old.filter (fun e => !new.any (·.1 == e.1)) ++ new

/-- Reception of a UE RADIO CAPABILITY INFO INDICATION by the AMF: the new
information replaces the stored one; the paging capability (both parts), the
E-UTRA format and the XR indication are used if supported. -/
@[req "REQ-38413-8.14.1.2-002" "REQ-38413-8.14.1.2-003" "REQ-38413-8.14.1.2-004"
  "REQ-38413-8.14.1.2-005"]
def capInfoRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.amfUeId, m.find? idUERadioCapability with
  | some a, some cap =>
    let paging : List Eff :=
      match m.find? idUERadioCapabilityForPaging with
      | some v => if pagingBoth v && cfg.supported idUERadioCapabilityForPaging
          then [.use m.ep idUERadioCapabilityForPaging v] else []
      | none => []
    ({ st with capStore := st.capStore.filter (·.1 != a) ++ [(a, cap)],
               capOther := storeOther cfg m a st.capOther },
      effs ([.storeCapability a cap] ++ paging ++
        useIEs cfg true m [idUERadioCapabilityEUTRAFormat, idXrDeviceWith2Rx]))
  | _, _ => (st, effs [.ignored m .logicalError])

/-- Reception of a UE RADIO CAPABILITY CHECK REQUEST by the NG-RAN node. The
UE Radio Capability, when present, determines the IMS Voice Support Indicator of
the response (the value is the decision of the node); the UE Radio Capability ID
is used if supported; with neither, and without capability information at the
node, the node requests it from the UE if supported. -/
@[req "REQ-38413-8.14.2.2-002" "REQ-38413-8.14.2.2-003"]
def capCheckRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match capCheck? m, m.ranUeId with
  | some c, some r =>
    let ims : List Eff := match c.capability with
      | some v => [.determineIms v] | none => []
    let id : List Eff := useIEs cfg true m [idUERadioCapabilityID]
    let ask : List Eff :=
      if c.capability.isNone && c.capabilityId.isNone && !st.capKnown.contains r &&
          cfg.supported idUERadioCapability then [.requestUeCapability r] else []
    awaitDecision st m (ims ++ id ++ ask)
  | _, _ => (st, effs [.ignored m .logicalError])

/-- The UE radio capability obtained from the UE is sent to the AMF in a UE RADIO
CAPABILITY INFO INDICATION. -/
def ueCapabilityEnv (st : NodeState) (ranUe : Nat) (cap : Val) : R :=
  match amfOfRan st ranUe with
  | some a => ({ st with capKnown := if st.capKnown.contains ranUe then st.capKnown
                                      else st.capKnown ++ [ranUe] },
      [.inl (mkCapInfo a ranUe cap none none none)])
  | none => (st, effs [.refused .noConnection])

/-- UE RADIO CAPABILITY ID MAPPING REQUEST at the AMF: the response must carry
the UE radio capability mapped to the UE Radio Capability ID (the response
without the mandatory UE Radio Capability IE is refused by `buildResp`). -/
def capIdMapRx (st : NodeState) (m : NgMsg) : R := awaitDecision st m []

/-! ## Secondary RAT data usage (8.15) -/

/-- SECONDARY RAT DATA USAGE REPORT; the User Location Information is included
if supported. -/
@[req "REQ-38413-8.15.1.2-003"]
def mkSecRat (cfg : Cfg) (amfUe ranUe : Nat) (usage : Val) (handoverFlag uli : Option Val) : NgMsg :=
  mkMsg .secondaryRATDataUsageReport .initiating
    ([(idPDUSessionResourceSecondaryRATUsageList, usage)] ++
      (match handoverFlag with | some v => [(idHandoverFlag, v)] | none => []) ++
      (match uli with
        | some v => if cfg.supported idUserLocationInformation
            then [(idUserLocationInformation, v)] else []
        | none => []))
    (some amfUe) (some ranUe)

/-- Reception of a SECONDARY RAT DATA USAGE REPORT by the AMF: for each PDU
session whose transfer carries the Secondary RAT Usage Information List, the
transfer is handed to the SMF; with the Handover Flag the AMF should buffer it. -/
@[req "REQ-38413-8.15.1.2-001" "REQ-38413-8.15.1.2-002"]
def secRatRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  let buffer := m.has idHandoverFlag
  let items := ((m.find? idPDUSessionResourceSecondaryRATUsageList).map V.elems).getD []
  let perSession : List Eff := items.filterMap fun it =>
    match (V.field? it 0) >>= V.nat?, V.field? it 1 with
    | some id, some tr =>
      let usage := (cfg.decodeOpen "SecondaryRATDataUsageReportTransfer" tr).any
        fun t => (V.field? t 0).isSome
      if buffer || usage then some (.smfUsage id tr buffer) else none
    | _, _ => none
  (st, effs ([.act m] ++ perSession))

/-! ## RIM information transfer (8.16) -/

/-- Reception of an UPLINK RIM INFORMATION TRANSFER by the AMF: the RIM
information is transferred unchanged toward the NG-RAN node indicated by the
Target RAN Node ID. -/
@[req "REQ-38413-8.16.1.2-001"]
def uplinkRimRx (st : NodeState) (m : NgMsg) : R :=
  match m.find? idRIMInformationTransfer with
  | some v =>
    match V.field? v 0 with
    | some target =>
      (st, effs [.forwardRim target (mkMsg .downlinkRIMInformationTransfer .initiating
        [(idRIMInformationTransfer, v)])])
    | none => (st, effs [.ignored m .logicalError])
  | none => (st, effs [.ignored m .logicalError])

/-- Reception of a DOWNLINK RIM INFORMATION TRANSFER by the NG-RAN node, which
may use the RIM information for its RIM functionality. -/
@[req "REQ-38413-8.16.2.2-001"]
def downlinkRimRx (st : NodeState) (m : NgMsg) : R :=
  match m.find? idRIMInformationTransfer with
  | some v => (st, effs [.rim v])
  | none => (st, effs [.ignored m .logicalError])

/-- Reception of the messages of clauses 8.13 to 8.16. -/
def ueRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep, side with
  | .uetnlaBindingRelease, .gnb => tnlaRx st m
  | .ueRadioCapabilityInfoIndication, .amf => capInfoRx cfg st m
  | .ueRadioCapabilityCheck, .gnb => capCheckRx cfg st m
  | .ueRadioCapabilityIDMapping, .amf => capIdMapRx st m
  | .secondaryRATDataUsageReport, .amf => secRatRx cfg st m
  | .uplinkRIMInformationTransfer, .amf => uplinkRimRx st m
  | .downlinkRIMInformationTransfer, .gnb => downlinkRimRx st m
  | _, _ => (st, effs [.unexpected m])

end FiveGLean.TS38413.Misc
