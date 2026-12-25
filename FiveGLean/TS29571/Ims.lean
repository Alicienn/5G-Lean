/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Qos
import FiveGLean.TS29571.Extra
import FiveGLean.TS29571.Subscription2

/-!
# TS 29.571 clause 5.11: common data types related to IMS SBA
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Enumerations -/

/-- Table 5.11.3.1-1: `MediaResourceType`. -/
inductive MediaResourceType where
  | dc
  | audio
  | video
  deriving DecidableEq, Repr

/-- Wire string of `MediaResourceType`. -/
def MediaResourceType.toString : MediaResourceType → String
  | .dc => "DC"
  | .audio => "AUDIO"
  | .video => "VIDEO"

/-- Parses the wire string of `MediaResourceType`. -/
@[req "REQ-29571-5.11.3.1-001"]
def MediaResourceType.ofString? : String → Option MediaResourceType
  | "DC" => some .dc
  | "AUDIO" => some .audio
  | "VIDEO" => some .video
  | _ => none

theorem MediaResourceType.ofString?_toString (e : MediaResourceType) : MediaResourceType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.2-1: `MediaProxy`. -/
inductive MediaProxy where
  | httpProxy
  | udpProxy
  | dcApplicationProxy
  deriving DecidableEq, Repr

/-- Wire string of `MediaProxy`. -/
def MediaProxy.toString : MediaProxy → String
  | .httpProxy => "HTTP_PROXY"
  | .udpProxy => "UDP_PROXY"
  | .dcApplicationProxy => "DC_APPLICATION_PROXY"

/-- Parses the wire string of `MediaProxy`. -/
@[req "REQ-29571-5.11.3.2-001"]
def MediaProxy.ofString? : String → Option MediaProxy
  | "HTTP_PROXY" => some .httpProxy
  | "UDP_PROXY" => some .udpProxy
  | "DC_APPLICATION_PROXY" => some .dcApplicationProxy
  | _ => none

theorem MediaProxy.ofString?_toString (e : MediaProxy) : MediaProxy.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.3-1: `SecuritySetup`. -/
inductive SecuritySetup where
  | active
  | passive
  | actpass
  deriving DecidableEq, Repr

/-- Wire string of `SecuritySetup`. -/
def SecuritySetup.toString : SecuritySetup → String
  | .active => "ACTIVE"
  | .passive => "PASSIVE"
  | .actpass => "ACTPASS"

/-- Parses the wire string of `SecuritySetup`. -/
@[req "REQ-29571-5.11.3.3-001"]
def SecuritySetup.ofString? : String → Option SecuritySetup
  | "ACTIVE" => some .active
  | "PASSIVE" => some .passive
  | "ACTPASS" => some .actpass
  | _ => none

theorem SecuritySetup.ofString?_toString (e : SecuritySetup) : SecuritySetup.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.4-1: `BdcUsedBy`. -/
inductive BdcUsedBy where
  | sender
  | receiver
  deriving DecidableEq, Repr

/-- Wire string of `BdcUsedBy`. -/
def BdcUsedBy.toString : BdcUsedBy → String
  | .sender => "SENDER"
  | .receiver => "RECEIVER"

/-- Parses the wire string of `BdcUsedBy`. -/
@[req "REQ-29571-5.11.3.4-001"]
def BdcUsedBy.ofString? : String → Option BdcUsedBy
  | "SENDER" => some .sender
  | "RECEIVER" => some .receiver
  | _ => none

theorem BdcUsedBy.ofString?_toString (e : BdcUsedBy) : BdcUsedBy.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.5-1: `AdcEndpointType`. -/
inductive AdcEndpointType where
  | ue
  | server
  deriving DecidableEq, Repr

/-- Wire string of `AdcEndpointType`. -/
def AdcEndpointType.toString : AdcEndpointType → String
  | .ue => "UE"
  | .server => "SERVER"

/-- Parses the wire string of `AdcEndpointType`. -/
@[req "REQ-29571-5.11.3.5-001"]
def AdcEndpointType.ofString? : String → Option AdcEndpointType
  | "UE" => some .ue
  | "SERVER" => some .server
  | _ => none

theorem AdcEndpointType.ofString?_toString (e : AdcEndpointType) : AdcEndpointType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.6-1: `ImsEvent`. -/
inductive ImsEvent where
  | adcEstablishment
  | adcRelease
  | bdcEstablishment
  | bdcRelease
  | adcIwkEstablishment
  deriving DecidableEq, Repr

/-- Wire string of `ImsEvent`. -/
def ImsEvent.toString : ImsEvent → String
  | .adcEstablishment => "ADC_ESTABLISHMENT"
  | .adcRelease => "ADC_RELEASE"
  | .bdcEstablishment => "BDC_ESTABLISHMENT"
  | .bdcRelease => "BDC_RELEASE"
  | .adcIwkEstablishment => "ADC_IWK_ESTABLISHMENT"

/-- Parses the wire string of `ImsEvent`. -/
@[req "REQ-29571-5.11.3.6-001"]
def ImsEvent.ofString? : String → Option ImsEvent
  | "ADC_ESTABLISHMENT" => some .adcEstablishment
  | "ADC_RELEASE" => some .adcRelease
  | "BDC_ESTABLISHMENT" => some .bdcEstablishment
  | "BDC_RELEASE" => some .bdcRelease
  | "ADC_IWK_ESTABLISHMENT" => some .adcIwkEstablishment
  | _ => none

theorem ImsEvent.ofString?_toString (e : ImsEvent) : ImsEvent.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.7-1: `AdcStatus`. -/
inductive AdcStatus where
  | adcEstablished
  | adcReleased
  | adcIwkEstablished
  deriving DecidableEq, Repr

/-- Wire string of `AdcStatus`. -/
def AdcStatus.toString : AdcStatus → String
  | .adcEstablished => "ADC_ESTABLISHED"
  | .adcReleased => "ADC_RELEASED"
  | .adcIwkEstablished => "ADC_IWK_ESTABLISHED"

/-- Parses the wire string of `AdcStatus`. -/
def AdcStatus.ofString? : String → Option AdcStatus
  | "ADC_ESTABLISHED" => some .adcEstablished
  | "ADC_RELEASED" => some .adcReleased
  | "ADC_IWK_ESTABLISHED" => some .adcIwkEstablished
  | _ => none

theorem AdcStatus.ofString?_toString (e : AdcStatus) : AdcStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.8-1: `BdcStatus`. -/
inductive BdcStatus where
  | bdcEstablished
  | bdcReleased
  deriving DecidableEq, Repr

/-- Wire string of `BdcStatus`. -/
def BdcStatus.toString : BdcStatus → String
  | .bdcEstablished => "BDC_ESTABLISHED"
  | .bdcReleased => "BDC_RELEASED"

/-- Parses the wire string of `BdcStatus`. -/
def BdcStatus.ofString? : String → Option BdcStatus
  | "BDC_ESTABLISHED" => some .bdcEstablished
  | "BDC_RELEASED" => some .bdcReleased
  | _ => none

theorem BdcStatus.ofString?_toString (e : BdcStatus) : BdcStatus.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.9-1: `ImsReportMode`. -/
inductive ImsReportMode where
  | onEventDetection
  | periodic
  deriving DecidableEq, Repr

/-- Wire string of `ImsReportMode`. -/
def ImsReportMode.toString : ImsReportMode → String
  | .onEventDetection => "ON_EVENT_DETECTION"
  | .periodic => "PERIODIC"

/-- Parses the wire string of `ImsReportMode`. -/
def ImsReportMode.ofString? : String → Option ImsReportMode
  | "ON_EVENT_DETECTION" => some .onEventDetection
  | "PERIODIC" => some .periodic
  | _ => none

theorem ImsReportMode.ofString?_toString (e : ImsReportMode) : ImsReportMode.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Table 5.11.3.10-1: `RenderingMode`. -/
inductive RenderingMode where
  | ueCentric
  | netCentricMf
  | netCentricDcas
  deriving DecidableEq, Repr

/-- Wire string of `RenderingMode`. -/
def RenderingMode.toString : RenderingMode → String
  | .ueCentric => "UE_CENTRIC"
  | .netCentricMf => "NET_CENTRIC_MF"
  | .netCentricDcas => "NET_CENTRIC_DCAS"

/-- Parses the wire string of `RenderingMode`. -/
@[req "REQ-29571-5.11.3.10-001"]
def RenderingMode.ofString? : String → Option RenderingMode
  | "UE_CENTRIC" => some .ueCentric
  | "NET_CENTRIC_MF" => some .netCentricMf
  | "NET_CENTRIC_DCAS" => some .netCentricDcas
  | _ => none

theorem RenderingMode.ofString?_toString (e : RenderingMode) : RenderingMode.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## Simple data types (clause 5.11.2) -/

abbrev MediaId := String
abbrev MaxMessageSize := Nat
abbrev SessionId := String
/-- Transparent object for IMS exposure services, kept as JSON. -/
abbrev ImsTranspInfo := JsonValue
abbrev Fingerprint := String
abbrev TlsId := String

/-- `TlsId`: `^[A-Za-z0-9+/_-]{20,255}$` (RFC 8842). -/
def isValidTlsId (s : TlsId) : Bool :=
  20 ≤ s.toList.length && s.toList.length ≤ 255 &&
    s.toList.all fun c => isAsciiAlnum c || c ∈ ['+', '/', '_', '-']

/-- `Fingerprint` (RFC 8122): hash name, space, colon separated upper-case octets. -/
def isValidFingerprint (s : Fingerprint) : Bool :=
  match splitOnChar ' ' s.toList with
  | [h, v] =>
    String.ofList h ∈ ["SHA-1", "SHA-224", "SHA-256", "SHA-384", "SHA-512", "MD5", "MD2"] &&
    let octets := splitOnChar ':' v
    2 ≤ octets.length &&
      octets.all fun o => o.length == 2 && o.all fun c => isAsciiDigit c || ('A' ≤ c && c ≤ 'F')
  | _ => false

#guard isValidFingerprint "SHA-1 4A:AD:B9:B1:3F:82:18:3B:54:02:12:DF:3E:5D:49:6B:19:E5:7C:AB"

/-! ## Data channel endpoints (Tables 5.11.4.1-1 to 5.11.4.7-1) -/

/-- Table 5.11.4.1-1: `DcEndpoint`. -/
structure DcEndpoint where
  sctpPort : Option Nat := none
  fingerprint : Option Fingerprint := none
  fingerprints : List Fingerprint := []
  tlsId : Option TlsId := none
  securitySetup : Option SecuritySetup := none
  deriving DecidableEq, Repr

def DcEndpoint.valid (e : DcEndpoint) : Bool :=
  e.sctpPort.all (· ≤ 65535) && e.fingerprints.all isValidFingerprint && e.tlsId.all isValidTlsId

/-- Table 5.11.4.2-1: `DcStream`. -/
structure DcStream where
  streamId : Nat
  subprotocol : Option String := none
  order : Option Bool := none
  maxRetry : Option Nat := none
  maxTime : Option Nat := none
  priority : Option Nat := none
  deriving DecidableEq, Repr

/-- Stream identifiers 0 to 999 belong to the bootstrap data channel. -/
def DcStream.isBootstrap (s : DcStream) : Bool := s.streamId < 1000

/-- NOTE 2: at most one of `maxRetry` and `maxTime`; priority defaults to 256. -/
def DcStream.valid (s : DcStream) : Bool :=
  s.streamId ≤ 65535 && !(s.maxRetry.isSome && s.maxTime.isSome)

def DcStream.effectivePriority (s : DcStream) : Nat := s.priority.getD 256

/-- Table 5.11.4.3-1: `ReplaceHttpUrl`; the stream is 0 or 100. -/
structure ReplaceHttpUrl where
  replaceHttpUrl : Uri
  streamId : Nat
  deriving DecidableEq, Repr

def ReplaceHttpUrl.valid (r : ReplaceHttpUrl) : Bool :=
  isValidUri r.replaceHttpUrl && (r.streamId == 0 || r.streamId == 100)

/-- Table 5.11.4.4-1: `Endpoint`. -/
structure Endpoint where
  ip : Part2.IpAddr
  transport : TransportProtocol
  portNumber : Uinteger
  deriving DecidableEq, Repr

/-- Table 5.11.4.6-1: `AppDcInfo`. -/
structure AppDcInfo where
  streamId : Nat
  adcEndpointType : Option AdcEndpointType := none
  deriving DecidableEq, Repr

/-- Table 5.11.4.5-1: `AppBindingInfo`. -/
structure AppBindingInfo where
  applicationId : String
  plmnId : Option NetworkId := none
  appDcInfo : Option AppDcInfo := none
  appDcInfoList : List AppDcInfo := []
  deriving DecidableEq, Repr

/-- The deprecated `appDcInfo` is only used when the list is absent. -/
def AppBindingInfo.dcInfos (i : AppBindingInfo) : List AppDcInfo :=
  if i.appDcInfoList.isEmpty then i.appDcInfo.toList else i.appDcInfoList

/-- Table 5.11.4.7-1: `MdcEndpoint`. -/
structure MdcEndpoint where
  ip : Part2.IpAddr
  portNumber : Uinteger
  sctpPort : Option Nat := none
  fingerprint : Option Fingerprint := none
  fingerprints : List Fingerprint := []
  tlsId : Option TlsId := none
  securitySetup : Option SecuritySetup := none
  deriving DecidableEq, Repr

/-- The `fingerprint` attribute on a DTLS connection. The table requires it although the
attribute is deprecated (AMB-2957103). -/
@[req "REQ-29571-5.11.4.7-002"]
def MdcEndpoint.fingerprintPresent (dtls : Bool) (e : MdcEndpoint) : Bool :=
  !dtls || e.fingerprint.isSome

/-- The `fingerprints` attribute on a DTLS connection. -/
@[req "REQ-29571-5.11.4.7-003"]
def MdcEndpoint.fingerprintsPresent (dtls : Bool) (e : MdcEndpoint) : Bool :=
  !dtls || !e.fingerprints.isEmpty

/-- What a receiver accepts: the SCTP port for SCTP over DTLS, and for DTLS a certificate
fingerprint in either the deprecated or the new attribute (AMB-2957103). -/
@[req "REQ-29571-5.11.4.7-001"]
def MdcEndpoint.valid (dtls sctpOverDtls : Bool) (e : MdcEndpoint) : Bool :=
  (!sctpOverDtls || e.sctpPort.isSome) && e.sctpPort.all (· ≤ 65535) &&
  (!dtls || e.fingerprint.isSome || !e.fingerprints.isEmpty)

/-- `securitySetup` may be present for a DTLS connection: adding it keeps a valid endpoint
valid. -/
@[req "REQ-29571-5.11.4.7-004"]
theorem MdcEndpoint.securitySetup_permitted (dtls sctpOverDtls : Bool) (e : MdcEndpoint)
    (s : SecuritySetup) (_hDtls : dtls = true) (h : e.valid dtls sctpOverDtls = true) :
    MdcEndpoint.valid dtls sctpOverDtls { e with securitySetup := some s } = true := h

/-! ## Events and reporting (Tables 5.11.4.8-1 to 5.11.4.15-1) -/

/-- Table 5.11.4.8-1: `ImsReportingOptions`. -/
structure ImsReportingOptions where
  reportMode : Option ImsReportMode := none
  oneTimeReport : Option Bool := none
  oneTimeNotification : Option Bool := none
  maxNumOfReports : Option Nat := none
  reportPeriod : Option DurationSec := none
  expiry : Option DateTime := none
  deriving DecidableEq, Repr

/-- The report mode, `ON_EVENT_DETECTION` by default. -/
@[req "REQ-29571-5.11.4.8-001"]
def ImsReportingOptions.mode (o : ImsReportingOptions) : ImsReportMode :=
  o.reportMode.getD .onEventDetection

/-- Exclusions of `oneTimeReport`: no report mode, no maximum, immediate report requested. -/
@[req "REQ-29571-5.11.4.8-002" "REQ-29571-5.11.4.8-003"]
def ImsReportingOptions.oneTimeValid (immediateReport : Bool) (o : ImsReportingOptions) : Bool :=
  o.oneTimeReport.isNone ||
    (o.reportMode.isNone && immediateReport && o.maxNumOfReports.isNone)

/-- A periodic report has a period and a bound (NOTE 2). -/
@[req "REQ-29571-5.11.4.8-005"]
def ImsReportingOptions.periodicValid (o : ImsReportingOptions) : Bool :=
  o.mode != .periodic ||
    (o.reportPeriod.isSome && (o.maxNumOfReports.isSome || o.expiry.isSome))

/-- For a group, `maxNumOfReports` counts per member UE. -/
def ImsReportingOptions.memberExhausted (o : ImsReportingOptions) (sentToUe : Nat) : Bool :=
  o.maxNumOfReports.any (· ≤ sentToUe)

/-- `maxNumOfReports` in a group subscription: the limit is compared with the count of each
member UE separately. -/
@[req "REQ-29571-5.11.4.8-004"]
def ImsReportingOptions.membersExhausted (o : ImsReportingOptions) (sentPerMember : List Nat) :
    List Bool :=
  sentPerMember.map o.memberExhausted

/-- Expiry in responses: set by operator policy, and immediate when the single report
is already in the response. -/
@[req "REQ-29571-5.11.4.8-006" "REQ-29571-5.11.4.8-008"]
def ImsReportingOptions.responseExpiryValid (policyNeedsExpiry reportIncluded : Bool)
    (now : DateTime) (o : ImsReportingOptions) : Bool :=
  (!policyNeedsExpiry || o.expiry.isSome) &&
  (!(o.maxNumOfReports == some 1 && reportIncluded) || o.expiry == some now)

/-- Table 5.11.4.10-1: `EventInformation`. -/
structure EventInformation where
  imsTranspEventConfig : Option ImsTranspInfo := none

/-- Table 5.11.4.11-1: `ImsEventFilter`. -/
structure ImsEventFilter where
  callingId : Option String := none
  calledId : Option String := none
  appBindingInfo : Option AppBindingInfo := none
  sessionId : Option SessionId := none
  imsTranspFilter : Option ImsTranspInfo := none

/-- `appBindingInfo` may be included for the application data channel events. `none` means that
the table says nothing for the event. -/
@[req "REQ-29571-5.11.4.11-001"]
def ImsEventFilter.appBindingInfoMayBeIncluded : ImsEvent → Option Bool
  | .adcEstablishment | .adcRelease | .adcIwkEstablishment => some true
  | _ => none

/-- Table 5.11.4.9-1: `ImsEventConfiguration`. -/
structure ImsEventConfiguration where
  imsEvent : ImsEvent
  eventInfo : Option EventInformation := none
  reqCurrentStatus : Option Bool := none
  imsEventFilters : List ImsEventFilter := []

/-- Table 5.11.4.14-1: `AdcReport`. -/
structure AdcReport where
  adcStatus : AdcStatus
  callingId : Option String := none
  deriving DecidableEq, Repr

/-- Interworking establishment reports the calling identity. -/
@[req "REQ-29571-5.11.4.14-001"]
def AdcReport.valid (r : AdcReport) : Bool :=
  r.adcStatus != .adcIwkEstablished || r.callingId.isSome

/-- Table 5.11.4.15-1: `BdcReport`. -/
structure BdcReport where
  bdcStatus : BdcStatus
  deriving DecidableEq, Repr

/-- Table 5.11.4.13-1: `ImsEventReportInfo`. -/
structure ImsEventReportInfo where
  adcReport : Option AdcReport := none
  bdcReport : Option BdcReport := none
  imsTranspEventReport : Option ImsTranspInfo := none

/-- Table 5.11.4.12-1: `ImsEventReport`. -/
structure ImsEventReport where
  imsevent : ImsEvent
  referenceId : Option Uint64 := none
  eventReport : Option ImsEventReportInfo := none
  sessionId : Option SessionId := none

/-! ## Rich call data: jCard properties of RFC 6350 (Tables 5.11.4.16-1 to 5.11.4.23-1) -/

/-- Components of a structured jCard value: `;` separates them, `,` separates the
values of one component. -/
@[req "REQ-29571-5.11.4.18-001" "REQ-29571-5.11.4.19-001"]
def structuredComponents (s : String) : List (List String) :=
  (splitOnChar ';' s.toList).map fun c => (splitOnChar ',' c).map String.ofList

#guard structuredComponents "Doe;John,Jon" == [["Doe"], ["John", "Jon"]]

/-- Table 5.11.4.18-1: `IdentificationProperties`. -/
structure IdentificationProperties where
  fns : List String
  nProp : Option String := none
  nickNames : List String := []
  photos : List Uri := []
  deriving DecidableEq, Repr

/-- Table 5.11.4.19-1: `DeliveringAddrProperties`. -/
structure DeliveringAddrProperties where
  adrs : List String := []
  deriving DecidableEq, Repr

/-- Table 5.11.4.20-1: `CommunicationsProperties`. -/
structure CommunicationsProperties where
  tels : List String := []
  emails : List String := []
  langs : List String := []
  deriving DecidableEq, Repr

/-- The languages usable to communicate with the object of the jCard. -/
@[req "REQ-29571-5.11.4.20-001"]
def CommunicationsProperties.mayUseLanguage (p : CommunicationsProperties) (tag : String) : Bool :=
  p.langs.contains tag

/-- Table 5.11.4.21-1: `GeographicalProperties`. -/
structure GeographicalProperties where
  tzs : List String := []
  geos : List Uri := []
  deriving DecidableEq, Repr

/-- Table 5.11.4.22-1: `OrganizationalProperties`. -/
structure OrganizationalProperties where
  titles : List String := []
  roles : List String := []
  logos : List Uri := []
  orgs : List String := []
  deriving DecidableEq, Repr

/-- Table 5.11.4.23-1: `ExplanatoryProperties`. -/
structure ExplanatoryProperties where
  categories : List String := []
  notes : List String := []
  sounds : List Uri := []
  uid : Option Uri := none
  urls : List Uri := []
  version : String
  deriving DecidableEq, Repr

/-- Table 5.11.4.17-1: `RcdInformation`. -/
structure RcdInformation where
  identifProps : IdentificationProperties
  delvAddrProps : Option DeliveringAddrProperties := none
  commsProps : Option CommunicationsProperties := none
  geogrProps : Option GeographicalProperties := none
  organProps : Option OrganizationalProperties := none
  explanProps : Option ExplanatoryProperties := none
  deriving DecidableEq, Repr

/-- Table 5.11.4.16-1: `RcdProperties` (`ServerAddressingInfo` kept as a string). -/
structure RcdProperties where
  rcdSrvAddr : Option String := none
  rcdUrl : Option Uri := none
  rcdInfo : Option RcdInformation := none
  deriving DecidableEq, Repr

/-- Table 5.11.4.24-1: `AudioVideoMedia`, from the SDP media description (RFC 8866). -/
structure AudioVideoMedia where
  transportProto : String
  fmt : Nat
  codec : Option String := none
  clockRate : Option Uinteger := none
  channels : Option Uinteger := none
  formatParams : List String := []
  deriving DecidableEq, Repr

/-- `fmt` is the format value of the SDP `m=` line. -/
@[req "REQ-29571-5.11.4.24-001"]
def AudioVideoMedia.matchesMLine (a : AudioVideoMedia) (proto : String) (fmts : List Nat) : Bool :=
  a.transportProto == proto && fmts.contains a.fmt

end FiveGLean.TS29571
