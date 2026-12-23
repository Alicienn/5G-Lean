/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Ids

/-!
# Typed views of the miscellaneous NGAP messages (TS 38.413 8.9 to 8.20)

A view is a function `NgMsg → Option View` (`none` when a mandatory IE is absent
or has an unexpected shape). It reads the abstract values (`ASN1.Val`) of the
top-level IEs with the identifiers of `Ids.lean`.

## `Val` shapes relied upon

* `INTEGER` → `.int`, `ENUMERATED` → `.enum idx` (index in the ASN.1 order,
  extension values following the root values), `BIT STRING` → `.bits`,
  `OCTET STRING` → `.octets`, `NULL` → `.null`.
* `SEQUENCE` → `.seq root ext`; `root` lists the components of the root in
  ASN.1 order, `none` for an absent `OPTIONAL` component.
* `SEQUENCE OF` → `.seqOf`; `CHOICE` → `.choice idx v`.
* `Cause` → `.choice group (.enum value)` (groups: radioNetwork 0, transport 1,
  nas 2, protocol 3, misc 4).
* A `ProtocolExtensionContainer` (the `iE-Extensions` component) → `.seqOf` of
  `.seq [some (.int id), some (.enum crit), some value]`.
* A `ProtocolIE-Container` inside a transfer IE → `.seq [some (.seqOf items)]`
  with the same item shape.
* The contents of an open type or of an `OCTET STRING (CONTAINING T)` are made
  available by the parameter `Cfg.decodeOpen` of the machines (the nested PER
  decoding is done by the ASN.1 layer); a value that is already structured is
  used as it is.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-! ## Reading values -/

namespace V

/-- A non-negative `INTEGER`. -/
def nat? : Val → Option Nat
  | .int i => if i ≥ 0 then some i.toNat else none
  | _ => none

/-- An `ENUMERATED` index. -/
def enum? : Val → Option Nat
  | .enum i => some i
  | _ => none

/-- Component `i` of the root of a `SEQUENCE`. -/
def field? (v : Val) (i : Nat) : Option Val :=
  match v with
  | .seq root _ => (root[i]?).getD none
  | _ => none

/-- The components of a `SEQUENCE OF`. -/
def elems : Val → List Val
  | .seqOf es => es
  | _ => []

/-- Items of a `ProtocolExtensionContainer` as `(id, value)`. -/
def extItems : Val → List (Nat × Val)
  | .seqOf es => es.filterMap fun
      | .seq [some (.int i), some _, some x] _ => if i ≥ 0 then some (i.toNat, x) else none
      | _ => none
  | _ => []

/-- The extension container of a `SEQUENCE` whose last root component (index
`i`) is its `iE-Extensions`. -/
def ext (v : Val) (i : Nat) : List (Nat × Val) :=
  match field? v i with
  | some e => extItems e
  | none => []

/-- Items of a `ProtocolIE-Container` carried in a transfer. -/
def ieList : Val → List (Nat × Val)
  | .seq [some c] _ => extItems c
  | _ => []

/-- Whether `v` carries the single value `true` of an `ENUMERATED {true, ...}`. -/
def isTrue (v : Val) : Bool := v == .enum 0

end V

/-! ## Causes -/

/-- The `Cause` value carried by an IE. -/
def causeVal : Cause → Val
  | .radioNetwork v => .choice 0 (.enum v)
  | .transport v => .choice 1 (.enum v)
  | .nas v => .choice 2 (.enum v)
  | .protocol c => .choice 3 (.enum (match c with
      | .transferSyntaxError => 0
      | .abstractSyntaxErrorReject => 1
      | .abstractSyntaxErrorIgnoreAndNotify => 2
      | .messageNotCompatibleWithReceiverState => 3
      | .semanticError => 4
      | .abstractSyntaxErrorFalselyConstructedMessage => 5
      | .unspecified => 6))
  | .misc v => .choice 4 (.enum v)

/-- Reads a `Cause`. -/
def causeOf? : Val → Option Cause
  | .choice 0 (.enum v) => some (.radioNetwork v)
  | .choice 1 (.enum v) => some (.transport v)
  | .choice 2 (.enum v) => some (.nas v)
  | .choice 3 (.enum 0) => some (.protocol .transferSyntaxError)
  | .choice 3 (.enum 1) => some (.protocol .abstractSyntaxErrorReject)
  | .choice 3 (.enum 2) => some (.protocol .abstractSyntaxErrorIgnoreAndNotify)
  | .choice 3 (.enum 3) => some (.protocol .messageNotCompatibleWithReceiverState)
  | .choice 3 (.enum 4) => some (.protocol .semanticError)
  | .choice 3 (.enum 5) => some (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
  | .choice 3 (.enum 6) => some (.protocol .unspecified)
  | .choice 4 (.enum v) => some (.misc v)
  | _ => none

theorem causeOf_causeVal (c : Cause) : causeOf? (causeVal c) = some c := by
  cases c with
  | protocol p => cases p <;> rfl
  | _ => rfl

/-! ## Messages -/

/-- The elementary procedures of the group (clauses 8.9 to 8.20). -/
def groupEPs : List EP :=
  [.writeReplaceWarning, .pwsCancel, .pwsRestartIndication, .pwsFailureIndication,
   .downlinkUEAssociatedNRPPaTransport, .uplinkUEAssociatedNRPPaTransport,
   .downlinkNonUEAssociatedNRPPaTransport, .uplinkNonUEAssociatedNRPPaTransport,
   .traceStart, .traceFailureIndication, .deactivateTrace, .cellTrafficTrace,
   .locationReportingControl, .locationReportingFailureIndication, .locationReport,
   .uetnlaBindingRelease, .ueRadioCapabilityInfoIndication, .ueRadioCapabilityCheck,
   .ueRadioCapabilityIDMapping, .secondaryRATDataUsageReport,
   .uplinkRIMInformationTransfer, .downlinkRIMInformationTransfer,
   .broadcastSessionSetup, .broadcastSessionModification, .broadcastSessionRelease,
   .broadcastSessionReleaseRequired, .broadcastSessionTransport,
   .distributionSetup, .distributionRelease, .multicastSessionActivation,
   .multicastSessionDeactivation, .multicastSessionUpdate,
   .timingSynchronisationStatus, .timingSynchronisationStatusReport,
   .inventoryRequest, .inventoryReport, .commandRequest, .aiotSessionRelease,
   .aiotSessionReleaseRequest]

/-- The two sides of the NG interface. The "A-IoT CN node" of clause 8.20 is on
the AMF side. -/
inductive Side where
  | gnb
  | amf
  deriving DecidableEq, Repr, Inhabited, BEq

def Side.other : Side → Side
  | .gnb => .amf
  | .amf => .gnb

/-- The side that sends the initiating message of each procedure of the group
(Tables 8.1-1 and 8.1-2 and the first sentence of each procedure description). -/
def initiatorOf : EP → Option Side
  | .writeReplaceWarning | .pwsCancel | .downlinkUEAssociatedNRPPaTransport
  | .downlinkNonUEAssociatedNRPPaTransport | .traceStart | .deactivateTrace
  | .locationReportingControl | .uetnlaBindingRelease | .ueRadioCapabilityCheck
  | .downlinkRIMInformationTransfer
  | .broadcastSessionSetup | .broadcastSessionModification | .broadcastSessionRelease
  | .multicastSessionActivation | .multicastSessionDeactivation | .multicastSessionUpdate
  | .timingSynchronisationStatus | .inventoryRequest | .commandRequest
  | .aiotSessionRelease => some .amf
  | .pwsRestartIndication | .pwsFailureIndication | .uplinkUEAssociatedNRPPaTransport
  | .uplinkNonUEAssociatedNRPPaTransport | .traceFailureIndication | .cellTrafficTrace
  | .locationReportingFailureIndication | .locationReport
  | .ueRadioCapabilityInfoIndication | .ueRadioCapabilityIDMapping
  | .secondaryRATDataUsageReport | .uplinkRIMInformationTransfer
  | .broadcastSessionReleaseRequired | .broadcastSessionTransport | .distributionSetup
  | .distributionRelease | .timingSynchronisationStatusReport | .inventoryReport
  | .aiotSessionReleaseRequest => some .gnb
  | _ => none

/-- The procedure belongs to the group. -/
def inGroup (ep : EP) : Bool := (initiatorOf ep).isSome

/-- The UE-associated procedures of the group: those whose initiating message
carries the two UE NGAP IDs. -/
def ueAssoc (ep : EP) : Bool := (ieShape ep .initiating).any (·.1 == idAMFUENGAPID)

/-- Procedures whose initiating message may establish the UE-associated
logical NG-connection (clauses 8.11.1.1 and 8.14.2.2). -/
def establishes : EP → Bool
  | .traceStart | .ueRadioCapabilityCheck => true
  | _ => false

/-- The IEs of the initiating message that the responder copies into its
response (the IDs "copied from" or "the same value as" the request). Only
those present in the request are copied. -/
def echoIds : EP → List Nat
  | .writeReplaceWarning | .pwsCancel => [idMessageIdentifier, idSerialNumber]
  | .ueRadioCapabilityIDMapping => [idUERadioCapabilityID]
  | .broadcastSessionSetup | .broadcastSessionModification | .broadcastSessionRelease
  | .broadcastSessionTransport | .multicastSessionActivation
  | .multicastSessionDeactivation => [idMBSSessionID]
  | .distributionSetup | .distributionRelease | .multicastSessionUpdate =>
      [idMBSSessionID, idMBSAreaSessionID]
  | .timingSynchronisationStatus => [idRoutingID]
  | .inventoryRequest | .aiotSessionRelease => [idAIOTFIdentifier, idAIoTCorrelationIdentifier]
  | .commandRequest =>
      [idAIOTFIdentifier, idAIoTCorrelationIdentifier, idRANAIOTDeviceNGAPID]
  | _ => []

/-- Position of an IE in the ASN.1 definition of a message, for ordering. -/
def shapeIndex (ep : EP) (k : MsgKind) (id : Nat) : Nat :=
  ((ieShape ep k).findIdx? (·.1 == id)).getD 1000

/-- Builds a message of the group. The criticality of each IE is the one of the
ASN.1 definition and the IEs are put in the order of the definition. UE NGAP
IDs are given by the two optional arguments. -/
def mkMsg (ep : EP) (k : MsgKind) (ies : List (Nat × Val))
    (amfUe ranUe : Option Nat := none) : NgMsg :=
  let sorted := ies.mergeSort fun a b => decide (shapeIndex ep k a.1 ≤ shapeIndex ep k b.1)
  { ep := ep, kind := k, amfUeId := amfUe, ranUeId := ranUe,
    ies := sorted.map fun (i, v) =>
      ⟨i, ((ieShape ep k).find? (·.1 == i)).elim .ignore (·.2.1), v⟩ }

/-- The `(id, value)` pairs of the top-level IEs. -/
def pairsOf (m : NgMsg) : List (Nat × Val) := m.ies.map fun i => (i.id, i.val)

/-- Mandatory IEs of the message shape that are absent (the UE NGAP IDs are
looked up in their dedicated fields). -/
def missingMandatory (m : NgMsg) : List Nat :=
  ((ieShape m.ep m.kind).filter (·.2.2 == .mandatory)).filterMap fun (i, _, _) =>
    if i == idAMFUENGAPID then (if m.amfUeId.isSome then none else some i)
    else if i == idRANUENGAPID then (if m.ranUeId.isSome then none else some i)
    else if m.has i then none else some i

/-- Identifiers of the IEs of `m` that its definition does not contain. -/
def unknownIEs (m : NgMsg) : List Nat :=
  m.ies.filterMap fun i => if (ieShape m.ep m.kind).any (·.1 == i.id) then none else some i.id

/-! ## Warning messages (8.9) -/

/-- WRITE-REPLACE WARNING REQUEST. -/
structure WriteReq where
  msgId : Val
  serial : Val
  areas : Option Val
  repetition : Nat
  broadcasts : Nat
  warningType : Option Val
  secInfo : Option Val
  dcs : Option Val
  contents : Option Val
  concurrent : Bool
  coords : Option Val
  deriving Repr, Inhabited, BEq

def writeReq? (m : NgMsg) : Option WriteReq := do
  guard (m.ep == .writeReplaceWarning && m.kind == .initiating)
  let msgId ← m.find? idMessageIdentifier
  let serial ← m.find? idSerialNumber
  let rep ← (m.find? idRepetitionPeriod) >>= V.nat?
  let nb ← (m.find? idNumberOfBroadcastsRequested) >>= V.nat?
  pure { msgId, serial, areas := m.find? idWarningAreaList, repetition := rep, broadcasts := nb,
         warningType := m.find? idWarningType, secInfo := m.find? idWarningSecurityInfo,
         dcs := m.find? idDataCodingScheme, contents := m.find? idWarningMessageContents,
         concurrent := m.has idConcurrentWarningMessageInd,
         coords := m.find? idWarningAreaCoordinates }

/-- PWS CANCEL REQUEST. -/
structure CancelReq where
  msgId : Val
  serial : Val
  areas : Option Val
  cancelAll : Bool
  deriving Repr, Inhabited, BEq

def cancelReq? (m : NgMsg) : Option CancelReq := do
  guard (m.ep == .pwsCancel && m.kind == .initiating)
  let msgId ← m.find? idMessageIdentifier
  let serial ← m.find? idSerialNumber
  pure { msgId, serial, areas := m.find? idWarningAreaList,
         cancelAll := m.has idCancelAllWarningMessages }

/-! ## Trace (8.11) -/

/-- The values of `MDT-Activation`. -/
inductive MdtActivation where
  | immediateOnly
  | loggedOnly
  | immediateAndTrace
  deriving DecidableEq, Repr, Inhabited, BEq

def mdtActivation? : Val → Option MdtActivation
  | .enum 0 => some .immediateOnly
  | .enum 1 => some .loggedOnly
  | .enum 2 => some .immediateAndTrace
  | _ => none

/-- The optional measurement configurations nested in the MDT mode of an MDT
configuration (clause 8.11.1.2). Their extraction from the nested encoding is
a parameter of the machines (`Cfg.mdtItems`). -/
inductive MdtItem where
  | locationInfo
  | bluetooth
  | wlan
  | sensor
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The part of an `MDT-Configuration-NR` that the sentences of 8.11.1 look at. -/
structure MdtNr where
  activation : MdtActivation
  /-- The `areaScopeOfMDT` alternative is the PNI-NPN based one. -/
  areaScopePniNpn : Bool
  pniNpnScope : Option Val
  sliceScope : Option Val
  plmnList : Option Val
  deriving Repr, Inhabited, BEq

/-- The `MDT-Configuration` of a Trace Activation. -/
structure MdtConf where
  nr : Option MdtNr
  eutraPresent : Bool
  eutraActivation : Option MdtActivation
  /-- The *Signalling Based MDT PLMN List* of the E-UTRA configuration. -/
  eutraPlmnList : Option Val
  mnOnly : Bool
  /-- The whole `MDT-Configuration` value (for the nested items, see `MdtItem`). -/
  raw : Val
  deriving Repr, Inhabited, BEq

/-- The `Trace Activation` IE of TRACE START. -/
structure TraceAct where
  traceId : Val
  mdt : Option MdtConf
  deriving Repr, Inhabited, BEq

/-- Decodes an `MDT-Configuration-NR`; `open_` decodes the contents of an open
type. The PNI-NPN based alternative of `AreaScopeOfMDT-NR` is the extension
alternative carrying the identifier `id-PNI-NPNBasedMDT` (alternative index 4,
a `choice-Extensions` item, with the value `.choice 4 (.seq [some (.int 1)...])`
reduced here to the index test below). -/
def mdtNr? (v : Val) : Option MdtNr := do
  let act ← (V.field? v 0) >>= V.enum? >>= (fun i => mdtActivation? (.enum i))
  let scope ← V.field? v 1
  let ext := V.ext v 4
  let pni := match scope with
    | .choice 4 _ => true
    | _ => false
  pure { activation := act, areaScopePniNpn := pni,
         pniNpnScope := ext.lookup idPNINPNAreaScopeofMDT,
         sliceScope := ext.lookup idNetworkSliceAreaScopeofMDT,
         plmnList := V.field? v 3 }

def mdtConf? (v : Val) : Option MdtConf :=
  match v with
  | .seq _ _ =>
    let nr := (V.field? v 0) >>= mdtNr?
    let eu := (V.field? v 1).isSome
    let ext := V.ext v 2
    some { nr, eutraPresent := eu,
           eutraActivation := (V.field? v 1) >>= (fun e => (V.field? e 0) >>= mdtActivation?),
           eutraPlmnList := (V.field? v 1) >>= (fun e => V.field? e 3),
           mnOnly := (ext.lookup idMNonlyMDTcollection) == some (.enum 0), raw := v }
  | _ => none

/-- Reads the Trace Activation IE of a TRACE START message. `open_` decodes the
open type of the extension `id-MDTConfiguration`. -/
def traceAct? (open_ : String → Val → Option Val) (m : NgMsg) : Option TraceAct := do
  guard (m.ep == .traceStart && m.kind == .initiating)
  let v ← m.find? idTraceActivation
  let tid ← V.field? v 0
  let ext := V.ext v 4
  let mdt := (ext.lookup idMDTConfiguration) >>= (open_ "MDT-Configuration") >>= mdtConf?
  pure { traceId := tid, mdt }

/-! ## Location reporting (8.12) -/

/-- The values of `EventType`. -/
inductive EventType where
  | direct
  | changeOfServeCell
  | uePresenceInAoI
  | stopChangeOfServeCell
  | stopUePresenceInAoI
  | cancelLocationReporting
  | changeOfServingCellAndUePresenceInAoI
  | reportAerialUeFlightInfo
  | cancelAerialUeFlightInfo
  deriving DecidableEq, Repr, Inhabited, BEq

def eventType? : Val → Option EventType
  | .enum 0 => some .direct
  | .enum 1 => some .changeOfServeCell
  | .enum 2 => some .uePresenceInAoI
  | .enum 3 => some .stopChangeOfServeCell
  | .enum 4 => some .stopUePresenceInAoI
  | .enum 5 => some .cancelLocationReporting
  | .enum 6 => some .changeOfServingCellAndUePresenceInAoI
  | .enum 7 => some .reportAerialUeFlightInfo
  | .enum 8 => some .cancelAerialUeFlightInfo
  | _ => none

/-- The `Location Reporting Request Type` IE. The extension IE identifiers inside
its `iE-Extensions` are not allocated by the ASN.1 module of the group's Ids
(`Additional Cancelled Location Reporting Reference ID List` is
`idAdditionalCancelledlocationReportingReferenceIDList`, the aerial UE report
control is `idAerialUEFlightInformationReportingControlList`). -/
structure LocReqType where
  event : EventType
  /-- `areaOfInterestList` items: the `locationReportingReferenceID` of each. -/
  aoiRefs : List Nat
  aoiPresent : Bool
  toBeCancelled : Option Nat
  includePSCell : Bool
  additionalCancelled : Option Val
  aerialControl : Option Val
  deriving Repr, Inhabited, BEq

def locReqType? (v : Val) : Option LocReqType := do
  let ev ← (V.field? v 0) >>= eventType?
  let aoi := V.field? v 2
  let refs := (aoi.map V.elems).getD [] |>.filterMap fun it => (V.field? it 1) >>= V.nat?
  let ext := V.ext v 4
  pure { event := ev, aoiRefs := refs, aoiPresent := aoi.isSome,
         toBeCancelled := (V.field? v 3) >>= V.nat?,
         includePSCell := (ext.lookup idLocationReportingAdditionalInfo) == some (.enum 0),
         additionalCancelled := ext.lookup idAdditionalCancelledlocationReportingReferenceIDList,
         aerialControl := ext.lookup idAerialUEFlightInformationReportingControlList }

/-- LOCATION REPORTING CONTROL. -/
structure LocControl where
  reqType : LocReqType
  deriving Repr, Inhabited, BEq

def locControl? (m : NgMsg) : Option LocControl := do
  guard (m.ep == .locationReportingControl && m.kind == .initiating)
  let rt ← (m.find? idLocationReportingRequestType) >>= locReqType?
  pure { reqType := rt }

/-- Whether a list has two equal elements. -/
def hasDup {α : Type} [BEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-! ## Radio capability (8.14), Secondary RAT (8.15), RIM (8.16) -/

structure CapCheck where
  capability : Option Val
  capabilityId : Option Val
  deriving Repr, Inhabited, BEq

def capCheck? (m : NgMsg) : Option CapCheck := do
  guard (m.ep == .ueRadioCapabilityCheck && m.kind == .initiating)
  pure { capability := m.find? idUERadioCapability, capabilityId := m.find? idUERadioCapabilityID }

/-- `IMS Voice Support Indicator` values. -/
def imsSupported : Val := .enum 0
def imsNotSupported : Val := .enum 1

/-! ## Timing synchronisation (8.19) -/

/-- `RAN TSS Request Type`. -/
inductive TssRequest where
  | start
  | stop
  deriving DecidableEq, Repr, Inhabited, BEq

def tssRequest? : Val → Option TssRequest
  | .enum 0 => some .start
  | .enum 1 => some .stop
  | _ => none

/-! ## A-IoT (8.20) -/

/-- The A-IoT session identity: AIOTF Identifier and A-IoT Correlation Identifier. -/
structure AiotId where
  aiotf : Val
  corr : Val
  deriving Repr, Inhabited, BEq

def aiotId? (m : NgMsg) : Option AiotId := do
  let a ← m.find? idAIOTFIdentifier
  let c ← m.find? idAIoTCorrelationIdentifier
  pure ⟨a, c⟩

end FiveGLean.TS38413.Misc
