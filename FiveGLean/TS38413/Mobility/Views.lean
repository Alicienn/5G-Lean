/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Message
import FiveGLean.TS38413.Mobility.Ids

/-!
# Typed views and builders for the mobility procedures (TS 38.413 clause 8.4)

`NgMsg` carries the top-level IEs as abstract values (`ASN1.Val`, the output of the
generic PER decoder). This module fixes the `Val` shapes the mobility procedures
rely on and offers

* generic accessors: UE NGAP IDs, `Cause`, PDU session lists, nested IE paths;
* `Codec`: the PER codec of the *transfer IEs* and *transparent containers*
  (`OCTET STRING (CONTAINING ...)`), a parameter of the machines because the
  octet strings hide a second PER encoding;
* `mkMsg` and one builder per message the machines send.

Val shapes (all produced by `ASN1.PER` from the schema of `asn1/38413.asn`):

* `AMF-UE-NGAP-ID`, `RAN-UE-NGAP-ID`: `.int n`;
* `Cause`: `.choice g (.enum v)` with `g` = 0 radioNetwork, 1 transport, 2 nas,
  3 protocol, 4 misc;
* a list of PDU session items (`PDUSessionResourceListHORqd` and the others):
  `.seqOf [ .seq [some (.int id), some (.octets transfer), _] _ ]` (the second
  component is the transfer IE, the third `iE-Extensions`);
* a SEQUENCE is `.seq root ext`, root components in declaration order, `none` for an
  absent OPTIONAL component; the `iE-Extensions` component is a `.seqOf` of
  `.seq [some (.int id), some (.enum crit), some value] _` (a
  `ProtocolExtensionField`).
-/

namespace FiveGLean.ASN1

/-- A natural number from an INTEGER value. -/
def Val.nat? : Val → Option Nat
  | .int i => if i < 0 then none else some i.toNat
  | _ => none

/-- The index of an ENUMERATED value. -/
def Val.enum? : Val → Option Nat
  | .enum i => some i
  | _ => none

/-- The bytes of an OCTET STRING or of an open type. -/
def Val.bytes? : Val → Option (List UInt8)
  | .octets os => some os
  | .open os => some os
  | _ => none

end FiveGLean.ASN1

namespace FiveGLean.TS38413

open FiveGLean.ASN1

/-- Read a `Cause` IE. -/
def Cause.ofVal? : Val → Option Cause
  | .choice 0 (.enum v) => some (.radioNetwork v)
  | .choice 1 (.enum v) => some (.transport v)
  | .choice 2 (.enum v) => some (.nas v)
  | .choice 3 (.enum v) => (CauseProtocol.ofIdx? v).map .protocol
  | .choice 4 (.enum v) => some (.misc v)
  | _ => none

theorem Cause.ofVal_toVal (c : Cause) : Cause.ofVal? c.toVal = some c := by
  cases c with
  | protocol p => cases p <;> rfl
  | _ => rfl

/-- The natural number carried by the top-level IE `id` of a message. -/
def NgMsg.ieNat? (m : NgMsg) (id : Nat) : Option Nat := (m.find? id).bind Val.nat?

/-- The items of a PDU session list IE: the PDU session ID and the first octet string
(the transfer IE) of each item. -/
def pduItems : Val → List (Nat × List UInt8)
  | .seqOf es => es.filterMap fun
      | .seq (some i :: rest) _ => do
          let n ← i.nat?
          let b ← rest.findSome? fun c => c.bind fun v => match v with
            | .octets os => some os
            | _ => none
          pure (n, b)
      | _ => none
  | _ => []

/-- A PDU session list IE from its items. -/
def pduList (items : List (Nat × List UInt8)) : Val :=
  .seqOf (items.map fun (i, t) => .seq [some (.int i), some (.octets t), none] [])

/-- The PDU session IDs of a list. -/
def pduIds (v : Val) : List Nat := (pduItems v).map (·.1)

/-- The PDU session list IE of a message (empty when the IE is absent). -/
def NgMsg.pduList (m : NgMsg) (id : Nat) : List (Nat × List UInt8) :=
  match m.find? id with
  | some v => pduItems v
  | none => []

end FiveGLean.TS38413

namespace FiveGLean.TS38413.Mobility

open FiveGLean.ASN1 FiveGLean.TS38413

/-! ## The codec of transfer IEs and transparent containers -/

/-- The PER codec of the types carried as `OCTET STRING (CONTAINING T)`, indexed by the
ASN.1 type name `T`: `dec` returns `none` when the octets do not decode (a transfer syntax
error of the contained type). A SEQUENCE made of a `ProtocolIE-Container` (the transfer IEs)
decodes to `.seq [some (.seqOf items)] []` where an item is
`.seq [some (.int id), some (.enum crit), some value] []` and `value` is already decoded. -/
structure Codec where
  dec : String → List UInt8 → Option Val
  enc : String → Val → List UInt8

/-- The codec that decodes nothing (every contained type is opaque). -/
def Codec.opaque : Codec := ⟨fun _ _ => none, fun _ _ => []⟩

/-! ## Paths into nested IEs -/

/-- One step into a nested value. -/
inductive Step where
  /-- Root component `i` of a SEQUENCE. -/
  | root (i : Nat)
  /-- The extension IE with this `ProtocolIE-ID` in the `iE-Extensions` component, root
  component `i`, of a SEQUENCE. -/
  | ext (i id : Nat)
  /-- The IE with this `ProtocolIE-ID` in the `protocolIEs` container of a decoded
  transfer IE. -/
  | ie (id : Nat)
  /-- Any item of a SEQUENCE OF. -/
  | item
  /-- Decode the octets of a contained type. -/
  | dec (t : String)
  /-- Alternative `i` of a CHOICE. -/
  | alt (i : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The component with `ProtocolIE-ID` `id` of a list of `ProtocolExtensionField` or
`ProtocolIE-Field` values. -/
def fieldWithId (id : Nat) (es : List Val) : List Val :=
  es.filterMap fun
    | .seq (some k :: _ :: some x :: _) _ => if k.nat? == some id then some x else none
    | _ => none

/-- Follow one step; several values when the step is `item`. -/
def Step.follow (cd : Codec) : Step → Val → List Val
  | .root i, .seq rs _ => match rs[i]? with
      | some (some x) => [x]
      | _ => []
  | .ext i id, .seq rs _ => match rs[i]? with
      | some (some (.seqOf es)) => fieldWithId id es
      | _ => []
  | .ie id, .seq (some (.seqOf es) :: _) _ => fieldWithId id es
  | .item, .seqOf es => es
  | .dec t, v => match v.bytes? with
      | some os => (cd.dec t os).toList
      | none => []
  | .alt i, .choice j x => if i == j then [x] else []
  | _, _ => []

/-- The values reached by a path from a list of values. -/
def followAll (cd : Codec) : List Step → List Val → List Val
  | [], vs => vs
  | s :: rest, vs => followAll cd rest (vs.flatMap (s.follow cd))

/-- An IE path: a top-level IE of a message and steps into it. -/
structure IePath where
  top : Nat
  steps : List Step := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The values at an IE path of a message. -/
def _root_.FiveGLean.TS38413.NgMsg.at (cd : Codec) (m : NgMsg) (p : IePath) : List Val :=
  match m.find? p.top with
  | some v => followAll cd p.steps [v]
  | none => []

/-- The IE at the path is present. -/
def _root_.FiveGLean.TS38413.NgMsg.hasAt (cd : Codec) (m : NgMsg) (p : IePath) : Bool := !(m.at cd p).isEmpty

/-! ## Values with the items that contain them -/

/-- The identity of an item of a SEQUENCE OF: its first component (PDU Session ID, DRB ID,
QoS Flow Identifier, ...). -/
def itemId : Val → List Val
  | .seq (some k :: _) _ => [k]
  | _ => []

/-- Follow one step from a value found inside the items `p.1`. -/
def Step.followIn (cd : Codec) (s : Step) (p : List Val × Val) : List (List Val × Val) :=
  (s.follow cd p.2).map fun v => (if s == .item then p.1 ++ itemId v else p.1, v)

/-- The values reached by a path, each with the identities of the list items crossed. -/
def followAllIn (cd : Codec) : List Step → List (List Val × Val) → List (List Val × Val)
  | [], vs => vs
  | s :: rest, vs => followAllIn cd rest (vs.flatMap (s.followIn cd))

/-- The values at an IE path of a message, each with the identities of the list items that
contain it, outermost first. -/
def _root_.FiveGLean.TS38413.NgMsg.foundAt (cd : Codec) (m : NgMsg) (p : IePath) :
    List (List Val × Val) :=
  match m.find? p.top with
  | some v => followAllIn cd p.steps [([], v)]
  | none => []

theorem followAllIn_values (cd : Codec) (ss : List Step) (vs : List (List Val × Val)) :
    (followAllIn cd ss vs).map (·.2) = followAll cd ss (vs.map (·.2)) := by
  induction ss generalizing vs with
  | nil => rfl
  | cons s rest ih =>
    simp only [followAllIn, followAll, ih, List.map_flatMap, List.flatMap_map]
    simp [Step.followIn, Function.comp_def]

/-- `foundAt` finds the values of `at`, in the same order. -/
theorem _root_.FiveGLean.TS38413.NgMsg.foundAt_values (cd : Codec) (m : NgMsg) (p : IePath) :
    (m.foundAt cd p).map (·.2) = m.at cd p := by
  unfold NgMsg.foundAt NgMsg.at
  split <;> simp [followAllIn_values]

/-! ## Builders -/

/-- A top-level IE. -/
def ie (id : Nat) (c : Criticality) (v : Val) : NgIE := ⟨id, c, v⟩

/-- A message of procedure `ep`; the UE NGAP IDs are read back from the IEs, so that
they always agree with the IE list. -/
def mkMsg (ep : EP) (kind : MsgKind) (ies : List NgIE) : NgMsg :=
  { ep, kind,
    amfUeId := (ies.find? (·.id == idAMFUENGAPID)).bind (·.val.nat?),
    ranUeId := (ies.find? (·.id == idRANUENGAPID)).bind (·.val.nat?),
    ies }

/-- An optional IE. -/
def optIe (id : Nat) (c : Criticality) : Option Val → List NgIE
  | some v => [ie id c v]
  | none => []

/-- The UE NGAP ID pair IEs with a given criticality. -/
def idIes (c : Criticality) (amf ran : Nat) : List NgIE :=
  [ie idAMFUENGAPID c (.int amf), ie idRANUENGAPID c (.int ran)]

/-! ### Messages sent by the NG-RAN node, source side -/

/-- RRC INACTIVE TRANSITION REPORT (clause 9.2.5.1): the RRC state (`inactive` is the
enumeration index 0, `connected` 1) and the user location information. -/
def mkRrcInactiveTransitionReport (amf ran : Nat) (inactive : Bool) (uli : Val) : NgMsg :=
  mkMsg .rrcInactiveTransitionReport .initiating
    (idIes .reject amf ran ++ [ie idRRCState .ignore (.enum (if inactive then 0 else 1)),
      ie idUserLocationInformation .ignore uli])

/-- HANDOVER REQUIRED (clause 9.2.3.1). -/
def mkHandoverRequired (amf ran handoverType : Nat) (cause : Cause) (targetId : Val)
    (directFwd : Option Nat) (sessions : List (Nat × List UInt8)) (container : List UInt8) :
    NgMsg :=
  mkMsg .handoverPreparation .initiating
    (idIes .reject amf ran ++
      [ie idHandoverType .reject (.enum handoverType), ie idCause .ignore cause.toVal,
       ie idTargetID .reject targetId] ++
      optIe idDirectForwardingPathAvailability .ignore (directFwd.map .enum) ++
      [ie idPDUSessionResourceListHORqd .reject (pduList sessions),
       ie idSourceToTargetTransparentContainer .reject (.octets container)])

/-- HANDOVER CANCEL (clause 9.2.3.10). -/
def mkHandoverCancel (amf ran : Nat) (cause : Cause) : NgMsg :=
  mkMsg .handoverCancel .initiating (idIes .reject amf ran ++ [ie idCause .ignore cause.toVal])

/-- UPLINK RAN STATUS TRANSFER. -/
def mkUplinkRANStatusTransfer (amf ran : Nat) (container : Val) : NgMsg :=
  mkMsg .uplinkRANStatusTransfer .initiating
    (idIes .reject amf ran ++ [ie idRANStatusTransferTransparentContainer .reject container])

/-- UPLINK RAN EARLY STATUS TRANSFER. -/
def mkUplinkRANEarlyStatusTransfer (amf ran : Nat) (container : Val) : NgMsg :=
  mkMsg .uplinkRANEarlyStatusTransfer .initiating
    (idIes .reject amf ran ++
      [ie idEarlyStatusTransferTransparentContainer .reject container])

/-! ### Messages sent by the AMF, source side -/

/-- HANDOVER COMMAND (clause 9.2.3.2). -/
def mkHandoverCommand (amf ran handoverType : Nat) (nasSec : Option Val)
    (handoverList : Option (List (Nat × List UInt8)))
    (releaseList : Option (List (Nat × List UInt8))) (container : List UInt8)
    (diag : Option CritDiag := none) : NgMsg :=
  mkMsg .handoverPreparation .successful
    (idIes .reject amf ran ++
      [ie idHandoverType .reject (.enum handoverType)] ++
      optIe idNASSecurityParametersFromNGRAN .reject nasSec ++
      optIe idPDUSessionResourceHandoverList .ignore (handoverList.map pduList) ++
      optIe idPDUSessionResourceToReleaseListHOCmd .ignore (releaseList.map pduList) ++
      [ie idTargetToSourceTransparentContainer .reject (.octets container)] ++
      (diag.map fun _ => ie idCriticalityDiagnostics .ignore .null).toList)

/-- HANDOVER PREPARATION FAILURE (clause 9.2.3.3). -/
def mkHandoverPreparationFailure (amf ran : Nat) (cause : Cause)
    (container : Option (List UInt8)) : NgMsg :=
  mkMsg .handoverPreparation .unsuccessful
    (idIes .ignore amf ran ++ [ie idCause .ignore cause.toVal] ++
      optIe idTargettoSourceFailureTransparentContainer .ignore (container.map .octets))

/-- HANDOVER CANCEL ACKNOWLEDGE. -/
def mkHandoverCancelAcknowledge (amf ran : Nat) : NgMsg :=
  mkMsg .handoverCancel .successful (idIes .ignore amf ran)

/-- HANDOVER SUCCESS (clause 9.2.3.14). -/
def mkHandoverSuccess (amf ran : Nat) : NgMsg :=
  mkMsg .handoverSuccess .initiating (idIes .reject amf ran)

/-- DOWNLINK RAN STATUS TRANSFER. -/
def mkDownlinkRANStatusTransfer (amf ran : Nat) (container : Val) : NgMsg :=
  mkMsg .downlinkRANStatusTransfer .initiating
    (idIes .reject amf ran ++ [ie idRANStatusTransferTransparentContainer .reject container])

/-- DOWNLINK RAN EARLY STATUS TRANSFER. -/
def mkDownlinkRANEarlyStatusTransfer (amf ran : Nat) (container : Val) : NgMsg :=
  mkMsg .downlinkRANEarlyStatusTransfer .initiating
    (idIes .reject amf ran ++
      [ie idEarlyStatusTransferTransparentContainer .reject container])

/-! ### Messages of the target side -/

/-- The optional content of a HANDOVER REQUEST that the model builds itself; all
further optional IEs are passed through `extra`. -/
structure HoRequestContent where
  handoverType : Nat
  cause : Cause
  ambr : Val
  ueSecCap : Val
  secContext : Val
  /-- The PDU sessions to set up: identifier, S-NSSAI and Handover Request Transfer. -/
  sessions : List (Nat × Val × List UInt8)
  allowedNssai : Val
  container : List UInt8
  guami : Val
  /-- Further IEs (Mobility Restriction List, Trace Activation, ...) in order. -/
  extra : List NgIE := []

/-- The IE ids of `HandoverRequestIEs`, in ASN.1 order. -/
def handoverRequestOrder : List Nat :=
  [10, 29, 15, 110, 18, 119, 93, 41, 37, 73, 0, 108, 34, 101, 36, 33, 91, 28, 146, 165, 177,
   199, 205, 209, 216, 215, 218, 217, 219, 222, 234, 254, 264, 206, 326, 335, 345, 346, 347,
   373, 374, 375, 376, 377, 378, 400, 403, 414, 430, 450, 455]

/-- The IE ids of `PathSwitchRequestAcknowledgeIEs`, in ASN.1 order. -/
def pathSwitchAckOrder : List Nat :=
  [10, 85, 119, 93, 41, 77, 68, 0, 18, 91, 19, 146, 165, 177, 205, 206, 209, 216, 215, 218,
   217, 219, 222, 234, 264, 254, 326, 345, 346, 347, 359, 199, 373, 374, 375, 376, 377, 378,
   400, 414, 430, 450]

/-- The `PDU Session Resource Setup List HO Req` IE: identifier, S-NSSAI and transfer. -/
def hoReqList (l : List (Nat × Val × List UInt8)) : Val :=
  .seqOf (l.map fun (i, s, t) => .seq [some (.int i), some s, some (.octets t), none] [])

/-- HANDOVER REQUEST (clause 9.2.3.4), with the IEs of `extra` at their place in
the order of the ASN.1. -/
def mkHandoverRequest (amf : Nat) (c : HoRequestContent) : NgMsg :=
  mkMsg .handoverResourceAllocation .initiating
    (inSetOrder handoverRequestOrder ([ie idAMFUENGAPID .reject (.int amf), ie idHandoverType .reject (.enum c.handoverType),
      ie idCause .ignore c.cause.toVal, ie idUEAggregateMaximumBitRate .reject c.ambr,
      ie idUESecurityCapabilities .reject c.ueSecCap, ie idSecurityContext .reject c.secContext,
      ie idPDUSessionResourceSetupListHOReq .reject (hoReqList c.sessions),
      ie idAllowedNSSAI .reject c.allowedNssai,
      ie idSourceToTargetTransparentContainer .reject (.octets c.container),
      ie idGUAMI .reject c.guami] ++ c.extra))

/-- HANDOVER REQUEST ACKNOWLEDGE (clause 9.2.3.5). -/
def mkHandoverRequestAcknowledge (amf ran : Nat) (admitted : List (Nat × List UInt8))
    (failed : List (Nat × List UInt8)) (container : List UInt8) (extra : List NgIE := []) :
    NgMsg :=
  mkMsg .handoverResourceAllocation .successful
    (idIes .ignore amf ran ++
      [ie idPDUSessionResourceAdmittedList .ignore (pduList admitted)] ++
      (if failed.isEmpty then []
        else [ie idPDUSessionResourceFailedToSetupListHOAck .ignore (pduList failed)]) ++
      [ie idTargetToSourceTransparentContainer .reject (.octets container)] ++ extra)

/-- HANDOVER FAILURE (clause 9.2.3.6). -/
def mkHandoverFailure (amf : Nat) (cause : Cause) (container : Option (List UInt8)) : NgMsg :=
  mkMsg .handoverResourceAllocation .unsuccessful
    ([ie idAMFUENGAPID .ignore (.int amf), ie idCause .ignore cause.toVal] ++
      optIe idTargettoSourceFailureTransparentContainer .ignore (container.map .octets))

/-- HANDOVER NOTIFY (clause 9.2.3.7). -/
def mkHandoverNotify (amf ran : Nat) (uli : Val) (notifySource : Bool) : NgMsg :=
  mkMsg .handoverNotification .initiating
    (idIes .reject amf ran ++ [ie idUserLocationInformation .ignore uli] ++
      (if notifySource then [ie idNotifySourceNGRANNode .ignore (.enum 0)] else []))

/-! ### Path switch -/

/-- PATH SWITCH REQUEST (clause 9.2.3.8). It is the first message of a new
UE-associated logical connection: it carries the new RAN UE NGAP ID and the AMF UE NGAP
ID of the source connection under another identifier, so the AMF UE NGAP ID field of the
message is empty. -/
def mkPathSwitchRequest (ran srcAmf : Nat) (uli ueSecCap : Val)
    (switched failedSetup : List (Nat × List UInt8)) (extra : List NgIE := []) : NgMsg :=
  mkMsg .pathSwitchRequest .initiating
    ([ie idRANUENGAPID .reject (.int ran), ie idSourceAMFUENGAPID .reject (.int srcAmf),
      ie idUserLocationInformation .ignore uli, ie idUESecurityCapabilities .ignore ueSecCap,
      ie idPDUSessionResourceToBeSwitchedDLList .reject (pduList switched)] ++
      (if failedSetup.isEmpty then []
        else [ie idPDUSessionResourceFailedToSetupListPSReq .ignore (pduList failedSetup)]) ++
      extra)

/-- PATH SWITCH REQUEST ACKNOWLEDGE (clause 9.2.3.9). -/
def mkPathSwitchRequestAcknowledge (amf ran : Nat) (secContext allowedNssai : Val)
    (switched : List (Nat × List UInt8)) (released : List (Nat × List UInt8))
    (extra : List NgIE := []) : NgMsg :=
  mkMsg .pathSwitchRequest .successful
    (inSetOrder pathSwitchAckOrder (idIes .ignore amf ran ++
      [ie idSecurityContext .reject secContext,
       ie idPDUSessionResourceSwitchedList .ignore (pduList switched)] ++
      (if released.isEmpty then []
        else [ie idPDUSessionResourceReleasedListPSAck .ignore (pduList released)]) ++
      [ie idAllowedNSSAI .reject allowedNssai] ++ extra))

/-- PATH SWITCH REQUEST FAILURE (clause 9.2.3.10). -/
def mkPathSwitchRequestFailure (amf ran : Nat) (released : List (Nat × List UInt8)) : NgMsg :=
  mkMsg .pathSwitchRequest .unsuccessful
    (idIes .ignore amf ran ++ [ie idPDUSessionResourceReleasedListPSFail .ignore (pduList released)])

end FiveGLean.TS38413.Mobility
