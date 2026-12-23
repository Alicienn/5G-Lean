/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import FiveGLean.TS38413.Iface.Amf
import FiveGLean.TS38413.Iface.Gnb
import FiveGLean.TS38413.Misc.Views
import FiveGLean.TS38413.Mobility.Views
import FiveGLean.TS38413.PduSession.Views
import FiveGLean.TS38413.UeContext.Views

/-!
# What the NGAP machines send fits the ASN.1 of TS 38.413

The procedure machines work on abstract values, so nothing in their proofs says that a message
they build can be encoded, or that its IEs are the ones of the message definition. Each builder
is called here with all its optional arguments. The message has to follow its object set
(known IEs, specified criticality, the order of clause 9.4.1, mandatory IEs present), and every
IE value that the builder makes itself has to PER encode with the type of that IE. Values that
the environment supplies are `Val.null` here and are not encoded. The values of extension IEs
are open types that the machines keep decoded, so none is encoded here either.

Not covered: the handover status transfer containers, and the further IEs of HANDOVER REQUEST
and PATH SWITCH REQUEST ACKNOWLEDGE.
-/

namespace InteropCheck

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.TS38413.UeContext FiveGLean.TS38413.Mobility
open FiveGLean.TS38413.PduSession (Hdr SetupReq RelCmd ModReq Notify ModInd)

/-- The object set of the message `m`: its name and its rows (id, criticality, presence). -/
def objectSet (m : NgMsg) : String × List (Nat × Nat × Nat) :=
  let name := ((openType (outerOf m.kind) m.ep.code).bind fun i => ngapEnv.names[i]?).getD "?"
  (name, ieSet name)

/-- `m` with the UE NGAP ID IEs that some machines keep only in the fields of `NgMsg`. -/
def withUeIds (m : NgMsg) : NgMsg :=
  let add (id : Nat) (x : Option Nat) : List NgIE :=
    match x, (objectSet m).2.find? (·.1 == id) with
    | some a, some (_, c, _) => if m.has id then [] else [⟨id, critOf c, .int a⟩]
    | _, _ => []
  { m with ies := add 10 m.amfUeId ++ add 85 m.ranUeId ++ m.ies }

/-- What is wrong with a built message, empty when nothing is. -/
def builtErrors (m : NgMsg) : List String :=
  let m := withUeIds m
  let name := (objectSet m).1
  structureErrors m ++ m.ies.filterMap fun ie =>
    if ie.val == .null then none
    else match ieType name ie.id with
      | some t =>
        if (PER.aperEncode ngapEnv t ie.val).isSome then none
        else some s!"{name}: IE {ie.id} does not encode"
      | none => some s!"{name}: IE {ie.id} has no type"

def conforms (m : NgMsg) : Bool := (builtErrors m).isEmpty

def one : List (Nat × List UInt8) := [(1, [0])]
def cause : Cause := .radioNetwork 0
def sst1 : Val := .seq [some (.octets [1]), none, none] []

/-! ## UE context management -/

#guard conforms (releaseRequest 1 1 one cause true)
#guard conforms (releaseCommand (.pair 1 1) cause)
#guard conforms (releaseCommand (.amfOnly 1) cause)
#guard conforms (releaseComplete 1 1 [])
#guard conforms (icsResponse 1 1 one one)
#guard conforms (icsFailure 1 1 one cause)
#guard conforms (modResponse 1 1 (some .inactive) (some .null))
#guard conforms (modFailure 1 1 cause)
#guard conforms (rrcReport 1 1 .inactive .null)
#guard conforms (radioCapInfoIndication 1 1 .null (some .null))
#guard conforms (ranCpRelocation 1 .null .null .null .null)
#guard conforms (retrieveUeInfo .null)
#guard conforms (ueInfoTransfer .null [])
#guard conforms (suspendRequest 1 1 [])
#guard conforms (suspendResponse 1 1 (some .null))
#guard conforms (suspendFailure 1 1 cause)
#guard conforms (resumeRequest 1 1 .null [])
#guard conforms (resumeResponse 1 1
  [UeContext.ie idPDUSessionResourceResumeListRESRes .reject (UeContext.pduList one),
   UeContext.ie idPDUSessionResourceFailedToResumeListRESRes .reject (pduCauseList [(2, cause)])])
#guard conforms (resumeFailure 1 1 cause)
-- the choice payload comes from the environment, so only the structure is checked
#guard (structureErrors (withUeIds (mtRequest 1 1 .activate one))).isEmpty
#guard conforms (mtResponse 1 1)
#guard conforms (mtFailure 1 1 cause)
#guard conforms (ranPagingRequest 1 1 [])

/-! ## Mobility -/

#guard conforms (Mobility.mkRrcInactiveTransitionReport 1 1 true .null)
#guard conforms (mkHandoverRequired 1 1 0 cause .null (some 0) one [])
#guard conforms (mkHandoverCancel 1 1 cause)
#guard conforms (mkHandoverCommand 1 1 0 (some .null) (some one) (some one) [] (some {}))
#guard conforms (mkHandoverPreparationFailure 1 1 cause (some []))
#guard conforms (mkHandoverCancelAcknowledge 1 1)
#guard conforms (mkHandoverSuccess 1 1)
#guard conforms (mkHandoverRequest 1
  { handoverType := 0, cause, ambr := .null, ueSecCap := .null, secContext := .null,
    sessions := [(1, sst1, [0])], allowedNssai := .null, container := [], guami := .null })
#guard conforms (mkHandoverRequestAcknowledge 1 1 one one [])
-- further IEs are placed where the ASN.1 lists them
#guard conforms (mkHandoverRequest 1
  { handoverType := 0, cause, ambr := .null, ueSecCap := .null, secContext := .null,
    sessions := [(1, sst1, [0])], allowedNssai := .null, container := [], guami := .null,
    extra := [Mobility.ie 36 .ignore .null, Mobility.ie 108 .ignore .null] })
#guard conforms (mkPathSwitchRequestAcknowledge 1 1 .null .null one one
  [Mobility.ie 119 .reject .null, Mobility.ie 41 .reject .null])
-- the status containers are `SEQUENCE`s
#guard conforms (mkUplinkRANStatusTransfer 1 1 .null)
#guard conforms (mkUplinkRANEarlyStatusTransfer 1 1 .null)
#guard conforms (mkDownlinkRANStatusTransfer 1 1 .null)
#guard conforms (mkDownlinkRANEarlyStatusTransfer 1 1 .null)
#guard conforms (mkHandoverFailure 1 cause (some []))
#guard conforms (mkHandoverNotify 1 1 .null true)
#guard conforms (mkPathSwitchRequest 1 1 .null .null one one)
#guard conforms (mkPathSwitchRequestAcknowledge 1 1 .null .null one one)
#guard conforms (mkPathSwitchRequestFailure 1 1 one)

/-! ## PDU session management -/

def hdr : Hdr := ⟨1, 1⟩
def psItems : List PduSession.Item := [{ id := 1, transfer := [0], snssai := some sst1 }]

#guard conforms (SetupReq.toMsg ⟨hdr, some 1, some [0], psItems, some .null, some .null⟩)
#guard conforms (PduSession.setupResMsg ⟨hdr, psItems, psItems, some .null⟩)
#guard conforms (PduSession.modResMsg ⟨hdr, psItems, psItems, some .null⟩)
#guard conforms (PduSession.modCfmMsg ⟨hdr, psItems, psItems, none⟩)
#guard conforms (RelCmd.toMsg ⟨hdr, some 1, some [0], psItems⟩)
#guard conforms (PduSession.relResMsg ⟨hdr, psItems, [], some .null⟩)
-- the S-NSSAI of a modify item is an extension, so it is left out here
#guard conforms (ModReq.toMsg ⟨hdr, some 1, psItems.map ({ · with snssai := none })⟩)
#guard conforms (Notify.toMsg ⟨hdr, psItems, psItems, some .null⟩)
#guard conforms (ModInd.toMsg ⟨hdr, psItems, some .null⟩)

/-! ## Interface management and NAS transport -/

#guard conforms (Iface.Gnb.initialUeMsg 1
  { nas := .null, uli := .null, rrcCause := 0, tmsi := some .null, guami := some .null,
    guamiType := some .null, requestedNssai := some .null })
#guard conforms (Iface.Gnb.setupReqMsg
  { ranNodeId := .null, name := some [97], tacs := [1], plmns := [1], retain := true })
#guard conforms (Iface.Gnb.ranCfgUpdateMsg
  { name := some [97], tacs := some [1], plmns := [1], defaultPagingDrx := some 0,
    ranNodeId := some .null, tnlToRemove := some .null })
#guard conforms (Iface.Gnb.amfUpdateFailureMsg cause (some 0))
#guard conforms (Iface.Amf.pagingMsg .null [⟨1, 100⟩] [])
-- an IE given by the environment goes to its place in the object set
#guard conforms (Iface.Amf.pagingMsg .null [⟨1, 100⟩] [⟨50, .ignore, .null⟩, ⟨52, .ignore, .null⟩])
#guard conforms (Iface.Amf.setupFailureMsg cause (some 0))
#guard conforms (Iface.Amf.ranUpdateFailureMsg cause (some 0))
#guard conforms (Iface.Amf.rerouteMsg 1 (some 1) .null .null (some [⟨1, none⟩]) (some [⟨1, none⟩]) (some .null))
#guard conforms (Iface.resetMsg cause .all)
#guard conforms (Iface.resetAckMsg true (.part [(some 1, some 1)]))
-- only empty psItems, which the AMF omits: the acknowledgement then has no list
#guard conforms (Iface.resetAckMsg false (.part [(none, none)]))
#guard (Iface.EiContent.toMsg
  { ids := some (1, 1), cause := some cause, diag := some {}, tmsi := some .null }).any conforms

/-! ## What the NG Setup machines answer -/

/-- What the AMF sends when it receives `m`. -/
def amfSends (cfg : Iface.AmfCfg) (m : NgMsg) : List NgMsg :=
  (Iface.Amf.onSetupRequest cfg {} m).2.filterMap Sum.getLeft?

def amfCfg : Iface.AmfCfg :=
  { plmns := [1], name := [65], plmnSupport := [1], servedGuamis := [⟨1, 1, 1, 1⟩] }
-- A gNB (alternative 0 of GlobalRANNodeID). -/
def setupReq : Iface.SetupReq := { ranNodeId := .choice 0 .null, tacs := [1], plmns := [1] }

-- accepted and rejected (unknown PLMN) NG Setup
#guard (amfSends amfCfg (Iface.Gnb.setupReqMsg setupReq)).map (·.kind) = [.successful]
#guard (amfSends amfCfg (Iface.Gnb.setupReqMsg setupReq)).all conforms
#guard (amfSends { amfCfg with plmns := [2] } (Iface.Gnb.setupReqMsg setupReq)).map (·.kind) =
  [.unsuccessful]
#guard (amfSends { amfCfg with plmns := [2] } (Iface.Gnb.setupReqMsg setupReq)).all conforms
#guard conforms (Iface.Amf.amfCfgUpdateMsg { name := some [65], plmnSupport := some [1] })

/-! ## The order lists that the builders use are those of the schema -/

def ids (name : String) : List Nat := (ieSet name).map (·.1)

#guard ids "InitialUEMessage" = Iface.Gnb.initialUeOrder
#guard ids "NGSetupRequest" = Iface.Gnb.setupRequestOrder
#guard ids "RANConfigurationUpdate" = Iface.Gnb.ranCfgUpdateOrder
#guard ids "Paging" = Iface.Amf.pagingOrder
#guard ids "DownlinkNASTransport" = Iface.Amf.downlinkNasOrder
#guard ids "AMFConfigurationUpdate" = Iface.Amf.amfCfgUpdateOrder

/-! ## The message shapes of the other procedures are the object sets of the schema -/

/-- The shape that `TS38413.Misc` gives to a message, as rows of an object set. -/
def shapeRows (ep : EP) (k : MsgKind) : List (Nat × Nat × Nat) :=
  (Misc.ieShape ep k).map fun x =>
    (x.1,
     match x.2.1 with | .reject => 0 | .ignore => 1 | .notify => 2,
     match x.2.2 with | .mandatory => 0 | .optional => 1 | .conditional => 2)

def shapeAgrees (ep : EP) (k : MsgKind) : Bool :=
  (Misc.ieShape ep k).isEmpty || shapeRows ep k == (objectSet { ep, kind := k }).2

#guard EP.all.all fun ep =>
  [MsgKind.initiating, .successful, .unsuccessful].all (shapeAgrees ep)

end InteropCheck
