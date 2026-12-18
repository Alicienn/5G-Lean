/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.PduSession.Types

/-!
# PDU session management procedures (TS 38.413 clause 8.2): message views

Typed views `NgMsg → Option View` of the ten messages of clause 8.2 and builders
for the messages the machines send. The shape of the abstract values
(`ASN1.Val`, output of the generic PER decoder) that the views rely on:

* a PDU session list IE (`PDUSessionResource…List…`) is `.seqOf items`;
* an item is `.seq root ext` where `root` lists the fields in ASN.1 order, an
  absent OPTIONAL field being `none`:
  * setup request item: `[PDUSessionID, NAS-PDU?, S-NSSAI, transfer, iE-Extensions?]`,
  * modify request item: `[PDUSessionID, NAS-PDU?, transfer, iE-Extensions?]`
    (the S-NSSAI of the Modify Request item is the extension IE `id-S-NSSAI` (148)
    of the `iE-Extensions` container, a `.seqOf` of `.seq [some (.int id),
    some (.enum crit), some value]`; other extension IEs are ignored),
  * every other item: `[PDUSessionID, transfer, iE-Extensions?]`;
* `PDUSessionID` is `.int`, the transfer and the NAS-PDU are `.octets`;
* a `Cause` is `.choice g (.enum v)` with `g` 0..4 for radioNetwork,
  transport, nas, protocol, misc.

A message whose mandatory IEs are missing or ill-shaped has no view; the
machines then report it (the error handling itself is clause 10, module
`Criticality`).
-/

namespace FiveGLean.TS38413.PduSession

open FiveGLean.ASN1

/-- Which item layout to read. -/
inductive ItemKind where
  | setupReq | modReq | plain
  deriving DecidableEq, Repr, Inhabited

/-- A PDU session item of a list IE. -/
structure Item where
  id : PsId
  nas : Option Octets := none
  /-- S-NSSAI (setup request) or the S-NSSAI extension IE (modify request). -/
  snssai : Option Val := none
  transfer : Octets
  deriving Repr, Inhabited, BEq

/-- `ProtocolIE-ID` of the S-NSSAI extension IE of the modify request item. -/
def idSnssaiExt : Int := 148

/-- The S-NSSAI among the extension IEs of an `iE-Extensions` container. -/
def snssaiOfExt : Option Val → Option Val
  | some (.seqOf es) => es.findSome? fun
      | .seq [some (.int i), some _, some x] _ => if i == idSnssaiExt then some x else none
      | _ => none
  | _ => none

/-- The `iE-Extensions` container carrying an S-NSSAI (criticality `reject`). -/
def snssaiExtVal (s : Option Val) : Option Val :=
  s.map fun x => .seqOf [.seq [some (.int idSnssaiExt), some (.enum 0), some x] []]

/-- Value of an item. -/
def Item.toVal (k : ItemKind) (i : Item) : Val :=
  let nas := i.nas.map Val.octets
  match k with
  | .setupReq => .seq [some (.int i.id), nas, some (i.snssai.getD .null), some (.octets i.transfer), none] []
  | .modReq => .seq [some (.int i.id), nas, some (.octets i.transfer), snssaiExtVal i.snssai] []
  | .plain => .seq [some (.int i.id), some (.octets i.transfer), none] []

def Item.ofVal (k : ItemKind) : Val → Option Item
  | .seq root _ =>
    match k, root with
    | .setupReq, [some (.int id), nas, some s, some (.octets t), _] =>
      some ⟨id.toNat, nas.bind fun | .octets o => some o | _ => none, some s, t⟩
    | .modReq, [some (.int id), nas, some (.octets t), ext] =>
      some ⟨id.toNat, nas.bind (fun | .octets o => some o | _ => none), snssaiOfExt ext, t⟩
    | .plain, [some (.int id), some (.octets t), _] => some ⟨id.toNat, none, none, t⟩
    | _, _ => none
  | _ => none

def itemsToVal (k : ItemKind) (is : List Item) : Val := .seqOf (is.map (Item.toVal k))

def itemsOfVal (k : ItemKind) : Val → Option (List Item)
  | .seqOf vs => vs.mapM (Item.ofVal k)
  | _ => none

/-- `Cause` as an abstract value. -/
def causeToVal : Cause → Val
  | .radioNetwork v => .choice 0 (.enum v)
  | .transport v => .choice 1 (.enum v)
  | .nas v => .choice 2 (.enum v)
  | .protocol c => .choice 3 (.enum (match c with
      | .transferSyntaxError => 0 | .abstractSyntaxErrorReject => 1
      | .abstractSyntaxErrorIgnoreAndNotify => 2 | .messageNotCompatibleWithReceiverState => 3
      | .semanticError => 4 | .abstractSyntaxErrorFalselyConstructedMessage => 5
      | .unspecified => 6))
  | .misc v => .choice 4 (.enum v)

/-- Smart constructor of a top-level IE. -/
def mkIe (id : Nat) (c : Criticality) (v : Val) : NgIE := ⟨id, c, v⟩

/-- A read-only view of the IEs common to the messages: the UE NGAP IDs are
mandatory in all ten messages. -/
structure Hdr where
  amf : Nat
  ran : Nat
  deriving DecidableEq, Repr, Inhabited, BEq

def hdrOf (m : NgMsg) : Option Hdr :=
  match m.amfUeId, m.ranUeId with
  | some a, some r => some ⟨a, r⟩
  | _, _ => none

def listOf (m : NgMsg) (id : Nat) (k : ItemKind) : Option (List Item) :=
  (m.find? id).bind (itemsOfVal k)

def pagingOf (m : NgMsg) : Option Nat :=
  (m.find? idRanPagingPriority).bind fun | .int i => some i.toNat | _ => none

def nasOf (m : NgMsg) : Option Octets :=
  (m.find? idNasPdu).bind fun | .octets o => some o | _ => none

/-- PDU SESSION RESOURCE SETUP REQUEST. -/
structure SetupReq where
  hdr : Hdr
  paging : Option Nat
  nas : Option Octets
  items : List Item
  ueAmbr : Option Val
  sliceAmbr : Option Val

def SetupReq.ofMsg (m : NgMsg) : Option SetupReq := do
  guard (m.ep == .pduSessionResourceSetup && m.kind == .initiating)
  let h ← hdrOf m
  let is ← listOf m idSetupListSUReq .setupReq
  some ⟨h, pagingOf m, nasOf m, is, m.find? idUeAggregateMaximumBitRate,
    m.find? idUeSliceMaximumBitRateList⟩

def SetupReq.toMsg (r : SetupReq) : NgMsg :=
  { ep := .pduSessionResourceSetup, kind := .initiating, amfUeId := some r.hdr.amf,
    ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .reject (.int r.hdr.amf), mkIe idRanUeNgapId .reject (.int r.hdr.ran)]
      ++ (r.paging.map fun p => mkIe idRanPagingPriority .ignore (.int p)).toList
      ++ (r.nas.map fun n => mkIe idNasPdu .reject (.octets n)).toList
      ++ [mkIe idSetupListSUReq .reject (itemsToVal .setupReq r.items)]
      ++ (r.ueAmbr.map fun v => mkIe idUeAggregateMaximumBitRate .ignore v).toList
      ++ (r.sliceAmbr.map fun v => mkIe idUeSliceMaximumBitRateList .ignore v).toList }

/-- A response message (Setup, Modify): the two lists, the location and no
other IE. `ok` and `failed` are the identifiers of the successful and failed lists. -/
structure Resp where
  hdr : Hdr
  ok : List Item
  failed : List Item
  uli : Option Val
  deriving Inhabited

def Resp.ofMsg (ep : EP) (okId failId : Nat) (m : NgMsg) : Option Resp := do
  guard (m.ep == ep && m.kind == .successful)
  let h ← hdrOf m
  let ok ← match m.find? okId with
    | none => some [] | some v => itemsOfVal .plain v
  let bad ← match m.find? failId with
    | none => some [] | some v => itemsOfVal .plain v
  some ⟨h, ok, bad, m.find? idUserLocationInformation⟩

def Resp.toMsg (ep : EP) (okId failId : Nat) (r : Resp) : NgMsg :=
  { ep := ep, kind := .successful, amfUeId := some r.hdr.amf, ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .ignore (.int r.hdr.amf), mkIe idRanUeNgapId .ignore (.int r.hdr.ran)]
      ++ (if r.ok.isEmpty then [] else [mkIe okId .ignore (itemsToVal .plain r.ok)])
      ++ (if r.failed.isEmpty then [] else [mkIe failId .ignore (itemsToVal .plain r.failed)])
      ++ (r.uli.map fun v => mkIe idUserLocationInformation .ignore v).toList }

def setupResOfMsg := Resp.ofMsg .pduSessionResourceSetup idSetupListSURes idFailedToSetupListSURes
def setupResMsg := Resp.toMsg .pduSessionResourceSetup idSetupListSURes idFailedToSetupListSURes
def modResOfMsg := Resp.ofMsg .pduSessionResourceModify idModifyListModRes idFailedToModifyListModRes
def modResMsg := Resp.toMsg .pduSessionResourceModify idModifyListModRes idFailedToModifyListModRes
def modCfmOfMsg := Resp.ofMsg .pduSessionResourceModifyIndication idModifyListModCfm idFailedToModifyListModCfm
def modCfmMsg := Resp.toMsg .pduSessionResourceModifyIndication idModifyListModCfm idFailedToModifyListModCfm

/-- PDU SESSION RESOURCE RELEASE COMMAND. -/
structure RelCmd where
  hdr : Hdr
  paging : Option Nat
  nas : Option Octets
  items : List Item

def RelCmd.ofMsg (m : NgMsg) : Option RelCmd := do
  guard (m.ep == .pduSessionResourceRelease && m.kind == .initiating)
  let h ← hdrOf m
  let is ← listOf m idToReleaseListRelCmd .plain
  some ⟨h, pagingOf m, nasOf m, is⟩

def RelCmd.toMsg (r : RelCmd) : NgMsg :=
  { ep := .pduSessionResourceRelease, kind := .initiating, amfUeId := some r.hdr.amf,
    ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .reject (.int r.hdr.amf), mkIe idRanUeNgapId .reject (.int r.hdr.ran)]
      ++ (r.paging.map fun p => mkIe idRanPagingPriority .ignore (.int p)).toList
      ++ (r.nas.map fun n => mkIe idNasPdu .ignore (.octets n)).toList
      ++ [mkIe idToReleaseListRelCmd .reject (itemsToVal .plain r.items)] }

/-- PDU SESSION RESOURCE RELEASE RESPONSE (the list is mandatory). -/
def relResOfMsg (m : NgMsg) : Option Resp := do
  guard (m.ep == .pduSessionResourceRelease && m.kind == .successful)
  let h ← hdrOf m
  let is ← listOf m idReleasedListRelRes .plain
  some ⟨h, is, [], m.find? idUserLocationInformation⟩

def relResMsg (r : Resp) : NgMsg :=
  { ep := .pduSessionResourceRelease, kind := .successful, amfUeId := some r.hdr.amf,
    ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .ignore (.int r.hdr.amf), mkIe idRanUeNgapId .ignore (.int r.hdr.ran),
      mkIe idReleasedListRelRes .ignore (itemsToVal .plain r.ok)]
      ++ (r.uli.map fun v => mkIe idUserLocationInformation .ignore v).toList }

/-- PDU SESSION RESOURCE MODIFY REQUEST. -/
structure ModReq where
  hdr : Hdr
  paging : Option Nat
  items : List Item

def ModReq.ofMsg (m : NgMsg) : Option ModReq := do
  guard (m.ep == .pduSessionResourceModify && m.kind == .initiating)
  let h ← hdrOf m
  let is ← listOf m idModifyListModReq .modReq
  some ⟨h, pagingOf m, is⟩

def ModReq.toMsg (r : ModReq) : NgMsg :=
  { ep := .pduSessionResourceModify, kind := .initiating, amfUeId := some r.hdr.amf,
    ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .reject (.int r.hdr.amf), mkIe idRanUeNgapId .reject (.int r.hdr.ran)]
      ++ (r.paging.map fun p => mkIe idRanPagingPriority .ignore (.int p)).toList
      ++ [mkIe idModifyListModReq .reject (itemsToVal .modReq r.items)] }

/-- PDU SESSION RESOURCE NOTIFY: the notify list, the released list, the location. -/
structure Notify where
  hdr : Hdr
  notify : List Item
  released : List Item
  uli : Option Val

def Notify.ofMsg (m : NgMsg) : Option Notify := do
  guard (m.ep == .pduSessionResourceNotify && m.kind == .initiating)
  let h ← hdrOf m
  let n ← match m.find? idNotifyList with | none => some [] | some v => itemsOfVal .plain v
  let r ← match m.find? idReleasedListNot with | none => some [] | some v => itemsOfVal .plain v
  some ⟨h, n, r, m.find? idUserLocationInformation⟩

def Notify.toMsg (r : Notify) : NgMsg :=
  { ep := .pduSessionResourceNotify, kind := .initiating, amfUeId := some r.hdr.amf,
    ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .reject (.int r.hdr.amf), mkIe idRanUeNgapId .reject (.int r.hdr.ran)]
      ++ (if r.notify.isEmpty then [] else [mkIe idNotifyList .reject (itemsToVal .plain r.notify)])
      ++ (if r.released.isEmpty then [] else
          [mkIe idReleasedListNot .ignore (itemsToVal .plain r.released)])
      ++ (r.uli.map fun v => mkIe idUserLocationInformation .ignore v).toList }

/-- PDU SESSION RESOURCE MODIFY INDICATION. -/
structure ModInd where
  hdr : Hdr
  items : List Item
  uli : Option Val

def ModInd.ofMsg (m : NgMsg) : Option ModInd := do
  guard (m.ep == .pduSessionResourceModifyIndication && m.kind == .initiating)
  let h ← hdrOf m
  let is ← listOf m idModifyListModInd .plain
  some ⟨h, is, m.find? idUserLocationInformation⟩

def ModInd.toMsg (r : ModInd) : NgMsg :=
  { ep := .pduSessionResourceModifyIndication, kind := .initiating, amfUeId := some r.hdr.amf,
    ranUeId := some r.hdr.ran,
    ies := [mkIe idAmfUeNgapId .reject (.int r.hdr.amf), mkIe idRanUeNgapId .reject (.int r.hdr.ran),
      mkIe idModifyListModInd .reject (itemsToVal .plain r.items)]
      ++ (r.uli.map fun v => mkIe idUserLocationInformation .ignore v).toList }

end FiveGLean.TS38413.PduSession
