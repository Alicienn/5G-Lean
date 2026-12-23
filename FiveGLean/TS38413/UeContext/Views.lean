/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.Message
import FiveGLean.TS38413.UeContext.Ids

/-!
# Typed views of the NGAP messages of clause 8.3

The behaviour of the procedures of clause 8.3 depends on a few fields of the
messages. This module reads them from the abstract values (`ASN1.Val`) that the
generic PER decoder produces, and builds the messages that the machines send.

Shape of `ASN1.Val` relied upon (see `FiveGLean/ASN1/Schema.lean`):

* an IE of a message is an `NgIE` with its identifier, criticality and `Val`;
  the two UE NGAP IDs are carried by `NgMsg.amfUeId` / `NgMsg.ranUeId`, not in
  `NgMsg.ies`;
* a `SEQUENCE` is `Val.seq root ext`; the optional `iE-Extensions` container, when
  the type has one, is the last root component and holds
  `Val.seqOf` of `Val.seq [some (int id), some (enum crit), some (open bytes)]`;
* `Cause` is `Val.choice g (Val.enum v)` with `g` the group
  (0 radioNetwork, 1 transport, 2 nas, 3 protocol, 4 misc);
* `UE-NGAP-IDs` is `choice 0 (seq [int amf, int ran])` or `choice 1 (int amf)`;
* a list of PDU session items is a `Val.seqOf` of `Val.seq` whose first root
  component is the `PDUSessionID` (`Val.int`);
* `ENUMERATED` values are `Val.enum` with the index of X.691 clause 14;
* `S-NSSAI` is a `Val.seq`; two S-NSSAIs are equal when their `Val`s are equal;
* the content of open types (for example `MDT-Configuration` inside the
  extension container of `TraceActivation`) is raw bytes and is not decoded
  here; the node-specific decoders of these are the parameters of `OpenViews`
  in `Machine.lean`.
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec

/-! ## Reading values -/

/-- The root component `i` of a `SEQUENCE` value, when present. -/
def _root_.FiveGLean.ASN1.Val.rootAt? : Val → Nat → Option Val
  | .seq root _, i => (root[i]?).getD none
  | _, _ => none

/-- The value of the extension IE `id` in the `iE-Extensions` container of a
`SEQUENCE` (the last root component), as the open type content. -/
def _root_.FiveGLean.ASN1.Val.extFind? (v : Val) (id : Nat) : Option Val :=
  match v with
  | .seq root _ =>
    match root.getLast? with
    | some (some (.seqOf items)) =>
      items.findSome? fun it =>
        match it with
        | .seq (some (.int i) :: _ :: some x :: _) _ => if i = (id : Int) then some x else none
        | _ => none
    | _ => none
  | _ => none

/-- Whether an enumerated value, or one of the enumerated root components or extension IEs
of a `SEQUENCE` of enumerations, is the second value of its enumeration (for the
authorisation IEs, `not-authorized`). A root component that is a list is the extension
container `iE-Extensions`: each of its items is `(id, criticality, extensionValue)` and
only the value is read. -/
partial def _root_.FiveGLean.ASN1.Val.anyEnum1 : Val → Bool
  | .enum 1 => true
  | .seq root _ => root.any fun o => match o with
    | some (.seqOf items) => items.any fun it => match it with
      | .seq (_ :: _ :: some x :: _) _ => x.anyEnum1
      | _ => false
    | some v => v.anyEnum1
    | none => false
  | _ => false

/-! ## Keys: where an information element lives in a message -/

/-- A position inside an IE that is itself a `SEQUENCE`. -/
inductive SubKey where
  /-- A root component. -/
  | root (idx : Nat)
  /-- An extension IE of the `iE-Extensions` container, by `ProtocolExtensionID`. -/
  | ext (id : Nat)
  deriving DecidableEq, Repr

/-- The identity of a piece of information held about a UE or received in a
message: a top-level IE, a component of a top-level IE, or node-internal
information. -/
inductive Key where
  | top (id : Nat)
  | sub (parent : Nat) (s : SubKey)
  /-- Information produced by the node itself (not received from the AMF). -/
  | node (name : String)
  deriving DecidableEq, Repr

/-- The value at a key. -/
def Key.find? (m : NgMsg) : Key → Option Val
  | .top id => m.find? id
  | .sub p (.root i) => (m.find? p).bind fun v => v.rootAt? i
  | .sub p (.ext i) => (m.find? p).bind fun v => v.extFind? i
  | .node _ => none

/-- The information held about a UE: the last value received for each key. -/
abbrev Store := List (Key × Val)

namespace Store

/-- Store `v` at `k`, replacing a previous value. -/
def put (s : Store) (k : Key) (v : Val) : Store := (k, v) :: s.filter (fun p => decide (p.1 ≠ k))

/-- The held value at `k`. -/
def get? (s : Store) (k : Key) : Option Val := (s.find? (fun p => decide (p.1 = k))).map (·.2)

/-- Forget `k`. -/
def drop (s : Store) (k : Key) : Store := s.filter (fun p => decide (p.1 ≠ k))

@[simp] theorem get?_put (s : Store) (k : Key) (v : Val) : (s.put k v).get? k = some v := by
  simp [put, get?]

theorem find_filter (l : Store) (k k' : Key) (h : k' ≠ k) :
    (l.filter (fun p => decide (p.1 ≠ k))).find? (fun p => decide (p.1 = k')) =
      l.find? (fun p => decide (p.1 = k')) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = k
    · have hx' : ¬ x.1 = k' := fun e => h (e.symm.trans hx)
      have h1 : decide (x.1 ≠ k) = false := by simp [hx]
      have h2 : decide (x.1 = k') = false := by simp [hx']
      rw [List.filter_cons, h1, ite_eq_right (by simp), List.find?_cons, h2]
      simpa using ih
    · have h1 : decide (x.1 ≠ k) = true := by simp [hx]
      rw [List.filter_cons, h1, ite_eq_left rfl, List.find?_cons, List.find?_cons]
      cases hq : decide (x.1 = k')
      · simp only; exact ih
      · simp

theorem get?_put_ne (s : Store) (k k' : Key) (v : Val) (h : k' ≠ k) :
    (s.put k v).get? k' = s.get? k' := by
  have hk : ¬ k = k' := fun e => h e.symm
  have h1 : decide (k = k') = false := by simp [hk]
  unfold put get?
  rw [List.find?_cons]
  simp only [h1]
  rw [find_filter s k k' h]

@[simp] theorem get?_drop (s : Store) (k : Key) : (s.drop k).get? k = none := by
  simp [drop, get?, List.find?_eq_none]

end Store

/-! ## Causes and identifiers -/

/-- Read a `Cause` IE value. -/
def _root_.FiveGLean.ASN1.Val.toCause? : Val → Option Cause
  | .choice 0 (.enum v) => some (.radioNetwork v)
  | .choice 1 (.enum v) => some (.transport v)
  | .choice 2 (.enum v) => some (.nas v)
  | .choice 3 (.enum v) => (CauseProtocol.ofIdx? v).map .protocol
  | .choice 4 (.enum v) => some (.misc v)
  | _ => none

/-- Radio network cause "user-inactivity" (index 20 of `CauseRadioNetwork`). -/
def causeUserInactivity : Cause := .radioNetwork 20
/-- Radio network cause "tngrelocoverall-expiry" (index 9). -/
def causeNgRelocOverallExpiry : Cause := .radioNetwork 9
/-- Radio network cause "txnrelocoverall-expiry" (index 1). -/
def causeXnRelocOverallExpiry : Cause := .radioNetwork 1
/-- Radio network cause "redirection" (index 41). -/
def causeRedirection : Cause := .radioNetwork 41
/-- Radio network cause "encryption-and-or-integrity-protection-algorithms-not-supported"
(index 30). -/
def causeAlgorithmsNotSupported : Cause := .radioNetwork 30

#guard causeUserInactivity == .radioNetwork 20
#guard Cause.toVal (.protocol .semanticError) == .choice 3 (.enum 4)
#guard (Cause.toVal (.radioNetwork 9)).toCause? == some (.radioNetwork 9)

/-- The identifiers of a `UE-NGAP-IDs` IE. -/
inductive UeIds where
  | pair (amf ran : Nat)
  | amfOnly (amf : Nat)
  deriving DecidableEq, Repr, BEq

/-- The `UE-NGAP-IDs` IE value. -/
def UeIds.toVal : UeIds → Val
  | .pair a r => .choice 0 (.seq [some (.int a), some (.int r), none] [])
  | .amfOnly a => .choice 1 (.int a)

/-- Read a `UE-NGAP-IDs` IE value. -/
def _root_.FiveGLean.ASN1.Val.toUeIds? : Val → Option UeIds
  | .choice 0 (.seq (some (.int a) :: some (.int r) :: _) _) =>
    if 0 ≤ a ∧ 0 ≤ r then some (.pair a.toNat r.toNat) else none
  | .choice 1 (.int a) => if 0 ≤ a then some (.amfOnly a.toNat) else none
  | _ => none

/-! ## Lists of PDU sessions and slices -/

/-- The PDU session identifiers of a list of PDU session items. -/
def pduIds : Val → List Nat
  | .seqOf items => items.filterMap fun it =>
      match it with
      | .seq (some (.int i) :: _) _ => if 0 ≤ i then some i.toNat else none
      | _ => none
  | _ => []

/-- The PDU session identifiers of a list of PDU session items with their
transfer octets. -/
def pduTransfers : Val → List (Nat × List UInt8)
  | .seqOf items => items.filterMap fun it =>
      match it with
      | .seq (some (.int i) :: some (.octets t) :: _) _ => if 0 ≤ i then some (i.toNat, t) else none
      | _ => none
  | _ => []

/-- A PDU session item: identifier and an opaque transfer (an open type that the
procedure only relays). -/
def pduItem (id : Nat) (transfer : List UInt8) : Val :=
  .seq [some (.int id), some (.octets transfer), none] []

/-- A PDU session item with a cause (failed to resume items). -/
def pduCauseItem (id : Nat) (c : Cause) : Val :=
  .seq [some (.int id), some c.toVal, none] []

/-- A list of PDU session items with a cause. -/
def pduCauseList (l : List (Nat × Cause)) : Val :=
  .seqOf (l.map fun p => pduCauseItem p.1 p.2)

/-- A list of PDU session items. -/
def pduList (l : List (Nat × List UInt8)) : Val :=
  .seqOf (l.map fun p => pduItem p.1 p.2)

/-- A list of PDU session items that hold only the identifier (UE CONTEXT RELEASE REQUEST
and MT COMMUNICATION HANDLING REQUEST). -/
def pduIdList (l : List Nat) : Val :=
  .seqOf (l.map fun (i : Nat) => .seq [some (.int i), none] [])

/-- The S-NSSAIs of an `Allowed-NSSAI` or `Partially-Allowed-NSSAI` value
(both are `SEQUENCE OF` an item whose first root component is the S-NSSAI). -/
def nssaiOf : Val → List Val
  | .seqOf items => items.filterMap fun it => it.rootAt? 0
  | _ => []

/-- The maximum number of S-NSSAIs of the Allowed NSSAI and Partially Allowed
NSSAI together (clauses 8.3.1.4, 8.3.6.3, 8.3.10.3). -/
def maxAllowedNssai : Nat := 8

/-- The Partially Allowed NSSAI is inconsistent with the Allowed NSSAI: more
than eight S-NSSAIs in total, or an S-NSSAI in both. -/
def partialNssaiInvalid (allowed part : Val) : Bool :=
  let a := nssaiOf allowed
  let p := nssaiOf part
  decide (a.length + p.length > maxAllowedNssai) || p.any fun s => a.contains s

/-! ## Enumerations -/

/-- `RRCState` IE (clause 9.3.1.92). -/
inductive RrcState where
  | inactive
  | connected
  deriving DecidableEq, Repr, BEq, Inhabited

def RrcState.toVal : RrcState → Val
  | .inactive => .enum 0
  | .connected => .enum 1

def _root_.FiveGLean.ASN1.Val.toRrcState? : Val → Option RrcState
  | .enum 0 => some .inactive
  | .enum 1 => some .connected
  | _ => none

/-- `RRC Inactive Transition Report Request` IE. -/
inductive ReportReq where
  | subsequent
  | single
  | cancel
  deriving DecidableEq, Repr, BEq, Inhabited

def _root_.FiveGLean.ASN1.Val.toReportReq? : Val → Option ReportReq
  | .enum 0 => some .subsequent
  | .enum 1 => some .single
  | .enum 2 => some .cancel
  | _ => none

/-- `Enhanced Coverage Restriction` IE: the single value is "restricted". -/
def _root_.FiveGLean.ASN1.Val.isRestricted : Val → Bool
  | .enum 0 => true
  | _ => false

/-- `5GC Action` IE: choice of `HLComActivate` or `HLComDeactivate`. -/
inductive FiveGAction where
  | activate
  | deactivate
  deriving DecidableEq, Repr, BEq, Inhabited

/-- The choice value; `payload` is the `NR Paging Long eDRX Information for RRC
INACTIVE` of "HLCom Activate" or the `UE Reachability Indication` of "HLCom
Deactivate". -/
def FiveGAction.toVal (payload : Val := .null) : FiveGAction → Val
  | .activate => .choice 0 payload
  | .deactivate => .choice 1 payload

/-- The payload of the choice: for "HLCom Activate", the NR Paging Long eDRX
Information for RRC INACTIVE. -/
def _root_.FiveGLean.ASN1.Val.activatePayload? : Val → Option Val
  | .choice 0 v => some v
  | _ => none

def _root_.FiveGLean.ASN1.Val.toFiveGAction? : Val → Option FiveGAction
  | .choice 0 _ => some .activate
  | .choice 1 _ => some .deactivate
  | _ => none

/-! ## UE security capabilities (clauses 8.3.1.2 and 8.3.1.4) -/

/-- The algorithm identifiers (1 for 128-xEA1 / 128-xIA1, ...) whose bit is set
in a capability bit string (first bit = identifier 1). The null algorithm 0 is
mandatory in every UE and does not appear in the bit string. -/
def algsOf : Val → List Nat
  | .bits bs => (bs.zipIdx.filterMap fun p => if p.1 then some (p.2 + 1) else none)
  | _ => []

/-- Whether some configured allowed algorithm is supported by the UE (its
capability bits plus the mandatory null algorithm 0). -/
def algMatch (allowed : List Nat) (caps : Val) : Bool :=
  allowed.any fun a => a == 0 || (algsOf caps).contains a

/-- The capability fields of the `UE Security Capabilities` IE:
`(nrEnc, nrInt, eutraEnc, eutraInt)`. -/
def _root_.FiveGLean.ASN1.Val.secCaps? : Val → Option (Val × Val × Val × Val)
  | .seq (some a :: some b :: some c :: some d :: _) _ => some (a, b, c, d)
  | _ => none

/-! ## Messages -/

/-- An IE with its criticality. -/
def ie (id : Nat) (c : Criticality) (v : Val) : NgIE := ⟨id, c, v⟩

/-- A message. -/
def mkMsg (ep : EP) (kind : MsgKind) (amf ran : Option Nat) (ies : List NgIE) : NgMsg :=
  { ep, kind, amfUeId := amf, ranUeId := ran, ies }

/-- Optional IE helper: the IE when the value is present. -/
def optIe (id : Nat) (c : Criticality) (v : Option Val) : List NgIE :=
  match v with
  | some x => [ie id c x]
  | none => []

/-- INITIAL CONTEXT SETUP RESPONSE (clause 9.2.2.2): the lists of PDU session
resources that were set up and failed to be set up. -/
def icsResponse (amf ran : Nat) (setup failed : List (Nat × List UInt8)) : NgMsg :=
  mkMsg .initialContextSetup .successful (some amf) (some ran)
    ((if setup.isEmpty then [] else [ie idPDUSessionResourceSetupListCxtRes .ignore (pduList setup)]) ++
     (if failed.isEmpty then []
      else [ie idPDUSessionResourceFailedToSetupListCxtRes .ignore (pduList failed)]))

/-- INITIAL CONTEXT SETUP FAILURE (clause 9.2.2.3). -/
def icsFailure (amf ran : Nat) (failed : List (Nat × List UInt8)) (c : Cause) : NgMsg :=
  mkMsg .initialContextSetup .unsuccessful (some amf) (some ran)
    ((if failed.isEmpty then []
      else [ie idPDUSessionResourceFailedToSetupListCxtFail .ignore (pduList failed)]) ++
     [ie idCause .ignore c.toVal])

/-- UE CONTEXT RELEASE REQUEST (clause 9.2.2.4). -/
def releaseRequest (amf ran : Nat) (pdus : List (Nat × List UInt8)) (c : Cause) (gw : Bool) :
    NgMsg :=
  mkMsg .ueContextReleaseRequest .initiating (some amf) (some ran)
    ((if pdus.isEmpty then []
      else [ie idPDUSessionResourceListCxtRelReq .reject (pduIdList (pdus.map (·.1)))]) ++
     [ie idCause .ignore c.toVal] ++
     (if gw then [ie idGWContextReleaseIndication .reject (.enum 0)] else []))

/-- UE CONTEXT RELEASE COMMAND (clause 9.2.2.5). -/
def releaseCommand (ids : UeIds) (c : Cause) : NgMsg :=
  match ids with
  | .pair a r =>
    mkMsg .ueContextRelease .initiating (some a) (some r)
      [ie idUENGAPIDs .reject ids.toVal, ie idCause .ignore c.toVal]
  | .amfOnly a =>
    mkMsg .ueContextRelease .initiating (some a) none
      [ie idUENGAPIDs .reject ids.toVal, ie idCause .ignore c.toVal]

/-- UE CONTEXT RELEASE COMPLETE (clause 9.2.2.6) with its optional IEs. -/
def releaseComplete (amf ran : Nat) (extra : List NgIE) : NgMsg :=
  mkMsg .ueContextRelease .successful (some amf) (some ran) extra

/-- UE CONTEXT MODIFICATION RESPONSE (clause 9.2.2.8). -/
def modResponse (amf ran : Nat) (rrc : Option RrcState) (uli : Option Val) : NgMsg :=
  mkMsg .ueContextModification .successful (some amf) (some ran)
    (optIe idRRCState .ignore (rrc.map RrcState.toVal) ++
     optIe idUserLocationInformation .ignore uli)

/-- UE CONTEXT MODIFICATION FAILURE (clause 9.2.2.9). -/
def modFailure (amf ran : Nat) (c : Cause) : NgMsg :=
  mkMsg .ueContextModification .unsuccessful (some amf) (some ran) [ie idCause .ignore c.toVal]

/-- RRC INACTIVE TRANSITION REPORT (clause 9.2.2.10). -/
def rrcReport (amf ran : Nat) (st : RrcState) (uli : Val) : NgMsg :=
  mkMsg .rrcInactiveTransitionReport .initiating (some amf) (some ran)
    [ie idRRCState .ignore st.toVal, ie idUserLocationInformation .ignore uli]

/-- UE RADIO CAPABILITY INFO INDICATION (clause 9.2.9.x): the radio capability
obtained from the UE and the radio capability for paging. -/
def radioCapInfoIndication (amf ran : Nat) (cap : Val) (forPaging : Option Val) : NgMsg :=
  mkMsg .ueRadioCapabilityInfoIndication .initiating (some amf) (some ran)
    ([ie idUERadioCapability .ignore cap] ++ optIe idUERadioCapabilityForPaging .ignore forPaging)

/-- RAN CP RELOCATION INDICATION (clause 9.2.2.14): sent by the NG-RAN node with
a RAN UE NGAP ID it has allocated. -/
def ranCpRelocation (ran : Nat) (stmsi cgi tai ulcp : Val) : NgMsg :=
  mkMsg .rancpRelocationIndication .initiating none (some ran)
    [ie idFiveGSTMSI .reject stmsi, ie idEUTRACGI .ignore cgi, ie idTAI .ignore tai,
     ie idULCPSecurityInformation .reject ulcp]

/-- RETRIEVE UE INFORMATION (clause 9.2.2.15), non-UE-associated. -/
def retrieveUeInfo (stmsi : Val) : NgMsg :=
  mkMsg .retrieveUEInformation .initiating none none [ie idFiveGSTMSI .reject stmsi]

/-- UE INFORMATION TRANSFER (clause 9.2.2.16), non-UE-associated; `extra` are the
optional IEs. -/
def ueInfoTransfer (stmsi : Val) (extra : List NgIE) : NgMsg :=
  mkMsg .ueInformationTransfer .initiating none none (ie idFiveGSTMSI .reject stmsi :: extra)

/-- UE CONTEXT SUSPEND REQUEST (clause 9.2.2.17); `extra` are the optional IEs. -/
def suspendRequest (amf ran : Nat) (extra : List NgIE) : NgMsg :=
  mkMsg .ueContextSuspend .initiating (some amf) (some ran) extra

/-- UE CONTEXT SUSPEND RESPONSE (clause 9.2.2.18). -/
def suspendResponse (amf ran : Nat) (sec : Option Val) : NgMsg :=
  mkMsg .ueContextSuspend .successful (some amf) (some ran) (optIe idSecurityContext .reject sec)

/-- UE CONTEXT SUSPEND FAILURE (clause 9.2.2.19). -/
def suspendFailure (amf ran : Nat) (c : Cause) : NgMsg :=
  mkMsg .ueContextSuspend .unsuccessful (some amf) (some ran) [ie idCause .ignore c.toVal]

/-- UE CONTEXT RESUME REQUEST (clause 9.2.2.20); `extra` are the IEs after the
mandatory RRC Resume Cause. -/
def resumeRequest (amf ran : Nat) (cause : Val) (extra : List NgIE) : NgMsg :=
  mkMsg .ueContextResume .initiating (some amf) (some ran)
    (ie idRRCResumeCause .ignore cause :: extra)

/-- UE CONTEXT RESUME RESPONSE (clause 9.2.2.21); `extra` are the optional IEs. -/
def resumeResponse (amf ran : Nat) (extra : List NgIE) : NgMsg :=
  mkMsg .ueContextResume .successful (some amf) (some ran) extra

/-- UE CONTEXT RESUME FAILURE (clause 9.2.2.22). -/
def resumeFailure (amf ran : Nat) (c : Cause) : NgMsg :=
  mkMsg .ueContextResume .unsuccessful (some amf) (some ran) [ie idCause .ignore c.toVal]

/-- MT COMMUNICATION HANDLING REQUEST (clause 9.2.2.23). -/
def mtRequest (amf ran : Nat) (act : FiveGAction) (pdus : List (Nat × List UInt8))
    (payload : Val := .null) : NgMsg :=
  mkMsg .mtCommunicationHandling .initiating (some amf) (some ran)
    [ie idFiveGCAction .reject (act.toVal payload), ie idPDUSessionListMTCommHReq .reject (pduIdList (pdus.map (·.1)))]

/-- MT COMMUNICATION HANDLING RESPONSE (clause 9.2.2.24). -/
def mtResponse (amf ran : Nat) : NgMsg :=
  mkMsg .mtCommunicationHandling .successful (some amf) (some ran) []

/-- MT COMMUNICATION HANDLING FAILURE (clause 9.2.2.25). -/
def mtFailure (amf ran : Nat) (c : Cause) : NgMsg :=
  mkMsg .mtCommunicationHandling .unsuccessful (some amf) (some ran) [ie idCause .ignore c.toVal]

/-- A UE-associated message sent by the AMF whose IEs are given by the
environment of the AMF. -/
def amfMsg (ep : EP) (kind : MsgKind) (amf ran : Nat) (ies : List NgIE) : NgMsg :=
  mkMsg ep kind (some amf) (some ran) ies

/-- RAN PAGING REQUEST (clause 9.2.2.26). -/
def ranPagingRequest (amf ran : Nat) (extra : List NgIE) : NgMsg :=
  mkMsg .ranPagingRequest .initiating (some amf) (some ran) extra


/-! ## Procedure and kind of the messages built here -/

@[simp] theorem releaseCommand_ep (ids : UeIds) (c : Cause) : (releaseCommand ids c).ep = .ueContextRelease := by cases ids <;> rfl
@[simp] theorem releaseCommand_kind (ids : UeIds) (c : Cause) : (releaseCommand ids c).kind = .initiating := by cases ids <;> rfl
@[simp] theorem releaseComplete_ep (amf ran : Nat) (extra : List NgIE) : (releaseComplete amf ran extra).ep = .ueContextRelease := rfl
@[simp] theorem releaseComplete_kind (amf ran : Nat) (extra : List NgIE) : (releaseComplete amf ran extra).kind = .successful := rfl
@[simp] theorem modResponse_ep (amf ran : Nat) (rrc : Option RrcState) (uli : Option Val) : (modResponse amf ran rrc uli).ep = .ueContextModification := rfl
@[simp] theorem modResponse_kind (amf ran : Nat) (rrc : Option RrcState) (uli : Option Val) : (modResponse amf ran rrc uli).kind = .successful := rfl
@[simp] theorem modFailure_ep (amf ran : Nat) (c : Cause) : (modFailure amf ran c).ep = .ueContextModification := rfl
@[simp] theorem modFailure_kind (amf ran : Nat) (c : Cause) : (modFailure amf ran c).kind = .unsuccessful := rfl
@[simp] theorem rrcReport_ep (amf ran : Nat) (st : RrcState) (uli : Val) : (rrcReport amf ran st uli).ep = .rrcInactiveTransitionReport := rfl
@[simp] theorem rrcReport_kind (amf ran : Nat) (st : RrcState) (uli : Val) : (rrcReport amf ran st uli).kind = .initiating := rfl
@[simp] theorem radioCapInfoIndication_ep (amf ran : Nat) (cap : Val) (forPaging : Option Val) : (radioCapInfoIndication amf ran cap forPaging).ep = .ueRadioCapabilityInfoIndication := rfl
@[simp] theorem radioCapInfoIndication_kind (amf ran : Nat) (cap : Val) (forPaging : Option Val) : (radioCapInfoIndication amf ran cap forPaging).kind = .initiating := rfl
@[simp] theorem ranCpRelocation_ep (ran : Nat) (stmsi cgi tai ulcp : Val) : (ranCpRelocation ran stmsi cgi tai ulcp).ep = .rancpRelocationIndication := rfl
@[simp] theorem ranCpRelocation_kind (ran : Nat) (stmsi cgi tai ulcp : Val) : (ranCpRelocation ran stmsi cgi tai ulcp).kind = .initiating := rfl
@[simp] theorem retrieveUeInfo_ep (stmsi : Val) : (retrieveUeInfo stmsi).ep = .retrieveUEInformation := rfl
@[simp] theorem retrieveUeInfo_kind (stmsi : Val) : (retrieveUeInfo stmsi).kind = .initiating := rfl
@[simp] theorem ueInfoTransfer_ep (stmsi : Val) (extra : List NgIE) : (ueInfoTransfer stmsi extra).ep = .ueInformationTransfer := rfl
@[simp] theorem ueInfoTransfer_kind (stmsi : Val) (extra : List NgIE) : (ueInfoTransfer stmsi extra).kind = .initiating := rfl
@[simp] theorem suspendRequest_ep (amf ran : Nat) (extra : List NgIE) : (suspendRequest amf ran extra).ep = .ueContextSuspend := rfl
@[simp] theorem suspendRequest_kind (amf ran : Nat) (extra : List NgIE) : (suspendRequest amf ran extra).kind = .initiating := rfl
@[simp] theorem suspendResponse_ep (amf ran : Nat) (sec : Option Val) : (suspendResponse amf ran sec).ep = .ueContextSuspend := rfl
@[simp] theorem suspendResponse_kind (amf ran : Nat) (sec : Option Val) : (suspendResponse amf ran sec).kind = .successful := rfl
@[simp] theorem suspendFailure_ep (amf ran : Nat) (c : Cause) : (suspendFailure amf ran c).ep = .ueContextSuspend := rfl
@[simp] theorem suspendFailure_kind (amf ran : Nat) (c : Cause) : (suspendFailure amf ran c).kind = .unsuccessful := rfl
@[simp] theorem resumeRequest_ep (amf ran : Nat) (cause : Val) (extra : List NgIE) : (resumeRequest amf ran cause extra).ep = .ueContextResume := rfl
@[simp] theorem resumeRequest_kind (amf ran : Nat) (cause : Val) (extra : List NgIE) : (resumeRequest amf ran cause extra).kind = .initiating := rfl
@[simp] theorem resumeResponse_ep (amf ran : Nat) (extra : List NgIE) : (resumeResponse amf ran extra).ep = .ueContextResume := rfl
@[simp] theorem resumeResponse_kind (amf ran : Nat) (extra : List NgIE) : (resumeResponse amf ran extra).kind = .successful := rfl
@[simp] theorem resumeFailure_ep (amf ran : Nat) (c : Cause) : (resumeFailure amf ran c).ep = .ueContextResume := rfl
@[simp] theorem resumeFailure_kind (amf ran : Nat) (c : Cause) : (resumeFailure amf ran c).kind = .unsuccessful := rfl
@[simp] theorem mtResponse_ep (amf ran : Nat) : (mtResponse amf ran).ep = .mtCommunicationHandling := rfl
@[simp] theorem mtResponse_kind (amf ran : Nat) : (mtResponse amf ran).kind = .successful := rfl
@[simp] theorem mtFailure_ep (amf ran : Nat) (c : Cause) : (mtFailure amf ran c).ep = .mtCommunicationHandling := rfl
@[simp] theorem mtFailure_kind (amf ran : Nat) (c : Cause) : (mtFailure amf ran c).kind = .unsuccessful := rfl
@[simp] theorem mtRequest_ep (amf ran : Nat) (act : FiveGAction) (pdus : List (Nat × List UInt8)) (payload : Val) : (mtRequest amf ran act pdus payload).ep = .mtCommunicationHandling := rfl
@[simp] theorem mtRequest_kind (amf ran : Nat) (act : FiveGAction) (pdus : List (Nat × List UInt8)) (payload : Val) : (mtRequest amf ran act pdus payload).kind = .initiating := rfl
@[simp] theorem ranPagingRequest_ep (amf ran : Nat) (extra : List NgIE) : (ranPagingRequest amf ran extra).ep = .ranPagingRequest := rfl
@[simp] theorem ranPagingRequest_kind (amf ran : Nat) (extra : List NgIE) : (ranPagingRequest amf ran extra).kind = .initiating := rfl
@[simp] theorem icsResponse_ep (amf ran : Nat) (setup failed : List (Nat × List UInt8)) : (icsResponse amf ran setup failed).ep = .initialContextSetup := rfl
@[simp] theorem icsResponse_kind (amf ran : Nat) (setup failed : List (Nat × List UInt8)) : (icsResponse amf ran setup failed).kind = .successful := rfl
@[simp] theorem icsFailure_ep (amf ran : Nat) (failed : List (Nat × List UInt8)) (c : Cause) : (icsFailure amf ran failed c).ep = .initialContextSetup := rfl
@[simp] theorem icsFailure_kind (amf ran : Nat) (failed : List (Nat × List UInt8)) (c : Cause) : (icsFailure amf ran failed c).kind = .unsuccessful := rfl
@[simp] theorem releaseRequest_ep (amf ran : Nat) (pdus : List (Nat × List UInt8)) (c : Cause) (gw : Bool) : (releaseRequest amf ran pdus c gw).ep = .ueContextReleaseRequest := rfl
@[simp] theorem releaseRequest_kind (amf ran : Nat) (pdus : List (Nat × List UInt8)) (c : Cause) (gw : Bool) : (releaseRequest amf ran pdus c gw).kind = .initiating := rfl

@[simp] theorem amfMsg_ep (ep : EP) (kind : MsgKind) (amf ran : Nat) (ies : List NgIE) :
    (amfMsg ep kind amf ran ies).ep = ep := rfl
@[simp] theorem amfMsg_kind (ep : EP) (kind : MsgKind) (amf ran : Nat) (ies : List NgIE) :
    (amfMsg ep kind amf ran ies).kind = kind := rfl

end FiveGLean.TS38413.UeContext
