/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdCore
import FiveGLean.TS24501.MM.RegAmf

/-!
# TS 24.501 clauses 5.5.1.3.1, 5.5.1.3.3 and 5.5.1.3.8: mobility and periodic registration update, AMF side

The AMF receives the REGISTRATION REQUEST of type "mobility registration updating"
or "periodic registration updating", may initiate 5GMM common procedures (clause
5.5.1.3.3), and ends the procedure with a REGISTRATION ACCEPT or REJECT (clauses
5.5.1.3.4 and 5.5.1.3.5, whose content is the AMF's policy). It mirrors
`Reg.Amf` (clause 5.5.1.2.8) and adds what clause 5.5.1.3.8 says in addition:

* the validity of the old and the new 5G-GUTI, TAI list, PEIPS assistance
  information, UE paging probability information, LP-WUSPS assistance information
  and LP-WUS status after the REGISTRATION ACCEPT (`Pair`, `Assist`), the
  generic UE configuration update procedure, and the paging during that period
  (`pagingPlan`);
* the non-delivery of the ACCEPT or REJECT due to a handover (case f);
* the DEREGISTRATION REQUEST before the REGISTRATION COMPLETE, with and without
  the "switch off" de-registration type (case g);
* the REGISTRATION REJECT with cause #10 for a periodic update without 5GMM
  context (case h).

Decisions that the specification leaves to the AMF ("may", "should") are fields of
`Config`; the decisions of the operator are inputs.
-/

namespace FiveGLean.TS24501.MM.Upd.Amf

open FiveGLean.Core
open FiveGLean.TS24501.MM.Reg (AcceptView)
open FiveGLean.TS24501.MM.Reg.Amf (Verdict ProtocolCause Common maxRetx)

/-! ## Clause 5.5.1.3.1: MUSIM UE registered for emergency services -/

/-- The features that the network indicates in the REGISTRATION ACCEPT message. -/
structure NetworkSupport where
  n1NasSignallingRelease : Bool
  pagingIndicationVoice : Bool
  rejectPagingRequest : Bool
  pagingRestriction : Bool
  deriving DecidableEq, Repr

/-- If the MUSIM UE is registered for emergency services and initiates the update,
the network indicates support of none of the N1 NAS signalling connection release,
the paging indication for voice services, the reject paging request and the paging
restriction. -/
@[req "REQ-24501-5.5.1.3.1-001" "REQ-24501-5.5.1.3.1-002" "REQ-24501-5.5.1.3.1-003"
  "REQ-24501-5.5.1.3.1-004" "REQ-24501-5.5.1.3.1-005"]
def indicatedSupport (musimEmergency : Bool) (n : NetworkSupport) : NetworkSupport :=
  if musimEmergency then ⟨false, false, false, false⟩ else n

/-! ## Clause 5.5.1.3.3: 5GMM common procedures -/

/-- The AMF may skip the authentication procedure and go to the security mode
control procedure: configured so, the UE has only an emergency PDU session and no 5G
NAS security context is available. -/
@[req "REQ-24501-5.5.1.3.3-002"]
def maySkipAuthentication (configured onlyEmergencyPduSession securityContextAvailable : Bool) : Bool :=
  configured && onlyEmergencyPduSession && !securityContextAvailable

/-- The facts of the prohibition of the authentication procedure after a handover or
an inter-system change in a shared network. -/
structure SharedCellCtx where
  /-- The UE initiated the update after handover or inter-system change to N1 mode
  in 5GMM-CONNECTED mode. -/
  afterHandoverOrIscConnected : Bool := false
  sharedNetworkCell : Bool := false
  /-- The PLMN identities of the 5G-GUTIs provided in the 5GS mobile identity IE or
  the Additional GUTI IE. -/
  gutiPlmns : List Bytes := []
  /-- The PLMN identity of the 5G-GUTI mapped from the 4G-GUTI, if it is in the 5GS
  mobile identity IE and no Additional GUTI IE is included. -/
  mappedGutiPlmn : Option Bytes := none
  /-- The selected PLMN identity of the target cell. -/
  selectedPlmn : Bytes := []
  deriving DecidableEq, Repr

/-- The AMF does not initiate an authentication procedure before the completion of
the update: after handover or inter-system change in 5GMM-CONNECTED mode, in a shared
network cell, and the PLMN of the 5G-GUTI provided (or of the mapped 5G-GUTI without
Additional GUTI) differs from the selected PLMN of the target cell. -/
@[req "REQ-24501-5.5.1.3.3-003" "REQ-24501-5.5.1.3.3-004" "REQ-24501-5.5.1.3.3-005"]
def authenticationForbidden (c : SharedCellCtx) : Bool :=
  c.afterHandoverOrIscConnected && c.sharedNetworkCell
    && (c.gutiPlmns.any (· != c.selectedPlmn) || (match c.mappedGutiPlmn with | some p => p != c.selectedPlmn | none => false))

/-! ## Assistance information and its validity -/

/-- The old and the current value of a parameter that the AMF assigned. Both are
valid until the old one can be considered invalid. -/
structure Pair (α : Type) where
  old : Option α := none
  cur : Option α := none
  deriving DecidableEq, Repr

/-- What the REGISTRATION ACCEPT carries for an IE: the IE is not included, the IE
is included without a value, or with a (new) value. -/
inductive IeVal (α : Type) where
  | absent
  | noValue
  | value (v : α)
  deriving DecidableEq, Repr

namespace Pair

/-- The values considered valid. -/
def valid {α : Type} (p : Pair α) : List α := p.old.toList ++ p.cur.toList

/-- The REGISTRATION ACCEPT assigns a new value: the previous value stays valid if
different (a same value is not duplicated); an IE without value or not included
deletes the old value. -/
def assign {α : Type} [DecidableEq α] (p : Pair α) : IeVal α → Pair α
  | .absent => {}
  | .noValue => {}
  | .value v => { old := match p.cur with | some o => if o = v then none else some o | none => none, cur := some v }

/-- The old value is invalid (the UE used the new 5G-GUTI, or the old one can be
considered invalid). -/
def retire {α : Type} (p : Pair α) : Pair α := { p with old := none }

/-- The values the AMF uses for paging: the new value if none was assigned
previously or if it is the same as the old one; otherwise the old value first (a
choice) followed by the new one. -/
def paging {α : Type} (oldFirst : Bool) (p : Pair α) : List α :=
  match p.cur with
  | none => []
  | some c => match p.old with
    | some o => if oldFirst then [o, c] else [c]
    | none => [c]

end Pair

/-- The assistance information of the 5GMM context of the UE: the paging subgroup ID
of the PEIPS assistance information, the UE paging probability information value of
the WUS assistance information, the LP-WUSPS paging subgroup ID, the LP-WUS status
(`true`: "LP-WUS disabled") and the stored "LP-WUS disabled". -/
structure Assist where
  peips : Pair Nat := {}
  wus : Pair Nat := {}
  lpWusps : Pair Nat := {}
  lpWus : Pair Bool := {}
  lpWusDisabled : Bool := false
  deriving DecidableEq, Repr

/-- The assistance information IEs of a REGISTRATION ACCEPT. -/
structure AcceptAssist where
  peips : IeVal Nat := .absent
  wus : IeVal Nat := .absent
  lpWusps : IeVal Nat := .absent
  lpWus : IeVal Bool := .absent
  deriving DecidableEq, Repr

/-- The assistance information after the REGISTRATION ACCEPT: new values are valid
with the old different ones; an IE with no value, or an IE that is not included,
deletes the old value (the "LP-WUS disabled" is stored if the new LP-WUS status is
"LP-WUS disabled" and deleted otherwise). Clause 5.5.1.3.8 item 1 for the absent
Negotiated PEIPS assistance information IE says "LP-WUSPS assistance information";
the PEIPS assistance information is read (see the notes of the module). -/
@[req "REQ-24501-5.5.1.3.8-004" "REQ-24501-5.5.1.3.8-005" "REQ-24501-5.5.1.3.8-006"
  "REQ-24501-5.5.1.3.8-007" "REQ-24501-5.5.1.3.8-008" "REQ-24501-5.5.1.3.8-009"
  "REQ-24501-5.5.1.3.8-010" "REQ-24501-5.5.1.3.8-011" "REQ-24501-5.5.1.3.8-012"
  "REQ-24501-5.5.1.3.8-013" "REQ-24501-5.5.1.3.8-014" "REQ-24501-5.5.1.3.8-020"
  "REQ-24501-5.5.1.3.8-021"]
def Assist.apply (a : Assist) (n : AcceptAssist) : Assist :=
  { peips := a.peips.assign n.peips
    wus := a.wus.assign n.wus
    lpWusps := a.lpWusps.assign n.lpWusps
    lpWus := a.lpWus.assign n.lpWus
    lpWusDisabled := match n.lpWus with | .value st => st | _ => false }

/-- The old values are invalid: the new 5G-GUTI is used by the UE, or the old 5G-GUTI
can be considered invalid. -/
@[req "REQ-24501-5.5.1.3.8-016" "REQ-24501-5.5.1.3.8-017" "REQ-24501-5.5.1.3.8-018"
  "REQ-24501-5.5.1.3.8-019"]
def Assist.retire (a : Assist) : Assist :=
  { a with peips := a.peips.retire, wus := a.wus.retire, lpWusps := a.lpWusps.retire, lpWus := a.lpWus.retire }

/-- A new value differs from the old one for the PEIPS assistance information, the
LP-WUSPS assistance information or the LP-WUS status. -/
def Assist.differs (a : Assist) : Bool :=
  a.peips.old.isSome || a.lpWusps.old.isSome || a.lpWus.old.isSome

/-! ## Messages, inputs, outputs -/

/-- The 5GS registration type of a received REGISTRATION REQUEST. -/
inductive RegType where
  | mobility
  | periodic
  deriving DecidableEq, Repr

/-- Messages from the UE. For a REGISTRATION REQUEST: the registration type, the IEs
as received, the REGISTRATION REQUEST obtained from the NAS message container IE if
there is one (clause 4.4.6), the checks of the AMF, whether the AMF has the 5GMM
context data of the subscription, and the facts of a shared network cell. -/
inductive UlMsg where
  | request (t : RegType) (ies : Bytes) (container : Option Bytes) (v : Verdict)
      (hasContext : Bool) (shared : SharedCellCtx)
  | complete
  /-- A DEREGISTRATION REQUEST; `switchOff` when the De-registration type IE is
  "switch off". -/
  | deregistrationRequest (switchOff : Bool)
  deriving DecidableEq, Repr

/-- The AMF's decision to accept. -/
structure AcceptDecision where
  view : AcceptView
  ies : Bytes
  /-- A new 5G-GUTI and a new TAI list are assigned. -/
  newGuti : Bool
  newTaiList : Bool
  /-- The old 5G-GUTI was allocated by another AMF. -/
  oldFromOtherAmf : Bool
  assist : AcceptAssist := {}
  /-- The MUSIM UE is registered for emergency services. -/
  musimEmergency : Bool := false
  support : NetworkSupport := ⟨false, false, false, false⟩
  deriving DecidableEq, Repr

inductive In where
  | ul (m : UlMsg)
  | startCommon (p : Common)
  | commonDone
  | decideAccept (d : AcceptDecision)
  | decideReject (cause : Nat) (dueToCag : Bool)
  | lowerLayerFailure
  /-- The UE uses the new 5G-GUTI in a subsequent message. -/
  | newGutiUsed
  /-- The UE uses the old 5G-GUTI in a subsequent message. -/
  | oldGutiUsed
  /-- The old 5G-GUTI can be considered invalid. -/
  | oldGutiInvalid
  /-- The lower layers indicate that the ACCEPT or REJECT could not be delivered due
  to a handover. -/
  | notDelivered
  /-- The intra AMF handover completed; `targetInTaiList` when the target TA is in
  the TAI list. -/
  | handoverCompleted (targetInTaiList : Bool)
  /-- The lower layers report a failure of the handover; `n1Exists` when the N1 NAS
  signalling connection exists. -/
  | handoverFailed (n1Exists : Bool)
  /-- The UE needs to be paged. -/
  | needPaging
  /-- The UE responded to the paging, from a tracking area within the old and the new
  TAI list (`inBothLists`). -/
  | pagingResponse (inBothLists : Bool)
  deriving Repr

/-- Which 5G-GUTI (5G-S-TMSI) is used for paging. -/
inductive GutiUse where
  | old
  | new
  deriving DecidableEq, Repr

/-- Which TAI list is used for paging. -/
inductive ListUse where
  | old
  | new
  deriving DecidableEq, Repr

/-- The paging of the UE: the 5G-GUTIs in order, the TAI lists for each, and the
paging parameters in order. -/
structure PagingPlan where
  gutis : List GutiUse
  oldGutiLists : List ListUse
  newGutiLists : List ListUse
  peipsSubgroups : List Nat
  wusProbabilities : List Nat
  lpWuspsSubgroups : List Nat
  lpWusStatuses : List Bool
  deriving DecidableEq, Repr

/-- The information of a generic UE configuration update procedure initiated after
the ACCEPT: which new values are in the Updated IEs. -/
structure ConfigUpdate where
  peips : Bool
  lpWusps : Bool
  lpWusStatus : Bool
  deriving DecidableEq, Repr

inductive Out where
  | dl (m : Dl)
  | common (p : Common)
  | abortRegistration
  | enterIdle
  /-- Progress the registration procedure for mobility and periodic registration
  update of this request. -/
  | progressUpdate (ies : Bytes)
  /-- Progress the de-registration procedure (clause 5.5.2.2). -/
  | progressDeregistration
  | ignoredRequest
  | bothGutisValid
  | bothTaiListsValid
  | allocatedGutiValid
  | networkSupport (n : NetworkSupport)
  | genericConfigUpdate (c : ConfigUpdate)
  | identificationThenConfigUpdate
  | paging (p : PagingPlan)
  deriving DecidableEq, Repr

/-- Where the procedure is. -/
inductive Phase where
  | idle
  /-- A request was received and no ACCEPT or REJECT was sent. -/
  | processing (ies : Bytes) (cag : Bool)
  /-- The ACCEPT was sent and the COMPLETE is expected; T3550 runs; `retx` is the
  number of retransmissions; `retain` says that the old and the new 5G-GUTI and the
  old assistance information stay valid if the procedure is aborted; `newTai` that a
  new TAI list was provided; `next` is the assistance information as sent. -/
  | awaitingComplete (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes) (retx : Nat)
      (retain : Bool) (newTai : Bool) (next : Assist)
  deriving DecidableEq, Repr

/-- The AMF's state for the procedure. -/
structure AmfUpd where
  st : AmfState
  phase : Phase
  bothGutis : Bool
  bothTaiLists : Bool
  assist : Assist
  /-- The last REGISTRATION ACCEPT or REJECT sent. -/
  lastDl : Option Dl
  /-- The last message could not be delivered due to a handover. -/
  undelivered : Bool
  /-- A DEREGISTRATION REQUEST other than "switch off" is to be progressed after the
  completion of the update. -/
  pendingDeregistration : Bool
  /-- No authentication procedure before the completion of the update. -/
  noAuthentication : Bool
  deriving DecidableEq, Repr

/-- Model parameters. -/
structure Config where
  timers : TimerConfig AmfTimer
  nonCagCause : Nat
  nonCagCause_ne : nonCagCause ≠ 76 := by decide
  retainOtherAmfGuti : Bool
  identifyOnOldGuti : Bool
  /-- The new AMF without 5GMM context rejects a periodic update with cause #10 (it
  may). -/
  rejectNoContext : Bool
  /-- The AMF first uses the old paging subgroup ID, UE paging probability
  information or LP-WUS status (it may). -/
  oldParamsFirst : Bool
  /-- The AMF first uses the old 5G-S-TMSI within the old TAI list (it may). -/
  oldGutiFirst : Bool
  /-- The new TAI list is also used with the old 5G-S-TMSI (it should). -/
  newTaiAlsoWithOldGuti : Bool
  /-- The AMF initiates the generic UE configuration update procedure upon the
  response to a paging (it may). -/
  configUpdateOnResponse : Bool

/-- The initial state. -/
def init : AmfUpd := ⟨.registered, .idle, false, false, {}, none, false, false, false⟩

/-- Send a REGISTRATION REJECT: the procedure ends. -/
def reject (s : AmfUpd) (cause : Nat) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  ({ s with phase := .idle, lastDl := some (.reject cause []) }, [.stop .t3550], [.dl (.reject cause [])])

/-- Start processing a new request. -/
def startProcessing (s : AmfUpd) (ies : Bytes) (cag : Bool) (shared : SharedCellCtx) : AmfUpd :=
  { s with phase := .processing ies cag, noAuthentication := authenticationForbidden shared }

/-- A REGISTRATION REQUEST received (cases b, d, e, h; the message obtained from the
NAS message container is processed, clause 5.5.1.3.2). A periodic update to a new
AMF without 5GMM context may be rejected with cause #10. A request in the middle of
the procedure: if its IEs differ from the previous one, the previous procedure is
aborted and the new one progressed; otherwise the ACCEPT is resent with T3550
restarted (the retransmission counter is not incremented) or the request is not
treated any further. -/
@[req "REQ-24501-5.5.1.3.2-168" "REQ-24501-5.5.1.3.8-044" "REQ-24501-5.5.1.3.8-046"
  "REQ-24501-5.5.1.3.8-047" "REQ-24501-5.5.1.3.8-048" "REQ-24501-5.5.1.3.8-049"
  "REQ-24501-5.5.1.3.8-054"]
def onRequest (cfg : Config) (s : AmfUpd) (t : RegType) (ies : Bytes) (container : Option Bytes) (v : Verdict)
    (hasContext : Bool) (shared : SharedCellCtx) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  let eff := container.getD ies
  match v with
  | .protocolError c => reject s c.code
  | .invalidSecurityCapabilities cause => reject s cause
  | .ok cag =>
    if t == .periodic && !hasContext && cfg.rejectNoContext then reject s 10
    else
      match s.phase with
      | .idle => (startProcessing s eff cag shared, [], [])
      | .processing ies0 _ =>
        if eff = ies0 then (s, [], [.ignoredRequest])
        else (startProcessing s eff cag shared, [], [.abortRegistration, .progressUpdate eff])
      | .awaitingComplete reqIes acc accIes _ _ _ _ =>
        if eff = reqIes then
          (s, [.start .t3550 (cfg.timers .t3550)], [.dl (.accept acc accIes)])
        else
          (startProcessing { s with st := .registered } eff cag shared, [.stop .t3550], [.abortRegistration, .progressUpdate eff])

/-- A lower layer failure before the REGISTRATION COMPLETE was received while T3550
runs: the procedure is aborted and the AMF enters 5GMM-IDLE mode; the old and the new
5G-GUTI both stay valid (unless the old one was allocated by another AMF and is not
retained), and so do the old and the new TAI list and the old and new assistance
information (only the old 5G-GUTI is exempted by the text). A failure while the
request is only being processed (T3550 not running) is not covered by the clause. -/
@[req "REQ-24501-5.5.1.3.8-001" "REQ-24501-5.5.1.3.8-002" "REQ-24501-5.5.1.3.8-003"]
def onLowerLayerFailure (s : AmfUpd) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete _ _ _ _ retain newTai next =>
    ({ s with st := .registered, phase := .idle, bothGutis := retain, bothTaiLists := newTai, assist := next },
      [.stop .t3550],
      [.abortRegistration, .enterIdle] ++ (if retain then [.bothGutisValid] else []) ++ (if newTai then [.bothTaiListsValid] else []))
  | .processing _ _ => (s, [], [])
  | .idle => (s, [], [])

/-- The T3550 time-out: the ACCEPT is retransmitted and T3550 restarted; on the fifth
expiry the procedure is aborted, the AMF acts as for a lower layer failure. -/
@[req "REQ-24501-5.5.1.3.8-045"]
def onT3550 (cfg : Config) (s : AmfUpd) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete reqIes acc accIes retx retain newTai next =>
    if retx < maxRetx then
      ({ s with phase := .awaitingComplete reqIes acc accIes (retx + 1) retain newTai next },
        [.start .t3550 (cfg.timers .t3550)], [.dl (.accept acc accIes)])
    else onLowerLayerFailure s
  | _ => (s, [], [])

/-- The generic UE configuration update procedure after an ACCEPT that assigns a new
PEIPS assistance information, LP-WUSPS assistance information or LP-WUS status. -/
@[req "REQ-24501-5.5.1.3.8-023" "REQ-24501-5.5.1.3.8-024" "REQ-24501-5.5.1.3.8-025"]
def configUpdateOf (n : AcceptAssist) : Option ConfigUpdate :=
  let isNew {α : Type} : IeVal α → Bool | .value _ => true | _ => false
  if isNew n.peips || isNew n.lpWusps || isNew n.lpWus then some ⟨isNew n.peips, isNew n.lpWusps, isNew n.lpWus⟩ else none

/-- The decision to accept: the ACCEPT is sent; with a REGISTRATION COMPLETE
expected, T3550 starts and the AMF enters 5GMM-COMMON-PROCEDURE-INITIATED. The old
5G-GUTI allocated by another AMF is not retained unless configured. The network
indicates no support of the features of clause 5.5.1.3.1 for a MUSIM UE registered
for emergency services. -/
@[req "REQ-24501-5.5.1.3.8-002" "REQ-24501-5.5.1.3.8-003"]
def onAccept (cfg : Config) (s : AmfUpd) (d : AcceptDecision) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .processing reqIes _ =>
    let next := s.assist.apply d.assist
    let extra : List Out := .networkSupport (indicatedSupport d.musimEmergency d.support) :: (match configUpdateOf d.assist with | some c => [.genericConfigUpdate c] | none => [])
    if d.view.needsComplete then
      let retain := d.newGuti && (!d.oldFromOtherAmf || cfg.retainOtherAmfGuti)
      ({ s with st := .commonProcedureInitiated, lastDl := some (.accept d.view d.ies),
                phase := .awaitingComplete reqIes d.view d.ies 0 retain d.newTaiList next },
        [.start .t3550 (cfg.timers .t3550)], .dl (.accept d.view d.ies) :: extra)
    else
      ({ s with st := .registered, phase := .idle, bothGutis := false, bothTaiLists := false, assist := next.retire, lastDl := some (.accept d.view d.ies) },
        [], .dl (.accept d.view d.ies) :: extra)
  | _ => (s, [], [])

/-- The decision to reject. A UE that does not support CAG is never rejected with
cause #76 (case i). -/
@[req "REQ-24501-5.5.1.3.8-055"]
def onDecideReject (cfg : Config) (s : AmfUpd) (cause : Nat) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .processing _ cag => reject s (if !cag && cause == 76 then cfg.nonCagCause else cause)
  | _ => (s, [], [])

/-- A DEREGISTRATION REQUEST before the REGISTRATION COMPLETE: with the de-registration
type "switch off" the update is aborted and the de-registration progressed; otherwise
the update proceeds and the de-registration is progressed after its completion. -/
@[req "REQ-24501-5.5.1.3.8-052" "REQ-24501-5.5.1.3.8-053"]
def onDeregistration (s : AmfUpd) (switchOff : Bool) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete _ _ _ _ _ _ _ =>
    if switchOff then
      ({ s with st := .deregistered, phase := .idle }, [.stop .t3550], [.abortRegistration, .progressDeregistration])
    else ({ s with pendingDeregistration := true }, [], [])
  | _ => (s, [], [])

/-- The REGISTRATION COMPLETE: the old values are invalid; a pending de-registration
is progressed. -/
def onComplete (s : AmfUpd) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .awaitingComplete _ _ _ _ _ _ next =>
    ({ s with st := .registered, phase := .idle, bothGutis := false, bothTaiLists := false, assist := next.retire, pendingDeregistration := false },
      [.stop .t3550], if s.pendingDeregistration then [.progressDeregistration] else [])
  | _ => (s, [], [])

/-- The new 5G-GUTI is used by the UE: the old 5G-GUTI (and the old TAI list) and
the old assistance information are invalid. -/
@[req "REQ-24501-5.5.1.3.8-015" "REQ-24501-5.5.1.3.8-016" "REQ-24501-5.5.1.3.8-017"
  "REQ-24501-5.5.1.3.8-018" "REQ-24501-5.5.1.3.8-019"]
def onNewGutiUsed (s : AmfUpd) : AmfUpd :=
  { s with bothGutis := false, bothTaiLists := false, assist := s.assist.retire }

/-- The old 5G-GUTI is used by the UE in a subsequent message while both are valid:
the network may use the identification procedure followed by a generic UE
configuration update procedure. -/
@[req "REQ-24501-5.5.1.3.8-022"]
def onOldGutiUsed (cfg : Config) (s : AmfUpd) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  if s.bothGutis && cfg.identifyOnOldGuti then (s, [], [.identificationThenConfigUpdate]) else (s, [], [])

/-- The ACCEPT or REJECT could not be delivered due to a handover: it is retransmitted
after the successful intra AMF handover with the target TA in the TAI list, or after
a handover failure if the N1 NAS signalling connection exists. -/
@[req "REQ-24501-5.5.1.3.8-050" "REQ-24501-5.5.1.3.8-051"]
def onHandover (s : AmfUpd) (flag : Bool) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  if s.undelivered && flag then
    match s.lastDl with
    | some m => ({ s with undelivered := false }, [], [.dl m])
    | none => (s, [], [])
  else (s, [], [])

/-- The paging of the UE during the period of validity of the old and the new
values: the new 5G-GUTI only, or the old 5G-S-TMSI first within the old TAI list
(with the new one too, if configured), then the new 5G-S-TMSI within the new TAI list
(instead of the old one if a new TAI list was provided). The paging parameters: the
new value if none was assigned or if it is the same; otherwise the old one first
(if configured) and the new one. -/
@[req "REQ-24501-5.5.1.3.8-026" "REQ-24501-5.5.1.3.8-027" "REQ-24501-5.5.1.3.8-028"
  "REQ-24501-5.5.1.3.8-029" "REQ-24501-5.5.1.3.8-030" "REQ-24501-5.5.1.3.8-031"
  "REQ-24501-5.5.1.3.8-032" "REQ-24501-5.5.1.3.8-033" "REQ-24501-5.5.1.3.8-034"
  "REQ-24501-5.5.1.3.8-035" "REQ-24501-5.5.1.3.8-036" "REQ-24501-5.5.1.3.8-037"
  "REQ-24501-5.5.1.3.8-038" "REQ-24501-5.5.1.3.8-042" "REQ-24501-5.5.1.3.8-043"]
def pagingPlan (cfg : Config) (s : AmfUpd) : PagingPlan :=
  let a := s.assist
  { gutis := if s.bothGutis then (if cfg.oldGutiFirst then [.old, .new] else [.new]) else [.new]
    oldGutiLists := .old :: (if s.bothTaiLists && cfg.newTaiAlsoWithOldGuti then [.new] else [])
    newGutiLists := if s.bothTaiLists then [.new] else [.old]
    peipsSubgroups := a.peips.paging cfg.oldParamsFirst
    wusProbabilities := a.wus.paging cfg.oldParamsFirst
    lpWuspsSubgroups := a.lpWusps.paging cfg.oldParamsFirst
    lpWusStatuses := a.lpWus.paging cfg.oldParamsFirst }

/-- The response of the UE to the paging: the network initiates the generic UE
configuration update procedure if the response is from a tracking area within the old
and the new TAI list, or if a new value that differs from the old one was assigned; it
may initiate it otherwise. -/
@[req "REQ-24501-5.5.1.3.8-039" "REQ-24501-5.5.1.3.8-040" "REQ-24501-5.5.1.3.8-041"]
def onPagingResponse (cfg : Config) (s : AmfUpd) (inBothLists : Bool) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  let upd : List Out := [.genericConfigUpdate ⟨s.assist.peips.old.isSome, s.assist.lpWusps.old.isSome, s.assist.lpWus.old.isSome⟩]
  if inBothLists || s.assist.differs || cfg.configUpdateOnResponse then (s, [], upd) else (s, [], [])

/-- Initiate a common procedure during the registration procedure (clause
5.5.1.3.3); no authentication procedure while it is forbidden. -/
@[req "REQ-24501-5.5.1.3.3-001"]
def onStartCommon (s : AmfUpd) (p : Common) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  match s.phase with
  | .processing _ _ =>
    if p == .authentication && s.noAuthentication then (s, [], [])
    else ({ s with st := .commonProcedureInitiated }, [], [.common p])
  | _ => (s, [], [])

/-- The AMF's handler. -/
def handle (cfg : Config) (_ : TCtx AmfTimer) (s : AmfUpd) :
    TEvent In AmfTimer → AmfUpd × List (TimerCmd AmfTimer) × List Out
  | .input (.ul (.request t ies c v h sh)) => onRequest cfg s t ies c v h sh
  | .input (.ul .complete) => onComplete s
  | .input (.ul (.deregistrationRequest so)) => onDeregistration s so
  | .input (.startCommon p) => onStartCommon s p
  | .input .commonDone =>
    match s.phase, s.st with
    | .processing _ _, .commonProcedureInitiated => ({ s with st := .registered }, [], [])
    | _, _ => (s, [], [])
  | .input (.decideAccept d) => onAccept cfg s d
  | .input (.decideReject cause _) => onDecideReject cfg s cause
  | .input .lowerLayerFailure => onLowerLayerFailure s
  | .input .newGutiUsed => (onNewGutiUsed s, [], [])
  | .input .oldGutiUsed => onOldGutiUsed cfg s
  | .input .oldGutiInvalid => (onNewGutiUsed s, [], [])
  | .input .notDelivered => ({ s with undelivered := true }, [], [])
  | .input (.handoverCompleted t) => onHandover s t
  | .input (.handoverFailed n1) => onHandover s n1
  | .input .needPaging => (s, [], [.paging (pagingPlan cfg s)])
  | .input (.pagingResponse b) => onPagingResponse cfg s b
  | .expiry .t3550 => onT3550 cfg s
  | .expiry _ => (s, [], [])

/-- The AMF. -/
def amf (cfg : Config) : TimedMachine AmfUpd In Out AmfTimer :=
  { init := init, handle := handle cfg }

end FiveGLean.TS24501.MM.Upd.Amf
