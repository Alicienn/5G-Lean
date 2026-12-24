/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.PduSession.Core
import FiveGLean.Core.LTS

/-!
# PDU session management procedures (TS 38.413 clause 8.2): machines

For one UE-associated logical connection (one pair of UE NGAP IDs), the
behaviour of the NG-RAN node (`gnb`) and of the AMF (`amf`) in the procedures

* PDU Session Resource Setup (8.2.1), Release (8.2.2) and Modify (8.2.3):
  initiated by the AMF, answered by the NG-RAN node;
* PDU Session Resource Notify (8.2.4): initiated by the NG-RAN node, class 2;
* PDU Session Resource Modify Indication (8.2.5): initiated by the NG-RAN node,
  answered by the AMF.

None of these procedures has a timer. The inputs of each machine are the NGAP
messages of the peer or triggers of the environment (`GnbEnv`, `AmfEnv`); its
outputs are NGAP messages or effects toward the environment (`GnbOut`,
`AmfOut`). Implementation choices are never fixed here: the environment of the
NG-RAN node answers resource requests (`SetupAns`, `ModAns`), the SMF behind
the AMF answers a Modify Indication (`CfmAns`).

A request that the environment must decide on is given a `tag`; the answer
quotes it. The NG-RAN node can thus have several procedures in progress.
-/

namespace FiveGLean.TS38413.PduSession

open FiveGLean.Core FiveGLean.Spec FiveGLean.ASN1

/-! ## NG-RAN node -/

/-- Why the node was forced to give up the ongoing procedures: the type of
handover that became necessary (clauses 8.2.1.2 and 8.2.3.2). -/
inductive HoKind where
  | ngIntraSystem | ngInterSystem | xn
  deriving DecidableEq, Repr, Inhabited

def HoKind.cause : HoKind → Cause
  | .ngIntraSystem => .radioNetwork crnNgIntraSystemHandoverTriggered
  | .ngInterSystem => .radioNetwork crnNgInterSystemHandoverTriggered
  | .xn => .radioNetwork crnXnHandoverTriggered

/-- A PDU session of a request in progress: failed already (cause) or handed to
the environment (transfer content and the flows already reported as failed). -/
structure PEntry (T : Type) where
  id : PsId
  nas : Option Octets
  snssai : Option Val
  body : Sum Cause (T × List (Qfi × Cause))
  deriving Repr, BEq

/-- A request in progress. -/
structure Pend (T : Type) where
  tag : Nat
  entries : List (PEntry T)
  deriving Repr, BEq

/-- A PDU session whose transport layer information was indicated to the AMF
and awaits the confirmation: the proposed bearers and the ones before. -/
structure PendInd where
  id : PsId
  proposed : List Bearer
  prev : List Bearer
  deriving Repr, BEq

structure GnbState where
  ids : Hdr
  nextTag : Nat := 0
  sessions : List Sess := []
  setups : List (Pend SetupTransfer) := []
  mods : List (Pend ModTransfer) := []
  inds : List (List PendInd) := []
  ueAmbr : Bool := false
  sliceAmbr : Bool := false
  paging : Option Nat := none
  deriving Repr, BEq

/-- Triggers from the environment of the NG-RAN node. -/
inductive GnbEnv where
  /-- Resource decision for the Setup Request `tag`. -/
  | setupDone (tag : Nat) (ans : PsId → SetupAns)
  /-- Resource decision for the Modify Request `tag`. -/
  | modifyDone (tag : Nat) (ans : PsId → ModAns)
  /-- A handover becomes necessary. -/
  | handover (k : HoKind)
  /-- QoS flows or PDU sessions released, or QoS flows not fulfilled /
  fulfilled again: initiate PDU Session Resource Notify. -/
  | notify (flows : List (PsId × NotifyTr)) (released : List (PsId × NotifyRel))
  /-- The transport layer information of PDU sessions changed (for example
  after a Path Switch): initiate PDU Session Resource Modify Indication. -/
  | modInd (items : List (PsId × ModIndTr))

/-- Effects of the NG-RAN node toward its environment. -/
inductive GnbOut where
  /-- Pass a NAS PDU to the UE (for a PDU session, or for the UE). -/
  | nasToUe (ps : Option PsId) (nas : Octets)
  /-- Execute the configuration of the listed PDU sessions and allocate resources. -/
  | allocateSetup (tag : Nat) (req : List (PsId × SetupTransfer))
  | allocateModify (tag : Nat) (req : List (PsId × ModTransfer))
  /-- Release the resources over Uu and NG of a PDU session. -/
  | releaseResources (ps : PsId)
  /-- Priority to use when paging the UE in RRC_INACTIVE. -/
  | pagingPriority (p : Nat)
  /-- Initiate EPS fallback or RAT fallback for IMS voice. -/
  | imsFallback (ps : PsId)
  /-- Flows (with these ARPs) are pre-empted to admit a request. -/
  | preempt (victims : List Victim)
  /-- Initiate the Handover Preparation procedure. -/
  | startHandover
  /-- A user plane failure leads to PDU Session Resource Notify / Modify Indication,
  which the node starts after the Modify Response (`startUpFailureProcs`). -/
  | triggerNotify (ps : PsId)
  | triggerModInd (ps : PsId)
  /-- A message of this procedure could not be read (the error handling of clause 10 applies). -/
  | malformed (ep : EP) (kind : MsgKind)
  /-- A message that does not fit the state of the procedure. -/
  | unexpected (ep : EP) (kind : MsgKind)
  /-- A message carrying other UE NGAP IDs than the connection's (clause 10.6). -/
  | wrongIds
  /-- An environment trigger that does not match any procedure in progress. -/
  | spurious

def GnbCfg.uliOpt (cfg : GnbCfg) : Option Val := if cfg.supportsUli then some cfg.uli else none

def Pend.tags {T : Type} (l : List (Pend T)) : List Nat := l.map (·.tag)

/-- Entry of a Setup Request item. -/
def setupEntry (cfg : GnbCfg) (active dups : List PsId) (it : Item) : PEntry SetupTransfer :=
  ⟨it.id, it.nas, it.snssai,
    match precheckSetup cfg active dups it with
    | .rejected c => .inl c
    | .admitted t pf => .inr (t, pf)⟩

def modEntry (cfg : GnbCfg) (known dups : List PsId) (it : Item) : PEntry ModTransfer :=
  ⟨it.id, it.nas, it.snssai,
    match precheckModify cfg known dups it with
    | .rejected c => .inl c
    | .admitted t pf => .inr (t, pf)⟩

def Item.plain (id : PsId) (t : Octets) : Item := ⟨id, none, none, t⟩

/-- Build the Setup Response for the entries of a request, given the answers of
the environment. -/
@[req "REQ-38413-8.2.1.2-005" "REQ-38413-8.2.1.2-006" "REQ-38413-8.2.1.2-058"
  "REQ-38413-8.2.1.2-059" "REQ-38413-8.2.1.2-063"]
def setupStep (cfg : GnbCfg) (ans : PsId → SetupAns)
    (acc : List Sess × List Item × List Item × List GnbOut) (e : PEntry SetupTransfer) :
    List Sess × List Item × List Item × List GnbOut :=
  match e.body with
  | .inl c => (acc.1, acc.2.1, acc.2.2.1 ++ [Item.plain e.id (cfg.codec.encSetupUnsucc c)], acc.2.2.2)
  | .inr (t, pf) =>
    match settleSetup cfg e.id e.snssai t pf (ans e.id) with
    | .failure c =>
      (acc.1, acc.2.1, acc.2.2.1 ++ [Item.plain e.id (cfg.codec.encSetupUnsucc c)], acc.2.2.2)
    | .success r ses vs =>
      (acc.1 ++ [ses], acc.2.1 ++ [Item.plain e.id (cfg.codec.encSetupRes r)], acc.2.2.1,
        acc.2.2.2 ++ (e.nas.map (GnbOut.nasToUe (some e.id))).toList ++
          (if vs.isEmpty then [] else [GnbOut.preempt vs]))

@[req "REQ-38413-8.2.1.2-076"]
def finishSetup (cfg : GnbCfg) (s : GnbState) (es : List (PEntry SetupTransfer))
    (ans : PsId → SetupAns) : GnbState × NgMsg × List GnbOut :=
  let (ss, ok, bad, outs) := es.foldl (setupStep cfg ans) (s.sessions, [], [], [])
  ({ s with sessions := ss }, setupResMsg ⟨s.ids, ok, bad, cfg.uliOpt⟩, outs)

/-- Settle one entry of a Modify Request: the session is reported in the list of successful or of
failed sessions, and its context is updated when it succeeded. -/
def modifyStep (cfg : GnbCfg) (ans : PsId → ModAns)
    (acc : List Sess × List Item × List Item × List GnbOut) (e : PEntry ModTransfer) :
    List Sess × List Item × List Item × List GnbOut :=
  let (ss, ok, bad, outs) := acc
  let fail := fun c => (ss, ok, bad ++ [Item.plain e.id (cfg.codec.encModUnsucc c)], outs)
  match e.body with
  | .inl c => fail c
  | .inr (t, pf) =>
    match ss.find? (·.id == e.id) with
    | none => fail cfg.causes.unknownId
    | some old =>
      match settleModify cfg old e.snssai t pf (ans e.id) with
      | .failure c => fail c
      | .success r ses vs up =>
        (ss.map fun x => if x.id == e.id then ses else x,
          ok ++ [Item.plain e.id (cfg.codec.encModRes r)], bad,
          outs ++ (e.nas.map (GnbOut.nasToUe (some e.id))).toList ++
            (if vs.isEmpty then [] else [GnbOut.preempt vs]) ++
            (match up with
             | some .release => [GnbOut.triggerNotify e.id]
             | some .move => [GnbOut.triggerModInd e.id]
             | _ => []))

@[req "REQ-38413-8.2.3.2-026" "REQ-38413-8.2.3.2-045" "REQ-38413-8.2.3.2-058"
  "REQ-38413-8.2.3.2-049"]
def finishModify (cfg : GnbCfg) (s : GnbState) (es : List (PEntry ModTransfer))
    (ans : PsId → ModAns) : GnbState × NgMsg × List GnbOut :=
  let (ss, ok, bad, outs) := es.foldl (modifyStep cfg ans) (s.sessions, [], [], [])
  ({ s with sessions := ss }, modResMsg ⟨s.ids, ok, bad, cfg.uliOpt⟩, outs)

/-- The entries of a request in progress, all failed with `c` (handover). -/
def failEntries {T : Type} (c : Cause) (es : List (PEntry T)) : List (PEntry T) :=
  es.map fun e => match e.body with
    | .inl c' => { e with body := .inl c' }
    | .inr _ => { e with body := .inl c }

/-- Release: the distinct PDU sessions are released, the duplicates ignored. -/
@[req "REQ-38413-8.2.2.2-002" "REQ-38413-8.2.2.2-003" "REQ-38413-8.2.2.2-004"
  "REQ-38413-8.2.2.2-006" "REQ-38413-8.2.2.4-001"
  "REQ-38413-8.2.2.2-005" "REQ-38413-8.2.2.2-007"]
def doRelease (cfg : GnbCfg) (s : GnbState) (r : RelCmd) : GnbState × NgMsg × List GnbOut :=
  let ids := dedup (r.items.map (·.id))
  let item := fun (id : PsId) =>
    let it := r.items.find? (·.id == id)
    let dl := (it.bind fun i => cfg.codec.decRel i.transfer).map (·.dlTlContainer)
    Item.plain id (cfg.codec.encRelRes ⟨dl.getD false && cfg.supports .dlTlContainer⟩)
  let outs := (r.nas.map (GnbOut.nasToUe none)).toList ++
    (r.paging.map GnbOut.pagingPriority).toList ++
    (ids.filter fun i => s.sessions.any (·.id == i)).map GnbOut.releaseResources
  ({ s with sessions := s.sessions.filter fun x => !ids.contains x.id,
            paging := r.paging.orElse fun _ => s.paging },
    relResMsg ⟨s.ids, ids.map item, [], cfg.uliOpt⟩, outs)

/-- Union of bearers, merging those with the same transport layer information. -/
def unionBearers (a b : List Bearer) : List Bearer :=
  b.foldl (fun acc x =>
    if acc.any (·.tnl == x.tnl) then
      acc.map fun y => if y.tnl == x.tnl then ⟨y.tnl, y.flows ++ x.flows.filter (!y.flows.contains ·)⟩ else y
    else acc ++ [x]) a

/-- Reaction to the Modify Confirm for the pending sessions `ps`. -/
def confirmStep (cfg : GnbCfg) (c : Resp) (acc : GnbState × List GnbOut) (p : PendInd) :
    GnbState × List GnbOut :=
  let (s, outs) := acc
  match s.sessions.find? (·.id == p.id) with
  | none => (s, outs)
  | some ses =>
    match c.failed.find? (·.id == p.id) with
    | some _ =>
      match cfg.onSessFail p.id with
      | .release => ({ s with sessions := s.sessions.filter (·.id != p.id) },
          outs ++ [GnbOut.releaseResources p.id])
      | .keep => (s, outs)
    | none =>
      match c.ok.find? (·.id == p.id) with
      | none => (s, outs)
      | some it =>
        match cfg.codec.decCfm it.transfer with
        | none => (s, outs)
        | some cf =>
          let failedQ := cf.failed.map (·.1)
          let keepQ := failedQ.filter fun q => cfg.onFlowFail p.id q == .keep
          let relQ := failedQ.filter fun q => cfg.onFlowFail p.id q == .release
          let good := restrictBearers p.proposed fun q => cf.modified.contains q
          let back := restrictBearers p.prev keepQ.contains
          let ses' := ses.deassociateDrb relQ
          let ses' := { ses' with bearers := unionBearers good back }
          ({ s with sessions := s.sessions.map fun x => if x.id == p.id then ses' else x }, outs)

@[req "REQ-38413-8.2.5.2-016" "REQ-38413-8.2.5.2-017" "REQ-38413-8.2.5.2-018"
  "REQ-38413-8.2.5.2-019"]
def applyConfirm (cfg : GnbCfg) (s : GnbState) (ps : List PendInd) (c : Resp) :
    GnbState × List GnbOut :=
  ps.foldl (confirmStep cfg c) (s, [])

abbrev GOut := NgMsg ⊕ GnbOut

/-- Outputs that tell the environment to initiate fallback for IMS voice. -/
def imsOuts {T : Type} (cfg : GnbCfg) (es : List (PEntry T)) : List GnbOut :=
  es.filterMap fun e => match e.body with
    | .inl c => if c == cfg.causes.imsFallback then some (GnbOut.imsFallback e.id) else none
    | .inr (_, pf) => if pf.any (·.2 == cfg.causes.imsFallback)
        then some (GnbOut.imsFallback e.id) else none

/-- Reception of a PDU SESSION RESOURCE SETUP REQUEST. -/
@[req "REQ-38413-8.2.1.2-002" "REQ-38413-8.2.1.2-003" "REQ-38413-8.2.1.2-007"
  "REQ-38413-8.2.1.2-065"]
def onSetupReq (cfg : GnbCfg) (s : GnbState) (r : SetupReq) : GnbState × List GOut :=
  let active := s.sessions.map (·.id)
  let dups := dupIds (r.items.map (·.id))
  let es := r.items.map (setupEntry cfg active dups)
  let todo := es.filter fun e => e.body.isRight
  let s1 := { s with ueAmbr := s.ueAmbr || r.ueAmbr.isSome,
                     sliceAmbr := s.sliceAmbr || (r.sliceAmbr.isSome && cfg.supportsSliceAmbr),
                     paging := r.paging.orElse fun _ => s.paging }
  let pre : List GnbOut := (r.nas.map (GnbOut.nasToUe none)).toList ++
    (r.paging.map GnbOut.pagingPriority).toList ++ imsOuts cfg es
  if todo.isEmpty then
    let F := finishSetup cfg s1 es (fun _ => .fail cfg.causes.noResources)
    (F.1, (pre ++ F.2.2).map Sum.inr ++ [Sum.inl F.2.1])
  else
    let req := todo.filterMap fun e => match e.body with
      | .inr (t, _) => some (e.id, t) | .inl _ => none
    ({ s1 with nextTag := s.nextTag + 1, setups := s1.setups ++ [⟨s.nextTag, es⟩] },
      (pre ++ [GnbOut.allocateSetup s.nextTag req]).map Sum.inr)

/-- Reception of a PDU SESSION RESOURCE MODIFY REQUEST. -/
@[req "REQ-38413-8.2.3.2-002" "REQ-38413-8.2.3.2-003"
  "REQ-38413-8.2.3.2-060"]
def onModReq (cfg : GnbCfg) (s : GnbState) (r : ModReq) : GnbState × List GOut :=
  let known := s.sessions.map (·.id)
  let dups := dupIds (r.items.map (·.id))
  let es := r.items.map (modEntry cfg known dups)
  let todo := es.filter fun e => e.body.isRight
  let s1 := { s with paging := r.paging.orElse fun _ => s.paging }
  let pre : List GnbOut := (r.paging.map GnbOut.pagingPriority).toList ++ imsOuts cfg es
  if todo.isEmpty then
    let F := finishModify cfg s1 es (fun _ => .fail cfg.causes.noResources)
    (F.1, (pre ++ F.2.2).map Sum.inr ++ [Sum.inl F.2.1])
  else
    let req := todo.filterMap fun e => match e.body with
      | .inr (t, _) => some (e.id, t) | .inl _ => none
    ({ s1 with nextTag := s.nextTag + 1, mods := s1.mods ++ [⟨s.nextTag, es⟩] },
      (pre ++ [GnbOut.allocateModify s.nextTag req]).map Sum.inr)

/-- Reception of a PDU SESSION RESOURCE MODIFY CONFIRM. -/
def onModCfm (cfg : GnbCfg) (s : GnbState) (c : Resp) : GnbState × List GOut :=
  match s.inds with
  | [] => (s, [Sum.inr (.unexpected .pduSessionResourceModifyIndication .successful)])
  | ps :: rest =>
    let (s2, outs) := applyConfirm cfg { s with inds := rest } ps c
    (s2, outs.map Sum.inr)

/-- The answer of the environment for a Setup Request in progress. -/
def onSetupDone (cfg : GnbCfg) (s : GnbState) (tag : Nat) (ans : PsId → SetupAns) :
    GnbState × List GOut :=
  match s.setups.find? (·.tag == tag) with
  | none => (s, [.inr .spurious])
  | some p =>
    let F := finishSetup cfg { s with setups := s.setups.filter (·.tag != tag) } p.entries ans
    (F.1, F.2.2.map Sum.inr ++ [Sum.inl F.2.1])

/-- A handover becomes necessary: the requests in progress are answered, every
PDU session not yet decided failed with the handover cause, and the handover is
triggered. -/
@[req "REQ-38413-8.2.1.2-079" "REQ-38413-8.2.1.2-080" "REQ-38413-8.2.1.2-081"
  "REQ-38413-8.2.3.2-069" "REQ-38413-8.2.3.2-070" "REQ-38413-8.2.3.2-071"]
def onHandover (cfg : GnbCfg) (s : GnbState) (k : HoKind) : GnbState × List GOut :=
  if s.setups.isEmpty && s.mods.isEmpty then (s, [.inr .spurious]) else
  let c := k.cause
  let rs := s.setups.map fun p =>
    Sum.inl (finishSetup cfg s (failEntries c p.entries) (fun _ => .fail c)).2.1
  let rm := s.mods.map fun p =>
    Sum.inl (finishModify cfg s (failEntries c p.entries) (fun _ => .fail c)).2.1
  ({ s with setups := [], mods := [] }, rs ++ rm ++ [Sum.inr .startHandover])

/-- Initiation of PDU SESSION RESOURCE NOTIFY. -/
@[req "REQ-38413-8.2.4.2-001" "REQ-38413-8.2.4.2-002" "REQ-38413-8.2.4.2-009"
  "REQ-38413-8.2.4.2-011"]
def onNotify (cfg : GnbCfg) (s : GnbState) (flows : List (PsId × NotifyTr))
    (rel : List (PsId × NotifyRel)) : GnbState × List GOut :=
  let step := fun (acc : List Sess × List Item) (p : PsId × NotifyTr) =>
    match acc.1.find? (·.id == p.1) with
    | none => acc
    | some ses =>
      let n := cleanNotify ses p.2
      if n.isEmpty then acc else
      (acc.1.map fun x => if x.id == p.1 then x.dropFlows (n.released.map (·.1)) else x,
        acc.2 ++ [Item.plain p.1 (cfg.codec.encNotify n)])
  let (ss, ni) := flows.foldl step (s.sessions, [])
  let rstep := fun (acc : List Sess × List Item) (p : PsId × NotifyRel) =>
    if acc.1.any (·.id == p.1) then
      (acc.1.filter (·.id != p.1), acc.2 ++ [Item.plain p.1 (cfg.codec.encNotifyRel p.2)])
    else acc
  let (ss2, ri) := rel.foldl rstep (ss, [])
  if ni.isEmpty && ri.isEmpty then ({ s with sessions := ss2 }, [.inr .spurious])
  else ({ s with sessions := ss2 },
    [Sum.inl (Notify.toMsg ⟨s.ids, ni, ri, cfg.uliOpt⟩)])

/-- Initiation of PDU SESSION RESOURCE MODIFY INDICATION. -/
@[req "REQ-38413-8.2.5.2-020"]
def onModInd (cfg : GnbCfg) (s : GnbState) (items : List (PsId × ModIndTr)) :
    GnbState × List GOut :=
  let its := items.filterMap fun p =>
    (s.sessions.find? (·.id == p.1)).map fun ses => (p.1, cleanModInd p.2, ses.bearers)
  if its.isEmpty then (s, [.inr .spurious]) else
  ({ s with inds := s.inds ++ [its.map fun (id, t, prev) => ⟨id, t.bearers, prev⟩] },
    [Sum.inl (ModInd.toMsg ⟨s.ids, its.map fun (id, t, _) => Item.plain id (cfg.codec.encModInd t),
      cfg.uliOpt⟩)])

/-- Move the QoS flows of the failed tunnel `dl` to the first other tunnel. -/
def moveFlows (dl : Tnl) (bs : List Bearer) : List Bearer :=
  match bs.filter (·.tnl != dl) with
  | [] => bs
  | b :: rest =>
    { b with flows := b.flows ++ (bs.filter (·.tnl == dl)).flatMap (·.flows) } :: rest

/-- For a PDU session of a Modify Request, the DL NG-U UP TNL information of the tunnel that
its *User Plane Failure Indication* IE names, and the session context. -/
def failedTunnel (s : GnbState) (es : List (PEntry ModTransfer)) (ps : PsId) :
    Option (Tnl × Sess) := do
  let e ← es.find? (·.id == ps)
  let t ← match e.body with | .inr (t, _) => some t | .inl _ => none
  let f ← t.upFail
  let ses ← s.sessions.find? (·.id == ps)
  pure (f.dl, ses)

/-- Clause 8.2.3.2, user plane failure: after the Modify Response, start the procedures that
`chosen` (the outputs of `finishModify`) names. PDU Session Resource Notify releases the failed
tunnel and its QoS flows, with the Transport Layer cause "transport resource unavailable"
(value 0); PDU Session Resource Modify Indication moves them to another tunnel. -/
@[req "REQ-38413-8.2.3.2-039" "REQ-38413-8.2.3.2-040"]
def startUpFailureProcs (cfg : GnbCfg) (s : GnbState) (es : List (PEntry ModTransfer))
    (chosen : List GnbOut) : GnbState × List GOut :=
  let released : List (PsId × NotifyTr) := chosen.filterMap fun
    | .triggerNotify ps => (failedTunnel s es ps).bind fun (dl, ses) =>
        let qs := (ses.bearers.filter (·.tnl == dl)).flatMap (·.flows)
        if qs.isEmpty then none
        else some (ps, { released := qs.map (·, Cause.transport 0) })
    | _ => none
  let moved : List (PsId × ModIndTr) := chosen.filterMap fun
    | .triggerModInd ps =>
        (failedTunnel s es ps).map fun (dl, ses) => (ps, { bearers := moveFlows dl ses.bearers })
    | _ => none
  let n := if released.isEmpty then (s, []) else onNotify cfg s released []
  let m := if moved.isEmpty then (n.1, []) else onModInd cfg n.1 moved
  (m.1, n.2 ++ m.2)

def onModifyDone (cfg : GnbCfg) (s : GnbState) (tag : Nat) (ans : PsId → ModAns) :
    GnbState × List GOut :=
  match s.mods.find? (·.tag == tag) with
  | none => (s, [.inr .spurious])
  | some p =>
    let F := finishModify cfg { s with mods := s.mods.filter (·.tag != tag) } p.entries ans
    let G := startUpFailureProcs cfg F.1 p.entries F.2.2
    (G.1, F.2.2.map Sum.inr ++ [Sum.inl F.2.1] ++ G.2)

/-- Reception of an NGAP message of clause 8.2 (with the UE NGAP IDs of the connection). -/
def onMsg (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GnbState × List GOut :=
  let bad := fun (o : GnbOut) => (s, [Sum.inr o])
  match hdrOf m with
  | none => bad (.malformed m.ep m.kind)
  | some h =>
    if h ≠ s.ids then bad .wrongIds else
    match m.ep, m.kind with
    | .pduSessionResourceSetup, .initiating =>
      match SetupReq.ofMsg m with
      | none => bad (.malformed m.ep m.kind)
      | some r => onSetupReq cfg s r
    | .pduSessionResourceRelease, .initiating =>
      match RelCmd.ofMsg m with
      | none => bad (.malformed m.ep m.kind)
      | some r =>
        let F := doRelease cfg s r
        (F.1, F.2.2.map Sum.inr ++ [Sum.inl F.2.1])
    | .pduSessionResourceModify, .initiating =>
      match ModReq.ofMsg m with
      | none => bad (.malformed m.ep m.kind)
      | some r => onModReq cfg s r
    | .pduSessionResourceModifyIndication, .successful =>
      match modCfmOfMsg m with
      | none => bad (.malformed m.ep m.kind)
      | some c => onModCfm cfg s c
    | ep, k => bad (.unexpected ep k)

/-- The step function of the NG-RAN node. -/
def gnbStep (cfg : GnbCfg) (s : GnbState) : NgMsg ⊕ GnbEnv → GnbState × List GOut
  | .inl m => onMsg cfg s m
  | .inr (.setupDone tag ans) => onSetupDone cfg s tag ans
  | .inr (.modifyDone tag ans) => onModifyDone cfg s tag ans
  | .inr (.handover k) => onHandover cfg s k
  | .inr (.notify flows rel) => onNotify cfg s flows rel
  | .inr (.modInd items) => onModInd cfg s items

/-- The NG-RAN node machine of one UE-associated logical connection. -/
def gnb (cfg : GnbCfg) (ids : Hdr) : Machine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) where
  init := { ids := ids }
  step := gnbStep cfg

/-! ## AMF -/

/-- The SMF's answer for a PDU session of a Modify Indication: the Modify
Confirm Transfer or the Unsuccessful Transfer, as opaque octets. -/
inductive CfmAns where
  | ok (t : Octets)
  | fail (t : Octets)

structure AmfCfg where
  /-- UE Aggregate Maximum Bit Rate and UE Slice Maximum Bit Rate List to send. -/
  ueAmbr : Option Val := none
  sliceAmbr : Option Val := none
  /-- Unsuccessful transfer reported for a session the SMF did not answer. -/
  noAnswer : Octets := []

structure AmfState where
  ids : Hdr
  ambrSent : Bool := false
  setups : List (List PsId) := []
  rels : List (List PsId) := []
  mods : List (List PsId) := []
  inds : List (List PsId) := []
  deriving Repr, BEq

inductive AmfEnv where
  /-- `resendAmbr`: send the UE Aggregate Maximum Bit Rate although it was sent
  before (clause 8.2.1.2: it "should" be sent if not sent previously). -/
  | startSetup (nas : Option Octets) (paging : Option Nat) (items : List Item)
      (resendAmbr : Bool := false)
  | startRelease (nas : Option Octets) (paging : Option Nat) (items : List Item)
  | startModify (paging : Option Nat) (items : List Item)
  /-- The SMF answered the oldest Modify Indication. -/
  | smfResult (ans : PsId → CfmAns)

inductive AmfOut where
  /-- Transparent transfer of a transfer IE to the SMF of the PDU session. -/
  | toSmf (ep : EP) (ps : PsId) (transfer : Octets) (ok : Bool)
  /-- Handle the received location information (TS 23.501). -/
  | uli (v : Val)
  | invalidStart
  | malformed (ep : EP) (kind : MsgKind)
  | unexpected (ep : EP) (kind : MsgKind)
  | wrongIds

/-- Transparent transfer of the transfer IEs to the SMF of each PDU session of a
response or of a message of the NG-RAN node (the SMF handles their content,
including the secondary RAT usage information). -/
@[req "REQ-38413-8.2.1.2-064" "REQ-38413-8.2.3.2-057" "REQ-38413-8.2.4.2-012"
  "REQ-38413-8.2.5.2-001"]
def fwd (ep : EP) (ok : Bool) (is : List Item) : List AmfOut :=
  is.map fun i => AmfOut.toSmf ep i.id i.transfer ok

/-- The AMF handles the User Location Information received (TS 23.501). -/
@[req "REQ-38413-8.2.1.2-077" "REQ-38413-8.2.2.2-008" "REQ-38413-8.2.3.2-066"
  "REQ-38413-8.2.4.2-014"]
def uliOut (u : Option Val) : List AmfOut := (u.map AmfOut.uli).toList

/-- The step function of the AMF. A Modify Indication is processed whatever
other procedure is pending (clause 8.2.5.2), a response consumes the oldest
pending request, and the AMF reports the result for each PDU session of a
Modify Indication in the Modify Confirm. -/
@[req "REQ-38413-8.2.5.2-011" "REQ-38413-8.2.5.2-021" "REQ-38413-8.2.5.2-012"
  "REQ-38413-8.2.5.2-015" "REQ-38413-8.2.1.2-067"]
def amfStep (cfg : AmfCfg) (s : AmfState) : NgMsg ⊕ AmfEnv → AmfState × List (NgMsg ⊕ AmfOut)
  | .inl m =>
    let bad := fun (o : AmfOut) => (s, [Sum.inr o])
    match hdrOf m with
    | none => bad (.malformed m.ep m.kind)
    | some h =>
      if h ≠ s.ids then bad .wrongIds else
      let resp := fun (ep : EP) (q : List (List PsId)) (upd : List (List PsId) → AmfState)
          (r : Option Resp) =>
        match r with
        | none => bad (.malformed m.ep m.kind)
        | some r =>
          match q with
          | [] => bad (.unexpected m.ep m.kind)
          | _ :: rest =>
            (upd rest, (fwd ep true r.ok ++ fwd ep false r.failed ++ uliOut r.uli).map Sum.inr)
      match m.ep, m.kind with
      | .pduSessionResourceSetup, .successful =>
        resp .pduSessionResourceSetup s.setups (fun q => { s with setups := q })
          (setupResOfMsg m)
      | .pduSessionResourceRelease, .successful =>
        resp .pduSessionResourceRelease s.rels (fun q => { s with rels := q }) (relResOfMsg m)
      | .pduSessionResourceModify, .successful =>
        resp .pduSessionResourceModify s.mods (fun q => { s with mods := q }) (modResOfMsg m)
      | .pduSessionResourceNotify, .initiating =>
        match Notify.ofMsg m with
        | none => bad (.malformed m.ep m.kind)
        | some n => (s, (fwd .pduSessionResourceNotify true n.notify ++
            fwd .pduSessionResourceNotify false n.released ++ uliOut n.uli).map Sum.inr)
      | .pduSessionResourceModifyIndication, .initiating =>
        match ModInd.ofMsg m with
        | none => bad (.malformed m.ep m.kind)
        | some n => ({ s with inds := s.inds ++ [n.items.map (·.id)] },
            (fwd .pduSessionResourceModifyIndication true n.items ++ uliOut n.uli).map Sum.inr)
      | ep, k => bad (.unexpected ep k)
  | .inr (.startSetup nas paging items resendAmbr) =>
    if items.isEmpty then (s, [.inr .invalidStart]) else
    let sendAmbr := (!s.ambrSent || resendAmbr) && cfg.ueAmbr.isSome
    let msg := SetupReq.toMsg ⟨s.ids, paging, nas, items, if sendAmbr then cfg.ueAmbr else none,
      cfg.sliceAmbr⟩
    ({ s with ambrSent := s.ambrSent || sendAmbr, setups := s.setups ++ [items.map (·.id)] },
      [.inl msg])
  | .inr (.startRelease nas paging items) =>
    if items.isEmpty then (s, [.inr .invalidStart]) else
    ({ s with rels := s.rels ++ [items.map (·.id)] },
      [.inl (RelCmd.toMsg ⟨s.ids, paging, nas, items⟩)])
  | .inr (.startModify paging items) =>
    if items.isEmpty then (s, [.inr .invalidStart]) else
    ({ s with mods := s.mods ++ [items.map (·.id)] }, [.inl (ModReq.toMsg ⟨s.ids, paging, items⟩)])
  | .inr (.smfResult ans) =>
    match s.inds with
    | [] => (s, [.inr (.unexpected .pduSessionResourceModifyIndication .successful)])
    | ids :: rest =>
      let ok := ids.filterMap fun i => match ans i with | .ok t => some (Item.plain i t) | _ => none
      let bad := ids.filterMap fun i => match ans i with | .fail t => some (Item.plain i t) | _ => none
      ({ s with inds := rest }, [.inl (modCfmMsg ⟨s.ids, ok, bad, none⟩)])

/-- The AMF machine of one UE-associated logical connection. -/
def amf (cfg : AmfCfg) (ids : Hdr) : Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut) where
  init := { ids := ids }
  step := amfStep cfg

end FiveGLean.TS38413.PduSession
