/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import FiveGLean.Core.Compose
import FiveGLean.TS38413.PduSession.Theorems

/-!
# PDU session group: the request/response ledger of the NG-RAN node

For the NG-RAN node machine `PduSession.gnb` of one UE-associated logical connection, alone, with
the log `R` of the messages it received and the log `S` of the messages it sent:

* a *request key* is the set of PDU session identifiers of an accepted request (a PDU SESSION
  RESOURCE SETUP REQUEST, MODIFY REQUEST or RELEASE COMMAND carrying the UE NGAP ID pair of the
  connection);
* a *response key* is the set of PDU session identifiers of a response message (both lists);
* the ledger `GLedger` says that the responses sent, together with the requests still in progress
  (`Pend`), are a permutation of the accepted requests received: a bijection between the responses
  sent and a subset of the requests received that preserves the set of PDU sessions, the rest being
  in progress. One request is answered at most once, and a response exists only for a request.

`gnb_ledger_stable` is the one-step preservation; `Composition/PduSession.lean` lifts it to the
connected machines.
-/

namespace FiveGLean.TS38413.Composition.Pdu

open FiveGLean.Core FiveGLean.TS38413.PduSession

/-! ## Keys -/

/-- The derived `BEq` of the procedure codes is lawful (needed to reason on the guards of the views). -/
instance epLawfulBEq : LawfulBEq EP where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))
  rfl {a} := by cases a <;> rfl

instance msgKindLawfulBEq : LawfulBEq MsgKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))
  rfl {a} := by cases a <;> rfl

/-- Set of PDU session identifiers of a list of items. -/
def keyOf (is : List Item) : Finset Nat := (is.map (·.id)).toFinset

/-- Set of PDU session identifiers of a response (successful and failed lists). -/
def respKey (r : Resp) : Finset Nat := keyOf (r.ok ++ r.failed)

/-- Set of PDU session identifiers of a request in progress. -/
def pendKey {T : Type} (p : Pend T) : Finset Nat := (p.entries.map (·.id)).toFinset

/-- The three procedures answered by a response of the NG-RAN node. -/
inductive Proc where
  | setup | modify | release
  deriving DecidableEq, Repr

def Proc.reqEp : Proc → EP
  | .setup => .pduSessionResourceSetup
  | .modify => .pduSessionResourceModify
  | .release => .pduSessionResourceRelease

/-- The message is a response (successful outcome message) of the procedure. -/
def isResp (p : Proc) (m : NgMsg) : Bool := m.ep == p.reqEp && m.kind == .successful

/-- The message is a request (initiating message) of the procedure. -/
def isReq (p : Proc) (m : NgMsg) : Bool := m.ep == p.reqEp && m.kind == .initiating

/-- The response message of a procedure built from a response view. -/
def Proc.respMsg : Proc → Resp → NgMsg
  | .setup => setupResMsg
  | .modify => modResMsg
  | .release => relResMsg

/-- Identifiers of the items of the request message `m` of procedure `p`, if `m` is a well-formed
request of `p` carrying the UE NGAP ID pair `ids`. -/
def reqKey (ids : Hdr) (p : Proc) (m : NgMsg) : List (Finset Nat) :=
  match p with
  | .setup => match SetupReq.ofMsg m with
    | some r => if r.hdr = ids then [keyOf r.items] else []
    | none => []
  | .modify => match ModReq.ofMsg m with
    | some r => if r.hdr = ids then [keyOf r.items] else []
    | none => []
  | .release => match RelCmd.ofMsg m with
    | some r => if r.hdr = ids then [keyOf r.items] else []
    | none => []

/-- The requests in progress of procedure `p` (the Release Command is answered at once). -/
def Proc.pend (p : Proc) (s : GnbState) : List (Finset Nat) :=
  match p with
  | .setup => s.setups.map pendKey
  | .modify => s.mods.map pendKey
  | .release => []

/-- The ledger of one procedure. -/
def Ledger (ids : Hdr) (p : Proc) (s : GnbState) (R S : List NgMsg) : Prop :=
  ∃ rs : List Resp, S.filter (isResp p) = rs.map p.respMsg ∧
    List.Perm (rs.map respKey ++ p.pend s) (R.flatMap (reqKey ids p))

/-- The ledger of the NG-RAN node for the three procedures, with the identity of the connection and
the well-formedness of the requests in progress. -/
structure GLedger (ids : Hdr) (s : GnbState) (R S : List NgMsg) : Prop where
  idsEq : s.ids = ids
  wf : Wf s
  setup : Ledger ids .setup s R S
  modify : Ledger ids .modify s R S
  release : Ledger ids .release s R S

/-! ## One step -/

/-- What one step of the node does to the ledger of `p`: the messages it sends (`ms`) contain
responses `rs` of `p`, and the requests in progress change as the new requests `nw` and the
responses say. -/
def Delta (p : Proc) (s s' : GnbState) (ms : List NgMsg) (nw : List (Finset Nat)) : Prop :=
  ∃ rs : List Resp, ms.filter (isResp p) = rs.map p.respMsg ∧
    List.Perm (rs.map respKey ++ p.pend s') (p.pend s ++ nw)

theorem Ledger.step {ids : Hdr} {p : Proc} {s s' : GnbState} {R S ms : List NgMsg}
    {nw : List (Finset Nat)} {R' : List NgMsg} (hR : R'.flatMap (reqKey ids p) = R.flatMap (reqKey ids p) ++ nw)
    (h : Ledger ids p s R S) (d : Delta p s s' ms nw) : Ledger ids p s' R' (S ++ ms) := by
  obtain ⟨rs, h1, h2⟩ := h
  obtain ⟨rs', d1, d2⟩ := d
  refine ⟨rs ++ rs', ?_, ?_⟩
  · rw [List.filter_append, h1, d1, List.map_append]
  · rw [hR, List.map_append, List.append_assoc]
    have e : rs.map respKey ++ (p.pend s ++ nw) = (rs.map respKey ++ p.pend s) ++ nw :=
      (List.append_assoc _ _ _).symm
    exact ((List.Perm.append_left _ d2).trans (e ▸ List.Perm.refl _)).trans (h2.append_right nw)

theorem delta_idle {p : Proc} {s s' : GnbState} {ms : List NgMsg}
    (hp : ∀ m ∈ ms, isResp p m = false) (hs : p.pend s' = p.pend s) :
    Delta p s s' ms [] := by
  refine ⟨[], ?_, by simp [hs]⟩
  simpa using List.filter_eq_nil_iff.2 (fun m hm => by simpa using hp m hm)

/-! ## The response of each procedure -/

theorem peerMsgs_inr {α β : Type} (l : List β) : peerMsgs (l.map (Sum.inr : β → α ⊕ β)) = [] := by
  simp [peerMsgs, List.filterMap_map]

theorem peerMsgs_resp {α β : Type} (l : List β) (m : α) :
    peerMsgs (l.map (Sum.inr : β → α ⊕ β) ++ [Sum.inl m]) = [m] := by
  simp [peerMsgs, List.filterMap_append, List.filterMap_map]

/-- The response view built by `finishSetup`. -/
def setupRespOf (cfg : GnbCfg) (s : GnbState) (es : List (PEntry SetupTransfer))
    (ans : PsId → SetupAns) : Resp :=
  ⟨s.ids, (es.foldl (setupStep cfg ans) (s.sessions, [], [], [])).2.1,
    (es.foldl (setupStep cfg ans) (s.sessions, [], [], [])).2.2.1, cfg.uliOpt⟩

theorem finishSetup_msg_eq (cfg : GnbCfg) (s : GnbState) (es : List (PEntry SetupTransfer))
    (ans : PsId → SetupAns) :
    (finishSetup cfg s es ans).2.1 = setupResMsg (setupRespOf cfg s es ans) := rfl

theorem respKey_setupRespOf (cfg : GnbCfg) (s : GnbState) (es : List (PEntry SetupTransfer))
    (ans : PsId → SetupAns) :
    respKey (setupRespOf cfg s es ans) = (es.map (·.id)).toFinset := by
  ext i
  have := setupFold_report cfg s es ans i
  simp only [setupRespOf, respKey, keyOf, respIds, List.mem_toFinset, List.mem_map] at this ⊢
  exact this

theorem modifyStep_ids (cfg : GnbCfg) (ans : PsId → ModAns) (acc) (e : PEntry ModTransfer) (i : PsId) :
    i ∈ respIds (modifyStep cfg ans acc e) ↔ i ∈ respIds acc ∨ i = e.id := by
  unfold modifyStep
  obtain ⟨ss, ok, bad, outs⟩ := acc
  simp only [respIds]
  split
  · simp [Item.plain]; grind
  · split
    · simp [Item.plain]; grind
    · split
      · simp [Item.plain]; grind
      · simp [Item.plain]; grind

theorem modifyFold_report (cfg : GnbCfg) (ans : PsId → ModAns) (es : List (PEntry ModTransfer)) (acc)
    (i : PsId) :
    i ∈ respIds (es.foldl (modifyStep cfg ans) acc) ↔ i ∈ respIds acc ∨ i ∈ es.map (·.id) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, modifyStep_ids, List.map_cons, List.mem_cons]
    grind

/-- The response view built by `finishModify`. -/
def modifyRespOf (cfg : GnbCfg) (s : GnbState) (es : List (PEntry ModTransfer))
    (ans : PsId → ModAns) : Resp :=
  ⟨s.ids, (es.foldl (modifyStep cfg ans) (s.sessions, [], [], [])).2.1,
    (es.foldl (modifyStep cfg ans) (s.sessions, [], [], [])).2.2.1, cfg.uliOpt⟩

theorem finishModify_msg_eq (cfg : GnbCfg) (s : GnbState) (es : List (PEntry ModTransfer))
    (ans : PsId → ModAns) :
    (finishModify cfg s es ans).2.1 = modResMsg (modifyRespOf cfg s es ans) := rfl

theorem respKey_modifyRespOf (cfg : GnbCfg) (s : GnbState) (es : List (PEntry ModTransfer))
    (ans : PsId → ModAns) :
    respKey (modifyRespOf cfg s es ans) = (es.map (·.id)).toFinset := by
  ext i
  have := modifyFold_report cfg ans es (s.sessions, [], [], []) i
  simp only [modifyRespOf, respKey, keyOf, respIds, List.mem_toFinset, List.mem_map] at this ⊢
  simpa using this

theorem doRelease_resp (cfg : GnbCfg) (s : GnbState) (r : RelCmd) :
    ∃ r', (doRelease cfg s r).2.1 = relResMsg r' ∧ respKey r' = keyOf r.items := by
  unfold doRelease
  dsimp only
  refine ⟨_, rfl, ?_⟩
  ext i
  simp [respKey, keyOf, dedup, Item.plain, List.mem_eraseDups]

/-! ## Request keys -/

theorem setupReq_hdr {m : NgMsg} {r : SetupReq} (h : SetupReq.ofMsg m = some r) :
    hdrOf m = some r.hdr := by
  simp only [SetupReq.ofMsg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, a, ha, _, _, h⟩ := h
  rw [Option.some.injEq] at h
  subst h
  exact ha

theorem modReq_hdr {m : NgMsg} {r : ModReq} (h : ModReq.ofMsg m = some r) :
    hdrOf m = some r.hdr := by
  simp only [ModReq.ofMsg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, a, ha, _, _, h⟩ := h
  rw [Option.some.injEq] at h
  subst h
  exact ha

theorem relCmd_hdr {m : NgMsg} {r : RelCmd} (h : RelCmd.ofMsg m = some r) :
    hdrOf m = some r.hdr := by
  simp only [RelCmd.ofMsg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, a, ha, _, _, h⟩ := h
  rw [Option.some.injEq] at h
  subst h
  exact ha

/-- A message that does not carry the pair of the connection is no accepted request. -/
theorem reqKey_nil {ids : Hdr} {p : Proc} {m : NgMsg} (h : hdrOf m ≠ some ids) :
    reqKey ids p m = [] := by
  cases p <;> simp only [reqKey]
  · split
    · rename_i r hr
      have := setupReq_hdr hr
      split
      · rename_i e; exact absurd (e ▸ this) h
      · rfl
    · rfl
  · split
    · rename_i r hr
      have := modReq_hdr hr
      split
      · rename_i e; exact absurd (e ▸ this) h
      · rfl
    · rfl
  · split
    · rename_i r hr
      have := relCmd_hdr hr
      split
      · rename_i e; exact absurd (e ▸ this) h
      · rfl
    · rfl

theorem isResp_respMsg (p q : Proc) (r : Resp) : isResp p (q.respMsg r) = decide (p = q) := by
  cases p <;> cases q <;>
    simp [isResp, Proc.reqEp, Proc.respMsg, setupResMsg, modResMsg, relResMsg, Resp.toMsg]

theorem isResp_other (p : Proc) (m : NgMsg) (h : m.kind ≠ .successful) : isResp p m = false := by
  cases hkd : m.kind <;> simp_all [isResp]

/-- A response of the procedure `p` answers one request: the key of the response is the key of a
request in progress (which goes away) or of the new request. -/
theorem delta_ans {p : Proc} {s s' : GnbState} {r' : Resp} {nw : List (Finset Nat)}
    (h : List.Perm ([respKey r'] ++ p.pend s') (p.pend s ++ nw)) :
    Delta p s s' [p.respMsg r'] nw := by
  refine ⟨[r'], ?_, by simpa using h⟩
  simp [isResp_respMsg]

/-- A response of another procedure does not concern the ledger of `p`. -/
theorem delta_oth {p q : Proc} {s s' : GnbState} {r' : Resp} (hq : p ≠ q)
    (h : p.pend s' = p.pend s) : Delta p s s' [q.respMsg r'] [] := by
  refine delta_idle ?_ h
  simp [isResp_respMsg, hq]

/-- A Setup Request: answered at once (one Setup Response) or put in progress. -/
theorem onSetupReq_delta (cfg : GnbCfg) (s : GnbState) (r : SetupReq) (p : Proc) :
    Delta p s (onSetupReq cfg s r).1 (peerMsgs (onSetupReq cfg s r).2)
      (if p = .setup then [keyOf r.items] else []) := by
  have hk : ∀ (c : GnbCfg) (x : GnbState),
      ((r.items.map (setupEntry c (x.sessions.map (·.id)) (dupIds (r.items.map (·.id))))).map
        (·.id)).toFinset = keyOf r.items := by
    intro c x; simp [keyOf, List.map_map, Function.comp_def, setupEntry]
  unfold onSetupReq
  dsimp only
  split
  · rw [peerMsgs_resp, finishSetup_msg_eq]
    have hst := finishSetup_state cfg
      { s with ueAmbr := s.ueAmbr || r.ueAmbr.isSome,
               sliceAmbr := s.sliceAmbr || (r.sliceAmbr.isSome && cfg.supportsSliceAmbr),
               paging := r.paging.orElse fun _ => s.paging }
      (r.items.map (setupEntry cfg (s.sessions.map (·.id)) (dupIds (r.items.map (·.id)))))
      (fun _ => .fail cfg.causes.noResources)
    simp only at hst
    cases p
    · exact delta_ans (p := .setup) (by
        simp only [Proc.pend, hst.2.1, respKey_setupRespOf, hk, ite_true]
        exact List.perm_append_comm.trans (by simp))
    · exact delta_oth (q := .setup) (by decide) (congrArg (List.map pendKey) hst.2.2.1)
    · exact delta_oth (q := .setup) (by decide) (by simp [Proc.pend])
  · rw [peerMsgs_inr]
    cases p
    · refine ⟨[], by simp, ?_⟩
      simp only [Proc.pend, List.map_append, List.map_cons, List.map_nil, List.map_nil, ite_true]
      rw [show pendKey (⟨s.nextTag, _⟩ : Pend SetupTransfer) = keyOf r.items from hk cfg s]
      exact List.perm_append_comm.trans (by simp)
    · exact delta_idle (by simp) (by simp [Proc.pend])
    · exact delta_idle (by simp) (by simp [Proc.pend])

/-- The Modify Request: answered at once or put in progress. -/
theorem onModReq_delta (cfg : GnbCfg) (s : GnbState) (r : ModReq) (p : Proc) :
    Delta p s (onModReq cfg s r).1 (peerMsgs (onModReq cfg s r).2)
      (if p = .modify then [keyOf r.items] else []) := by
  have hk : ∀ (c : GnbCfg) (x : GnbState),
      ((r.items.map (modEntry c (x.sessions.map (·.id)) (dupIds (r.items.map (·.id))))).map
        (·.id)).toFinset = keyOf r.items := by
    intro c x; simp [keyOf, List.map_map, Function.comp_def, modEntry]
  unfold onModReq
  dsimp only
  split
  · rw [peerMsgs_resp, finishModify_msg_eq]
    have hst := finishModify_state cfg
      { s with paging := r.paging.orElse fun _ => s.paging }
      (r.items.map (modEntry cfg (s.sessions.map (·.id)) (dupIds (r.items.map (·.id)))))
      (fun _ => .fail cfg.causes.noResources)
    simp only at hst
    cases p
    · exact delta_oth (q := .modify) (by decide) (congrArg (List.map pendKey) hst.2.1)
    · exact delta_ans (p := .modify) (by
        simp only [Proc.pend, hst.2.2.1, respKey_modifyRespOf, hk, ite_true]
        exact List.perm_append_comm.trans (by simp))
    · exact delta_oth (q := .modify) (by decide) (by simp [Proc.pend])
  · rw [peerMsgs_inr]
    cases p
    · exact delta_idle (by simp) (by simp [Proc.pend])
    · refine ⟨[], by simp, ?_⟩
      simp only [Proc.pend, List.map_append, List.map_cons, List.map_nil, List.map_nil, ite_true]
      rw [show pendKey (⟨s.nextTag, _⟩ : Pend ModTransfer) = keyOf r.items from hk cfg s]
      exact List.perm_append_comm.trans (by simp)
    · exact delta_idle (by simp) (by simp [Proc.pend])

/-- The Release Command is answered at once. -/
theorem doRelease_delta (cfg : GnbCfg) (s : GnbState) (r : RelCmd) (p : Proc) :
    Delta p s (doRelease cfg s r).1
      (peerMsgs ((doRelease cfg s r).2.2.map Sum.inr ++ [Sum.inl (doRelease cfg s r).2.1]))
      (if p = .release then [keyOf r.items] else []) := by
  obtain ⟨r', hm, hk⟩ := doRelease_resp cfg s r
  rw [peerMsgs_resp, hm]
  have hst := doRelease_state cfg s r
  cases p
  · exact delta_oth (q := .release) (by decide) (congrArg (List.map pendKey) hst.2.1)
  · exact delta_oth (q := .release) (by decide) (congrArg (List.map pendKey) hst.2.2.1)
  · exact delta_ans (p := .release) (by simp [Proc.pend, hk])

/-! ## Requests in progress and the environment's answers -/

theorem perm_find_filter {T : Type} (l : List (Pend T)) (t : Nat) (q : Pend T)
    (hn : (l.map (·.tag)).Nodup) (hf : l.find? (·.tag == t) = some q) :
    List.Perm l (q :: l.filter (·.tag != t)) := by
  induction l with
  | nil => simp at hf
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hx : x.tag = t
    · rw [List.find?_cons_of_pos (by simpa using hx)] at hf
      cases hf
      have : l.filter (·.tag != t) = l := by
        apply List.filter_eq_self.2
        intro y hy
        have : y.tag ≠ t := fun h => hn.1 (List.mem_map.2 ⟨y, hy, h.trans hx.symm⟩)
        simpa using this
      rw [List.filter_cons_of_neg (by simp [hx]), this]
    · rw [List.find?_cons_of_neg (by simpa using hx)] at hf
      rw [List.filter_cons_of_pos (by simpa using hx)]
      exact (List.Perm.cons x (ih hn.2 hf)).trans (List.Perm.swap _ _ _)

theorem peerMsgs_spurious {α β : Type} (x : β) : peerMsgs [(Sum.inr x : α ⊕ β)] = [] := by
  simp [peerMsgs]

/-- The answer of the environment for a Setup Request in progress consumes it and sends its
response. -/
theorem onSetupDone_delta (cfg : GnbCfg) (s : GnbState) (tag : Nat) (ans : PsId → SetupAns)
    (hw : Wf s) (p : Proc) :
    Delta p s (onSetupDone cfg s tag ans).1 (peerMsgs (onSetupDone cfg s tag ans).2) [] := by
  unfold onSetupDone
  split
  · rw [peerMsgs_spurious]
    exact delta_idle (by simp) rfl
  · rename_i q hq
    rw [peerMsgs_resp, finishSetup_msg_eq]
    have hst := finishSetup_state cfg { s with setups := s.setups.filter (·.tag != tag) } q.entries ans
    simp only at hst
    cases p
    · refine delta_ans (p := .setup) ?_
      have hp := (perm_find_filter s.setups tag q hw.1 hq).map pendKey
      simp only [Proc.pend, hst.2.1, respKey_setupRespOf, List.append_nil]
      refine List.Perm.trans ?_ hp.symm
      simp [pendKey]
    · exact delta_oth (q := .setup) (by decide) (congrArg (List.map pendKey) hst.2.2.1)
    · exact delta_oth (q := .setup) (by decide) (by simp [Proc.pend])

theorem failEntries_ids {T : Type} (c : Cause) (es : List (PEntry T)) :
    (failEntries c es).map (·.id) = es.map (·.id) := by
  simp only [failEntries, List.map_map]
  apply List.map_congr_left
  intro e _
  cases hb : e.body <;> simp [hb]

theorem filter_isResp_map {p q : Proc} (rs : List Resp) :
    (rs.map q.respMsg).filter (isResp p) = if p = q then rs.map q.respMsg else [] := by
  by_cases h : p = q
  · subst h
    simp only [ite_true]
    exact List.filter_eq_self.2 (fun m hm => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hm; simp [isResp_respMsg])
  · simp only [h, ite_false]
    exact List.filter_eq_nil_iff.2 (fun m hm => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hm; simp [isResp_respMsg, h])

/-- A handover answers every request in progress at once. -/
theorem onHandover_delta (cfg : GnbCfg) (s : GnbState) (k : HoKind) (p : Proc) :
    Delta p s (onHandover cfg s k).1 (peerMsgs (onHandover cfg s k).2) [] := by
  unfold onHandover
  by_cases h : (s.setups.isEmpty && s.mods.isEmpty) = true
  · rw [ite_eq_left h, peerMsgs_spurious]
    exact delta_idle (by simp) rfl
  · rw [ite_eq_right h]
    dsimp only
    set rsS := s.setups.map fun q => setupRespOf cfg s (failEntries k.cause q.entries) (fun _ => .fail k.cause)
    set rsM := s.mods.map fun q => modifyRespOf cfg s (failEntries k.cause q.entries) (fun _ => .fail k.cause)
    have hms : peerMsgs ((s.setups.map fun q => (Sum.inl (finishSetup cfg s (failEntries k.cause q.entries)
          (fun _ => .fail k.cause)).2.1 : NgMsg ⊕ GnbOut)) ++
        (s.mods.map fun q => (Sum.inl (finishModify cfg s (failEntries k.cause q.entries)
          (fun _ => .fail k.cause)).2.1 : NgMsg ⊕ GnbOut)) ++ [Sum.inr GnbOut.startHandover]) =
        rsS.map Proc.setup.respMsg ++ rsM.map Proc.modify.respMsg := by
      simp [peerMsgs, List.filterMap_append, List.filterMap_map, Function.comp_def, rsS, rsM,
        setupRespOf, modifyRespOf, finishSetup_msg_eq, finishModify_msg_eq, Proc.respMsg]
    have kS : rsS.map respKey = s.setups.map pendKey := by
      simp only [rsS, List.map_map]
      apply List.map_congr_left
      intro q _
      simp [respKey_setupRespOf, failEntries_ids, pendKey]
    have kM : rsM.map respKey = s.mods.map pendKey := by
      simp only [rsM, List.map_map]
      apply List.map_congr_left
      intro q _
      simp [respKey_modifyRespOf, failEntries_ids, pendKey]
    rw [hms]
    cases p
    · refine ⟨rsS, ?_, ?_⟩
      · rw [List.filter_append, filter_isResp_map, filter_isResp_map]
        simp
      · simp [Proc.pend, kS]
    · refine ⟨rsM, ?_, ?_⟩
      · rw [List.filter_append, filter_isResp_map, filter_isResp_map]
        simp
      · simp [Proc.pend, kM]
    · refine ⟨[], ?_, by simp [Proc.pend]⟩
      rw [List.filter_append, filter_isResp_map, filter_isResp_map]
      simp

theorem onModCfm_delta (cfg : GnbCfg) (s : GnbState) (c : Resp) (p : Proc) :
    Delta p s (onModCfm cfg s c).1 (peerMsgs (onModCfm cfg s c).2) [] := by
  unfold onModCfm
  split
  · rw [peerMsgs_spurious]
    exact delta_idle (by simp) rfl
  · rename_i ps rest hi
    show Delta p s (applyConfirm cfg { s with inds := rest } ps c).1
      (peerMsgs ((applyConfirm cfg { s with inds := rest } ps c).2.map Sum.inr)) []
    rw [peerMsgs_inr]
    have h := applyConfirm_state cfg { s with inds := rest } ps c
    refine delta_idle (by simp) ?_
    cases p
    · exact congrArg (List.map pendKey) h.2.1
    · exact congrArg (List.map pendKey) h.2.2.1
    · rfl

theorem onNotify_delta (cfg : GnbCfg) (s : GnbState) (f : List (PsId × NotifyTr))
    (r : List (PsId × NotifyRel)) (p : Proc) :
    Delta p s (onNotify cfg s f r).1 (peerMsgs (onNotify cfg s f r).2) [] := by
  unfold onNotify
  dsimp only
  split
  · exact delta_idle (by simp [peerMsgs]) (by cases p <;> rfl)
  · refine delta_idle ?_ (by cases p <;> rfl)
    intro m hm
    simp only [peerMsgs, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hm
    subst hm
    exact isResp_other _ _ (by simp [Notify.toMsg])

theorem onModInd_delta (cfg : GnbCfg) (s : GnbState) (i : List (PsId × ModIndTr)) (p : Proc) :
    Delta p s (onModInd cfg s i).1 (peerMsgs (onModInd cfg s i).2) [] := by
  unfold onModInd
  dsimp only
  split
  · exact delta_idle (by simp [peerMsgs]) (by cases p <;> rfl)
  · refine delta_idle ?_ (by cases p <;> rfl)
    intro m hm
    simp only [peerMsgs, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hm
    subst hm
    exact isResp_other _ _ (by simp [ModInd.toMsg])

/-- Two successive steps that expect no new answer compose. -/
theorem Delta.trans {p : Proc} {s s1 s2 : GnbState} {ms ms' : List NgMsg}
    (h1 : Delta p s s1 ms []) (h2 : Delta p s1 s2 ms' []) : Delta p s s2 (ms ++ ms') [] := by
  obtain ⟨rs, a1, a2⟩ := h1
  obtain ⟨rs', b1, b2⟩ := h2
  refine ⟨rs ++ rs', by rw [List.filter_append, a1, b1, List.map_append], ?_⟩
  rw [List.append_nil] at a2 b2 ⊢
  rw [List.map_append, List.append_assoc]
  exact (List.Perm.append_left _ b2).trans a2

theorem peerMsgs_append (a b : List (NgMsg ⊕ GnbOut)) :
    peerMsgs (a ++ b) = peerMsgs a ++ peerMsgs b := by
  simp [peerMsgs, List.filterMap_append]

/-- The procedures started after a user plane failure are requests of the node: they answer
nothing and leave the requests in progress unchanged. -/
theorem startUpFailureProcs_delta (cfg : GnbCfg) (s : GnbState) (es : List (PEntry ModTransfer))
    (o : List GnbOut) (p : Proc) :
    Delta p s (startUpFailureProcs cfg s es o).1 (peerMsgs (startUpFailureProcs cfg s es o).2) [] := by
  have idle : ∀ s : GnbState, Delta p s s [] [] := fun s =>
    delta_idle (by simp) (by cases p <;> rfl)
  unfold startUpFailureProcs
  dsimp only
  rw [peerMsgs_append]
  split <;> split <;> first
    | exact Delta.trans (idle _) (idle _)
    | exact Delta.trans (idle _) (onModInd_delta cfg _ _ p)
    | exact Delta.trans (onNotify_delta cfg _ _ _ p) (idle _)
    | exact Delta.trans (onNotify_delta cfg _ _ _ p) (onModInd_delta cfg _ _ p)

theorem onModifyDone_delta (cfg : GnbCfg) (s : GnbState) (tag : Nat) (ans : PsId → ModAns)
    (hw : Wf s) (p : Proc) :
    Delta p s (onModifyDone cfg s tag ans).1 (peerMsgs (onModifyDone cfg s tag ans).2) [] := by
  unfold onModifyDone
  split
  · rw [peerMsgs_spurious]
    exact delta_idle (by simp) rfl
  · rename_i q hq
    dsimp only
    rw [peerMsgs_append, peerMsgs_resp, finishModify_msg_eq]
    have hst := finishModify_state cfg { s with mods := s.mods.filter (·.tag != tag) } q.entries ans
    simp only at hst
    refine Delta.trans ?_ (startUpFailureProcs_delta cfg _ q.entries _ p)
    cases p
    · exact delta_oth (q := .modify) (by decide) (congrArg (List.map pendKey) hst.2.1)
    · refine delta_ans (p := .modify) ?_
      have hp := (perm_find_filter s.mods tag q hw.2.2.1 hq).map pendKey
      simp only [Proc.pend, hst.2.2.1, respKey_modifyRespOf, List.append_nil]
      refine List.Perm.trans ?_ hp.symm
      simp [pendKey]
    · exact delta_oth (q := .modify) (by decide) (by simp [Proc.pend])

/-! ## All inputs of the NG-RAN node -/

theorem Delta.nw_eq {p : Proc} {s s' : GnbState} {ms : List NgMsg} {nw nw' : List (Finset Nat)}
    (h : Delta p s s' ms nw) (e : nw = nw') : Delta p s s' ms nw' := e ▸ h

theorem reqKey_setup_some {ids : Hdr} {m : NgMsg} {r : SetupReq} (hr : SetupReq.ofMsg m = some r)
    (hh : r.hdr = ids) : reqKey ids .setup m = [keyOf r.items] := by simp [reqKey, hr, hh]

theorem reqKey_modify_some {ids : Hdr} {m : NgMsg} {r : ModReq} (hr : ModReq.ofMsg m = some r)
    (hh : r.hdr = ids) : reqKey ids .modify m = [keyOf r.items] := by simp [reqKey, hr, hh]

theorem reqKey_release_some {ids : Hdr} {m : NgMsg} {r : RelCmd} (hr : RelCmd.ofMsg m = some r)
    (hh : r.hdr = ids) : reqKey ids .release m = [keyOf r.items] := by simp [reqKey, hr, hh]

theorem reqKey_ep_ne {ids : Hdr} {p : Proc} {m : NgMsg} (h : m.ep ≠ p.reqEp) :
    reqKey ids p m = [] := by
  cases p <;> simp only [Proc.reqEp] at h <;> simp [reqKey, SetupReq.ofMsg, ModReq.ofMsg,
    RelCmd.ofMsg, h]

theorem reqKey_none {ids : Hdr} {p : Proc} {m : NgMsg}
    (h : match p with
      | .setup => SetupReq.ofMsg m = none
      | .modify => ModReq.ofMsg m = none
      | .release => RelCmd.ofMsg m = none) : reqKey ids p m = [] := by
  cases p <;> simp_all [reqKey]

/-- The keys of the requests accepted among the inputs of the node. -/
def newKeys (ids : Hdr) (p : Proc) : NgMsg ⊕ GnbEnv → List (Finset Nat)
  | .inl m => reqKey ids p m
  | .inr _ => []

/-- One step of the NG-RAN node, whatever the input: the ledger of every procedure moves as `Delta`
says. -/
theorem gnb_delta (cfg : GnbCfg) (s : GnbState) (i : NgMsg ⊕ GnbEnv) (hw : Wf s) (p : Proc) :
    Delta p s (gnbStep cfg s i).1 (peerMsgs (gnbStep cfg s i).2) (newKeys s.ids p i) := by
  rcases i with m | e
  · show Delta p s (onMsg cfg s m).1 (peerMsgs (onMsg cfg s m).2) (reqKey s.ids p m)
    have bad : ∀ (o : GnbOut), reqKey s.ids p m = [] →
        Delta p s (s, ([Sum.inr o] : List (NgMsg ⊕ GnbOut))).1
          (peerMsgs (s, ([Sum.inr o] : List (NgMsg ⊕ GnbOut))).2) (reqKey s.ids p m) := by
      intro o h
      rw [h]
      exact delta_idle (by simp [peerMsgs]) rfl
    unfold onMsg
    dsimp only
    split
    · rename_i hh
      exact bad _ (reqKey_nil (by simp [hh]))
    · rename_i h hh
      split
      · rename_i hne
        exact bad _ (reqKey_nil (by simp [hh, hne]))
      · rename_i hne
        have hne : h = s.ids := by simpa using hne
        subst hne
        split
        · rename_i hep hk
          split
          · rename_i hn
            refine bad _ (reqKey_none ?_)
            cases p <;> simp [hn, ModReq.ofMsg, RelCmd.ofMsg, hep]
          · rename_i r hr
            have hh' : r.hdr = s.ids := Option.some.inj ((setupReq_hdr hr).symm.trans hh)
            cases p
            · rw [reqKey_setup_some hr hh']
              exact (onSetupReq_delta cfg s r .setup).nw_eq (by simp)
            · rw [reqKey_ep_ne (by simp [hep, Proc.reqEp])]
              exact (onSetupReq_delta cfg s r .modify).nw_eq (by simp)
            · rw [reqKey_ep_ne (by simp [hep, Proc.reqEp])]
              exact (onSetupReq_delta cfg s r .release).nw_eq (by simp)
        · rename_i hep hk
          split
          · rename_i hn
            refine bad _ (reqKey_none ?_)
            cases p <;> simp [hn, ModReq.ofMsg, SetupReq.ofMsg, hep]
          · rename_i r hr
            have hh' : r.hdr = s.ids := Option.some.inj ((relCmd_hdr hr).symm.trans hh)
            cases p
            · rw [reqKey_ep_ne (by simp [hep, Proc.reqEp])]
              exact (doRelease_delta cfg s r .setup).nw_eq (by simp)
            · rw [reqKey_ep_ne (by simp [hep, Proc.reqEp])]
              exact (doRelease_delta cfg s r .modify).nw_eq (by simp)
            · rw [reqKey_release_some hr hh']
              exact (doRelease_delta cfg s r .release).nw_eq (by simp)
        · rename_i hep hk
          split
          · rename_i hn
            refine bad _ (reqKey_none ?_)
            cases p <;> simp [hn, RelCmd.ofMsg, SetupReq.ofMsg, hep]
          · rename_i r hr
            have hh' : r.hdr = s.ids := Option.some.inj ((modReq_hdr hr).symm.trans hh)
            cases p
            · rw [reqKey_ep_ne (by simp [hep, Proc.reqEp])]
              exact (onModReq_delta cfg s r .setup).nw_eq (by simp)
            · rw [reqKey_modify_some hr hh']
              exact (onModReq_delta cfg s r .modify).nw_eq (by simp)
            · rw [reqKey_ep_ne (by simp [hep, Proc.reqEp])]
              exact (onModReq_delta cfg s r .release).nw_eq (by simp)
        · rename_i hep hk
          split
          · rename_i hn
            exact bad _ (reqKey_ep_ne (by cases p <;> simp [Proc.reqEp, hep]))
          · rename_i c hc
            rw [reqKey_ep_ne (by cases p <;> simp [Proc.reqEp, hep])]
            exact onModCfm_delta cfg s c p
        · exact bad _ (by
            rename_i ep k n1 n2 n3 n4
            cases p <;> apply reqKey_none <;>
              simp [SetupReq.ofMsg, ModReq.ofMsg, RelCmd.ofMsg] <;> intros <;> simp_all)
  · rcases e with ⟨t, a⟩ | ⟨t, a⟩ | k | ⟨f, r⟩ | i
    · exact onSetupDone_delta cfg s t a hw p
    · exact onModifyDone_delta cfg s t a hw p
    · exact onHandover_delta cfg s k p
    · exact onNotify_delta cfg s f r p
    · exact onModInd_delta cfg s i p

/-! ## The ledger is stable -/

theorem GLedger.init (cfg : GnbCfg) (ids : Hdr) : GLedger ids (gnb cfg ids).init [] [] :=
  ⟨rfl, gnb_wf_init cfg ids, ⟨[], by simp, by simp [Proc.pend, gnb]⟩, ⟨[], by simp, by simp [Proc.pend, gnb]⟩,
    ⟨[], by simp, by simp [Proc.pend]⟩⟩

/-- One step of the NG-RAN node preserves the ledger, when the log of the received messages grows
by the message that was delivered (if the input is a message) and the log of the sent messages by
the messages the step sends. -/
theorem GLedger.step (cfg : GnbCfg) {ids : Hdr} {s : GnbState} {R S : List NgMsg}
    (h : GLedger ids s R S) (i : NgMsg ⊕ GnbEnv) {R' : List NgMsg}
    (hR : ∀ p, R'.flatMap (reqKey ids p) = R.flatMap (reqKey ids p) ++ newKeys ids p i) :
    GLedger ids (gnbStep cfg s i).1 R' (S ++ peerMsgs (gnbStep cfg s i).2) := by
  have hd := fun p => gnb_delta cfg s i h.wf p
  have hid : s.ids = ids := h.idsEq
  subst hid
  exact ⟨(gnbStep_ids cfg s i).trans rfl, gnb_wf cfg s.ids s i h.wf,
    Ledger.step (hR .setup) h.setup (hd .setup),
    Ledger.step (hR .modify) h.modify (hd .modify),
    Ledger.step (hR .release) h.release (hd .release)⟩

end FiveGLean.TS38413.Composition.Pdu
