/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionInvariants

/-!
# TS 29.244: a CP and a UP function stay consistent over any sequence of procedures

`N4Pair.step` runs one whole procedure between the two functions: the request is delivered, handled
and answered (retransmissions are handled by `UpNode.receive`, which applies a request once). The
procedures are session establishment, modification and deletion, a usage measurement, a usage
report, and the setup and release of the association, with or without session retention.

After any sequence of them:

* both functions hold the same sessions, with the same rules, and know each other's F-SEID;
* the UP function holds no session the CP function does not know;
* every measured volume is at the CP function, still pending in the UP function, or was discarded
  with its session by a release or a new setup of the association.
-/

namespace FiveGLean.TS29244

open FiveGLean.Spec

/-! ## Volumes -/

/-- Total volume of a list of usage reports. -/
def volumeOf (us : List UsageReport) : Nat := (us.map (·.volume)).sum

/-- Total volume the CP function has received. -/
def reportedVolume (s : SessionProcState) : Nat := volumeOf (s.collectedUsageReports.map Prod.snd)

/-- Volume still pending in one session. -/
def pendingOfSession (p : Seid × SessionContext) : Nat := volumeOf p.2.pendingUsageReports

/-- Total volume still pending in the UP function. -/
def pendingVolume (s : SessionProcState) : Nat := (s.sessions.map pendingOfSession).sum

theorem volumeOf_append (a b : List UsageReport) : volumeOf (a ++ b) = volumeOf a + volumeOf b := by
  simp [volumeOf]

theorem reportedVolume_add (l : List (Seid × UsageReport)) (k : Seid) (us : List UsageReport) :
    volumeOf ((l ++ us.map (fun u => (k, u))).map Prod.snd) =
      volumeOf (l.map Prod.snd) + volumeOf us := by
  simp [volumeOf, Function.comp_def]

theorem volumeOf_filter (us : List UsageReport) (keep : UsageReport → Bool) :
    volumeOf (us.filter keep) + volumeOf (us.filter fun u => !keep u) = volumeOf us := by
  induction us with
  | nil => rfl
  | cons u tl ih =>
    simp only [volumeOf, List.filter_cons] at ih ⊢
    cases keep u <;> simp <;> omega

/-- Pending volume of an optional session. -/
def pendingOpt (c : Option SessionContext) : Nat :=
  (c.map fun c => volumeOf c.pendingUsageReports).getD 0

theorem pending_set (m : List (Seid × SessionContext)) (k : Seid) (v : SessionContext) :
    ((assocSet m k v).map pendingOfSession).sum + pendingOpt (assocLookup m k) =
      (m.map pendingOfSession).sum + volumeOf v.pendingUsageReports := by
  induction m with
  | nil => simp [assocSet, assocLookup, pendingOpt, pendingOfSession]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases h : k = k'
    · subst h
      simp [assocSet, assocLookup, pendingOpt, pendingOfSession]
      omega
    · have h' : (k == k') = false := beq_eq_false_iff_ne.mpr h
      simp only [assocSet, assocLookup, h', Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons]
      omega

theorem pending_erase (m : List (Seid × SessionContext)) (k : Seid) :
    ((assocErase m k).map pendingOfSession).sum + pendingOpt (assocLookup m k) =
      (m.map pendingOfSession).sum := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases h : k = k'
    · subst h
      simp [assocErase, assocLookup, pendingOpt, pendingOfSession]
      omega
    · have h' : (k == k') = false := beq_eq_false_iff_ne.mpr h
      simp only [assocErase, assocLookup, h', Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons]
      omega

theorem pending_filter_le (m : List (Seid × SessionContext))
    (keep : Seid × SessionContext → Bool) :
    ((m.filter keep).map pendingOfSession).sum ≤ (m.map pendingOfSession).sum := by
  induction m with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : keep hd = true
    · simp only [List.filter_cons, h, ite_true, List.map_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      omega

/-! ## The procedures -/

/-- A CP function, a UP function, and the volumes measured and discarded so far. -/
structure N4Pair where
  cp : SessionProcState
  up : SessionProcState
  measured : Nat := 0
  discarded : Nat := 0

/-- One procedure between the two functions. -/
inductive N4Event where
  | establish (rules : List PfcpRule) (valid : PfcpRule → Bool)
  | modify (cpSeid : Seid) (ops : List RuleUpdateOp) (valid : PfcpRule → Bool)
      (queryUrrs : List RuleId) (queryAllUrrs : Bool)
  | delete (cpSeid : Seid)
  | measure (upSeid : Seid) (urrId : RuleId) (volume : Nat)
  | report (upSeid : Seid)
  | setup (retention : Option SessionRetentionInfo)
  | release

/-- The UP function measures traffic for a URR of a session. -/
def recordUsage (s : SessionProcState) (upSeid : Seid) (urrId : RuleId) (volume : Nat) :
    Option SessionProcState :=
  match assocLookup s.sessions upSeid with
  | none => none
  | some ctx =>
    if ctx.rules.any (fun r => r.key == (.urr, urrId)) then
      some { s with sessions := assocSet s.sessions upSeid
                      { ctx with pendingUsageReports :=
                          ctx.pendingUsageReports ++ [{ urrId, volume }] } }
    else none

/-- The UP function forgets the usage reports of a session once the CP function has them. -/
def clearPending (s : SessionProcState) (upSeid : Seid) : SessionProcState :=
  match assocLookup s.sessions upSeid with
  | none => s
  | some ctx =>
    { s with sessions := assocSet s.sessions upSeid { ctx with pendingUsageReports := [] } }

@[req "REQ-29244-6.3.2.1-001"]
def establishStep (p : N4Pair) (rules : List PfcpRule) (valid : PfcpRule → Bool) : N4Pair :=
  match buildCpSessionEstReq p.cp p.up.nodeId rules with
  | none => p
  | some (req, cp1) =>
    let res := handleUpSessionEstReq p.up valid req
    { p with cp := (handleCpSessionEstResp cp1 req.cpFseid.seid res.2).1, up := res.1 }

@[req "REQ-29244-6.3.3.1-001"]
def modifyStep (p : N4Pair) (cpSeid : Seid) (ops : List RuleUpdateOp)
    (valid : PfcpRule → Bool) (queryUrrs : List RuleId) (queryAllUrrs : Bool) : N4Pair :=
  match buildCpSessionModReq p.cp cpSeid ops true queryUrrs queryAllUrrs with
  | none => p
  | some (req, cp1) =>
    let res := handleUpSessionModReq p.up req valid
    { p with cp := (handleCpSessionModResp cp1 cpSeid res.2).1, up := res.1 }

@[req "REQ-29244-6.3.4.1-001"]
def deleteStep (p : N4Pair) (cpSeid : Seid) : N4Pair :=
  match buildCpSessionDelReq p.cp cpSeid with
  | none => p
  | some (req, cp1) =>
    let res := handleUpSessionDelReq p.up req
    { p with cp := (handleCpSessionDelResp cp1 cpSeid res.2).1, up := res.1 }

def reportStep (p : N4Pair) (upSeid : Seid) : N4Pair :=
  match assocLookup p.up.sessions upSeid with
  | none => p
  | some ctx =>
    match buildUpSessionReportReq p.up upSeid
        { reportKind := 1, usageReports := ctx.pendingUsageReports } with
    | none => p
    | some (req, up1) =>
      let res := handleCpSessionReportReq p.cp req
      { p with
        cp := res.1
        up := if res.2.cause.isSuccess then clearPending up1 upSeid else up1 }

def setupStep (p : N4Pair) (retention : Option SessionRetentionInfo) : N4Pair :=
  let (req, cp1) := buildCpAssocSetupReq p.cp retention
  match handleUpAssocSetupReq p.up p.cp.localIp req with
  | (up1, .setupResponse resp) =>
    { p with
      cp := handleCpAssocSetupResp cp1 p.up.localIp resp retention
      up := up1
      discarded := p.discarded + (pendingVolume p.up - pendingVolume up1) }
  | (up1, .versionNotSupported _) => { p with cp := cp1, up := up1 }

def releaseStep (p : N4Pair) : N4Pair :=
  let (req, cp1) := buildCpAssocReleaseReq p.cp
  let res := handleUpAssocReleaseReq p.up req
  { p with
    cp := handleCpAssocReleaseResp cp1 res.2
    up := res.1
    discarded := p.discarded + (pendingVolume p.up - pendingVolume res.1) }

/-- Run one procedure. -/
def N4Pair.step (p : N4Pair) : N4Event → N4Pair
  | .establish rules valid => establishStep p rules valid
  | .modify k ops valid query all => modifyStep p k ops valid query all
  | .delete k => deleteStep p k
  | .measure k urr v =>
    match recordUsage p.up k urr v with
    | none => p
    | some up1 => { p with up := up1, measured := p.measured + v }
  | .report k => reportStep p k
  | .setup retention => setupStep p retention
  | .release => releaseStep p

/-! ## The invariant -/

/-- The association of the two functions, on both sides or on neither. -/
structure Associated (p : N4Pair) : Prop where
  cp_none : p.cp.associations = [] → p.up.associations = [] ∧ p.cp.sessions = []
  up_none : p.up.associations = [] → p.cp.associations = []
  cp_one : p.cp.associations ≠ [] → ∃ a, p.cp.associations = [(p.up.nodeId, a)] ∧
    a.peerFeatures = p.up.features ∧ a.established = true
  up_one : p.up.associations ≠ [] → ∃ b, p.up.associations = [(p.cp.nodeId, b)] ∧
    b.peerFeatures = p.cp.features

/-- The CP function and the UP function agree. -/
structure Coherent (p : N4Pair) : Prop where
  assoc : Associated p
  idle : p.cp.pendingOps = []
  cp_nodup : (p.cp.sessions.map Prod.fst).Nodup
  up_nodup : (p.up.sessions.map Prod.fst).Nodup
  /-- Every CP session is known by the UP function, with the same rules. -/
  cp_up : ∀ k ctx, assocLookup p.cp.sessions k = some ctx →
    ctx.localFseid.seid = k ∧ ctx.peer = p.up.nodeId ∧
      ∃ u uctx, ctx.remoteFseid = some u ∧ assocLookup p.up.sessions u.seid = some uctx ∧
        uctx.localFseid = u ∧ uctx.remoteFseid = some ctx.localFseid ∧ uctx.rules = ctx.rules
  /-- Every UP session is known by the CP function. -/
  up_cp : ∀ j uctx, assocLookup p.up.sessions j = some uctx →
    uctx.localFseid.seid = j ∧ uctx.peer = p.cp.nodeId ∧
      ∃ k ctx, assocLookup p.cp.sessions k = some ctx ∧
        ctx.remoteFseid = some uctx.localFseid ∧ uctx.remoteFseid = some ctx.localFseid

/-- Coherence together with the accounting of the measured volume. -/
structure N4Inv (p : N4Pair) : Prop extends Coherent p where
  volume : p.measured = reportedVolume p.cp + pendingVolume p.up + p.discarded

/-- Two CP sessions do not share a UP session. -/
theorem Coherent.injective {p : N4Pair} (h : Coherent p) {k k' : Seid}
    {c c' : SessionContext} {u u' : FSeid}
    (hk : assocLookup p.cp.sessions k = some c) (hk' : assocLookup p.cp.sessions k' = some c')
    (hu : c.remoteFseid = some u) (hu' : c'.remoteFseid = some u') (he : u.seid = u'.seid) :
    k = k' := by
  obtain ⟨hl, _, u1, x, h1, h2, _, h4, _⟩ := h.cp_up k c hk
  obtain ⟨hl', _, u2, x', h1', h2', _, h4', _⟩ := h.cp_up k' c' hk'
  rw [hu] at h1; rw [hu'] at h1'
  cases h1; cases h1'
  rw [he] at h2
  rw [h2] at h2'
  cases h2'
  rw [h4] at h4'
  have := Option.some.inj h4'
  rw [← hl, ← hl', this]

/-! ### Establishment -/

theorem erase_set_fresh {K V : Type} [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : k ∉ m.map Prod.fst) : assocErase (assocSet m k v) k = m := by
  induction m with
  | nil => simp [assocSet, assocErase]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have h' : (k == k') = false := beq_eq_false_iff_ne.mpr h.1
    simp [assocSet, assocErase, h', ih h.2]

theorem set_set {K V : Type} [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v w : V) :
    assocSet (assocSet m k v) k w = assocSet m k w := by
  induction m with
  | nil => simp [assocSet]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases h : k = k'
    · subst h; simp [assocSet]
    · have h' : (k == k') = false := beq_eq_false_iff_ne.mpr h
      simp [assocSet, h', ih]

theorem lookup_none_of_fresh (s : SessionProcState) :
    assocLookup s.sessions (s.allocFreshSeid).1.seid = none :=
  assocLookup_eq_none_of_not_mem _ _ (allocFreshSeid_not_in_sessions s)

/-- Both functions hold the new session with the same rules. -/
theorem coherent_add (p : N4Pair) (h : Coherent p) (cp' up' : SessionProcState)
    (rules : List PfcpRule) (k j : Seid) (ipc ipu : EntityAddr)
    (hk : assocLookup p.cp.sessions k = none) (hj : assocLookup p.up.sessions j = none)
    (hcp : cp'.sessions = assocSet p.cp.sessions k
      { localFseid := ⟨ipc, k⟩, peer := p.up.nodeId, remoteFseid := some ⟨ipu, j⟩,
        rules := rules })
    (hup : up'.sessions = assocSet p.up.sessions j
      { localFseid := ⟨ipu, j⟩, peer := p.cp.nodeId, remoteFseid := some ⟨ipc, k⟩,
        rules := rules })
    (hcpid : cp'.nodeId = p.cp.nodeId) (hupid : up'.nodeId = p.up.nodeId)
    (hcpa : cp'.associations = p.cp.associations) (hupa : up'.associations = p.up.associations)
    (hcpf : cp'.features = p.cp.features) (hupf : up'.features = p.up.features)
    (hidle : cp'.pendingOps = []) (hne : p.cp.associations ≠ []) (m d : Nat) :
    Coherent ⟨cp', up', m, d⟩ where
  assoc := by
    constructor
    · intro e; exact absurd (hcpa ▸ e) hne
    · intro e; rw [hcpa]; exact h.assoc.up_none (hupa ▸ e)
    · intro e
      obtain ⟨a, h1, h2, h3⟩ := h.assoc.cp_one (hcpa ▸ e)
      exact ⟨a, by simp [hcpa, h1, hupid], by simp [h2, hupf], h3⟩
    · intro e
      obtain ⟨b, h1, h2⟩ := h.assoc.up_one (hupa ▸ e)
      exact ⟨b, by simp [hupa, h1, hcpid], by simp [h2, hcpf]⟩
  idle := hidle
  cp_nodup := by
    simp only [hcp]; exact assocSet_map_fst_nodup _ _ _ h.cp_nodup
  up_nodup := by
    simp only [hup]; exact assocSet_map_fst_nodup _ _ _ h.up_nodup
  cp_up := by
    intro k' ctx hl
    dsimp only at hl ⊢
    rw [hcp, lookup_set] at hl
    split at hl
    · rename_i e
      cases hl
      refine ⟨e.symm, hupid.symm, ⟨ipu, j⟩,
        { localFseid := ⟨ipu, j⟩, peer := p.cp.nodeId, remoteFseid := some ⟨ipc, k⟩,
          rules := rules }, rfl, ?_, rfl, rfl, rfl⟩
      rw [hup, lookup_set, ite_eq_left rfl]
    · obtain ⟨h1, h2, u, uctx, h3, h4, h5, h6, h7⟩ := h.cp_up k' ctx hl
      have hne' : u.seid ≠ j := fun e => by rw [e, hj] at h4; cases h4
      refine ⟨h1, h2.trans hupid.symm, u, uctx, h3, ?_, h5, h6, h7⟩
      rw [hup, lookup_set, ite_eq_right hne']; exact h4
  up_cp := by
    intro j' uctx hl
    dsimp only at hl ⊢
    rw [hup, lookup_set] at hl
    split at hl
    · rename_i e
      cases hl
      refine ⟨e.symm, hcpid.symm, k,
        { localFseid := ⟨ipc, k⟩, peer := p.up.nodeId, remoteFseid := some ⟨ipu, j⟩,
          rules := rules }, ?_, rfl, rfl⟩
      rw [hcp, lookup_set, ite_eq_left rfl]
    · obtain ⟨h1, h2, k', ctx, h3, h4, h5⟩ := h.up_cp j' uctx hl
      have hne' : k' ≠ k := fun e => by rw [e, hk] at h3; cases h3
      refine ⟨h1, h2.trans hcpid.symm, k', ctx, ?_, h4, h5⟩
      rw [hcp, lookup_set, ite_eq_right hne']; exact h3

/-- Nothing changes in the sessions or the association. -/
theorem coherent_same (p : N4Pair) (h : Coherent p) (cp' up' : SessionProcState)
    (hcp : cp'.sessions = p.cp.sessions) (hup : up'.sessions = p.up.sessions)
    (hcpid : cp'.nodeId = p.cp.nodeId) (hupid : up'.nodeId = p.up.nodeId)
    (hcpa : cp'.associations = p.cp.associations) (hupa : up'.associations = p.up.associations)
    (hcpf : cp'.features = p.cp.features) (hupf : up'.features = p.up.features)
    (hidle : cp'.pendingOps = []) (m d : Nat) : Coherent ⟨cp', up', m, d⟩ where
  assoc := by
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := h.assoc.cp_none (hcpa ▸ e)
      exact ⟨hupa.trans h1, hcp.trans h2⟩
    · intro e; exact hcpa.trans (h.assoc.up_none (hupa ▸ e))
    · intro e
      obtain ⟨a, h1, h2, h3⟩ := h.assoc.cp_one (hcpa ▸ e)
      exact ⟨a, by simp [hcpa, h1, hupid], by simp [h2, hupf], h3⟩
    · intro e
      obtain ⟨b, h1, h2⟩ := h.assoc.up_one (hupa ▸ e)
      exact ⟨b, by simp [hupa, h1, hcpid], by simp [h2, hcpf]⟩
  idle := hidle
  cp_nodup := by simp only [hcp]; exact h.cp_nodup
  up_nodup := by simp only [hup]; exact h.up_nodup
  cp_up := by
    intro k ctx hl
    dsimp only at hl ⊢
    rw [hcp] at hl
    rw [hup, hupid]
    exact h.cp_up k ctx hl
  up_cp := by
    intro j uctx hl
    dsimp only at hl ⊢
    rw [hup] at hl
    rw [hcp, hcpid]
    exact h.up_cp j uctx hl

theorem establishStep_inv (p : N4Pair) (rules : List PfcpRule) (valid : PfcpRule → Bool)
    (h : N4Inv p) : N4Inv (establishStep p rules valid) := by
  unfold establishStep
  split
  · exact h
  rename_i req cp1 hb
  unfold buildCpSessionEstReq at hb
  split at hb
  · cases hb
  rename_i hcan
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
    Bool.not_eq_true] at hcan
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨hreq, hcp1⟩ := hb
  have hne : p.cp.associations ≠ [] := fun e => by
    have := hcan.1
    simp [cpCanInitiateSession, e, assocLookup] at this
  obtain ⟨a, ha, haf, _⟩ := h.assoc.cp_one hne
  have hupne : p.up.associations ≠ [] := fun e => hne (h.assoc.up_none e)
  obtain ⟨b, hb', hbf⟩ := h.assoc.up_one hupne
  have hupl : assocLookup p.up.associations p.cp.nodeId = some b := by
    simp [hb', assocLookup]
  have hfresh := lookup_none_of_fresh p.cp
  have hfreshm := allocFreshSeid_not_in_sessions p.cp
  have hufresh := lookup_none_of_fresh p.up
  have hreqn : req.nodeId = p.cp.nodeId := by rw [← hreq]
  have hcpf : req.cpFseid = (p.cp.allocFreshSeid).1 := by rw [← hreq]
  have hrules : req.rules = rules := by rw [← hreq]
  have hseq : ∀ (mt : Nat) (sd : Option Seid),
      (buildMatchedResponseHeader mt sd req.header).sequence = p.cp.nextSeq := by
    intro mt sd; rw [← hreq]; rfl
  have hops : cp1.pendingOps =
      [((req.cpFseid.seid, p.cp.nextSeq), rules.map RuleUpdateOp.create)] := by
    rw [← hcp1, hcpf]
    simp [SessionProcState.allocSeq, SessionProcState.allocFreshSeid, h.idle, assocSet]
  have hsess : cp1.sessions = assocSet p.cp.sessions req.cpFseid.seid
      { localFseid := req.cpFseid, peer := p.up.nodeId } := by
    rw [← hcp1, hcpf]; rfl
  have hcp1a : cp1.associations = p.cp.associations := by rw [← hcp1]; rfl
  have hcp1n : cp1.nodeId = p.cp.nodeId := by rw [← hcp1]; rfl
  have hcp1f : cp1.features = p.cp.features := by rw [← hcp1]; rfl
  have hcp1u : cp1.collectedUsageReports = p.cp.collectedUsageReports := by rw [← hcp1]; rfl
  have hk : req.cpFseid.seid ∉ p.cp.sessions.map Prod.fst := by rw [hcpf]; exact hfreshm
  have hk' : assocLookup p.cp.sessions req.cpFseid.seid = none := by rw [hcpf]; exact hfresh
  have hpend : assocLookup cp1.pendingOps (req.cpFseid.seid, p.cp.nextSeq) =
      some (rules.map RuleUpdateOp.create) := by simp [hops, assocLookup]
  have hsl : assocLookup cp1.sessions req.cpFseid.seid =
      some { localFseid := req.cpFseid, peer := p.up.nodeId } := by
    rw [hsess, lookup_set, ite_eq_left rfl]
  have hpsucc : psuccWith p.up p.cp.nodeId = (p.up.features.psucc && p.cp.features.psucc) := by
    simp [psuccWith, hupl, mutualPsucc, hbf]
  have hcpal : assocLookup cp1.associations p.up.nodeId = some a := by
    simp [hcp1a, ha, assocLookup]
  -- the successful cases, for a full or a partial acceptance
  have success : ∀ (out : List PfcpRule) (failed : List RuleKey) (cause : PfcpSessCause)
      (accepted : List RuleKey) (off : Option RuleKey),
      out = mirrorOps [] (rules.map .create) failed →
      cpAcceptsCause cp1 p.up.nodeId cause = true →
      N4Inv
        { p with
          cp := (handleCpSessionEstResp cp1 req.cpFseid.seid
            { header := buildMatchedResponseHeader msgTypeSessionEstResp
                (some req.cpFseid.seid) req.header
              cause := cause
              nodeId := p.up.nodeId
              upFseid := some (createUpSession p.up req out).2
              offendingRuleId := off
              acceptedRuleIds := accepted
              failedRuleIds := failed }).1
          up := (createUpSession p.up req out).1 } := by
    intro out failed cause accepted off hout hacc
    have hresp : (handleCpSessionEstResp cp1 req.cpFseid.seid
          { header := buildMatchedResponseHeader msgTypeSessionEstResp
              (some req.cpFseid.seid) req.header
            cause := cause
            nodeId := p.up.nodeId
            upFseid := some (createUpSession p.up req out).2
            offendingRuleId := off
            acceptedRuleIds := accepted
            failedRuleIds := failed }).1 =
        { cp1 with
          sessions := assocSet cp1.sessions req.cpFseid.seid
            { localFseid := req.cpFseid, peer := p.up.nodeId,
              remoteFseid := some (createUpSession p.up req out).2,
              rules := mirrorOps [] (rules.map .create) failed }
          pendingOps := assocErase cp1.pendingOps (req.cpFseid.seid, p.cp.nextSeq)
          continuedProcs := (req.cpFseid.seid, msgTypeSessionEstResp) :: cp1.continuedProcs } := by
      simp only [handleCpSessionEstResp, hseq, hpend, hsl, hacc]
    rw [hresp, hsess, set_set]
    have hcoh := coherent_add p h.toCoherent
      { cp1 with
        sessions := assocSet p.cp.sessions req.cpFseid.seid
          { localFseid := req.cpFseid, peer := p.up.nodeId,
            remoteFseid := some (createUpSession p.up req out).2,
            rules := mirrorOps [] (rules.map .create) failed }
        pendingOps := assocErase cp1.pendingOps (req.cpFseid.seid, p.cp.nextSeq)
        continuedProcs := (req.cpFseid.seid, msgTypeSessionEstResp) :: cp1.continuedProcs }
      (createUpSession p.up req out).1 out req.cpFseid.seid (p.up.allocFreshSeid).1.seid
      req.cpFseid.entityIp p.up.localIp hk' hufresh
      (by rw [hout]; rfl)
      (by
        show _ = assocSet p.up.sessions (p.up.allocFreshSeid).1.seid _
        unfold createUpSession
        dsimp only
        rw [hreqn]
        rfl)
      hcp1n rfl hcp1a rfl hcp1f rfl (by simp [hops, assocErase]) hne p.measured p.discarded
    refine { hcoh with volume := ?_ }
    have hpv : pendingVolume (createUpSession p.up req out).1 = pendingVolume p.up := by
      have := pending_set p.up.sessions (p.up.allocFreshSeid).1.seid
        { localFseid := (p.up.allocFreshSeid).1, peer := req.nodeId,
          remoteFseid := some req.cpFseid, rules := out }
      rw [hufresh] at this
      simp only [pendingOpt, Option.map_none, Option.getD_none, volumeOf, List.map_nil,
        List.sum_nil, Nat.add_zero] at this
      exact this
    show p.measured = reportedVolume _ + pendingVolume _ + p.discarded
    rw [hpv]
    simp only [reportedVolume, hcp1u]
    exact h.volume
  -- the refusal
  have refusal : ∀ (resp : SessionEstRespMsg),
      resp.header.sequence = p.cp.nextSeq → cpAcceptsCause cp1 resp.nodeId resp.cause = false →
      N4Inv { p with cp := (handleCpSessionEstResp cp1 req.cpFseid.seid resp).1, up := p.up } := by
    intro resp hs hc
    have hr : (handleCpSessionEstResp cp1 req.cpFseid.seid resp).1 =
        { cp1 with
          sessions := assocErase cp1.sessions req.cpFseid.seid
          pendingOps := assocErase cp1.pendingOps (req.cpFseid.seid, p.cp.nextSeq) } := by
      simp only [handleCpSessionEstResp, hs, hpend, hsl, hc]
    rw [hr]
    have hcoh := coherent_same p h.toCoherent
      { cp1 with
        sessions := assocErase cp1.sessions req.cpFseid.seid
        pendingOps := assocErase cp1.pendingOps (req.cpFseid.seid, p.cp.nextSeq) }
      p.up (by simp only; rw [hsess]; exact erase_set_fresh _ _ _ hk) rfl hcp1n rfl hcp1a rfl
      hcp1f rfl (by simp [hops, assocErase]) p.measured p.discarded
    refine { hcoh with volume := ?_ }
    show p.measured = reportedVolume _ + pendingVolume _ + p.discarded
    simp only [reportedVolume, hcp1u]
    exact h.volume
  unfold handleUpSessionEstReq
  dsimp only
  rw [hreqn, hupl]
  dsimp only
  rw [hrules, hpsucc]
  split
  · rename_i out hadm
    exact success out [] .requestAccepted _ none (admitOps_full hadm).1 rfl
  · rename_i out failed hadm
    obtain ⟨hps, hout, _⟩ := admitOps_partly hadm
    refine success out failed .requestPartiallyAccepted _ failed.head? hout ?_
    simp only [Bool.and_eq_true] at hps
    simp [cpAcceptsCause, hcpal, haf, hcp1f, hps.1, hps.2]
  · rename_i k hadm
    exact refusal _ (hseq _ _) rfl

/-! ### Modification -/

/-- Both functions replace the rules of one session by the same rules. -/
theorem coherent_rules (p : N4Pair) (h : Coherent p) (cp' up' : SessionProcState)
    (k : Seid) (ctx uctx : SessionContext) (u : FSeid) (rules : List PfcpRule)
    (us : List UsageReport)
    (hk : assocLookup p.cp.sessions k = some ctx) (hu : ctx.remoteFseid = some u)
    (hj : assocLookup p.up.sessions u.seid = some uctx)
    (hcp : cp'.sessions = assocSet p.cp.sessions k { ctx with rules := rules })
    (hup : up'.sessions = assocSet p.up.sessions u.seid
      { uctx with rules := rules, pendingUsageReports := us })
    (hcpid : cp'.nodeId = p.cp.nodeId) (hupid : up'.nodeId = p.up.nodeId)
    (hcpa : cp'.associations = p.cp.associations) (hupa : up'.associations = p.up.associations)
    (hcpf : cp'.features = p.cp.features) (hupf : up'.features = p.up.features)
    (hidle : cp'.pendingOps = []) (m d : Nat) : Coherent ⟨cp', up', m, d⟩ where
  assoc := by
    have hne : p.cp.associations ≠ [] := fun e => by
      rw [(h.assoc.cp_none e).2] at hk; simp [assocLookup] at hk
    constructor
    · intro e; exact absurd (hcpa ▸ e) hne
    · intro e; exact hcpa.trans (h.assoc.up_none (hupa ▸ e))
    · intro e
      obtain ⟨a, h1, h2, h3⟩ := h.assoc.cp_one (hcpa ▸ e)
      exact ⟨a, by simp [hcpa, h1, hupid], by simp [h2, hupf], h3⟩
    · intro e
      obtain ⟨b, h1, h2⟩ := h.assoc.up_one (hupa ▸ e)
      exact ⟨b, by simp [hupa, h1, hcpid], by simp [h2, hcpf]⟩
  idle := hidle
  cp_nodup := by simp only [hcp]; exact assocSet_map_fst_nodup _ _ _ h.cp_nodup
  up_nodup := by simp only [hup]; exact assocSet_map_fst_nodup _ _ _ h.up_nodup
  cp_up := by
    intro k' c hl
    dsimp only at hl ⊢
    rw [hcp, lookup_set] at hl
    obtain ⟨h1, h2, u0, x, h3, h4, h5, h6, h7⟩ := h.cp_up k ctx hk
    rw [hu] at h3; cases h3
    rw [hj] at h4; cases h4
    split at hl
    · rename_i e
      cases hl
      refine ⟨h1.trans e.symm, h2.trans hupid.symm, u,
        { uctx with rules := rules, pendingUsageReports := us }, hu, ?_, h5, h6, rfl⟩
      rw [hup, lookup_set, ite_eq_left rfl]
    · rename_i e
      obtain ⟨g1, g2, u', x', g3, g4, g5, g6, g7⟩ := h.cp_up k' c hl
      have hne : u'.seid ≠ u.seid := fun eq => e (h.injective hl hk g3 hu eq)
      refine ⟨g1, g2.trans hupid.symm, u', x', g3, ?_, g5, g6, g7⟩
      rw [hup, lookup_set, ite_eq_right hne]; exact g4
  up_cp := by
    intro j x hl
    dsimp only at hl ⊢
    rw [hup, lookup_set] at hl
    have old : ∀ x0, assocLookup p.up.sessions j = some x0 →
        x0.localFseid.seid = j ∧ x0.peer = cp'.nodeId ∧
          ∃ k' c, assocLookup cp'.sessions k' = some c ∧ c.remoteFseid = some x0.localFseid ∧
            x0.remoteFseid = some c.localFseid := by
      intro x0 hx
      obtain ⟨g1, g2, k', c, g3, g4, g5⟩ := h.up_cp j x0 hx
      refine ⟨g1, g2.trans hcpid.symm, k', ?_⟩
      by_cases e : k' = k
      · subst e
        rw [hk] at g3; cases g3
        exact ⟨{ ctx with rules := rules }, by rw [hcp, lookup_set, ite_eq_left rfl], g4, g5⟩
      · exact ⟨c, by rw [hcp, lookup_set, ite_eq_right e]; exact g3, g4, g5⟩
    split at hl
    · rename_i e
      cases hl
      subst e
      exact old uctx hj
    · exact old x hl

theorem modifyStep_inv (p : N4Pair) (k : Seid) (ops : List RuleUpdateOp)
    (valid : PfcpRule → Bool) (query : List RuleId) (all : Bool) (h : N4Inv p) :
    N4Inv (modifyStep p k ops valid query all) := by
  unfold modifyStep
  split
  · exact h
  rename_i req cp1 hb
  unfold buildCpSessionModReq at hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  rename_i ctx hctx
  split at hb
  · cases hb
  split at hb
  · cases hb
  rename_i u hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨hreq, hcp1⟩ := hb
  obtain ⟨_, _, u0, uctx, h3, h4, h5, _, h7⟩ := h.cp_up k ctx hctx
  rw [hu] at h3; cases h3
  have hne : p.cp.associations ≠ [] := fun e => by
    rw [(h.assoc.cp_none e).2] at hctx; simp [assocLookup] at hctx
  obtain ⟨a, ha, haf, _⟩ := h.assoc.cp_one hne
  have hupne : p.up.associations ≠ [] := fun e => hne (h.assoc.up_none e)
  obtain ⟨b, hb', hbf⟩ := h.assoc.up_one hupne
  have hupl : assocLookup p.up.associations p.cp.nodeId = some b := by simp [hb', assocLookup]
  have hpeer : uctx.peer = p.cp.nodeId := (h.up_cp _ _ h4).2.1
  have hpsucc : psuccWith p.up uctx.peer = (p.up.features.psucc && p.cp.features.psucc) := by
    simp [hpeer, psuccWith, hupl, mutualPsucc, hbf]
  have hrf : req.upFseid = u := by rw [← hreq]
  have hro : req.ops = ops := by rw [← hreq]
  have hrq : req.queryUrrs = query := by rw [← hreq]
  have hra : req.queryAllUrrs = all := by rw [← hreq]
  have hseq : ∀ (mt : Nat) (sd : Option Seid),
      (buildMatchedResponseHeader mt sd req.header).sequence = p.cp.nextSeq := by
    intro mt sd; rw [← hreq]; rfl
  have hops : cp1.pendingOps = [((k, p.cp.nextSeq), ops)] := by
    rw [← hcp1]
    simp [SessionProcState.allocSeq, h.idle, assocSet]
  have hsess : cp1.sessions = p.cp.sessions := by rw [← hcp1]; rfl
  have hcp1a : cp1.associations = p.cp.associations := by rw [← hcp1]; rfl
  have hcp1n : cp1.nodeId = p.cp.nodeId := by rw [← hcp1]; rfl
  have hcp1f : cp1.features = p.cp.features := by rw [← hcp1]; rfl
  have hcp1u : cp1.collectedUsageReports = p.cp.collectedUsageReports := by rw [← hcp1]; rfl
  have hpend : assocLookup cp1.pendingOps (k, p.cp.nextSeq) = some ops := by
    simp [hops, assocLookup]
  have hsl : assocLookup cp1.sessions k = some ctx := by rw [hsess]; exact hctx
  have hcpal : assocLookup cp1.associations p.up.nodeId = some a := by
    simp [hcp1a, ha, assocLookup]
  have success : ∀ (out : List PfcpRule) (failed : List RuleKey) (cause : PfcpSessCause)
      (applied : List RuleKey) (off : Option RuleKey) (keep : UsageReport → Bool),
      out = mirrorOps uctx.rules ops failed →
      cpAcceptsCause cp1 p.up.nodeId cause = true →
      N4Inv
        { p with
          cp := (handleCpSessionModResp cp1 k
            { header := buildMatchedResponseHeader msgTypeSessionModResp
                  (some (peerSeidOf p.up u.seid)) req.header
              cause := cause
              nodeId := p.up.nodeId
              offendingRuleId := off
              appliedRuleIds := applied
              failedRuleIds := failed
              usageReports := uctx.pendingUsageReports.filter keep }).1
          up := { p.up with
            sessions := assocSet p.up.sessions u.seid
              { uctx with
                rules := out
                pendingUsageReports :=
                  uctx.pendingUsageReports.filter fun x => !keep x } } } := by
    intro out failed cause applied off keep hout hacc
    have hresp : (handleCpSessionModResp cp1 k
          { header := buildMatchedResponseHeader msgTypeSessionModResp
                (some (peerSeidOf p.up u.seid)) req.header
            cause := cause
            nodeId := p.up.nodeId
            offendingRuleId := off
            appliedRuleIds := applied
            failedRuleIds := failed
            usageReports := uctx.pendingUsageReports.filter keep }).1 =
        { cp1 with
          sessions := assocSet cp1.sessions k { ctx with rules := mirrorOps ctx.rules ops failed }
          pendingOps := assocErase cp1.pendingOps (k, p.cp.nextSeq)
          collectedUsageReports := cp1.collectedUsageReports ++
            (uctx.pendingUsageReports.filter keep).map (fun x => (k, x))
          continuedProcs := (k, msgTypeSessionModResp) :: cp1.continuedProcs } := by
      simp only [handleCpSessionModResp, hseq, hpend, hsl, hacc, ite_true]
    rw [hresp, hsess]
    have hrules : mirrorOps ctx.rules ops failed = out := by rw [hout, h7]
    have hcoh := coherent_rules p h.toCoherent
      { cp1 with
        sessions := assocSet p.cp.sessions k { ctx with rules := mirrorOps ctx.rules ops failed }
        pendingOps := assocErase cp1.pendingOps (k, p.cp.nextSeq)
        collectedUsageReports := cp1.collectedUsageReports ++
          (uctx.pendingUsageReports.filter keep).map (fun x => (k, x))
        continuedProcs := (k, msgTypeSessionModResp) :: cp1.continuedProcs }
      { p.up with sessions := assocSet p.up.sessions u.seid
                    { uctx with
                      rules := out
                      pendingUsageReports :=
                        uctx.pendingUsageReports.filter fun x => !keep x } }
      k ctx uctx u out _ hctx hu h4 (by rw [hrules]) rfl hcp1n rfl hcp1a rfl hcp1f rfl
      (by simp [hops, assocErase]) p.measured p.discarded
    refine { hcoh with volume := ?_ }
    have hsplit : volumeOf (uctx.pendingUsageReports.filter keep) +
        volumeOf (uctx.pendingUsageReports.filter fun x => !keep x) =
        volumeOf uctx.pendingUsageReports := volumeOf_filter _ _
    have hpv := pending_set p.up.sessions u.seid
      { uctx with
        rules := out
        pendingUsageReports := uctx.pendingUsageReports.filter fun x => !keep x }
    rw [h4] at hpv
    simp only [pendingOpt, Option.map_some, Option.getD_some] at hpv
    have hv := h.volume
    simp only [reportedVolume, pendingVolume] at hv
    show p.measured = volumeOf ((cp1.collectedUsageReports ++
        (uctx.pendingUsageReports.filter keep).map (fun x => (k, x))).map Prod.snd) +
      ((assocSet p.up.sessions u.seid
        { uctx with
          rules := out
          pendingUsageReports := uctx.pendingUsageReports.filter fun x => !keep x }).map
        pendingOfSession).sum + p.discarded
    rw [reportedVolume_add, hcp1u]
    omega
  have refusal : ∀ (resp : SessionModRespMsg),
      resp.header.sequence = p.cp.nextSeq → cpAcceptsCause cp1 resp.nodeId resp.cause = false →
      N4Inv { p with cp := (handleCpSessionModResp cp1 k resp).1, up := p.up } := by
    intro resp hs hc
    have hr : (handleCpSessionModResp cp1 k resp).1 =
        { cp1 with pendingOps := assocErase cp1.pendingOps (k, p.cp.nextSeq) } := by
      simp only [handleCpSessionModResp, hs, hpend, hsl, hc, Bool.false_eq_true, ite_false]
    rw [hr]
    have hcoh := coherent_same p h.toCoherent
      { cp1 with pendingOps := assocErase cp1.pendingOps (k, p.cp.nextSeq) }
      p.up (by simp only; exact hsess) rfl hcp1n rfl hcp1a rfl hcp1f rfl
      (by simp [hops, assocErase]) p.measured p.discarded
    refine { hcoh with volume := ?_ }
    show p.measured = reportedVolume _ + pendingVolume _ + p.discarded
    simp only [reportedVolume, hcp1u]
    exact h.volume
  unfold handleUpSessionModReq
  dsimp only
  rw [hrf, h4]
  dsimp only
  rw [hro, hrq, hra, hpsucc]
  split
  · rename_i out hadm
    exact success out [] .requestAccepted _ none
      (reportedOnModification all query uctx.rules out) (admitOps_full hadm).1 rfl
  · rename_i out failed hadm
    obtain ⟨hps, hout, _⟩ := admitOps_partly hadm
    refine success out failed .requestPartiallyAccepted _ failed.head?
      (reportedOnModification all query uctx.rules out) hout ?_
    simp only [Bool.and_eq_true] at hps
    simp [cpAcceptsCause, hcpal, haf, hcp1f, hps.1, hps.2]
  · rename_i bad hadm
    exact refusal _ (hseq _ _) rfl

/-! ### Deletion -/

theorem deleteStep_inv (p : N4Pair) (k : Seid) (h : N4Inv p) : N4Inv (deleteStep p k) := by
  unfold deleteStep
  split
  · exact h
  rename_i req cp1 hb
  unfold buildCpSessionDelReq at hb
  split at hb
  · cases hb
  rename_i ctx hctx
  split at hb
  · cases hb
  split at hb
  · cases hb
  rename_i u hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨hreq, hcp1⟩ := hb
  obtain ⟨_, _, u0, uctx, h3, h4, h5, h6, _⟩ := h.cp_up k ctx hctx
  rw [hu] at h3; cases h3
  have hrf : req.upFseid = u := by rw [← hreq]
  have hsess : cp1.sessions = p.cp.sessions := by rw [← hcp1]; rfl
  have hcp1a : cp1.associations = p.cp.associations := by rw [← hcp1]; rfl
  have hcp1n : cp1.nodeId = p.cp.nodeId := by rw [← hcp1]; rfl
  have hcp1f : cp1.features = p.cp.features := by rw [← hcp1]; rfl
  have hcp1u : cp1.collectedUsageReports = p.cp.collectedUsageReports := by rw [← hcp1]; rfl
  have hcp1p : cp1.pendingOps = [] := by rw [← hcp1]; exact h.idle
  have hne : p.cp.associations ≠ [] := fun e => by
    rw [(h.assoc.cp_none e).2] at hctx; simp [assocLookup] at hctx
  have hup : handleUpSessionDelReq p.up req =
      ({ p.up with sessions := assocErase p.up.sessions u.seid },
        { header := buildMatchedResponseHeader msgTypeSessionDelResp
              (some (peerSeidOf p.up u.seid)) req.header
          cause := .requestAccepted
          nodeId := p.up.nodeId
          usageReports := uctx.pendingUsageReports }) := by
    simp [handleUpSessionDelReq, hrf, h4]
  have hcpr : ∀ resp : SessionDelRespMsg, resp.cause = .requestAccepted →
      (handleCpSessionDelResp cp1 k resp).1 =
        { cp1 with
          sessions := assocErase cp1.sessions k
          pendingOps := cp1.pendingOps.filter (fun p => p.1.1 != k)
          collectedUsageReports :=
            cp1.collectedUsageReports ++ resp.usageReports.map (fun u => (k, u))
          continuedProcs := (k, msgTypeSessionDelResp) :: cp1.continuedProcs
          deletedSessionsLog := k :: cp1.deletedSessionsLog } := by
    intro resp hc
    simp [handleCpSessionDelResp, hc, PfcpSessCause.isSuccess]
  dsimp only
  rw [hup]
  dsimp only
  rw [hcpr _ rfl]
  have hcoh : Coherent
      ⟨{ cp1 with
          sessions := assocErase cp1.sessions k
          pendingOps := cp1.pendingOps.filter (fun p => p.1.1 != k)
          collectedUsageReports :=
            cp1.collectedUsageReports ++ uctx.pendingUsageReports.map (fun u => (k, u))
          continuedProcs := (k, msgTypeSessionDelResp) :: cp1.continuedProcs
          deletedSessionsLog := k :: cp1.deletedSessionsLog },
        { p.up with sessions := assocErase p.up.sessions u.seid }, p.measured, p.discarded⟩ := by
    constructor
    · constructor
      · intro e; exact absurd (hcp1a ▸ e) hne
      · intro e; exact hcp1a.trans (h.assoc.up_none e)
      · intro e
        obtain ⟨a, h1, h2, h3⟩ := h.assoc.cp_one hne
        exact ⟨a, hcp1a.trans h1, h2, h3⟩
      · intro e
        obtain ⟨b, h1, h2⟩ := h.assoc.up_one e
        exact ⟨b, by simp [h1, hcp1n], by simp [h2, hcp1f]⟩
    · simp [hcp1p]
    · simp only [hsess]; exact erase_nodup _ _ h.cp_nodup
    · exact erase_nodup _ _ h.up_nodup
    · intro k' c hl
      dsimp only at hl ⊢
      rw [hsess, lookup_erase _ _ _ h.cp_nodup] at hl
      split at hl
      · cases hl
      rename_i e
      obtain ⟨g1, g2, u', x', g3, g4, g5, g6, g7⟩ := h.cp_up k' c hl
      have hne' : u'.seid ≠ u.seid := fun eq => e (h.injective hl hctx g3 hu eq)
      refine ⟨g1, g2, u', x', g3, ?_, g5, g6, g7⟩
      rw [lookup_erase _ _ _ h.up_nodup, ite_eq_right hne']; exact g4
    · intro j x hl
      dsimp only at hl ⊢
      rw [lookup_erase _ _ _ h.up_nodup] at hl
      split at hl
      · cases hl
      rename_i e
      obtain ⟨g1, g2, k', c, g3, g4, g5⟩ := h.up_cp j x hl
      have hne' : k' ≠ k := fun eq => by
        subst eq
        rw [hctx] at g3; cases g3
        rw [hu] at g4; cases g4
        exact e g1.symm
      refine ⟨g1, g2.trans hcp1n.symm, k', c, ?_, g4, g5⟩
      rw [hsess, lookup_erase _ _ _ h.cp_nodup, ite_eq_right hne']; exact g3
  refine { hcoh with volume := ?_ }
  have hpv := pending_erase p.up.sessions u.seid
  rw [h4] at hpv
  simp only [pendingOpt, Option.map_some, Option.getD_some] at hpv
  have hv := h.volume
  show p.measured = volumeOf ((cp1.collectedUsageReports ++
      uctx.pendingUsageReports.map (fun u => (k, u))).map Prod.snd) +
    ((assocErase p.up.sessions u.seid).map pendingOfSession).sum + p.discarded
  rw [reportedVolume_add, hcp1u]
  simp only [reportedVolume, pendingVolume] at hv
  omega

/-! ### Measurement and usage report -/

/-- Both functions keep their rules: only the pending usage of one UP session changes. -/
theorem coherent_pending (p : N4Pair) (h : Coherent p) (cp' up' : SessionProcState)
    (j : Seid) (uctx : SessionContext) (us : List UsageReport)
    (hj : assocLookup p.up.sessions j = some uctx)
    (hcp : cp'.sessions = p.cp.sessions)
    (hup : up'.sessions = assocSet p.up.sessions j { uctx with pendingUsageReports := us })
    (hcpid : cp'.nodeId = p.cp.nodeId) (hupid : up'.nodeId = p.up.nodeId)
    (hcpa : cp'.associations = p.cp.associations) (hupa : up'.associations = p.up.associations)
    (hcpf : cp'.features = p.cp.features) (hupf : up'.features = p.up.features)
    (hidle : cp'.pendingOps = []) (m d : Nat) : Coherent ⟨cp', up', m, d⟩ where
  assoc := by
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := h.assoc.cp_none (hcpa ▸ e)
      exact ⟨hupa.trans h1, hcp.trans h2⟩
    · intro e; exact hcpa.trans (h.assoc.up_none (hupa ▸ e))
    · intro e
      obtain ⟨a, h1, h2, h3⟩ := h.assoc.cp_one (hcpa ▸ e)
      exact ⟨a, by simp [hcpa, h1, hupid], by simp [h2, hupf], h3⟩
    · intro e
      obtain ⟨b, h1, h2⟩ := h.assoc.up_one (hupa ▸ e)
      exact ⟨b, by simp [hupa, h1, hcpid], by simp [h2, hcpf]⟩
  idle := hidle
  cp_nodup := by simp only [hcp]; exact h.cp_nodup
  up_nodup := by simp only [hup]; exact assocSet_map_fst_nodup _ _ _ h.up_nodup
  cp_up := by
    intro k ctx hl
    dsimp only at hl ⊢
    rw [hcp] at hl
    obtain ⟨g1, g2, u, x, g3, g4, g5, g6, g7⟩ := h.cp_up k ctx hl
    refine ⟨g1, g2.trans hupid.symm, u, ?_⟩
    by_cases e : u.seid = j
    · rw [e, hj] at g4
      cases g4
      exact ⟨{ uctx with pendingUsageReports := us }, g3,
        by rw [hup, lookup_set, ite_eq_left e], g5, g6, g7⟩
    · exact ⟨x, g3, by rw [hup, lookup_set, ite_eq_right e]; exact g4, g5, g6, g7⟩
  up_cp := by
    intro j' x hl
    dsimp only at hl ⊢
    rw [hup, lookup_set] at hl
    rw [hcp, hcpid]
    split at hl
    · rename_i e
      cases hl
      subst e
      exact h.up_cp _ uctx hj
    · exact h.up_cp _ x hl

theorem measureStep_inv (p : N4Pair) (k : Seid) (urr : RuleId) (v : Nat) (h : N4Inv p) :
    N4Inv (p.step (.measure k urr v)) := by
  dsimp only [N4Pair.step]
  split
  · exact h
  rename_i up1 hr
  unfold recordUsage at hr
  split at hr
  · cases hr
  rename_i ctx hctx
  split at hr
  · cases hr
    let us := ctx.pendingUsageReports ++ [{ urrId := urr, volume := v }]
    have hcoh := coherent_pending p h.toCoherent p.cp
      { p.up with
        sessions := assocSet p.up.sessions k { ctx with pendingUsageReports := us } }
      k ctx us hctx rfl rfl rfl rfl rfl rfl rfl rfl h.idle (p.measured + v) p.discarded
    refine { hcoh with volume := ?_ }
    have hpv : ((assocSet p.up.sessions k { ctx with pendingUsageReports := us }).map
        pendingOfSession).sum = pendingVolume p.up + v := by
      have := pending_set p.up.sessions k { ctx with pendingUsageReports := us }
      rw [hctx] at this
      have hus : volumeOf us = volumeOf ctx.pendingUsageReports + v := by
        simp [us, volumeOf]
      simp only [pendingOpt, Option.map_some, Option.getD_some, hus] at this
      simp only [pendingVolume]
      omega
    have hv := h.volume
    show p.measured + v = reportedVolume p.cp +
      ((assocSet p.up.sessions k { ctx with pendingUsageReports := us }).map
        pendingOfSession).sum + p.discarded
    rw [hpv]
    omega
  · cases hr

theorem reportStep_inv (p : N4Pair) (k : Seid) (h : N4Inv p) : N4Inv (reportStep p k) := by
  unfold reportStep
  split
  · exact h
  rename_i uctx hu
  split
  · exact h
  rename_i req up1 hb
  unfold buildUpSessionReportReq at hb
  rw [hu] at hb
  dsimp only at hb
  split at hb
  · cases hb
  rename_i f hf
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨hreq, hup1⟩ := hb
  obtain ⟨_, _, c, ctx, hc, hcr, hur⟩ := h.up_cp k uctx hu
  rw [hf] at hur
  cases hur
  obtain ⟨hcl, _⟩ := h.cp_up c ctx hc
  have hfc : req.cpFseid = ctx.localFseid := by rw [← hreq]
  have hrep : req.report = { reportKind := 1, usageReports := uctx.pendingUsageReports } := by
    rw [← hreq]
  have hpsdbu : req.psdbu = false := by rw [← hreq]; simp
  have hsl : assocLookup p.cp.sessions req.cpFseid.seid = some ctx := by
    rw [hfc, hcl]; exact hc
  have hres : handleCpSessionReportReq p.cp req =
      ({ p.cp with
          receivedSessionReports := (c, req.report) :: p.cp.receivedSessionReports
          collectedUsageReports :=
            p.cp.collectedUsageReports ++ uctx.pendingUsageReports.map (fun u => (c, u)) },
        { header := buildMatchedResponseHeader msgTypeSessionReportResp
            (some (peerSeidOf p.cp req.cpFseid.seid)) req.header
          cause := .requestAccepted
          nodeId := p.cp.nodeId }) := by
    unfold handleCpSessionReportReq
    dsimp only
    rw [hsl]
    simp only [hpsdbu, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [hfc, hcl, set_eq_self _ _ _ hc, hrep]
  have hu1 : up1.sessions = p.up.sessions := by rw [← hup1]; rfl
  have hu1n : up1.nodeId = p.up.nodeId := by rw [← hup1]; rfl
  have hu1a : up1.associations = p.up.associations := by rw [← hup1]; rfl
  have hu1f : up1.features = p.up.features := by rw [← hup1]; rfl
  have hclear : clearPending up1 k =
      { up1 with sessions := assocSet p.up.sessions k { uctx with pendingUsageReports := [] } } := by
    simp [clearPending, hu1, hu]
  dsimp only
  rw [hres]
  dsimp only [PfcpSessCause.isSuccess]
  rw [hclear]
  have hcoh := coherent_pending p h.toCoherent
    { p.cp with
      receivedSessionReports := (c, req.report) :: p.cp.receivedSessionReports
      collectedUsageReports :=
        p.cp.collectedUsageReports ++ uctx.pendingUsageReports.map (fun u => (c, u)) }
    { up1 with sessions := assocSet p.up.sessions k { uctx with pendingUsageReports := [] } }
    k uctx [] hu rfl rfl rfl hu1n rfl hu1a rfl hu1f h.idle p.measured p.discarded
  refine { hcoh with volume := ?_ }
  have hpv := pending_set p.up.sessions k { uctx with pendingUsageReports := [] }
  rw [hu] at hpv
  simp only [pendingOpt, Option.map_some, Option.getD_some] at hpv
  have hnil : volumeOf [] = 0 := rfl
  have hv := h.volume
  simp only [reportedVolume, pendingVolume] at hv
  show p.measured = volumeOf ((p.cp.collectedUsageReports ++
      uctx.pendingUsageReports.map (fun u => (c, u))).map Prod.snd) +
    ((assocSet p.up.sessions k { uctx with pendingUsageReports := [] }).map
      pendingOfSession).sum + p.discarded
  rw [reportedVolume_add]
  omega

/-! ### Setup and release of the association -/

theorem lookup_of_mem_nodup {K V : Type} [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (hnd : (m.map Prod.fst).Nodup) (h : (k, v) ∈ m) : assocLookup m k = some v := by
  induction m with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | e
    · cases e; simp [assocLookup]
    · have hne : (k == k') = false := beq_eq_false_iff_ne.mpr fun eq => by
        subst eq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), e, rfl⟩)
      simp only [assocLookup, hne, Bool.false_eq_true, ite_false]
      exact ih hnd.2 e

theorem mem_of_lookup {K V : Type} [BEq K] [LawfulBEq K] (m : List (K × V)) (k : K) (v : V)
    (h : assocLookup m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp [assocLookup] at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases e : (k == k') = true
    · simp only [assocLookup, e, ite_true] at h
      cases h
      rw [eq_of_beq e]
      exact List.mem_cons_self
    · simp only [assocLookup, e, Bool.false_eq_true, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Both functions drop the same sessions and end with the same association. -/
theorem coherent_filter (p : N4Pair) (h : Coherent p) (cp' up' : SessionProcState)
    (keepCp keepUp : Seid × SessionContext → Bool)
    (a b : SessionAssocRecord)
    (hkeep : ∀ k ctx u uctx, assocLookup p.cp.sessions k = some ctx →
      assocLookup p.up.sessions u = some uctx → ctx.remoteFseid = some uctx.localFseid →
      uctx.remoteFseid = some ctx.localFseid → keepCp (k, ctx) = keepUp (u, uctx))
    (hcp : cp'.sessions = p.cp.sessions.filter keepCp)
    (hup : up'.sessions = p.up.sessions.filter keepUp)
    (hcpid : cp'.nodeId = p.cp.nodeId) (hupid : up'.nodeId = p.up.nodeId)
    (hcpa : cp'.associations = [(p.up.nodeId, a)]) (hupa : up'.associations = [(p.cp.nodeId, b)])
    (ha : a.peerFeatures = p.up.features ∧ a.established = true)
    (hb : b.peerFeatures = p.cp.features)
    (hcpf : cp'.features = p.cp.features) (hupf : up'.features = p.up.features)
    (hidle : cp'.pendingOps = []) (m d : Nat) : Coherent ⟨cp', up', m, d⟩ where
  assoc := by
    constructor
    · intro e; rw [hcpa] at e; cases e
    · intro e; rw [hupa] at e; cases e
    · intro _; exact ⟨a, by simp [hcpa, hupid], by simp [ha.1, hupf], ha.2⟩
    · intro _; exact ⟨b, by simp [hupa, hcpid], by simp [hb, hcpf]⟩
  idle := hidle
  cp_nodup := by simp only [hcp]; exact filter_nodup _ _ h.cp_nodup
  up_nodup := by simp only [hup]; exact filter_nodup _ _ h.up_nodup
  cp_up := by
    intro k ctx hl
    dsimp only at hl ⊢
    rw [hcp, lookup_filter _ _ _ h.cp_nodup, Option.filter_eq_some_iff] at hl
    obtain ⟨hl, hk⟩ := hl
    obtain ⟨g1, g2, u, x, g3, g4, g5, g6, g7⟩ := h.cp_up k ctx hl
    refine ⟨g1, g2.trans hupid.symm, u, x, g3, ?_, g5, g6, g7⟩
    rw [hup, lookup_filter _ _ _ h.up_nodup, Option.filter_eq_some_iff]
    refine ⟨g4, ?_⟩
    rw [← hkeep k ctx u.seid x hl g4 (by rw [g3, g5]) g6]
    exact hk
  up_cp := by
    intro j x hl
    dsimp only at hl ⊢
    rw [hup, lookup_filter _ _ _ h.up_nodup, Option.filter_eq_some_iff] at hl
    obtain ⟨hl, hk⟩ := hl
    obtain ⟨g1, g2, k, c, g3, g4, g5⟩ := h.up_cp j x hl
    refine ⟨g1, g2.trans hcpid.symm, k, c, ?_, g4, g5⟩
    rw [hcp, lookup_filter _ _ _ h.cp_nodup, Option.filter_eq_some_iff]
    refine ⟨g3, ?_⟩
    rw [hkeep k c j x g3 hl g4 g5]
    exact hk

theorem setupStep_inv (p : N4Pair) (retention : Option SessionRetentionInfo) (h : N4Inv p) :
    N4Inv (setupStep p retention) := by
  unfold setupStep
  generalize hb : buildCpAssocSetupReq p.cp retention = built
  obtain ⟨req, cp1⟩ := built
  unfold buildCpAssocSetupReq at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨hreq, hcp1⟩ := hb
  have hreqn : req.nodeId = p.cp.nodeId := by rw [← hreq]
  have hreqf : req.features = p.cp.features := by rw [← hreq]
  have hreqr : req.retentionInfo = retention := by rw [← hreq]
  have hsess : cp1.sessions = p.cp.sessions := by rw [← hcp1]; rfl
  have hcp1a : cp1.associations = p.cp.associations := by rw [← hcp1]; rfl
  have hcp1n : cp1.nodeId = p.cp.nodeId := by rw [← hcp1]; rfl
  have hcp1f : cp1.features = p.cp.features := by rw [← hcp1]; rfl
  have hcp1u : cp1.collectedUsageReports = p.cp.collectedUsageReports := by rw [← hcp1]; rfl
  have hcp1p : cp1.pendingOps = [] := by rw [← hcp1]; exact h.idle
  dsimp only
  by_cases hv : (req.protocolVersion != p.up.supportedVersion) = true
  · have hup : handleUpAssocSetupReq p.up p.cp.localIp req =
        (p.up, .versionNotSupported
          { header := (buildMatchedResponseHeader msgTypeVersionNotSupportedResp none
              req.header) }) := by
      simp [handleUpAssocSetupReq, hv]
    rw [hup]
    have hcoh := coherent_same p h.toCoherent cp1 p.up hsess rfl hcp1n rfl hcp1a rfl hcp1f rfl
      hcp1p p.measured p.discarded
    refine { hcoh with volume := ?_ }
    show p.measured = reportedVolume cp1 + pendingVolume p.up + p.discarded
    simp only [reportedVolume, hcp1u]
    exact h.volume
  -- the association is (re-)established
  have hassocUp : assocSet p.up.associations p.cp.nodeId
      = fun r => [(p.cp.nodeId, r)] := by
    funext r
    by_cases e : p.up.associations = []
    · simp [e, assocSet]
    · obtain ⟨b, h1, _⟩ := h.assoc.up_one e
      simp [h1, assocSet]
  have hassocCp : assocSet p.cp.associations p.up.nodeId
      = fun r => [(p.up.nodeId, r)] := by
    funext r
    by_cases e : p.cp.associations = []
    · simp [e, assocSet]
    · obtain ⟨a, h1, _⟩ := h.assoc.cp_one e
      simp [h1, assocSet]
  -- what each side keeps
  let kept (ip : EntityAddr) := keptByRetention retention (some ip)
  let psrei := (assocLookup p.up.associations p.cp.nodeId).isSome &&
    p.up.sessions.any (fun q => q.2.peer == p.cp.nodeId &&
      keptByRetention retention (q.2.remoteFseid.map (·.entityIp)))
  let keepUp : Seid × SessionContext → Bool := fun q =>
    !(assocLookup p.up.associations p.cp.nodeId).isSome ||
      (q.2.peer != p.cp.nodeId || keptByRetention retention (q.2.remoteFseid.map (·.entityIp)))
  let keepCp : Seid × SessionContext → Bool := fun q =>
    q.2.peer != p.up.nodeId || (psrei && kept q.2.localFseid.entityIp)
  have hfil : (if (assocLookup p.up.associations p.cp.nodeId).isSome = true then
        filterSessionsForRetention p.up.sessions p.cp.nodeId retention
      else (p.up.sessions, false)) = (p.up.sessions.filter keepUp, psrei) := by
    cases hs : (assocLookup p.up.associations p.cp.nodeId).isSome
    · simp only [Bool.false_eq_true, ite_false, keepUp, psrei, hs, Bool.not_false, Bool.true_or,
        Bool.false_and, List.filter_eq_self.mpr (fun _ _ => rfl)]
    · simp only [ite_true, filterSessionsForRetention, keepUp, psrei, hs, Bool.not_true,
        Bool.false_or, Bool.true_and]
  unfold handleUpAssocSetupReq upStoreAssociation
  rw [ite_eq_right hv]
  dsimp only
  rw [hreqn, hreqr, hfil]
  dsimp only
  unfold handleCpAssocSetupResp
  simp only [PfcpSessCause.isSuccess, ite_true]
  unfold SessionProcState.dropSessions
  dsimp only
  -- corresponding sessions are kept or dropped together
  have hkeep : ∀ k ctx u uctx, assocLookup p.cp.sessions k = some ctx →
      assocLookup p.up.sessions u = some uctx → ctx.remoteFseid = some uctx.localFseid →
      uctx.remoteFseid = some ctx.localFseid → keepCp (k, ctx) = keepUp (u, uctx) := by
    intro k ctx u uctx hk hu _ hur
    have hcpne : p.cp.associations ≠ [] := fun e => by
      rw [(h.assoc.cp_none e).2] at hk; simp [assocLookup] at hk
    have hupne : p.up.associations ≠ [] := fun e => hcpne (h.assoc.up_none e)
    obtain ⟨b, h1, _⟩ := h.assoc.up_one hupne
    have hs : (assocLookup p.up.associations p.cp.nodeId).isSome = true := by
      simp [h1, assocLookup]
    have hcpeer : ctx.peer = p.up.nodeId := (h.cp_up k ctx hk).2.1
    have hupeer : uctx.peer = p.cp.nodeId := (h.up_cp u uctx hu).2.1
    have hmem : (u, uctx) ∈ p.up.sessions := mem_of_lookup _ _ _ hu
    simp only [keepCp, keepUp, psrei, kept, hs, hcpeer, hupeer, hur, bne_self_eq_false,
      Bool.not_true, Bool.false_or, Bool.true_and, Option.map_some]
    cases hkv : keptByRetention retention (some ctx.localFseid.entityIp)
    · rw [Bool.and_false]
    · rw [Bool.and_true]
      exact List.any_eq_true.mpr ⟨(u, uctx), hmem, by simp [hupeer, hur, hkv]⟩
  have hcoh := coherent_filter p h.toCoherent
    { cp1 with
      sessions := p.cp.sessions.filter keepCp
      pendingOps := []
      associations := [(p.up.nodeId,
        { peer := p.up.nodeId, peerEntities := [p.up.localIp],
          recoveryTimestamp := p.up.recoveryTimestamp, peerFeatures := p.up.features,
          ueIpPools := p.up.ueIpPools, nfInstanceId := p.up.nfInstanceId,
          packetInspection := p.up.packetInspection, operatorCaps := p.up.operatorCaps,
          isIpups := p.up.isIpups, established := true })]
      drainingPeers := cp1.drainingPeers.filter (· != p.up.nodeId) }
    { p.up with
      associations := [(p.cp.nodeId,
        { peer := p.cp.nodeId, peerEntities := [p.cp.localIp],
          recoveryTimestamp := req.recoveryTimestamp, peerFeatures := req.features,
          smfSetId := req.smfSetId, established := true })]
      sessions := p.up.sessions.filter keepUp
      drainingPeers := p.up.drainingPeers.filter (· != p.cp.nodeId) }
    keepCp keepUp _ _ hkeep rfl rfl hcp1n rfl rfl rfl ⟨rfl, rfl⟩ hreqf hcp1f rfl rfl
  have hle : pendingVolume { p.up with sessions := p.up.sessions.filter keepUp } ≤
      pendingVolume p.up := pending_filter_le _ _
  simp only [hsess, hcp1a, hcp1p, hassocUp, hassocCp, List.filter_nil]
  refine { hcoh p.measured _ with volume := ?_ }
  have hv' := h.volume
  simp only [pendingVolume] at hv' hle ⊢
  simp only [reportedVolume, hcp1u] at hv' ⊢
  omega

theorem releaseStep_inv (p : N4Pair) (h : N4Inv p) : N4Inv (releaseStep p) := by
  unfold releaseStep
  generalize hb : buildCpAssocReleaseReq p.cp = built
  obtain ⟨req, cp1⟩ := built
  unfold buildCpAssocReleaseReq at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨hreq, hcp1⟩ := hb
  have hreqn : req.nodeId = p.cp.nodeId := by rw [← hreq]
  have hsess : cp1.sessions = p.cp.sessions := by rw [← hcp1]; rfl
  have hcp1a : cp1.associations = p.cp.associations := by rw [← hcp1]; rfl
  have hcp1f : cp1.features = p.cp.features := by rw [← hcp1]; rfl
  have hcp1u : cp1.collectedUsageReports = p.cp.collectedUsageReports := by rw [← hcp1]; rfl
  have hcp1p : cp1.pendingOps = [] := by rw [← hcp1]; exact h.idle
  have hnext : smfSetSuccessor p.up p.cp.nodeId = none := by
    unfold smfSetSuccessor
    by_cases e : p.up.associations = []
    · simp [e, assocLookup]
    · obtain ⟨b, h1, _⟩ := h.assoc.up_one e
      simp only [h1, assocLookup, beq_self_eq_true, ite_true]
      split
      · rfl
      · split <;> simp
  have hpre : shouldPreserveSessionsOnRelease cp1 p.up.nodeId false = false := by
    unfold shouldPreserveSessionsOnRelease
    split <;> simp
  have hup0 : p.up.sessions.filter (fun q => q.2.peer != p.cp.nodeId) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨j, x⟩ hm
    have hx := lookup_of_mem_nodup _ _ _ h.up_nodup hm
    simp [(h.up_cp j x hx).2.1]
  have hcp0 : p.cp.sessions.filter (fun q => q.2.peer != p.up.nodeId) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨k, x⟩ hm
    have hx := lookup_of_mem_nodup _ _ _ h.cp_nodup hm
    simp [(h.cp_up k x hx).2.1]
  have herase : assocErase p.up.associations p.cp.nodeId = [] := by
    by_cases e : p.up.associations = []
    · simp [e, assocErase]
    · obtain ⟨b, h1, _⟩ := h.assoc.up_one e
      simp [h1, assocErase]
  have herase' : assocErase p.cp.associations p.up.nodeId = [] := by
    by_cases e : p.cp.associations = []
    · simp [e, assocErase]
    · obtain ⟨a, h1, _⟩ := h.assoc.cp_one e
      simp [h1, assocErase]
  unfold handleUpAssocReleaseReq handleCpAssocReleaseResp SessionProcState.dropSessions
  dsimp only [PfcpSessCause.isSuccess]
  rw [hreqn, hnext]
  dsimp only
  rw [hpre]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, hsess, hcp1a, hcp1p, hup0, hcp0,
    herase, herase', List.filter_nil]
  refine { assoc := ?_, idle := rfl, cp_nodup := List.nodup_nil, up_nodup := List.nodup_nil,
           cp_up := ?_, up_cp := ?_, volume := ?_ }
  · constructor
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; rfl
    · intro e; exact absurd rfl e
    · intro e; exact absurd rfl e
  · intro k ctx hl; simp [assocLookup] at hl
  · intro j x hl; simp [assocLookup] at hl
  · have hv := h.volume
    show p.measured = reportedVolume _ + 0 + (p.discarded + (pendingVolume p.up - 0))
    simp only [reportedVolume, hcp1u] at hv ⊢
    omega

/-! ## Any sequence of procedures -/

theorem step_inv (p : N4Pair) (e : N4Event) (h : N4Inv p) : N4Inv (p.step e) := by
  cases e with
  | establish rules valid => exact establishStep_inv p rules valid h
  | modify k ops valid query all => exact modifyStep_inv p k ops valid query all h
  | delete k => exact deleteStep_inv p k h
  | measure k urr v => exact measureStep_inv p k urr v h
  | report k => exact reportStep_inv p k h
  | setup retention => exact setupStep_inv p retention h
  | release => exact releaseStep_inv p h

theorem run_inv (events : List N4Event) (p : N4Pair) (h : N4Inv p) :
    N4Inv (events.foldl N4Pair.step p) := by
  induction events generalizing p with
  | nil => exact h
  | cons e es ih => exact ih _ (step_inv p e h)

/-- Whatever procedures run, a SEID identifies one session endpoint, in the CP function and in
the UP function. -/
@[req "REQ-29244-7.2.2.4.1-020"]
theorem seid_identifies_endpoint (p : N4Pair) (h : N4Inv p) (events : List N4Event) :
    ((events.foldl N4Pair.step p).cp.sessions.map Prod.fst).Nodup ∧
      ((events.foldl N4Pair.step p).up.sessions.map Prod.fst).Nodup :=
  ⟨(run_inv events p h).cp_nodup, (run_inv events p h).up_nodup⟩

/-- Two functions with no association and no session satisfy the invariant. -/
theorem initial_inv (cp up : SessionProcState) (hcpa : cp.associations = [])
    (hupa : up.associations = []) (hcps : cp.sessions = []) (hups : up.sessions = [])
    (hcpp : cp.pendingOps = []) (hcpu : cp.collectedUsageReports = []) :
    N4Inv { cp, up } where
  assoc := by
    constructor
    · intro _; exact ⟨hupa, hcps⟩
    · intro _; exact hcpa
    · intro e; exact absurd hcpa e
    · intro e; exact absurd hupa e
  idle := hcpp
  cp_nodup := by simp [hcps]
  up_nodup := by simp [hups]
  cp_up := by intro k ctx hl; simp [hcps, assocLookup] at hl
  up_cp := by intro j x hl; simp [hups, assocLookup] at hl
  volume := by simp [reportedVolume, pendingVolume, volumeOf, hcpu, hups]

/-- After any sequence of procedures, both functions hold the same sessions with the same rules,
and each knows the F-SEID of the other. -/
theorem sessions_coherent (p : N4Pair) (h : N4Inv p) (events : List N4Event) :
    Coherent (events.foldl N4Pair.step p) :=
  (run_inv events p h).toCoherent

/-- After any sequence of procedures, every measured volume is at the CP function, still pending
in the UP function, or was discarded with its session. None is counted twice. -/
theorem usage_conserved (p : N4Pair) (h : N4Inv p) (events : List N4Event) :
    let q := events.foldl N4Pair.step p
    q.measured = reportedVolume q.cp + pendingVolume q.up + q.discarded :=
  (run_inv events p h).volume

/-! ### Restart of a peer

A restarted function has lost its sessions and its association. The two functions disagree until
the association is set up again; the new setup, without session retention, makes the survivor
delete its sessions too. -/

/-- The UP function restarts. -/
def restartUp (p : N4Pair) : N4Pair :=
  { p with
    up := { p.up with sessions := [], associations := [],
                      recoveryTimestamp := p.up.recoveryTimestamp + 1 }
    discarded := p.discarded + pendingVolume p.up }

/-- The CP function restarts. The usage it had received is charging data and is not lost. -/
def restartCp (p : N4Pair) : N4Pair :=
  { p with
    cp := { p.cp with sessions := [], associations := [], pendingOps := [],
                      recoveryTimestamp := p.cp.recoveryTimestamp + 1 } }

theorem empty_inv (p : N4Pair) (a b : SessionAssocRecord)
    (hcps : p.cp.sessions = []) (hups : p.up.sessions = []) (hidle : p.cp.pendingOps = [])
    (hcpa : p.cp.associations = [(p.up.nodeId, a)])
    (hupa : p.up.associations = [(p.cp.nodeId, b)])
    (ha : a.peerFeatures = p.up.features ∧ a.established = true)
    (hb : b.peerFeatures = p.cp.features)
    (hv : p.measured = reportedVolume p.cp + p.discarded) : N4Inv p where
  assoc := by
    constructor
    · intro e; rw [hcpa] at e; cases e
    · intro e; rw [hupa] at e; cases e
    · intro _; exact ⟨a, hcpa, ha.1, ha.2⟩
    · intro _; exact ⟨b, hupa, hb⟩
  idle := hidle
  cp_nodup := by simp [hcps]
  up_nodup := by simp [hups]
  cp_up := by intro k ctx hl; simp [hcps, assocLookup] at hl
  up_cp := by intro j x hl; simp [hups, assocLookup] at hl
  volume := by simpa [pendingVolume, hups] using hv

/-- A UP restart followed by a new association setup restores the invariant. -/
theorem restart_up_then_setup (p : N4Pair) (h : N4Inv p)
    (hver : p.cp.supportedVersion = p.up.supportedVersion) :
    N4Inv (setupStep (restartUp p) none) := by
  have hcp : assocSet p.cp.associations p.up.nodeId
      = fun r => [(p.up.nodeId, r)] := by
    funext r
    by_cases e : p.cp.associations = []
    · simp [e, assocSet]
    · obtain ⟨a, h1, _⟩ := h.assoc.cp_one e
      simp [h1, assocSet]
  have hdrop : p.cp.sessions.filter (fun q => q.2.peer != p.up.nodeId) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨k, x⟩ hm
    have hx := lookup_of_mem_nodup _ _ _ h.cp_nodup hm
    simp [(h.cp_up k x hx).2.1]
  have hv := h.volume
  unfold setupStep buildCpAssocSetupReq restartUp
  simp only [SessionProcState.allocSeq, handleUpAssocSetupReq, upStoreAssociation, hver,
    bne_self_eq_false,
    Bool.false_eq_true, ite_false, assocLookup, Option.isSome_none, handleCpAssocSetupResp,
    PfcpSessCause.isSuccess, ite_true, SessionProcState.dropSessions, Bool.false_and,
    Bool.or_false]
  refine empty_inv _
    { peer := p.up.nodeId, peerEntities := [p.up.localIp],
      recoveryTimestamp := p.up.recoveryTimestamp + 1, peerFeatures := p.up.features,
      ueIpPools := p.up.ueIpPools, nfInstanceId := p.up.nfInstanceId,
      packetInspection := p.up.packetInspection, operatorCaps := p.up.operatorCaps,
      isIpups := p.up.isIpups, established := true }
    { peer := p.cp.nodeId, peerEntities := [p.cp.localIp],
      recoveryTimestamp := p.cp.recoveryTimestamp, peerFeatures := p.cp.features,
      smfSetId := if p.cp.features.mpas then p.cp.smfSetId else none, established := true }
    hdrop rfl (by simp [h.idle]) (by rw [hcp]) rfl ⟨rfl, rfl⟩ rfl ?_
  simp only [reportedVolume, pendingVolume, List.map_nil, List.sum_nil, Nat.sub_self,
    Nat.add_zero] at hv ⊢
  omega

/-- A CP restart followed by a new association setup restores the invariant. -/
theorem restart_cp_then_setup (p : N4Pair) (h : N4Inv p)
    (hver : p.cp.supportedVersion = p.up.supportedVersion) :
    N4Inv (setupStep (restartCp p) none) := by
  have hup : assocSet p.up.associations p.cp.nodeId
      = fun r => [(p.cp.nodeId, r)] := by
    funext r
    by_cases e : p.up.associations = []
    · simp [e, assocSet]
    · obtain ⟨b, h1, _⟩ := h.assoc.up_one e
      simp [h1, assocSet]
  -- every UP session belongs to the restarted CP function
  have hpeer : ∀ q ∈ p.up.sessions, q.2.peer = p.cp.nodeId := by
    rintro ⟨j, x⟩ hm
    exact (h.up_cp j x (lookup_of_mem_nodup _ _ _ h.up_nodup hm)).2.1
  have hfil : (if (assocLookup p.up.associations p.cp.nodeId).isSome = true then
        filterSessionsForRetention p.up.sessions p.cp.nodeId none
      else (p.up.sessions, false)) = ([], false) := by
    by_cases e : p.up.associations = []
    · have hs : p.up.sessions = [] := by
        have hc := (h.assoc.cp_none (h.assoc.up_none e)).2
        cases hm : p.up.sessions with
        | nil => rfl
        | cons q tl =>
          obtain ⟨j, x⟩ := q
          have hx : assocLookup p.up.sessions j = some x := by simp [hm, assocLookup]
          obtain ⟨_, _, k, c, hk, _⟩ := h.up_cp j x hx
          rw [hc] at hk; simp [assocLookup] at hk
      simp [e, assocLookup, hs]
    · obtain ⟨b, h1, _⟩ := h.assoc.up_one e
      have hs : (assocLookup p.up.associations p.cp.nodeId).isSome = true := by
        simp [h1, assocLookup]
      rw [ite_eq_left hs]
      simp only [filterSessionsForRetention, keptByRetention, Bool.or_false, Bool.and_false,
        Prod.mk.injEq]
      refine ⟨?_, by simp⟩
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp [hpeer q hq]
  have hv := h.volume
  unfold setupStep buildCpAssocSetupReq restartCp
  simp only [SessionProcState.allocSeq, handleUpAssocSetupReq, upStoreAssociation, hver,
    bne_self_eq_false,
    Bool.false_eq_true, ite_false, hfil, handleCpAssocSetupResp,
    PfcpSessCause.isSuccess, ite_true, SessionProcState.dropSessions, Bool.false_and,
    Bool.or_false, List.filter_nil, assocSet]
  refine empty_inv _
    { peer := p.up.nodeId, peerEntities := [p.up.localIp],
      recoveryTimestamp := p.up.recoveryTimestamp, peerFeatures := p.up.features,
      ueIpPools := p.up.ueIpPools, nfInstanceId := p.up.nfInstanceId,
      packetInspection := p.up.packetInspection, operatorCaps := p.up.operatorCaps,
      isIpups := p.up.isIpups, established := true }
    { peer := p.cp.nodeId, peerEntities := [p.cp.localIp],
      recoveryTimestamp := p.cp.recoveryTimestamp + 1, peerFeatures := p.cp.features,
      smfSetId := if p.cp.features.mpas then p.cp.smfSetId else none, established := true }
    rfl rfl rfl rfl (by rw [hup]) ⟨rfl, rfl⟩ rfl ?_
  simp only [reportedVolume, pendingVolume, List.map_nil, List.sum_nil, Nat.sub_zero] at hv ⊢
  omega

end FiveGLean.TS29244
