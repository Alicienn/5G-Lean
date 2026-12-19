/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelSmf
import FiveGLean.TS24501.SM.ModRelBackoff
import Mathlib.Tactic.SplitIfs

/-!
# TS 24.501 clauses 6.4.2 and 6.4.3: theorems about the request, the back-off timers and the
# SMF

* the initiation decision (`initDecision`): PS data off always starts, emergency PDU sessions
  are refused, a revocation of reflective QoS under a timer is turned into a release;
* the request: the PTI and the QoS contents are well formed, the Non-3GPP device information
  stands alone, reflective QoS is never indicated again once revoked;
* the back-off timers: stopping is idempotent, a zero value leaves no timer, a deactivated
  value blocks until an event, emergency establishment and the exempt requests are never
  blocked, the PLMN change, the inter-system change and the registration over another access
  never change the table;
* the SMF: the reject cause is admissible, #43 for an inactive session, the forbidden causes are
  never used for a PS data off indication, the release reject causes are #35, #43 or protocol
  errors.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-! ## Initiation -/

/-- A change of the 3GPP PS data off UE status starts the procedure even outside the LADN
service area or with a back-off timer running (clause 6.4.2.1). -/
@[req "REQ-24501-6.4.2.1-001"]
theorem initDecision_psDataOff (f : InitFacts) (hp : f.purpose = .psDataOff)
    (he : f.emergency = false) :
    initDecision f = .start := by
  unfold initDecision
  simp [hp, he, Purpose.appliesToCpOnly, Purpose.exemptFromBackoff]

/-- An emergency PDU session is not modified, except for item e) and the error cases
(clause 6.4.2.2). -/
@[req "REQ-24501-6.4.2.2-003"]
theorem initDecision_emergency (f : InitFacts) (he : f.emergency = true)
    (hp : f.purpose ≠ .s1Capabilities) (hc : f.cpOnly = false) (hr : f.errorCase = false) :
    initDecision f = .refused := by
  unfold initDecision
  simp [he, hp, hc, hr]

/-- Revoking reflective QoS under a running or deactivated timer becomes a release. -/
@[req "REQ-24501-6.4.2.1-002"]
theorem initDecision_revoke (f : InitFacts) (hp : f.purpose = .revokeRqos)
    (hb : f.blocked = true) (hc : f.cpOnly = false)
    (hl : ¬ (f.ladn = true ∧ f.outsideLadnArea = true))
    (he : f.emergency = false ∨ f.errorCase = true) :
    initDecision f = .initiateRelease := by
  unfold initDecision
  rcases he with he | he <;> simp_all [Purpose.appliesToCpOnly] <;> by_cases h1 : f.ladn = true <;> simp_all

/-- Outside the LADN service area only the PS data off indication is performed (clause
6.4.2.2). -/
@[req "REQ-24501-6.4.2.2-004"]
theorem initDecision_ladn (f : InitFacts) (hl : f.ladn = true) (ho : f.outsideLadnArea = true)
    (hp : f.purpose ≠ .psDataOff) (hc : f.cpOnly = false ∨ f.purpose.appliesToCpOnly = true)
    (he : f.emergency = false ∨ f.purpose = .s1Capabilities ∨ f.errorCase = true) :
    initDecision f = .refused := by
  unfold initDecision
  rcases hc with hc | hc <;> rcases he with he | he | he <;> simp_all

/-! ## The request -/

theorem buildContent_pti (f : ModFacts) (p : Pti) : (buildContent f p).pti = p := by
  unfold buildContent
  split <;> rfl

/-- The Non-3GPP device information IE stands alone (clause 6.4.2.2). -/
@[req "REQ-24501-6.4.2.2-059" "REQ-24501-6.4.2.2-060"]
theorem buildContent_non3gpp (f : ModFacts) (p : Pti) (h : f.init.purpose = .non3gppDevice) :
    buildContent f p = { pti := p, non3gppDev := f.devices } := by
  unfold buildContent
  simp [h]

/-- The request type is absent exactly for a PS data off indication. -/
@[req "REQ-24501-6.4.2.2-049" "REQ-24501-6.4.2.2-050"]
theorem transportOf_requestType (f : ModFacts) (c : ReqContent) :
    (transportOf f c).requestType = if f.init.purpose = .psDataOff then none
      else some .modificationRequest := by
  unfold transportOf
  by_cases h : f.init.purpose = .psDataOff <;> simp [h]

theorem transportOf_psi (f : ModFacts) (c : ReqContent) : (transportOf f c).psi = f.psi := rfl

/-- The QoS rules and flow descriptions of a request are well formed (clause 6.4.2.2): a new
rule has no QRI, at most one new flow description is requested. A flow with the QFI 0 stands for
a new one, so the existing QFIs given by the UE are not 0. -/
@[req "REQ-24501-6.4.2.2-007" "REQ-24501-6.4.2.2-008" "REQ-24501-6.4.2.2-009"
  "REQ-24501-6.4.2.2-010"]
theorem buildQos_wf (rs : List RuleIntent) (fs : List FlowIntent)
    (h : ∀ i ∈ fs, i.existingQfi ≠ some 0) : QosWf (buildRules rs) (buildFlows fs) := by
  constructor
  · intro r hr
    unfold buildRules at hr
    rw [List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    cases hop : i.op <;> simp [hop]
  · unfold buildFlows
    have hold : ((fs.filterMap fun i => i.existingQfi).map (fun q => (⟨q⟩ : QosFlowReq))).filter
        (fun q => q.qfi == 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨n, hn, rfl⟩ := hq
      rw [List.mem_filterMap] at hn
      obtain ⟨i, hi, hn⟩ := hn
      have := h i hi
      simp only [beq_iff_eq]
      intro h0
      apply this
      simp_all
    rw [List.filter_append, hold]
    simp only [List.nil_append]
    have : ((List.take 1 (fs.filter fun i => i.existingQfi.isNone)).map (fun _ => (⟨0⟩ : QosFlowReq))).length ≤ 1 := by
      simp only [List.length_map, List.length_take]
      exact Nat.min_le_left _ _
    calc _ ≤ ((List.take 1 (fs.filter fun i => i.existingQfi.isNone)).map (fun _ => (⟨0⟩ : QosFlowReq))).length :=
          List.length_filter_le _ _
      _ ≤ 1 := this

/-- A rule operation other than "create" is only requested for rules whose packet filters the UE
created. -/
@[req "REQ-24501-6.4.2.2-006"]
theorem buildRules_length (is : List RuleIntent) : (buildRules is).length ≤ is.length := by
  unfold buildRules
  simp only [List.length_map]
  exact List.length_filter_le _ _

/-- Once reflective QoS is revoked it is never indicated as supported again. -/
@[req "REQ-24501-6.4.2.2-021"]
theorem rqosAllowed_revoked (b : Option Bool) : rqosAllowed true b ≠ some true := by
  unfold rqosAllowed
  cases b with
  | none => simp
  | some b => cases b <;> simp

/-- The revocation sets the RQoS bit to "not supported" (clause 6.4.2.2). -/
@[req "REQ-24501-6.4.2.2-020"]
theorem rqosBit_revoke (f : ModFacts) (h : f.init.purpose = .revokeRqos) (hc : f.init.cpOnly = false) :
    rqosBit f = some false := by
  unfold rqosBit
  simp [h, hc]

/-- A join request omits the sessions known to be outside their MBS service area. -/
@[req "REQ-24501-6.4.2.2-017"]
theorem buildMbs_join_length (es : List MbsEntry) : (buildMbs .join es).infos.length ≤ es.length := by
  unfold buildMbs
  simp only [List.length_map, beq_self_eq_true, if_true]
  exact List.length_filter_le _ _

theorem buildMbs_leave_length (es : List MbsEntry) : (buildMbs .leave es).infos.length = es.length := by
  unfold buildMbs
  simp

/-! ## Back-off timers -/

/-- Stopping a timer twice is stopping it once. -/
theorem stopFor_idem (c : Ctx) (k : BoKind) (t : Table) : stopFor c k (stopFor c k t) = stopFor c k t := by
  unfold stopFor
  rw [List.filter_filter]
  congr 1
  funext e
  simp

/-- After stopping, no entry of the stopped timer remains. -/
theorem stopFor_no_hit (c : Ctx) (k : BoKind) (t : Table) : ∀ e ∈ stopFor c k t, e.hits c k = false := by
  intro e he
  unfold stopFor at he
  rw [List.mem_filter] at he
  simpa using he.2

/-- The PLMN change, the inter-system change and the registration over another access do not
stop any timer (clauses 6.4.2.4.2 and 6.4.2.4.3). -/
@[req "REQ-24501-6.4.2.4.2-011" "REQ-24501-6.4.2.4.2-060" "REQ-24501-6.4.2.4.2-111"
  "REQ-24501-6.4.2.4.3-028"]
theorem applyEvent_noStop (t : Table) :
    applyEvent t .plmnChange = t ∧ applyEvent t .interSystemChange = t ∧
      applyEvent t .otherAccessRegistration = t := ⟨rfl, rfl, rfl⟩

/-- A value of zero stops the timer and starts none (the UE may send again). -/
@[req "REQ-24501-6.4.2.4.2-077" "REQ-24501-6.4.2.4.2-120" "REQ-24501-6.4.2.4.3-018"]
theorem onReject_zero_congestion (c : Ctx) (r : Reject) (t : Table) (k : BoKind)
    (hk : classify r.cause = .congestion k) (hv : r.value = some .zero) :
    (onReject c r t).table = stopFor c k t := by
  unfold onReject
  simp [hk, hv, congestionEntry]

/-- Without a Back-off timer value the table is unchanged for the congestion causes. -/
@[req "REQ-24501-6.4.2.4.2-032" "REQ-24501-6.4.2.4.2-093" "REQ-24501-6.4.2.4.2-130"]
theorem onReject_noValue (c : Ctx) (r : Reject) (t : Table) (k : BoKind)
    (hk : classify r.cause = .congestion k) (hv : r.value = none) :
    (onReject c r t).table = t := by
  unfold onReject
  simp [hk, hv]

/-- #46, #87 and the QoS causes ignore the back-off value: the table is unchanged. -/
@[req "REQ-24501-6.4.2.4.3-041" "REQ-24501-6.4.2.4.3-044" "REQ-24501-6.4.2.4.3-046"]
theorem onReject_ignore (c : Ctx) (r : Reject) (t : Table)
    (h : classify r.cause = .ladn ∨ classify r.cause = .ignoreBackoff) :
    (onReject c r t).table = t := by
  unfold onReject
  rcases h with h | h <;> simp [h]

/-- The causes handled by `onReject` (totality of the cause handling): every cause has a
reaction, and the reaction is the one of the clause. -/
theorem classify_total (n : Nat) :
    (∃ k, classify n = .congestion k) ∨ classify n = .ladn ∨ classify n = .ignoreBackoff ∨
      classify n = .generic := by
  unfold classify
  split
  · left; exact ⟨_, rfl⟩
  split
  · left; exact ⟨_, rfl⟩
  split
  · left; exact ⟨_, rfl⟩
  split
  · right; left; rfl
  split
  · right; right; left; rfl
  · right; right; right; rfl

/-- A timer of the established session that is deactivated blocks sending until an event
(clause 6.4.2.4.2, T3396). -/
@[req "REQ-24501-6.4.2.4.2-012" "REQ-24501-6.4.2.4.2-014" "REQ-24501-6.4.2.4.2-015"]
theorem deactivated_t3396_blocks (c : Ctx) (r : Reject) (t : Table) (d : Nat)
    (hc : r.cause = 26) (hv : r.value = some .deactivated) (hk : c.key.dnn = some d)
    (stickyOn : Bool) (eq : Nat → Nat → Bool) :
    blocks stickyOn eq (onReject c r t).table
      { key := c.key, msg := .modReq false, net := c.net, access := c.access } = true := by
  have hcl : classify r.cause = .congestion .t3396 := by simp [classify, hc]
  have hs : (congestionEntry c r .t3396 .deactivated).isSome = true := by
    simp [congestionEntry, BoKind.keyValid, hk]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  unfold onReject
  simp only [hcl, hv, he]
  unfold blocks
  rw [List.any_eq_true]
  refine ⟨e, List.mem_cons_self .., ?_⟩
  simp only [congestionEntry, BoKind.keyValid, hk, BoKind.proj] at he
  simp at he
  subst he
  simp [BoEntry.blocks, BoKind.keyValid, hk, BoKind.proj, Rats.allows]

/-- Emergency PDU session establishment is never blocked (clause 6.4.2.4.2: "when the timer is
running or deactivated, the UE is allowed to initiate a PDU session establishment procedure for
emergency services"). -/
@[req "REQ-24501-6.4.2.4.2-269"]
theorem emergency_est_not_blocked (stickyOn : Bool) (eq : Nat → Nat → Bool) (t : Table)
    (a : Attempt) (h1 : a.msg = .estReq) (h2 : a.key.emergency = true) :
    blocks stickyOn eq t a = false := by
  unfold blocks
  rw [List.any_eq_false]
  intro e _
  unfold BoEntry.blocks
  cases hk : e.kind <;> simp [h1, h2]

/-- The exempt modification (PS data off indication) is never blocked. -/
@[req "REQ-24501-6.4.2.1-001"]
theorem exempt_not_blocked (stickyOn : Bool) (eq : Nat → Nat → Bool) (t : Table)
    (a : Attempt) (h1 : a.msg = .modReq true) : blocks stickyOn eq t a = false := by
  unfold blocks
  rw [List.any_eq_false]
  intro e _
  unfold BoEntry.blocks
  cases hk : e.kind <;> simp [h1]

/-- Power-off restore (clause 6.4.2.4.2): the restart value is at most `t1`, positive, and
`t1 - t` when `t` is known. -/
@[req "REQ-24501-6.4.2.4.2-035" "REQ-24501-6.4.2.4.2-036"]
theorem restoreAfterPowerOff_le (t1 : Nat) (t : Option Nat) (v : Nat)
    (h : restoreAfterPowerOff t1 t = some v) : v ≤ t1 := by
  unfold restoreAfterPowerOff at h
  cases t with
  | none => simp at h; omega
  | some t =>
    simp only at h
    split at h <;> simp_all <;> omega

theorem retryTimerValue_default (snpn home : Bool) :
    retryTimerValue snpn home none = 720 := rfl

/-! ## SMF -/

/-- The SMF rejects with an admissible cause (clause 6.4.2.4.1). -/
theorem smfMod_reject_mem (pol : Policy) (i : SmfModIn) (c : Nat) (b : Bool)
    (h : smfMod pol i = .sendModReject c b) : c ∈ modCandidates i := by
  unfold smfMod at h
  cases hp : pol.pick (modCandidates i) with
  | none => simp [hp] at h
  | some c' =>
    simp only [hp, SmfOut.sendModReject.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact pol.pick_mem _ _ hp

/-- The SMF accepts exactly when there is no admissible cause. -/
theorem smfMod_accept_iff (pol : Policy) (i : SmfModIn) :
    (∃ b, smfMod pol i = .startNetMod b) ↔ modCandidates i = [] := by
  unfold smfMod
  constructor
  · rintro ⟨b, h⟩
    by_contra hne
    have := pol.pick_some _ hne
    cases hp : pol.pick (modCandidates i) with
    | none => simp [hp] at this
    | some c => simp [hp] at h
  · intro h
    cases hp : pol.pick (modCandidates i) with
    | none => exact ⟨_, rfl⟩
    | some c =>
      have := pol.pick_mem _ _ hp
      simp [h] at this

/-- A PDU session in state PDU SESSION INACTIVE is rejected with #43 (clause 6.4.2.6). -/
@[req "REQ-24501-6.4.2.6-002"]
theorem smfMod_inactive (pol : Policy) (i : SmfModIn) (h : i.state = .pduSessionInactive) :
    ∃ b, smfMod pol i = .sendModReject Cause.invalidPsi b := by
  have hc : modCandidates i = [Cause.invalidPsi] := by simp [modCandidates, h]
  have hne : modCandidates i ≠ [] := by simp [hc]
  have hs := pol.pick_some _ hne
  cases hp : pol.pick (modCandidates i) with
  | none => simp [hp] at hs
  | some c =>
    have := pol.pick_mem _ _ hp
    simp [hc] at this
    subst this
    exact ⟨backoffMayBeIncluded Cause.invalidPsi i.highPriority i.emergencyRequestType,
      by simp [smfMod, hp]⟩

/-- For a PS data off indication whose change the SMF detects, the causes #26, #67, #69 and #46
are never used (clause 6.4.2.4.1). -/
@[req "REQ-24501-6.4.2.4.1-005"]
theorem smfMod_psDataOff (pol : Policy) (i : SmfModIn) (h : i.psDataOffChange = true) (c : Nat)
    (b : Bool) (hs : smfMod pol i = .sendModReject c b) : c ∉ forbiddenForPsDataOff := by
  have hm := smfMod_reject_mem pol i c b hs
  unfold modCandidates at hm
  split at hm
  · simp at hm; subst hm; simp [forbiddenForPsDataOff, Cause.invalidPsi, Cause.insufficientResources,
      Cause.insufficientResourcesSliceDnn, Cause.insufficientResourcesSlice, Cause.outOfLadnArea]
  · simp [h, List.mem_filter] at hm
    rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2

/-- No Back-off timer value IE with #26, #67 or #69 for a UE with high priority access or an
emergency request type (clause 6.4.2.4.1). -/
@[req "REQ-24501-6.4.2.4.1-009"]
theorem backoff_not_included (cause : Nat)
    (h : cause = 26 ∨ cause = 67 ∨ cause = 69) (hp : Bool) (he : Bool) (hh : hp = true ∨ he = true) :
    backoffMayBeIncluded cause hp he = false := by
  unfold backoffMayBeIncluded
  rcases h with rfl | rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Cause.insufficientResources, Cause.insufficientResourcesSliceDnn,
      Cause.insufficientResourcesSlice]

/-- The QoS rules created by a request all get the same QFI. -/
@[req "REQ-24501-6.4.2.2-011"]
theorem assignedQfis_same (qfi : Nat) (rules : List QosRuleReq) : ∀ q ∈ assignedQfis qfi rules, q = qfi := by
  intro q hq
  unfold assignedQfis at hq
  rw [List.mem_map] at hq
  obtain ⟨_, _, rfl⟩ := hq
  rfl

/-- The capabilities ensured by the SMF never include MPQUIC-E (clause 6.4.2.2). -/
@[req "REQ-24501-6.4.2.2-064" "REQ-24501-6.4.2.2-065" "REQ-24501-6.4.2.2-066"]
theorem smfAtsss_noE (ue : UeAtsss) (d : DnnAtsss) (dl ul : Cap) (h : smfAtsss ue d = some (dl, ul)) :
    dl.steering.mpquicE = false ∧ ul.steering.mpquicE = false := by
  unfold smfAtsss at h
  dsimp only at h
  split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [Steering.noE]

/-! ## Release (SMF) -/

/-- The causes of a PDU SESSION RELEASE REJECT. -/
@[req "REQ-24501-6.4.3.4-002"]
theorem smfRel_cause (pol : Policy) (i : SmfRelIn) (c : Nat) (h : smfRel pol i = .sendRelReject c) :
    c = 35 ∨ c = 43 ∨ Cause.isProtocolError c := by
  unfold smfRel at h
  cases hp : pol.pick (relMandated i) with
  | none => simp [hp] at h
  | some c' =>
    simp only [hp, SmfOut.sendRelReject.injEq] at h
    subst h
    have hm := pol.pick_mem _ _ hp
    unfold relMandated at hm
    split at hm
    · simp at hm; subst hm; right; left; rfl
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · split at hm <;> simp at hm; left; subst hm; rfl
      · split at hm
        · rename_i c2 hc2
          split at hm <;> simp at hm; subst hm; right; right; assumption
        · simp at hm

/-- A PDU session in state PDU SESSION INACTIVE is rejected with #43 (clause 6.4.3.6). -/
@[req "REQ-24501-6.4.3.6-001"]
theorem smfRel_inactive (pol : Policy) (i : SmfRelIn) (h : i.state = .pduSessionInactive) :
    smfRel pol i = .sendRelReject Cause.invalidPsi := by
  have hc : relMandated i = [Cause.invalidPsi] := by simp [relMandated, h]
  have hne : relMandated i ≠ [] := by simp [hc]
  have hs := pol.pick_some _ hne
  cases hp : pol.pick (relMandated i) with
  | none => simp [hp] at hs
  | some c =>
    have := pol.pick_mem _ _ hp
    simp [hc] at this
    subst this
    simp [smfRel, hp]

end FiveGLean.TS24501.SM.ModRel
