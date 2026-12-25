/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EpsState
import FiveGLean.TS24501.SM.EpsIsc
import FiveGLean.TS24501.SM.EpsQos

/-!
# Theorems about the Eps modules (clauses 6.1.3, 6.1.4, 6.1.4A, 6.1.5)
-/

namespace FiveGLean.TS24501.SM.Eps

open FiveGLean.TS24501.SM FiveGLean.TS24501.IE.Sm

/-! ## State machines -/

/-- A pending state always has its timer and a pending procedure transaction (UE). -/
theorem ue_timer_iff_pending (s : UeState) :
    (ueTimer s).isSome ↔ ptUeOf s = .procedureTransactionPending := by
  cases s <;> simp [ueTimer, ptUeOf]

theorem net_timer_iff_pending (s : NetState) :
    (netTimer s).isSome ↔ ptNetOf s = .procedureTransactionPending := by
  cases s <;> simp [netTimer, ptNetOf]

/-- The local release is handled in every state of the UE and leads to PDU SESSION INACTIVE. -/
theorem ue_localRelease (s : UeState) : ueStep s .localRelease = some .pduSessionInactive := by
  cases s <;> rfl

theorem net_localRelease_of_ne (s : NetState) (h : s ≠ .pduSessionActivePending) :
    netStep s .localRelease = some .pduSessionInactive := by
  cases s <;> first | rfl | exact absurd rfl h

/-- The network never enters PDU SESSION ACTIVE PENDING. -/
theorem netStep_ne_activePending (s : NetState) (e : NetEvent) :
    netStep s e ≠ some .pduSessionActivePending := by
  cases s <;> cases e <;> simp [netStep]

theorem netRun_ne_activePending (es : List NetEvent) (s : NetState)
    (h : s ≠ .pduSessionActivePending) (t : NetState) (hr : netRun s es = some t) :
    t ≠ .pduSessionActivePending := by
  induction es generalizing s with
  | nil =>
    simp [netRun] at hr; subst hr; exact h
  | cons e es ih =>
    simp only [netRun, List.foldlM] at hr
    cases hs : netStep s e with
    | none => simp [hs] at hr
    | some s' =>
      rw [hs] at hr
      exact ih s' (by intro h'; exact netStep_ne_activePending s e (hs ▸ h' ▸ rfl)) (by simpa [netRun] using hr)

/-- Every pending state of the UE is left by the abort event or by the local release. -/
theorem ue_pending_exit (s : UeState) (hp : ptUeOf s = .procedureTransactionPending) :
    ∃ e, ueStep s e = some .pduSessionInactive ∨ ueStep s e = some .pduSessionActive := by
  cases s <;> simp [ptUeOf] at hp
  · exact ⟨.establishmentAbort, Or.inl rfl⟩
  · exact ⟨.releaseAbort, Or.inl rfl⟩
  · exact ⟨.modificationAbort, Or.inr rfl⟩

/-- The UE machine preserves the invariant "pending procedure transaction ↔ a pending state" in
the sense that the transaction state is a function of the state (so no inconsistency can arise). -/
theorem ptUeOf_deterministic (s : UeState) (a b : PtState) (ha : ptUeOf s = a) (hb : ptUeOf s = b) :
    a = b := ha ▸ hb

/-- The transitions of the UE are deterministic. -/
theorem ueStep_deterministic (s : UeState) (e : UeEvent) (a b : Option UeState)
    (ha : ueStep s e = a) (hb : ueStep s e = b) : a = b := ha ▸ hb

/-- A UE-initiated procedure leaves PDU SESSION INACTIVE only by sending the establishment
request. -/
theorem ue_leaves_inactive (e : UeEvent) (t : UeState) (h : ueStep .pduSessionInactive e = some t)
    (hne : t ≠ .pduSessionInactive) : e = .sendEstablishmentRequest := by
  cases e <;> simp [ueStep] at h <;> subst h <;> simp_all

/-! ## Mappings -/

theorem pduToPdn_total (b : Bool) (t : PduSessionType) (h : t ≠ .reserved) :
    (pduToPdn b t).isSome := by cases t <;> simp [pduToPdn] at * 

/-- The mapping back of the PDN type recovers the PDU session type when the S1 mode keeps the
local information (Ethernet and Unstructured sessions), for the types that the PDU session type
is "maintained" for (clause 6.1.4.1). -/
theorem roundtrip_ip (b : Bool) (t : PduSessionType) (p : PdnType)
    (ht : t = .ipv4 ∨ t = .ipv6 ∨ t = .ipv4v6) (h : pduToPdn b t = some p) (i : Option LocalPduInfo) :
    pdnToPdu i p = t := by
  rcases ht with rfl | rfl | rfl <;> simp [pduToPdn] at h <;> subst h <;> rfl

theorem roundtrip_unstructured :
    pdnToPdu (some .unstructured) (.nonIp) = .unstructured := rfl

theorem roundtrip_ethernet_local (p : PdnType) (h : pduToPdn true .ethernet = some p) (i) :
    pdnToPdu i p = .ethernet := by
  simp [pduToPdn] at h; subst h; rfl

/-- Without Ethernet PDN type support an Ethernet session becomes "non-IP" and comes back as
"Ethernet" iff the local information says so. -/
theorem ethernet_via_nonIp :
    (pduToPdn false .ethernet).map (pdnToPdu (some .ethernet)) = some .ethernet := rfl

/-- An emergency session has no APN; a non-emergency one keeps its DNN through the mapping. -/
theorem dnn_roundtrip (d : List UInt8) : (dnnToApn false d).bind (apnToDnn false) = some d := rfl

theorem dnn_emergency (d : List UInt8) : dnnToApn true d = none := rfl

/-- Address mapping: Ethernet and Unstructured sessions have the zero PDN address. -/
theorem pdnAddr_zero (a : PduAddress) :
    pduAddrToPdn .ethernet a = .zero ∧ pduAddrToPdn .unstructured a = .zero := ⟨rfl, rfl⟩

theorem pdnAddr_roundtrip_ip (a : PduAddress) :
    pdnAddrToPdu .ipv4 (pduAddrToPdn .ipv4 a) = some a ∧
    pdnAddrToPdu .ipv6 (pduAddrToPdn .ipv6 a) = some a ∧
    pdnAddrToPdu .ipv4v6 (pduAddrToPdn .ipv4v6 a) = some a := ⟨rfl, rfl, rfl⟩

/-- A mapped bearer state is defined for every default bearer and for WB-S1 mode. -/
theorem mappedBearerState_default (a : N1Mode) (s : UeState) :
    (mappedBearerState a .nb s true).isSome := by
  cases s <;> simp [mappedBearerState]

theorem mappedBearerState_wb (a : N1Mode) (s : UeState) (d : Bool) :
    (mappedBearerState a .wb s d).isSome := by
  cases s <;> simp [mappedBearerState]

/-- Only excluded sessions can be deleted by the UE, and exactly those the SMF must not map. -/
theorem mapped_excluded (s : Session) : ueMayDeleteMapped s = !smfMayIncludeMapped s := rfl

theorem transfer_requires_ssc1 (s : Session) (h : ueMayTransferIdle s = true) : s.ssc = .mode1 := by
  simp [ueMayTransferIdle, interworkable] at h; exact h.2

/-- The request type for a handover distinguishes emergency sessions only. -/
theorem handoverRequestType_emergency (e : Bool) :
    handoverRequestType e = .handoverEmergency ↔ e = true := by
  cases e <;> simp [handoverRequestType]

/-- The PDU session identity allocator returns an allowed free value. -/
theorem allocatePsi_spec (n : Bool) (used : List Nat) (p : Nat)
    (h : allocatePsi n used = some p) : psiAllowed n p = true ∧ used.contains p = false := by
  unfold allocatePsi at h
  have := List.find?_some h
  simp at this
  simp [this]

theorem allocatePsi_never_15_n5cw (used : List Nat) (p : Nat) (h : allocatePsi true used = some p) :
    p ≠ 15 := by
  have := (allocatePsi_spec true used p h).1
  intro hp; subst hp; simp [psiAllowed] at this

theorem assumedPacketFilters_ge (i : Option Nat) : 16 ≤ assumedPacketFilters i := by
  exact Nat.le_max_left _ _

theorem otherAccessOptions_nonempty (b : Bool) : otherAccessOptions b ≠ [] := by
  cases b <;> simp [otherAccessOptions]

/-! ## Flow map -/

theorem removeFlow_not_mem (m : FlowMap) (q : Nat) : ∀ p ∈ removeFlow m q, p.1 ≠ q := by
  intro p hp; simp [removeFlow] at hp; exact hp.2

/-- A bearer is reported orphaned iff it had a flow before and none afterwards. -/
theorem mem_orphanedBearers (b a : FlowMap) (e : Nat) :
    e ∈ orphanedBearers b a ↔ (∃ p ∈ b, p.2 = e) ∧ ∀ p ∈ a, p.2 ≠ e := by
  simp [orphanedBearers, List.mem_filter, List.mem_eraseDups]

theorem releaseBearer_removes (m : FlowMap) (e : Nat) : ∀ p ∈ releaseBearer m e, p.2 ≠ e := by
  intro p hp; simp [releaseBearer] at hp; exact hp.2

/-- Deleting a flow keeps an EPS bearer that another flow uses. -/
theorem removeFlow_keeps_shared (m : FlowMap) (q q' e : Nat) (hq : q ≠ q') (h : (q', e) ∈ m) :
    e ∉ orphanedBearers m (removeFlow m q) := by
  rw [mem_orphanedBearers]
  intro ⟨_, hn⟩
  exact hn (q', e) (by simp [removeFlow, h, Ne.symm hq]) rfl

/-! ## QoS validator -/

theorem causes_in_set (k : Case) : k.cat.cause = causeSemPf ∨ k.cat.cause = causeSynPf ∨
    k.cat.cause = causeSemQos ∨ k.cat.cause = causeSynQos := by
  cases k.cat <;> simp [Cat.cause]

/-- Every verdict carries one of the four causes of the clause, or none. -/
theorem handle_cause_in_set (c : Ctx) (s : Store) (it : Item) (k : Case) (x : Cause5GSM)
    (h : (handle c s it k).cause = some x) :
    x = causeSemPf ∨ x = causeSynPf ∨ x = causeSemQos ∨ x = causeSynQos := by
  have hk := causes_in_set k
  unfold handle at h
  split at h <;> (try dsimp only at h) <;> (try split at h) <;> simp_all

/-- Every verdict carries one of the four causes of the clause, or none. -/
theorem verdict_cause_in_set (c : Ctx) (s : Store) (it : Item) (x : Cause5GSM)
    (h : (verdict c s it).cause = some x) :
    x = causeSemPf ∨ x = causeSynPf ∨ x = causeSemQos ∨ x = causeSynQos := by
  unfold verdict at h
  split at h
  · rename_i y hy
    have : y = causeSynQos := by
      cases it with
      | rule r => simp [ebiCause] at hy
      | flow f =>
        simp only [ebiCause, flowEbiCheck] at hy
        split at hy <;> (try split at hy) <;> simp_all
    simp_all
  · split at h
    · simp at h
    · exact handle_cause_in_set _ _ _ _ _ h

/-! ## EPS bearer identity of a flow description -/

/-- A new flow description with the bearer's EPS bearer identity, or none, and no other error is
stored for that bearer, and so are the QoS rules associated with it. -/
@[req "REQ-24501-6.1.4.1-096"]
theorem validate_flow_ebi_match (p : Pick) (c : Ctx) (s : Store) (f : FlowIn)
    (hop : f.op = .create) (hebi : f.ebi = none ∨ f.ebi = some c.ebi)
    (hsem : flowSemCases c s f = []) (hsyn : flowSynCases c s f = []) :
    ⟨f.qfi, c.ebi⟩ ∈ (validate p c s [.flow f]).store.flows ∧
      ∀ r ∈ s.rules, r.qfi = f.qfi →
        { r with flowEbi := some c.ebi } ∈ (validate p c s [.flow f]).store.rules := by
  have hcause : ebiCause c (.flow f) = none := by
    rcases hebi with h | h <;> simp [ebiCause, flowEbiCheck, h]
  have hv : verdict c s (.flow f) = ⟨.proceed, none⟩ := by
    simp [verdict, hcause, cases, hsem, hsyn]
  have hstore : (validate p c s [.flow f]).store =
      s.apply c (.flow f) ⟨.proceed, none⟩ := by
    simp [validate, hv]
  refine ⟨by simp [hstore, Store.apply, hop], fun r hr hq => ?_⟩
  simp only [hstore, Store.apply, hop]
  exact List.mem_map.2 ⟨r, hr, by simp [hq]⟩

/-- In a modification, a flow description that creates or modifies, with the bearer's EPS bearer
identity or none and with no other error, is stored for that bearer afterwards, and the QoS rules
associated with it stay stored. The store keeps the identifiers of a flow description only, so a
modification of a stored one leaves the store as it is. -/
@[req "REQ-24501-6.1.4.1-049"]
theorem validate_flow_ebi_match_kept (p : Pick) (c : Ctx) (s : Store) (f : FlowIn)
    (hop : f.op ≠ .delete) (hebi : f.ebi = none ∨ f.ebi = some c.ebi)
    (hsem : flowSemCases c s f = []) (hsyn : flowSynCases c s f = []) :
    ⟨f.qfi, c.ebi⟩ ∈ (validate p c s [.flow f]).store.flows ∧
      ∀ r ∈ s.rules, r.qfi = f.qfi →
        ∃ r' ∈ (validate p c s [.flow f]).store.rules, r'.qri = r.qri ∧ r'.qfi = f.qfi := by
  cases hf : f.op with
  | delete => exact absurd hf hop
  | create =>
    have h := validate_flow_ebi_match p c s f hf hebi hsem hsyn
    exact ⟨h.1, fun r hr hq => ⟨_, h.2 r hr hq, rfl, hq⟩⟩
  | modify =>
    have hcause : ebiCause c (.flow f) = none := by
      rcases hebi with h | h <;> simp [ebiCause, flowEbiCheck, h]
    have hv : verdict c s (.flow f) = ⟨.proceed, none⟩ := by
      simp [verdict, hcause, cases, hsem, hsyn]
    have hstore : (validate p c s [.flow f]).store = s := by
      simp [validate, hv, Store.apply, hf]
    have hmine : s.hasFlow f.qfi c.ebi = true := by
      unfold flowSemCases at hsem
      cases hm : c.mode <;> simp [hm, hf] at hsem
      exact hsem
    rw [hstore]
    refine ⟨?_, fun r hr hq => ⟨r, hr, rfl, hq⟩⟩
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 hmine
    simp only [Bool.and_eq_true, beq_iff_eq] at hxe
    obtain ⟨xq, xe⟩ := x
    obtain ⟨h1, h2⟩ := hxe
    subst h1; subst h2
    exact hx

/-- A flow description with another bearer's EPS bearer identity is deleted locally with its QoS
rules, and the cause of the ACCEPT message is #84 (when the message has no other error). -/
@[req "REQ-24501-6.1.4.1-050" "REQ-24501-6.1.4.1-097"]
theorem validate_flow_ebi_other (p : Pick) (c : Ctx) (s : Store) (f : FlowIn) (e : Nat)
    (hebi : f.ebi = some e) (hne : e ≠ c.ebi) :
    (∀ x ∈ (validate p c s [.flow f]).store.flows, x.qfi ≠ f.qfi) ∧
      (∀ r ∈ (validate p c s [.flow f]).store.rules, r.qfi ≠ f.qfi) ∧
      (bearerDefaultRuleError c (validate p c s [.flow f]).store = false →
        (validate p c s [.flow f]).cause = some causeSynQos) := by
  have hcause : ebiCause c (.flow f) = some causeSynQos := by
    simp [ebiCause, flowEbiCheck, hebi, hne]
  have hv : verdict c s (.flow f) = ⟨.deleteRuleCause, some causeSynQos⟩ := by
    simp [verdict, hcause]
  have hc : causesOf c s (.flow f) = [causeSynQos] := by simp [causesOf, hcause]
  have hstore : (validate p c s [.flow f]).store =
      s.apply c (.flow f) ⟨.deleteRuleCause, some causeSynQos⟩ := by
    simp [validate, hv]
  refine ⟨fun x hx => ?_, fun r hr => ?_, fun hd => ?_⟩
  · simp [hstore, Store.apply] at hx
    exact hx.2
  · simp [hstore, Store.apply] at hr
    exact hr.2
  · have hsel : p.sel [causeSynQos] = some causeSynQos := by
      cases h : p.sel [causeSynQos] with
      | none => simp [p.none_iff] at h
      | some y => simpa using p.mem _ _ h
    have hn : noDefaultRuleInMessage c [.flow f] = false := by simp [noDefaultRuleInMessage]
    have : (validate p c s [.flow f]).cause =
        p.sel ([causeSynQos] ++ if bearerDefaultRuleError c (validate p c s [.flow f]).store ||
          noDefaultRuleInMessage c [.flow f] then [causeSemQos] else []) := by
      simp [validate, hv, hc]
    rw [this, hd, hn]
    simpa using hsel

end FiveGLean.TS24501.SM.Eps
