/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Eap
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Properties of the EAP based primary authentication

* `Eap.amf_retx_le_four`, `Eap.amf_retx_run`: the AMF never has a request with
  more than four retransmissions (five transmissions), in every reachable state
  of the executable machine.
* `Eap.agreement`: when the EAP server accepts the response, the AMF stores a
  new partial native context and the UE, which has the key material of the
  exchange, stores the same one on the EAP-success the AMF sends;
  `Eap.agreement_early` is the case where the ME generated the keys earlier.
* `Eap.ue_valid_unchanged`: the K_AUSF that is used for
  the verification of the SOR and UE parameters update containers, and the
  stored SOR and update counters, change only on receipt of an EAP-success.
* `Eap.dropExchange_clears`: an EAP-failure removes the new keys and the partial
  native context of the exchange.
* `Eap.ue_current_unchanged`: except for an AUTHENTICATION
  REJECT, the UE never changes its current security context: the procedure
  creates only a non-current partial native context, which a security mode
  control procedure takes into use.
-/

namespace FiveGLean.TS24501.MM.Eap

open FiveGLean.Core FiveGLean.TS24501.Security

/-! ## The AMF retransmits at most four times -/

theorem onReply_retx {σ : Type} (cfg : AmfConfig) (s : AmfEap σ) (k : Ksi) (r : AusfReply) :
    ∀ p, (onReply cfg s k r).1.pending = some p → p.retx ≤ 4 := by
  intro p hp
  cases r with
  | request eid body => simp [onReply] at hp; subst hp; simp
  | success ks ak => simp [onReply] at hp
  | failure => simp [onReply] at hp

/-- The AMF never has a request with more than four retransmissions. -/
theorem amf_retx_le_four {σ : Type} (cfg : AmfConfig) (ausf : Ausf σ) (tc : TCtx Aka.Timer)
    (s : AmfEap σ) (e : TEvent (Ul ⊕ AmfIn) Aka.Timer)
    (hs : ∀ p, s.pending = some p → p.retx ≤ 4) :
    ∀ p, (amfHandle cfg ausf tc s e).1.pending = some p → p.retx ≤ 4 := by
  intro p hp
  unfold amfHandle at hp
  split at hp
  · split at hp
    · exact onReply_retx _ _ _ _ p hp
    · exact hs p hp
  · split at hp
    · split at hp
      · simp at hp; subst hp; simp
      · exact hs p hp
    · exact hs p hp
  · split at hp
    · simp at hp
    · exact hs p hp
  · split at hp <;> exact hs p hp
  · split at hp
    · rename_i q hq
      split at hp
      · simp at hp; subst hp; simp; omega
      · simp at hp
    · exact hs p hp
  · split at hp
    · split at hp
      · exact onReply_retx _ _ _ _ p hp
      · exact hs p hp
    · exact hs p hp
  · split at hp
    · split at hp
      · simp at hp
      · simp at hp
    · exact hs p hp

theorem amf_retx_run {σ : Type} (cfg : AmfConfig) (ausf : Ausf σ) (st : Store)
    (ik : Option Ksi) (ord : ExpiryOrder Aka.Timer) (is : List (TInput (Ul ⊕ AmfIn))) :
    ∀ p, (((amf cfg ausf st ik).toMachine ord).run ((amf cfg ausf st ik).toMachine ord).init is).1.st.pending
      = some p → p.retx ≤ 4 :=
  TimedMachine.invariant_of_handle (P := fun s : AmfEap σ => ∀ p, s.pending = some p → p.retx ≤ 4)
    (fun tc s e hs => amf_retx_le_four cfg ausf tc s e hs) (by simp [amf]) ord is


/-! ## Agreement -/

theorem modAcc_acc (u : UeMm) (a : Access) (f : AccessData → AccessData) :
    (u.modAcc a f).acc a = f (u.acc a) := by
  simp [UeMm.modAcc, UeMm.acc_setAcc]

theorem networkPassed_fst (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) :
    (networkPassed cfg tc u a).1.1 = u := by
  unfold networkPassed; split <;> rfl

/-- The UE's non-current context after an EAP-success that carries the ABBA, when
it has the key material of the exchange and has not created a context yet: a
partial native context identified by the ngKSI of the message, with the K_AMF
derived from the ABBA and the new K_SEAF. -/
theorem onSuccess_store {cfg : UeConfig} {tc : TCtx UeTimer} {u : UeMm} {a : UeEap}
    {c : Carrier} {ksi : Ksi} {ab m : Bytes} {k : Option Bytes} (hc : a.created = none)
    (hm : a.material = some m) :
    (((onSuccess cfg tc u a c ksi (some ab) k).1.1).acc cfg.access).store.nonCurrent =
      some (SecCtx.partialNative ksi.value (kamfOf cfg ab m)) := by
  unfold onSuccess
  simp only [hc, hm, Option.map_some]
  split
  · rw [networkPassed_fst]; simp [withContext, modAcc_acc, Store.afterAuthentication]
  · simp [withContext, modAcc_acc, Store.afterAuthentication]

/-- If the ME created the partial native context earlier, the EAP-success does not
change the UE's stored contexts. -/
theorem onSuccess_created {cfg : UeConfig} {tc : TCtx UeTimer} {u : UeMm} {a : UeEap}
    {c : Carrier} {ksi k0 : Ksi} {ab : Option Bytes} {k : Option Bytes}
    (hc : a.created = some k0) :
    (onSuccess cfg tc u a c ksi ab k).1.1 = u := by
  unfold onSuccess
  simp only [hc]
  split
  · rw [networkPassed_fst]
  · split <;> rfl

/-- The AMF's store and its EAP-success after the EAP server accepts the
response to the pending request. -/
theorem amf_success {σ : Type} {cfg : AmfConfig} {ausf : Ausf σ} {tc : TCtx Aka.Timer}
    {s : AmfEap σ} {p : Pending} {eid : Nat} {body kseaf : Bytes} {ak : Aun3Keys}
    (hp : s.pending = some p) (he : p.eid = eid)
    (hr : (ausf.respond s.srv eid body).2 = .success (some kseaf) ak) :
    let r := amfHandle cfg ausf tc s (.input (.inl (.response eid body)))
    r.1.store.nonCurrent = some (SecCtx.partialNative p.ksi.value (cfg.keys.kamf abba kseaf)) ∧
      ∃ c k, .inl (.final c p.ksi (some abba) .success k) ∈ r.2.2 := by
  simp only [amfHandle, hp, he, ↓reduceIte, hr, onReply]
  refine ⟨by simp [Store.afterAuthentication], ?_⟩
  exact ⟨_, _, List.mem_cons_self ..⟩

/-- Agreement: if the EAP server accepts the UE's response to the pending
request and the UE has the key material `m` of the exchange, with K_SEAF the
server provided equal to the one the UE derives from `m` (the AUSF and the ME
derive the same key from the same EMSK or MSK), then the EAP-success that the AMF
sends makes the UE store the same new partial native context as the AMF's. -/
theorem agreement {σ : Type} {cfgA : AmfConfig} {cfgU : UeConfig} {ausf : Ausf σ}
    {tcA : TCtx Aka.Timer} {tcU : TCtx UeTimer} {s : AmfEap σ} {p : Pending} {eid : Nat}
    {body kseaf m : Bytes} {ak : Aun3Keys} {u : UeMm} {a : UeEap}
    (hk : cfgU.keys = cfgA.keys) (hp : s.pending = some p) (he : p.eid = eid)
    (hr : (ausf.respond s.srv eid body).2 = .success (some kseaf) ak)
    (hc : a.created = none) (hm : a.material = some m)
    (hs : kseaf = cfgU.keys.kseaf (cfgU.keys.kausf m)) :
    let r := amfHandle cfgA ausf tcA s (.input (.inl (.response eid body)))
    ∃ c k, .inl (.final c p.ksi (some abba) .success k) ∈ r.2.2 ∧
      (((onSuccess cfgU tcU u a c p.ksi (some abba) k).1.1).acc cfgU.access).store.nonCurrent =
        r.1.store.nonCurrent := by
  obtain ⟨h1, c, k, h2⟩ := amf_success (cfg := cfgA) (tc := tcA) hp he hr
  refine ⟨c, k, h2, ?_⟩
  rw [onSuccess_store hc hm, h1]
  simp [kamfOf, kseafOf, kausfOf, hk, hs]

/-- Agreement when the ME created the context while handling the EAP-request, with
the ngKSI and the ABBA of the request, which are those of the EAP-success. -/
theorem agreement_early {σ : Type} {cfgA : AmfConfig} {cfgU : UeConfig} {ausf : Ausf σ}
    {tcA : TCtx Aka.Timer} {tcU : TCtx UeTimer} {s : AmfEap σ} {p : Pending} {eid : Nat}
    {body kseaf : Bytes} {ak : Aun3Keys} {u : UeMm} {a : UeEap}
    (hp : s.pending = some p) (he : p.eid = eid)
    (hr : (ausf.respond s.srv eid body).2 = .success (some kseaf) ak)
    (hc : a.created = some p.ksi)
    (hu : ((u.acc cfgU.access).store.nonCurrent) =
      some (SecCtx.partialNative p.ksi.value (cfgA.keys.kamf abba kseaf))) :
    let r := amfHandle cfgA ausf tcA s (.input (.inl (.response eid body)))
    ∃ c k, .inl (.final c p.ksi (some abba) .success k) ∈ r.2.2 ∧
      (((onSuccess cfgU tcU u a c p.ksi (some abba) k).1.1).acc cfgU.access).store.nonCurrent =
        r.1.store.nonCurrent := by
  obtain ⟨h1, c, k, h2⟩ := amf_success (cfg := cfgA) (tc := tcA) hp he hr
  refine ⟨c, k, h2, ?_⟩
  rw [onSuccess_created hc, h1, hu]


/-! ## The valid K_AUSF changes only on an EAP-success -/

/-- The valid K_AUSF and K_SEAF (which the ME uses to verify the SOR transparent
container and the UE parameters update transparent container) and the two
counters stored with them are the same. -/
def Keep (a b : UeEap) : Prop :=
  b.valid = a.valid ∧ b.sorCounter = a.sorCounter ∧ b.uparCounter = a.uparCounter

theorem networkFailed_keep (cfg : UeConfig) (u : UeMm) (a : UeEap) :
    Keep a (networkFailed cfg u a).1.2 := by
  simp [Keep, networkFailed]

theorem networkPassed_keep (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) :
    Keep a (networkPassed cfg tc u a).1.2 := by
  unfold networkPassed; split <;> simp [Keep]

theorem dropExchange_keep (cfg : UeConfig) (u : UeMm) (a : UeEap) :
    Keep a (dropExchange cfg u a).2 := by
  simp [Keep, dropExchange]

theorem failed_keep (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap)
    (outs : List (Ul ⊕ UeOut)) (last : Option (Nat × Bytes × Bool)) :
    Keep a (onRequest.failed cfg tc u a outs last).1.2 := by
  unfold onRequest.failed
  simp only [Keep, networkFailed]
  split <;> split <;> simp

theorem fresh_keep (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (ksi : Ksi)
    (ab : Bytes) (eid : Nat) (body : Bytes) :
    Keep a (onRequest.fresh cfg tc u a ksi ab eid body).1.2 := by
  unfold onRequest.fresh
  split
  · exact failed_keep cfg tc u a _ _
  · split
    · exact failed_keep cfg tc u a _ _
    · simp only [Keep]; split <;> simp

theorem onRequest_keep (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (ksi : Ksi)
    (ab : Bytes) (eid : Nat) (body : Bytes) :
    Keep a (onRequest cfg tc u a ksi ab eid body).1.2 := by
  unfold onRequest
  split
  · split
    · simp [Keep]
    · exact fresh_keep cfg tc u a ksi ab eid body
  · exact fresh_keep cfg tc u a ksi ab eid body

theorem onReject_keep (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (ic : Bool) :
    Keep a (onReject cfg tc u a ic).1.2 := by
  unfold onReject
  simp only []
  split
  · simp [Keep]
  · split
    · simpa using dropExchange_keep cfg u a
    · simpa using dropExchange_keep cfg u a

/-- Except on receipt of an EAP-success, the valid K_AUSF and K_SEAF, and the SOR
and UE parameters update counters, do not change: a new K_AUSF generated while
the EAP-request is handled is not valid, and so is not used to verify any
container, until the EAP-success. -/
theorem ue_valid_unchanged (cfg : UeConfig) (tc : TCtx UeTimer) (s : UeMm × UeEap)
    (e : TEvent (Dl ⊕ UeIn) UeTimer)
    (h : ∀ c ksi ab k, e ≠ .input (.inl (.final c ksi ab .success k))) :
    Keep s.2 (ueHandle cfg tc s e).1.2 := by
  unfold ueHandle
  split
  · exact onRequest_keep _ _ _ _ _ _ _ _
  · exact absurd rfl (h _ _ _ _)
  · exact dropExchange_keep _ _ _
  · exact onReject_keep _ _ _ _ _
  · simp [Keep]
  · exact networkPassed_keep _ _ _ _
  · simp [Keep]
  · simp only []; split <;> simp [Keep, networkFailed]
  · simp [Keep]

/-! ## An EAP-failure removes the exchange -/

theorem dropPartial_clears (st : Store) (k : Ksi) (c : SecCtx)
    (hc : (dropPartial st (some k)).nonCurrent = some c) (hk : c.ksi = k)
    (hp : c.isPartial = true) : False := by
  unfold dropPartial at hc
  cases hn : st.nonCurrent with
  | none => simp [hn] at hc
  | some d =>
    simp only [hn] at hc
    by_cases hd : d.ksi = k ∧ d.isPartial = true
    · simp [hd] at hc
    · simp only [hd, ↓reduceIte] at hc
      rw [hn] at hc
      cases hc
      exact hd ⟨hk, hp⟩

/-- After an EAP-failure the new keys are gone and the partial native context
created during the exchange is no longer stored. -/
theorem dropExchange_clears (cfg : UeConfig) (u : UeMm) (a : UeEap) :
    (dropExchange cfg u a).2.created = none ∧ (dropExchange cfg u a).2.fresh = none ∧
      ∀ c, ((dropExchange cfg u a).1.acc cfg.access).store.nonCurrent = some c →
        some c.ksi = a.created → c.isPartial = true → False := by
  refine ⟨rfl, rfl, ?_⟩
  intro c hc hk hp
  simp only [dropExchange, modAcc_acc] at hc
  cases hcr : a.created with
  | none => rw [hcr] at hk; simp at hk
  | some k =>
    rw [hcr] at hk hc
    simp only [Option.some.injEq] at hk
    exact dropPartial_clears _ k c hc hk hp

/-! ## The UE never takes a context into use -/

theorem withContext_current (cfg : UeConfig) (u : UeMm) (ksi : Ksi) (k : Bytes) :
    ((withContext cfg u ksi k).acc cfg.access).store.current = (u.acc cfg.access).store.current := by
  simp [withContext, modAcc_acc, Store.afterAuthentication]

theorem dropPartial_current (st : Store) (k : Option Ksi) : (dropPartial st k).current = st.current := by
  unfold dropPartial; split
  · split <;> rfl
  · rfl

theorem dropExchange_current (cfg : UeConfig) (u : UeMm) (a : UeEap) :
    ((dropExchange cfg u a).1.acc cfg.access).store.current = (u.acc cfg.access).store.current := by
  simp [dropExchange, modAcc_acc, dropPartial_current]

theorem failed_current (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap)
    (outs : List (Ul ⊕ UeOut)) (last : Option (Nat × Bytes × Bool)) :
    (onRequest.failed cfg tc u a outs last).1.1 = u := by
  unfold onRequest.failed
  simp only [networkFailed]
  split <;> split <;> rfl

theorem onRequest_current (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap) (ksi : Ksi)
    (ab : Bytes) (eid : Nat) (body : Bytes) :
    ((onRequest cfg tc u a ksi ab eid body).1.1.acc cfg.access).store.current =
      (u.acc cfg.access).store.current := by
  have hf : ((onRequest.fresh cfg tc u a ksi ab eid body).1.1.acc cfg.access).store.current =
      (u.acc cfg.access).store.current := by
    unfold onRequest.fresh
    split
    · rw [failed_current]
    · split
      · rw [failed_current]
      · simp only []
        split
        · exact withContext_current _ _ _ _
        · rfl
  unfold onRequest
  split
  · split
    · rfl
    · exact hf
  · exact hf

theorem onSuccess_current (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeEap)
    (c : Carrier) (ksi : Ksi) (ab k : Option Bytes) :
    (((onSuccess cfg tc u a c ksi ab k).1.1).acc cfg.access).store.current =
      (u.acc cfg.access).store.current := by
  unfold onSuccess
  simp only []
  split
  · rw [networkPassed_fst]
    split
    · exact withContext_current _ _ _ _
    · rfl
  · split
    · exact withContext_current _ _ _ _
    · rfl

/-- Except for an AUTHENTICATION REJECT, which deletes the ngKSI, the UE never
changes its current 5G NAS security context: the procedure only creates and
deletes the non-current partial native context. Taking a context into use is
the job of the security mode control procedure. -/
theorem ue_current_unchanged (cfg : UeConfig) (tc : TCtx UeTimer) (s : UeMm × UeEap)
    (e : TEvent (Dl ⊕ UeIn) UeTimer) (h : ∀ ksi ic, e ≠ .input (.inl (.reject ksi ic))) :
    (((ueHandle cfg tc s e).1.1).acc cfg.access).store.current = (s.1.acc cfg.access).store.current := by
  unfold ueHandle
  split
  · exact onRequest_current _ _ _ _ _ _ _ _
  · exact onSuccess_current _ _ _ _ _ _ _ _
  · exact dropExchange_current _ _ _
  · exact absurd rfl (h _ _)
  · rfl
  · simp only [networkPassed_fst]
  · rfl
  · simp only []; split
    · rfl
    · simp [networkFailed]
  · rfl

/-! ## T3560 is stopped by every AUTHENTICATION RESPONSE -/

/-- Upon receipt of an AUTHENTICATION RESPONSE, the AMF stops timer T3560,
whatever the EAP identifier of the response and whether a request is pending. -/
theorem amf_response_stops_t3560 {σ : Type} (cfg : AmfConfig) (ausf : Ausf σ)
    (tc : TCtx Aka.Timer) (s : AmfEap σ) (eid : Nat) (body : Bytes) :
    TimerCmd.stop Aka.Timer.t3560 ∈
      (amfHandle cfg ausf tc s (.input (.inl (.response eid body)))).2.1 := by
  unfold amfHandle
  simp only []
  split
  · split
    · exact List.mem_cons_self ..
    · exact List.mem_cons_self ..
  · exact List.mem_cons_self ..

/-! ## T3247 and the AUN3 device key -/

/-- The value of T3247 that the UE starts is between 30 and 60 minutes. -/
theorem t3247Ticks_range (cfg : UeConfig) :
    30 * cfg.ticksPerMinute ≤ t3247Ticks cfg ∧ t3247Ticks cfg ≤ 60 * cfg.ticksPerMinute := by
  unfold t3247Ticks
  omega

/-- The AUN3 device security key is the Master session key for a device without
5G key hierarchy support and K_WAGF for a device with it. -/
theorem aun3KeyFor_spec (k : Aun3Keys) :
    aun3KeyFor false k = k.msk ∧ aun3KeyFor true k = k.kwagf := ⟨rfl, rfl⟩

end FiveGLean.TS24501.MM.Eap
