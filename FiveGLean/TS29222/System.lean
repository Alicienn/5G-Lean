/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.General

/-!
# TS 29.222: the CAPIF core function as a whole

`Op` lists the requests that change the state of the CAPIF core function, `Ccf.step` executes
one, and `Reachable` is the set of states obtained from the empty one. The theorems hold for
every order of requests: every access token and security context that the CCF holds belongs to an
onboarded invoker, and an off-boarded invoker is never onboarded again, so it never gets a token
or a security context again.
-/

namespace FiveGLean.TS29222

/-- A request, or a decision of the administrator, that the CCF processes. -/
inductive Op
  | registerProvider (authorized : String → Bool) (d : APIProviderEnrolmentDetails)
  | updateProvider (authorized : String → Bool) (domain : Id)
      (old new : APIProviderEnrolmentDetails)
  | deregisterProvider (authorized : Bool) (domain : Id)
  | publish (rnaa : Bool) (apf : Id) (d : ServiceAPIDescription)
  | publishFromPeer (rnaa : Bool) (peer : Id) (d : ServiceAPIDescription)
  | unpublish (apf api : Id)
  | updateApi (rnaa : Bool) (apf api : Id) (d : ServiceAPIDescription)
  | patchApi (rnaa capif6 : Bool) (apf api : Id) (p : ServiceAPIDescriptionPatch)
  | subscribe (ext1 : Bool) (who : Id) (e : EventSubscription)
  | unsubscribe (who sub : Id)
  | updateSubscription (ext1 : Bool) (who sub : Id) (e : EventSubscription)
  | onboard (d : APIInvokerEnrolmentDetails)
  | decide (handle : Id) (accept : Bool)
  | offboard (caller invoker : Id)
  | updateInvoker (caller invoker : Id) (d : APIInvokerEnrolmentDetails)
  | negotiate (invoker : Id) (req : ServiceSecurity)
  | updateContext (invoker : Id) (req : ServiceSecurity)
  | obtainToken (rnaa : Bool) (invoker : Id) (r : AccessTokenReq) (now : Time)
  | revokeAll (invoker : Id) (cause : Cause)
  | revokeSome (invoker : Id) (apiIds : List Id) (cause : Cause)
  | log (aef : Id) (l : InvocationLog)
  | setPolicy (api : Id) (p : ApiInvokerPolicy)

/-- Processes one request. A refused request leaves the state unchanged. -/
def Ccf.step (s : Ccf) (cfg : Cfg) : Op → Ccf
  | .registerProvider a d => (s.registerProvider a d).1
  | .updateProvider a dom old new => (s.updateProvider a dom old new).1
  | .deregisterProvider a dom => (s.deregisterProvider a dom).1
  | .publish rnaa apf d => (s.publish cfg rnaa apf d).1
  | .publishFromPeer rnaa peer d => (s.publishFromPeer cfg rnaa peer d).1
  | .unpublish apf api => (s.unpublish cfg apf api).1
  | .updateApi rnaa apf api d => (s.update cfg rnaa apf api d).1
  | .patchApi rnaa capif6 apf api p => (s.patch cfg rnaa capif6 apf api p).1
  | .subscribe ext1 who e => (s.subscribe ext1 who e).1
  | .unsubscribe who sub => (s.unsubscribe who sub).1
  | .updateSubscription ext1 who sub e => (s.updateSubscription ext1 who sub e).1
  | .onboard d => (s.onboard cfg d).1
  | .decide h accept => s.decide cfg h accept
  | .offboard caller i => (s.offboard caller i).1
  | .updateInvoker caller i d => (s.updateInvoker cfg caller i d).1
  | .negotiate i req => (s.negotiate cfg i req).1
  | .updateContext i req => (s.updateContext cfg i req).1
  | .obtainToken rnaa i r now => (s.obtainToken cfg rnaa i r now).1
  | .revokeAll i cause => (s.revokeAll i cause).1
  | .revokeSome i apis cause => (s.revokeSome i apis cause).1
  | .log aef l => (s.log aef l).1
  | .setPolicy api p => s.setPolicy api p

/-- Processes a sequence of requests. -/
def Ccf.run (s : Ccf) (cfg : Cfg) (ops : List Op) : Ccf := ops.foldl (·.step cfg) s

/-- States obtained from the initial state by processing requests. -/
inductive Reachable (cfg : Cfg) : Ccf → Prop
  | init : Reachable cfg {}
  | step {s : Ccf} (op : Op) : Reachable cfg s → Reachable cfg (s.step cfg op)

/-! ## The part of the state that decides who has access -/

/-- Whether two states agree on invokers, security contexts and tokens, identifiers only moving
forward. -/
structure Ccf.Same (s s' : Ccf) : Prop where
  invokers : s'.invokers = s.invokers
  security : s'.security = s.security
  tokens : s'.tokens = s.tokens
  next : s.next ≤ s'.next

theorem Ccf.Same.refl (s : Ccf) : s.Same s := ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Ccf.Same.trans {a b c : Ccf} (h : a.Same b) (k : b.Same c) : a.Same c :=
  ⟨k.invokers.trans h.invokers, k.security.trans h.security, k.tokens.trans h.tokens,
    Nat.le_trans h.next k.next⟩

theorem Ccf.same_emit (s : Ccf) (ev : CAPIFEvent) (x : Facts) : s.Same (s.emit ev x) :=
  ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Ccf.same_emitTo (s : Ccf) (who : Id) (ev : CAPIFEvent) (x : Facts) :
    s.Same (s.emitTo who ev x) := ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Ccf.same_conceal (s : Ccf) (cfg : Cfg) (a : Id) (d : ServiceAPIDescription) :
    s.Same (s.conceal cfg a d).1 := by
  unfold Ccf.conceal
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  · exact .refl s

theorem Ccf.same_register (s : Ccf) (cfg : Cfg) (apf : Id) (d : ServiceAPIDescription) :
    s.Same (s.register cfg apf d).1 := by
  have h := Ccf.same_conceal { s with next := s.next + 1 } cfg s.next d
  have h0 : s.Same { s with next := s.next + 1 } := ⟨rfl, rfl, rfl, Nat.le_succ _⟩
  exact (h0.trans h).trans ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Ccf.same_replaceApi (s : Ccf) (cfg : Cfg) (r : PublishedApi)
    (d : ServiceAPIDescription) : s.Same (s.replaceApi cfg r d).1 :=
  (Ccf.same_conceal s cfg r.apiId d).trans ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Ccf.same_unhide (s : Ccf) (cfg : Cfg) (a : Id) : s.Same (s.unhide cfg a) := by
  unfold Ccf.unhide
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  · exact .refl s

theorem Ccf.same_remove (s : Ccf) (cfg : Cfg) (a : Id) : s.Same (s.remove cfg a) := by
  have h0 : s.Same { s with published := s.published.filter (·.apiId != a) } :=
    ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  exact (h0.trans (Ccf.same_unhide _ cfg a)).trans ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Ccf.same_announceInvocations (s : Ccf) (l : InvocationLog) :
    s.Same (s.announceInvocations l) := by
  unfold Ccf.announceInvocations
  generalize l.logs = es
  induction es generalizing s with
  | nil => exact .refl s
  | cons e es ih => exact (Ccf.same_emit s _ _).trans (ih _)

/-! ## Invariant -/

/-- What holds in every reachable state. -/
structure Ccf.Inv (s : Ccf) : Prop where
  /-- Invoker identifiers have been assigned by the CCF. -/
  invoker_lt : ∀ v ∈ s.invokers, v.apiInvokerId < s.next
  /-- A security context belongs to an onboarded invoker. -/
  context_onboarded : ∀ c ∈ s.security, s.onboarded c.apiInvokerId = true
  /-- A token belongs to an invoker that has a security context. -/
  token_context : ∀ t ∈ s.tokens, ∃ c ∈ s.security, c.apiInvokerId = t.apiInvokerId

theorem Ccf.onboarded_iff (s : Ccf) (i : Id) :
    s.onboarded i = true ↔ ∃ v ∈ s.invokers, v.apiInvokerId = i := by
  simp [Ccf.onboarded]

theorem Ccf.Inv.of_same {s s' : Ccf} (h : s.Inv) (k : s.Same s') : s'.Inv := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [k.invokers] at hv
    exact Nat.lt_of_lt_of_le (h.invoker_lt v hv) k.next
  · intro c hc
    rw [k.security] at hc
    have := h.context_onboarded c hc
    simpa only [Ccf.onboarded, k.invokers] using this
  · intro t ht
    rw [k.tokens] at ht
    rw [k.security]
    exact h.token_context t ht

/-- An identifier that was assigned and belongs to no onboarded invoker. -/
def Ccf.Gone (s : Ccf) (i : Id) : Prop := i < s.next ∧ s.onboarded i = false

/-- What a step may do to the invokers: keep identifiers or assign the next one. -/
def Ccf.Grows (s s' : Ccf) : Prop :=
  s.next ≤ s'.next ∧ ∀ v ∈ s'.invokers,
    (∃ w ∈ s.invokers, w.apiInvokerId = v.apiInvokerId) ∨ v.apiInvokerId = s.next

theorem Ccf.Grows.gone {s s' : Ccf} {i : Id} (g : s.Grows s') (h : s.Gone i) : s'.Gone i := by
  refine ⟨Nat.lt_of_lt_of_le h.1 g.1, Bool.eq_false_iff.mpr fun hc => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (s'.onboarded_iff i).mp hc
  rcases g.2 v hv with ⟨w, hw, e⟩ | e
  · have : s.onboarded v.apiInvokerId = true := (s.onboarded_iff _).mpr ⟨w, hw, e⟩
    rw [h.2] at this
    exact Bool.false_ne_true this
  · have := h.1
    rw [e] at this
    exact Nat.lt_irrefl _ this

theorem Ccf.Same.grows {s s' : Ccf} (h : s.Same s') : s.Grows s' :=
  ⟨h.next, fun v hv => .inl ⟨v, h.invokers ▸ hv, rfl⟩⟩

/-- A step preserves the invariant and only grows the invoker identifiers. -/
def Ccf.Good (s s' : Ccf) : Prop := s'.Inv ∧ s.Grows s'

theorem Ccf.Same.good {s s' : Ccf} (k : s.Same s') (h : s.Inv) : s.Good s' :=
  ⟨h.of_same k, k.grows⟩

/-! ## Every step is good -/

theorem Ccf.good_createInvoker (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails)
    (h : s.Inv) : s.Good (s.createInvoker cfg d).1 := by
  have mono : ∀ j, s.onboarded j = true → (s.createInvoker cfg d).1.onboarded j = true := by
    intro j hj
    simp only [Ccf.onboarded] at hj ⊢
    simp [Ccf.createInvoker, hj]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.invoker_lt v hv)
  · intro c hc
    exact mono _ (h.context_onboarded c hc)
  · exact h.token_context
  · exact Nat.le_succ _
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inr rfl
    · exact .inl ⟨v, hv, rfl⟩

/-- Rewriting the invokers without changing identifiers keeps the step good. -/
theorem Ccf.good_mapInvokers (s s' : Ccf) (f : Invoker → Invoker)
    (hf : ∀ v, (f v).apiInvokerId = v.apiInvokerId) (hi : s'.invokers = s.invokers.map f)
    (hs : s'.security = s.security) (ht : s'.tokens = s.tokens) (hn : s.next ≤ s'.next)
    (h : s.Inv) : s.Good s' := by
  have onb : ∀ j, s'.onboarded j = s.onboarded j := by
    intro j
    simp only [Ccf.onboarded, hi, List.any_map]
    congr 1
    funext v
    simp [hf]
  have ids : ∀ v ∈ s'.invokers, ∃ w ∈ s.invokers, w.apiInvokerId = v.apiInvokerId := by
    intro v hv
    rw [hi] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨w, hw, (hf w).symm⟩
  refine ⟨⟨?_, ?_, ?_⟩, hn, fun v hv => .inl (ids v hv)⟩
  · intro v hv
    obtain ⟨w, hw, e⟩ := ids v hv
    exact e ▸ Nat.lt_of_lt_of_le (h.invoker_lt w hw) hn
  · intro c hc
    rw [hs] at hc
    rw [onb]
    exact h.context_onboarded c hc
  · intro t ht'
    rw [ht] at ht'
    rw [hs]
    exact h.token_context t ht'

theorem Ccf.good_decide (s : Ccf) (cfg : Cfg) (handle : Id) (accept : Bool) (h : s.Inv) :
    s.Good (s.decide cfg handle accept) := by
  unfold Ccf.decide
  split
  · exact (Ccf.Same.refl s).good h
  · rename_i p _
    dsimp only
    have h0 : s.Same { s with pending := s.pending.filter (·.handle != handle) } :=
      ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    split
    · have g := Ccf.good_createInvoker _ cfg p.details (h.of_same h0)
      refine ⟨g.1.of_same ⟨rfl, rfl, rfl, Nat.le_refl _⟩, ?_⟩
      exact ⟨g.2.1, g.2.2⟩
    · exact Ccf.Same.good ⟨rfl, rfl, rfl, Nat.le_refl _⟩ h
    · rename_i i _
      refine Ccf.good_mapInvokers s _ (fun (v : Invoker) =>
        if v.apiInvokerId = i then
          { v with details := p.details,
                   allowed := match p.details.apiList with
                              | some l => allowedApis cfg i (some l)
                              | none => v.allowed }
        else v) (fun v => ?_) rfl rfl rfl (Nat.le_refl _) h
      split <;> rfl
    · exact Ccf.Same.good ⟨rfl, rfl, rfl, Nat.le_refl _⟩ h

theorem Ccf.good_onboard (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails) (h : s.Inv) :
    s.Good (s.onboard cfg d).1 := by
  unfold Ccf.onboard
  split
  · exact (Ccf.Same.refl s).good h
  · split
    · split
      · exact Ccf.good_createInvoker s cfg d h
      · exact (Ccf.Same.refl s).good h
    · exact Ccf.Same.good ⟨rfl, rfl, rfl, Nat.le_succ _⟩ h

theorem Ccf.good_updateInvoker (s : Ccf) (cfg : Cfg) (caller i : Id)
    (d : APIInvokerEnrolmentDetails) (h : s.Inv) :
    s.Good (s.updateInvoker cfg caller i d).1 := by
  unfold Ccf.updateInvoker
  split
  · exact (Ccf.Same.refl s).good h
  · rename_i v hv
    have hid : v.apiInvokerId = i := by
      have := List.find?_some hv
      simpa using this
    split
    · exact (Ccf.Same.refl s).good h
    · split
      · exact (Ccf.Same.refl s).good h
      · split
        · split
          · refine Ccf.good_mapInvokers s _ (fun (w : Invoker) =>
              if w.apiInvokerId = i then updatedInvoker cfg v d else w) (fun w => ?_)
              rfl rfl rfl (Nat.le_refl _) h
            split
            · rename_i hw
              rw [hw, ← hid]
              rfl
            · rfl
          · exact (Ccf.Same.refl s).good h
        · exact Ccf.Same.good ⟨rfl, rfl, rfl, Nat.le_succ _⟩ h

theorem Ccf.good_offboard (s : Ccf) (caller i : Id) (h : s.Inv) :
    s.Good (s.offboard caller i).1 := by
  unfold Ccf.offboard
  split
  · have onb : ∀ j, j ≠ i → s.onboarded j = true →
        (s.invokers.filter (·.apiInvokerId != i)).any (·.apiInvokerId == j) = true := by
      intro j hj hon
      obtain ⟨v, hv, e⟩ := (s.onboarded_iff j).mp hon
      exact List.any_eq_true.mpr
        ⟨v, List.mem_filter.mpr ⟨hv, by simpa [e] using hj⟩, by simpa using e⟩
    refine ⟨⟨?_, ?_, ?_⟩, Nat.le_refl _, ?_⟩
    · intro v hv
      exact h.invoker_lt v (List.mem_filter.mp hv).1
    · intro c hc
      have hc' := List.mem_filter.mp hc
      exact onb _ (by simpa using hc'.2) (h.context_onboarded c hc'.1)
    · intro t ht
      have ht' := List.mem_filter.mp ht
      obtain ⟨c, hc, e⟩ := h.token_context t ht'.1
      refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, e⟩
      rw [e]
      exact ht'.2
    · intro v hv
      exact .inl ⟨v, (List.mem_filter.mp hv).1, rfl⟩
  · exact (Ccf.Same.refl s).good h

/-- Replacing the context of an onboarded invoker keeps the invariant. -/
theorem Ccf.good_negotiate (s : Ccf) (cfg : Cfg) (i : Id) (req : ServiceSecurity) (h : s.Inv) :
    s.Good (s.negotiate cfg i req).1 := by
  unfold Ccf.negotiate
  split
  · exact (Ccf.Same.refl s).good h
  · rename_i hon
    have hon : s.onboarded i = true := by simpa using hon
    split
    · exact (Ccf.Same.refl s).good h
    · dsimp only
      split
      · refine ⟨⟨h.invoker_lt, ?_, ?_⟩, Nat.le_refl _, fun v hv => .inl ⟨v, hv, rfl⟩⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hon
          · exact h.context_onboarded c (List.mem_filter.mp hc).1
        · intro t ht
          obtain ⟨c, hc, e⟩ := h.token_context t ht
          by_cases hi : c.apiInvokerId = i
          · exact ⟨_, List.mem_cons_self .., hi.symm.trans e⟩
          · exact ⟨c, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, by simpa using hi⟩), e⟩
      · exact (Ccf.Same.refl s).good h

theorem Ccf.context_some (s : Ccf) (i : Id) (c : Context) (h : s.context i = some c) :
    c ∈ s.security ∧ c.apiInvokerId = i :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Ccf.good_obtainToken (s : Ccf) (cfg : Cfg) (rnaa : Bool) (i : Id) (r : AccessTokenReq)
    (now : Time) (h : s.Inv) : s.Good (s.obtainToken cfg rnaa i r now).1 := by
  unfold Ccf.obtainToken
  split
  · exact (Ccf.Same.refl s).good h
  · split
    · exact (Ccf.Same.refl s).good h
    · split
      · exact (Ccf.Same.refl s).good h
      · split
        · exact (Ccf.Same.refl s).good h
        · rename_i c hc
          have hc := s.context_some i c hc
          dsimp only
          split
          · exact (Ccf.Same.refl s).good h
          · refine ⟨⟨h.invoker_lt, h.context_onboarded, ?_⟩, Nat.le_refl _,
              fun v hv => .inl ⟨v, hv, rfl⟩⟩
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact ⟨c, hc.1, hc.2⟩
            · exact h.token_context t ht

theorem Ccf.good_revokeAll (s : Ccf) (i : Id) (cause : Cause) (h : s.Inv) :
    s.Good (s.revokeAll i cause).1 := by
  unfold Ccf.revokeAll
  split
  · exact (Ccf.Same.refl s).good h
  · refine ⟨⟨h.invoker_lt, ?_, ?_⟩, Nat.le_refl _, fun v hv => .inl ⟨v, hv, rfl⟩⟩
    · intro c hc
      exact h.context_onboarded c (List.mem_filter.mp hc).1
    · intro t ht
      have ht' := List.mem_filter.mp ht
      obtain ⟨c, hc, e⟩ := h.token_context t ht'.1
      refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, e⟩
      rw [e]
      exact ht'.2

theorem Ccf.good_revokeSome (s : Ccf) (i : Id) (apis : List Id) (cause : Cause) (h : s.Inv) :
    s.Good (s.revokeSome i apis cause).1 := by
  unfold Ccf.revokeSome
  split
  · exact (Ccf.Same.refl s).good h
  · rename_i c hc
    have hc := s.context_some i c hc
    dsimp only
    refine ⟨⟨h.invoker_lt, ?_, ?_⟩, Nat.le_refl _, fun v hv => .inl ⟨v, hv, rfl⟩⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases hyi : y.apiInvokerId = i
      · simp only [hyi, ite_true]
        exact h.context_onboarded c hc.1
      · simp only [hyi, ite_false]
        exact h.context_onboarded y hy
    · intro t ht
      have ht' : t ∈ s.tokens := by
        have ht : t ∈ (if c.apiIds.all (apis ++ c.revoked).contains
            then s.tokens.filter (·.apiInvokerId != i) else s.tokens) := ht
        split at ht
        · exact (List.mem_filter.mp ht).1
        · exact ht
      obtain ⟨y, hy, e⟩ := h.token_context t ht'
      refine ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
      split
      · rename_i hyi
        exact hc.2.trans (hyi.symm.trans e)
      · exact e

/-- **Every request keeps the invariant**, and no request brings back an identifier. -/
theorem Ccf.good_step (s : Ccf) (cfg : Cfg) (op : Op) (h : s.Inv) : s.Good (s.step cfg op) := by
  cases op with
  | registerProvider a d =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.registerProvider]
    split
    · exact .refl s
    · split
      · exact .refl s
      · exact ⟨rfl, rfl, rfl, Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)⟩
  | updateProvider a dom old new =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.updateProvider]
    split
    · exact .refl s
    · split
      · exact .refl s
      · split
        · exact .refl s
        · exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
  | deregisterProvider a dom =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.deregisterProvider]
    split
    · exact .refl s
    · split
      · exact .refl s
      · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  | publish rnaa apf d =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.publish]
    split
    · split
      · exact Ccf.same_register ..
      · exact .refl s
    · exact .refl s
  | publishFromPeer rnaa peer d =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.publishFromPeer]
    split
    · split
      · exact .refl s
      · split
        · exact Ccf.same_register ..
        · exact .refl s
    · exact .refl s
  | unpublish apf api =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.unpublish]
    split
    · exact .refl s
    · exact Ccf.same_remove ..
  | updateApi rnaa apf api d =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.update]
    split
    · exact .refl s
    · split
      · exact Ccf.same_replaceApi ..
      · exact .refl s
  | patchApi rnaa capif6 apf api p =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.patch]
    split
    · exact .refl s
    · split
      · exact Ccf.same_replaceApi ..
      · exact .refl s
  | subscribe ext1 who e =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.subscribe]
    split
    · split
      · exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩
      · exact .refl s
    · exact .refl s
  | unsubscribe who sub =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.unsubscribe]
    split
    · exact .refl s
    · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  | updateSubscription ext1 who sub e =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.updateSubscription]
    split
    · exact .refl s
    · split
      · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      · exact .refl s
  | onboard d => exact Ccf.good_onboard s cfg d h
  | decide handle accept => exact Ccf.good_decide s cfg handle accept h
  | offboard caller i => exact Ccf.good_offboard s caller i h
  | updateInvoker caller i d => exact Ccf.good_updateInvoker s cfg caller i d h
  | negotiate i req => exact Ccf.good_negotiate s cfg i req h
  | updateContext i req =>
    simp only [Ccf.step, Ccf.updateContext]
    split
    · exact (Ccf.Same.refl s).good h
    · exact Ccf.good_negotiate s cfg i req h
  | obtainToken rnaa i r now => exact Ccf.good_obtainToken s cfg rnaa i r now h
  | revokeAll i cause => exact Ccf.good_revokeAll s i cause h
  | revokeSome i apis cause => exact Ccf.good_revokeSome s i apis cause h
  | log aef l =>
    refine Ccf.Same.good ?_ h
    simp only [Ccf.step, Ccf.log]
    split
    · exact .refl s
    · split
      · exact .refl s
      · have h0 : s.Same { s with next := s.next + 1, logs := l :: s.logs } :=
          ⟨rfl, rfl, rfl, Nat.le_succ _⟩
        exact h0.trans (Ccf.same_announceInvocations _ l)
  | setPolicy api p =>
    exact Ccf.Same.good ⟨rfl, rfl, rfl, Nat.le_refl _⟩ h

/-! ## Consequences -/

/-- The invariant holds in every reachable state. -/
theorem Reachable.inv {cfg : Cfg} {s : Ccf} (h : Reachable cfg s) : s.Inv := by
  induction h with
  | init => exact ⟨by simp, by simp, by simp⟩
  | step op _ ih => exact (Ccf.good_step _ cfg op ih).1

/-- **The CCF only holds tokens of onboarded invokers that negotiated a security method.** -/
theorem reachable_token {cfg : Cfg} {s : Ccf} (h : Reachable cfg s) (t : Token)
    (ht : t ∈ s.tokens) :
    s.onboarded t.apiInvokerId = true ∧ ∃ c ∈ s.security, c.apiInvokerId = t.apiInvokerId := by
  obtain ⟨c, hc, e⟩ := h.inv.token_context t ht
  exact ⟨e ▸ h.inv.context_onboarded c hc, c, hc, e⟩

/-- A sequence of requests keeps the invariant, and an invoker that is gone stays gone. -/
theorem Ccf.run_gone (cfg : Cfg) (ops : List Op) (s : Ccf) (i : Id) (h : s.Inv)
    (g : s.Gone i) : (s.run cfg ops).Inv ∧ (s.run cfg ops).Gone i := by
  induction ops generalizing s with
  | nil => exact ⟨h, g⟩
  | cons op ops ih =>
    have k := Ccf.good_step s cfg op h
    exact ih _ k.1 (k.2.gone g)

/-- **After off-boarding, whatever happens next, the invoker is not onboarded, has no security
context and holds no token at the CCF.** -/
theorem offboarded_forever {cfg : Cfg} {s : Ccf} (h : Reachable cfg s) (caller i : Id)
    (ok : (s.offboard caller i).2 = .ok ()) (ops : List Op) :
    let s' := (s.offboard caller i).1.run cfg ops
    s'.onboarded i = false ∧ s'.context i = none ∧ ∀ t ∈ s'.tokens, t.apiInvokerId ≠ i := by
  intro s'
  have hinv := h.inv
  have gone : (s.offboard caller i).1.Gone i := by
    refine ⟨?_, (offboard_removes s caller i ok).1⟩
    have hown : s.ownsInvoker caller i = true := by
      cases hc : s.ownsInvoker caller i with
      | true => rfl
      | false => simp [Ccf.offboard, hc] at ok
    have hon : s.onboarded i = true := by
      simp only [Ccf.ownsInvoker, Bool.and_eq_true] at hown
      exact hown.2
    obtain ⟨v, hv, e⟩ := (s.onboarded_iff i).mp hon
    have := hinv.invoker_lt v hv
    rw [e] at this
    exact Nat.lt_of_lt_of_le this (Ccf.good_offboard s caller i hinv).2.1
  obtain ⟨inv', gone'⟩ :=
    Ccf.run_gone cfg ops _ i (Ccf.good_offboard s caller i hinv).1 gone
  have no_ctx : ∀ c ∈ s'.security, c.apiInvokerId ≠ i := by
    intro c hc e
    have := inv'.context_onboarded c hc
    rw [e, gone'.2] at this
    exact Bool.false_ne_true this
  refine ⟨gone'.2, ?_, ?_⟩
  · refine List.find?_eq_none.mpr fun c hc => ?_
    simpa using no_ctx c hc
  · intro t ht e
    obtain ⟨c, hc, ec⟩ := inv'.token_context t ht
    exact no_ctx c hc (ec.trans e)

end FiveGLean.TS29222
