/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29519.Server
import FiveGLean.TS29505.Overview
import FiveGLean.TS29505.Authentication
import FiveGLean.TS29505.Groups

/-!
# TS 29.505: the subscription data served by the UDR

The server of `TS29519.Server` on the operations of clause 5.2, with the two PATCH restrictions of
the document: only the sequence number of the authentication subscription and only the AF specific
UE identifiers of the identity data may be modified.

The main result is over any sequence of requests: the permanent key and every other attribute of
an authentication subscription, the sequence number excepted, keep their value
(`auth_attributes_immutable`).
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29501 (Method)
open FiveGLean.TS29504 (Store Entry ResourceId)
open FiveGLean.TS29519 (Operation)
open FiveGLean.TS29519.Server

/-- The authentication subscription of a UE. -/
def authResource (ue : String) : ResourceId :=
  ⟨.subscription, [ue, "authentication-data", "authentication-subscription"]⟩

/-- The attributes that a PATCH may modify: the restrictions of the document on top of the
`policy` of the deployment. -/
def allowedBy (policy : ResourceId → String → Bool) (r : ResourceId) (pointer : String) : Bool :=
  policy r pointer &&
    match r.dataSet, r.path with
    | .subscription, [_, "authentication-data", "authentication-subscription"] => sqnAllowed pointer
    | .subscription, [_, "identity-data"] => afUeIdPointer pointer
    | _, _ => true

set_option maxRecDepth 20000 in
/-- The only method table that the server cannot answer: the `GET` of the individual EE group
subscription lists `204` with a body, and no `200` (AMB-2950508). -/
theorem unanswerable :
    allOperations.filter (!answerable ·) = [individualEeGroupSubscriptionGet] := by
  decide

/-- Every other successful answer is a status code that the table of the operation lists. -/
theorem success_listed_505 (allowed : ResourceId → String → Bool) (s : Store)
    (q : FiveGLean.TS29504.Request)
    (o : Operation) (hr : route allOperations q.method q.target.segments = some o)
    (hne : o ≠ individualEeGroupSubscriptionGet)
    (h : (serve allOperations allowed s q).response.status < 300) :
    lists o (serve allOperations allowed s q).response.status = true := by
  refine serve_success_listed _ _ _ _ _ hr ?_ h
  cases ha : answerable o with
  | true => rfl
  | false =>
    have : o ∈ allOperations.filter (!answerable ·) :=
      List.mem_filter.2 ⟨(route_spec _ _ _ _ hr).1, by simp [ha]⟩
    rw [unanswerable] at this
    exact absurd (List.mem_singleton.1 this) hne

set_option maxRecDepth 20000 in
private theorem auth_templates :
    ∀ o ∈ allOperations, couldMatch (templateOf o.resource.uri)
      [some "subscription-data".toList, none, some "authentication-data".toList,
        some "authentication-subscription".toList] = true →
      o.method = .get ∨ o.method = .patch := by
  decide

set_option maxRecDepth 20000 in
private theorem auth_parent_templates :
    ∀ o ∈ allOperations, couldMatch (templateOf o.resource.uri)
      [some "subscription-data".toList, none, some "authentication-data".toList] = true →
      o.method ≠ .post := by
  decide

/-- The authentication subscription offers only `GET` and `PATCH`: it cannot be created, replaced
or deleted on this interface. -/
theorem auth_methods (m : Method) (ue : String) (o : Operation)
    (h : route allOperations m (authResource ue).segments = some o) : m = .get ∨ m = .patch := by
  obtain ⟨hmem, hm, hmatch⟩ := route_spec _ _ _ _ h
  refine hm ▸ auth_templates o hmem (couldMatch_of_matches _ _ _ hmatch ?_)
  exact ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl, trivial⟩

private theorem auth_parent_no_post (ue : String) :
    route allOperations .post
      (ResourceId.segments ⟨.subscription, [ue, "authentication-data"]⟩) = none := by
  cases h : route allOperations .post
      (ResourceId.segments ⟨.subscription, [ue, "authentication-data"]⟩) with
  | none => rfl
  | some o =>
    obtain ⟨hmem, hm, hmatch⟩ := route_spec _ _ _ _ h
    refine absurd hm (auth_parent_templates o hmem (couldMatch_of_matches _ _ _ hmatch ?_))
    exact ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, trivial⟩

/-- The data of the authentication subscription after one request, outside the sequence number. -/
private theorem auth_step (policy : ResourceId → String → Bool) (s : Store)
    (q : FiveGLean.TS29504.Request)
    (ue : String) (e : Entry) (h : s.find (authResource ue) = some e) :
    ∃ e', (serve allOperations (allowedBy policy) s q).store.find (authResource ue) = some e' ∧
      ∀ k, sqnAllowed k = false → e'.data.lookup k = e.data.lookup k := by
  have keep : ∀ s' : Store, s'.find (authResource ue) = s.find (authResource ue) →
      ∃ e', s'.find (authResource ue) = some e' ∧
        ∀ k, sqnAllowed k = false → e'.data.lookup k = e.data.lookup k :=
    fun s' hs => ⟨e, hs.trans h, fun _ _ => rfl⟩
  by_cases ht : q.target = authResource ue
  · unfold serve
    split
    · unfold unrouted
      split <;> exact keep s rfl
    · rename_i o hr
      split
      case isFalse => exact keep s rfl
      rcases auth_methods q.method ue o (ht ▸ hr) with hm | hm
      · unfold perform
        simp only [hm]
        unfold serveGet
        split
        · exact keep s rfl
        · split <;> exact keep s rfl
      · unfold perform
        rw [hm]
        cases q.content with
        | none => exact keep s rfl
        | some d =>
          simp only [servePatch, ht, h]
          split
          case isFalse => exact keep s rfl
          rename_i hall
          refine ⟨_, FiveGLean.TS29504.find_write _ _ _, fun k hk => ?_⟩
          apply lookup_applyPatch_other
          intro op hop hkop
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hop
          have := List.all_eq_true.1 hall a ha
          simp only [allowedBy, authResource, Bool.and_eq_true] at this
          simp only at hkop
          rw [hkop, hk] at this
          exact Bool.false_ne_true this.2
  · have he := serve_effect allOperations (allowedBy policy) s q
    generalize hg : serve allOperations (allowedBy policy) s q = out at he
    cases he with
    | unchanged => exact keep _ rfl
    | written r d resp _ hr =>
      rcases hr with ⟨rfl, _⟩ | ⟨hm, seg, rfl⟩
      · exact keep _ (find_write_ne _ _ _ _ (Ne.symm ht))
      · refine keep _ (find_write_ne _ _ _ _ fun hc => ?_)
        have hp : q.target = ⟨.subscription, [ue, "authentication-data"]⟩ := by
          have h1 := congrArg ResourceId.parent hc
          simp only [authResource, ResourceId.parent, ResourceId.child,
            List.dropLast_concat] at h1
          exact h1.symm.trans rfl
        rw [serve, hm, hp, auth_parent_no_post] at hg
        have := congrArg (·.changed) hg
        simp only [unrouted] at this
        split at this <;> simp [refuse] at this
    | erased resp _ _ => exact keep _ (find_erase_ne _ _ _ (Ne.symm ht))

/-- Whatever sequence of requests the UDR serves, an authentication subscription stays, and each of
its attributes outside the sequence number (the permanent key, the OPc, the authentication method)
keeps its value. -/
@[req "REQ-29505-5.2.1-001" "REQ-29505-5.2.1-002"]
theorem auth_attributes_immutable (policy : ResourceId → String → Bool) (s : Store)
    (l : List FiveGLean.TS29504.Request) (ue : String) (e : Entry)
    (h : s.find (authResource ue) = some e) :
    ∃ e', (run allOperations (allowedBy policy) s l).find (authResource ue) = some e' ∧
      ∀ k, sqnAllowed k = false → e'.data.lookup k = e.data.lookup k := by
  induction l generalizing s e with
  | nil => exact ⟨e, h, fun _ _ => rfl⟩
  | cons q l ih =>
    obtain ⟨e1, h1, k1⟩ := auth_step policy s q ue e h
    obtain ⟨e2, h2, k2⟩ := ih _ e1 h1
    exact ⟨e2, h2, fun k hk => (k2 k hk).trans (k1 k hk)⟩

end FiveGLean.TS29505
