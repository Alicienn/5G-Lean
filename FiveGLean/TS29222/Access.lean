/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http

/-!
# TS 29.222 clauses 5.10 and 5.12: access control policy and routing information

`CAPIF_Access_Control_Policy_API` and `CAPIF_Routing_Info_API`, both used by an API exposing
function.

## Main results

* `policy_for_invoker`: asked for one invoker, the answer holds only that invoker's policy.
* `routing_needs_hiding_aef`: only the AEF that hides an API learns how to route its calls.
-/

namespace FiveGLean.TS29222

/-- The policy is obtained with a GET carrying the exposing function and the API. -/
def policyRequest : Request :=
  { method := .get, uri := "{apiRoot}/access-control-policy/v1/accessControlPolicyList/{serviceApiId}" }

/-- Routing information is obtained with a GET carrying the exposing function and the API. -/
def routingRequest : Request :=
  { method := .get, uri := "{apiRoot}/capif-routing-info/v1/service-apis/{serviceApiId}" }

/-! ## Access control policy -/

/-- The operator sets the policy of an invoker for an API; subscribers are told. -/
def Ccf.setPolicy (s : Ccf) (apiId : Id) (p : ApiInvokerPolicy) : Ccf :=
  let policies := (apiId, p) ::
    s.policies.filter fun x => !(x.1 == apiId && x.2.apiInvokerId == p.apiInvokerId)
  ({ s with policies } : Ccf).emit .accessControlPolicyUpdate
    { apiIds := [apiId], apiInvokerIds := [p.apiInvokerId],
      accCtrlPolList := some
        { apiId := some apiId,
          apiInvokerPolicies := (policies.filter (·.1 == apiId)).map (·.2) } }

/-- `AccessControlPolicyList`. -/
structure AccessControlPolicyList where
  apiInvokerPolicies : List ApiInvokerPolicy := []
  deriving DecidableEq, Repr, Inhabited

/-- The consumer of the policy is a registered exposing function that exposes the API. -/
@[req "REQ-29222-5.10.2.2.2-004"]
def Ccf.mayObtainPolicy (s : Ccf) (aef apiId : Id) : Bool :=
  s.hasRole aef .aef &&
    s.published.any fun r => r.apiId == apiId && r.api.aefProfiles.any (·.aefId == aef)

/-- `ObtainAccessControlPolicy`: the policy of the API, restricted to one invoker when the
request names it. -/
@[req "REQ-29222-5.10.2.2.2-002" "REQ-29222-5.10.2.2.2-005" "REQ-29222-5.10.2.2.2-006"]
def Ccf.obtainPolicy (s : Ccf) (aef apiId : Id) (invoker : Option Id) :
    Except Err AccessControlPolicyList :=
  if s.mayObtainPolicy aef apiId then
    .ok { apiInvokerPolicies := (s.policies.filter fun x =>
            x.1 == apiId && invoker.all (x.2.apiInvokerId == ·)).map (·.2) }
  else .error ⟨403, none⟩

/-- **Asked for one invoker, only that invoker's policy is returned.** -/
theorem policy_for_invoker (s : Ccf) (aef apiId i : Id) (r : AccessControlPolicyList)
    (h : s.obtainPolicy aef apiId (some i) = .ok r) :
    ∀ p ∈ r.apiInvokerPolicies, p.apiInvokerId = i ∧ (apiId, p) ∈ s.policies := by
  unfold Ccf.obtainPolicy at h
  split at h
  · obtain rfl := Except.ok.inj h
    intro p hp
    obtain ⟨⟨a, q⟩, hq, rfl⟩ := List.mem_map.mp hp
    have hm := List.mem_filter.mp hq
    simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨hm.2.2, hm.2.1 ▸ hm.1⟩
  · simp at h

/-! ## Routing information -/

/-- `RoutingInfo`. -/
structure RoutingInfo where
  routingRules : List RoutingRule
  deriving DecidableEq, Repr, Inhabited

/-- `ObtainRoutingInfo`: the routing rules of a hidden API, for the AEF that hides it. -/
@[req "REQ-29222-5.12.2.2.2-003" "REQ-29222-5.12.2.2.2-004"]
def Ccf.obtainRouting (s : Ccf) (cfg : Cfg) (aef apiId : Id) : Except Err RoutingInfo :=
  if !(s.hasRole aef .aef && aef == cfg.hidingAef) then .error ⟨403, none⟩
  else
    match s.hidden.find? (·.apiId == apiId) with
    | none => .error ⟨404, none⟩
    | some t => .ok { routingRules := t.routingRules }

/-- Only the hiding AEF learns how to route the calls of a hidden API. -/
theorem routing_needs_hiding_aef (s : Ccf) (cfg : Cfg) (aef apiId : Id) (r : RoutingInfo)
    (h : s.obtainRouting cfg aef apiId = .ok r) : aef = cfg.hidingAef := by
  unfold Ccf.obtainRouting at h
  split at h
  · simp at h
  · rename_i hn
    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hn
    exact hn.2

end FiveGLean.TS29222
