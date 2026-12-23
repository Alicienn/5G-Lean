/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 4.4: trust domain handling of header fields and URI parameters

What an entity at the trust domain boundary removes, in both directions.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- Header fields removed when a request or response leaves the trust domain ("Reason" only
from a response). -/
def outboundRemoved : List String :=
  ["P-Access-Network-Info", "Resource-Priority", "Reason", "P-Private-Network-Indication",
    "Relayed-Charge", "Service-Interact-Info", "Cellular-Network-Info"]

def inboundRemoved : List String :=
  ["Resource-Priority", "P-Private-Network-Indication", "Feature-Caps",
    "Cellular-Network-Info", "Service-Interact-Info", "Relayed-Charge"]

/-- Remove the listed header fields. -/
def removeAll (names : List String) (m : Msg) : Msg :=
  { m with headers := m.headers.filter fun h => !names.contains h.name }

theorem removeAll_has (names : List String) (m : Msg) (n : String) (h : n ∈ names) :
    (removeAll names m).has n = false := by
  simp only [removeAll, Msg.has, List.any_eq_false, List.mem_filter]
  rintro x ⟨_, hx⟩ he
  have : x.name = n := eq_of_beq he
  simp [this] at hx
  exact hx h

/-- What is removed from `m`: a request keeps its Reason (RFC 6432 restricts it in responses
only; a CANCEL or BYE needs it). -/
def removedOnLeave (m : Msg) : List String :=
  match m.start with
  | .response _ => outboundRemoved
  | .request .. => outboundRemoved.filter (· != "Reason")

/-- The crossing of the boundary. A response's Reason goes; "id" stays in Privacy. -/
@[req "REQ-24229-4.4.3-001" "REQ-24229-4.4.6-002" "REQ-24229-4.4.7-002"
  "REQ-24229-4.4.10-002"]
def leaveTrustDomain (m : Msg) : Msg := removeAll (removedOnLeave m) m

/-- A header field that may only be forwarded within the trust domain is gone outside. -/
@[req "REQ-24229-4.4.6-001" "REQ-24229-4.4.10-001" "REQ-24229-4.4.19-001"]
theorem leave_only_within (m : Msg) (n : String)
    (h : n ∈ ["Resource-Priority", "P-Private-Network-Indication", "Cellular-Network-Info"]) :
    (leaveTrustDomain m).has n = false := by
  refine removeAll_has _ _ _ ?_
  have hn : n ∈ outboundRemoved ∧ n ≠ "Reason" := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  unfold removedOnLeave
  split
  · exact hn.1
  · exact List.mem_filter.mpr ⟨hn.1, bne_iff_ne.mpr hn.2⟩

/-- A response leaving the trust domain carries no Reason; a request keeps its own. -/
@[req "REQ-24229-4.4.7-001"]
theorem leave_reason (m : Msg) (c : Nat) (h : m.start = .response c) :
    (leaveTrustDomain m).has "Reason" = false := by
  refine removeAll_has _ _ _ ?_
  simp only [removedOnLeave, h]
  decide

@[req "REQ-24229-4.4.17-002" "REQ-24229-4.4.18-001" "REQ-24229-4.4.19-002"]
theorem leave_clean (m : Msg) :
    (leaveTrustDomain m).has "Relayed-Charge" = false ∧
    (leaveTrustDomain m).has "Service-Interact-Info" = false ∧
    (leaveTrustDomain m).has "Cellular-Network-Info" = false := by
  have h : ∀ n, n ∈ outboundRemoved → n ≠ "Reason" → (leaveTrustDomain m).has n = false := by
    intro n hn hr
    refine removeAll_has _ _ _ ?_
    unfold removedOnLeave
    split
    · exact hn
    · exact List.mem_filter.mpr ⟨hn, bne_iff_ne.mpr hr⟩
  exact ⟨h _ (by decide) (by decide), h _ (by decide) (by decide), h _ (by decide) (by decide)⟩

/-- What arrives from an untrusted entity (the UE rules of clause 5.2 apart). -/
@[req "REQ-24229-4.4.6-003" "REQ-24229-4.4.10-003" "REQ-24229-4.4.13-001"
  "REQ-24229-4.4.19-003"]
def enterTrustDomain (m : Msg) : Msg := removeAll inboundRemoved m

@[req "REQ-24229-4.4.13-001"]
theorem enter_no_featureCaps (m : Msg) : (enterTrustDomain m).has "Feature-Caps" = false :=
  removeAll_has _ _ _ (by decide)

/-- Privacy "id" is never removed at the boundary. -/
@[req "REQ-24229-4.4.2-001"]
def boundaryPrivacy (values : List String) : List String := values

/-- Trusted domains decide where the "cpc", "oli" and "iotl" parameters and Relayed-Charge may
go: they are removed at the boundary. -/
@[req "REQ-24229-4.4.12-001" "REQ-24229-4.4.12-002" "REQ-24229-4.4.15-001"
  "REQ-24229-4.4.15-002"]
def boundaryParams (params : List Param) : List Param :=
  params.filter fun p => !["cpc", "oli", "iotl"].contains p.name

@[req "REQ-24229-4.4.17-001" "REQ-24229-4.4.1-001"]
def trusted (interconnectAgreement ownDomain : Bool) : Bool := ownDomain || interconnectAgreement

/-- By policy, "psap-callback" Priority header fields go. -/
@[req "REQ-24229-4.4.14-001"]
def dropPsapCallback (policy : Bool) (m : Msg) : Msg :=
  if policy then
    { m with headers := m.headers.filter fun h =>
        !(h.name == "Priority" && h.value == "psap-callback") }
  else m

#guard (leaveTrustDomain { start := .request "BYE" "a", headers := [hdr "Reason" "SIP"] }).has
  "Reason"
#guard !(leaveTrustDomain { start := .response 488, headers := [hdr "Reason" "SIP"] }).has "Reason"

end FiveGLean.TS24229
