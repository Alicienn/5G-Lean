/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Procedures5x

/-!
# TS 23.401 clause 5.19: dedicated core networks

NAS message redirection, attach and update with a Dedicated Core Network, and network initiated
change of the serving DCN.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## NAS message redirection (clause 5.19.1) -/

/-- A CN node with its group ID. -/
structure CnNode where
  id : Nat
  group : Nat
  usageTypes : List Nat
  deriving DecidableEq, Repr

/-- Data of a Reroute NAS Message Request. -/
structure Reroute where
  group : Nat
  usageType : Option Nat
  imsi : Option Nat
  deriving DecidableEq, Repr

/-- The group ID is found by DNS; the request carries the UE Usage Type if available. -/
@[req "REQ-23401-5.19.1-001" "REQ-23401-5.19.1-002" "REQ-23401-5.19.1-005"]
def rerouteRequest (dns : Nat → Option Nat) (dcn : Nat) (usageType imsi : Option Nat) :
    Option Reroute :=
  (dns dcn).map fun g => ⟨g, usageType, imsi⟩

/-- A valid node of the group identified by the Additional GUTI or P-TMSI is preferred. -/
@[req "REQ-23401-5.19.1-003"]
def selectRerouteNode (valid : List CnNode) (additional : Option Nat) : Option CnNode :=
  match additional.bind fun a => valid.find? fun n => n.id = a with
  | some n => some n
  | none => valid.head?

theorem selected_is_valid (v : List CnNode) (a : Option Nat) (n : CnNode)
    (h : selectRerouteNode v a = some n) : n ∈ v := by
  unfold selectRerouteNode at h
  split at h
  · rename_i m hm
    cases h
    obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp hm
    exact List.mem_of_find?_eq_some hx
  · exact List.mem_of_head? h

/-- A message carrying a group ID from the RAN is a rerouted one and is not rerouted again. -/
@[req "REQ-23401-5.19.1-004" "REQ-23401-5.19.2-013"]
def mayReroute (groupFromRan : Option Nat) : Bool := groupFromRan.isNone

theorem no_second_reroute (g : Nat) : mayReroute (some g) = false := rfl

/-! ## Attach, TAU and RAU with a DCN (clause 5.19.2) -/

/-- The UE provides its PLMN specific DCN-ID, else the provisioned standard one. -/
@[req "REQ-23401-5.19.2-001"]
def ueDcnId (plmnSpecific provisioned : Option Nat) : Option Nat :=
  plmnSpecific.orElse fun _ => provisioned

/-- Whether the first new node knows enough to decide itself; otherwise it asks the HSS for
the UE Usage Type, possibly with authentication vectors. -/
@[req "REQ-23401-5.19.2-004" "REQ-23401-5.19.2-005"]
def needsUsageType (configurationDecides : Bool) : Bool := !configurationDecides

@[req "REQ-23401-5.19.2-002" "REQ-23401-5.19.2-003"]
def authenticationInfoRequest (needUsage : Bool) (vectors : Nat) : Option (Bool × Nat) :=
  if needUsage then some (true, vectors) else none

/-- No redirection for TAU or RAU in connected mode, and none if the node keeps the UE; it may
instead reject. -/
@[req "REQ-23401-5.19.2-006" "REQ-23401-5.19.2-007"]
def rerouteDecision (connectedMode serves rejectInstead : Bool) : String :=
  if connectedMode || serves then "continue" else if rejectInstead then "reject" else "reroute"

#guard rerouteDecision true false false = "continue"

/-- Rerouting a TAU or RAU after fetching context, the node tells the old one that it did not
succeed; the old node carries on as if never asked. -/
@[req "REQ-23401-5.19.2-008" "REQ-23401-5.19.2-009"]
def contextAfterReroute (context : Nat) (contextAckFailed : Bool) : Nat × Bool :=
  (context, contextAckFailed)

/-- The reroute uses the NAS Message Redirection Procedure and includes an IMSI retrieved
unencrypted. -/
@[req "REQ-23401-5.19.2-010" "REQ-23401-5.19.2-011"]
def rerouteImsi (unencrypted : Bool) (imsi : Nat) : Option Nat :=
  if unencrypted then some imsi else none

/-- Without a Selected PLMN from the UE, the SGSN may name the operator in the NAS Accept. -/
@[req "REQ-23401-5.19.2-012"]
def acceptPlmn (sharing ueSelected : Bool) (operator : Nat) : Option Nat :=
  if sharing && !ueSelected then some operator else none

/-- A rejection carries a cause and back-off time; a second node may check whether PDN GWs
need changing at TAU or RAU. -/
@[req "REQ-23401-5.19.2-014"]
def rejectNas (cause backoff : Nat) : Nat × Nat := (cause, backoff)

@[req "REQ-23401-5.19.2-015"]
def pdnGwsToChange (pdns : List (Nat × Bool)) (rerouted : Bool) : List Nat :=
  if rerouted then (pdns.filter fun p => !p.2).map (·.1) else []

/-- Handover to a node not serving the usage type succeeds, and the DCN may be changed
afterwards. -/
@[req "REQ-23401-5.19.2-016"]
def handoverThenChangeDcn (servesType : Bool) : List String :=
  "handover complete" :: (if servesType then [] else ["5.19.3"])

/-! ## Network initiated change of DCN (clause 5.19.3) -/

/-- Triggers: change of subscription or configuration, or after a handover. -/
@[req "REQ-23401-5.19.3-001" "REQ-23401-5.19.3-002" "REQ-23401-5.19.3-003"]
def dcnChangeTriggers : List String := ["subscription", "configuration", "after handover"]

/-- Changes of many subscriptions are spread as in MME rebalancing. -/
@[req "REQ-23401-5.19.3-004"]
def throttled (ues : List Nat) (rate : Nat) : List Nat := ues.take rate

theorem throttled_le (u : List Nat) (r : Nat) : (throttled u r).length ≤ r := by
  simpa [throttled] using Nat.min_le_left _ _

/-- The GUTI or P-TMSI Reallocation Command carries the new DCN-ID; a non broadcast TAI or RAI
forces reselection when the node must change. -/
structure Reallocation where
  dcnId : Option Nat
  nonBroadcastTai : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-5.19.3-005" "REQ-23401-5.19.3-006" "REQ-23401-5.19.3-007"]
def reallocation (dcnId : Option Nat) (reselect : Bool) (nonBroadcast : Nat) : Reallocation :=
  ⟨dcnId, if reselect then some nonBroadcast else none⟩

/-- The UE passes a new DCN-ID to the RAN. -/
@[req "REQ-23401-5.19.3-008"]
def ueToRan (newDcnId : Option Nat) : Option Nat := newDcnId

end FiveGLean.TS23401
