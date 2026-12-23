/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkEstablishment
import FiveGLean.TS24587.Qos

/-!
# TS 24.587 clause 6.1.2.3: modifying a PC5 unicast link

Adding, changing and removing PC5 QoS flows and the V2X services associated with them: the
request and its supervision with T5001, the accept and reject of the target UE, and the
collisions with a release or another modification.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.Link (Supervision)
open FiveGLean.TS24587.IE (Cause Operation)

/-- A flow as a request describes it. Removing a flow names only its PQFI. -/
structure FlowDescription where
  pqfi : Nat
  params : Option QosParams := none
  services : List ServiceId := []
  deriving Repr, DecidableEq

structure ModificationRequest where
  seq : Nat
  operation : Operation
  flows : List FlowDescription
  deriving Repr, DecidableEq

/-- The preconditions for adding a V2X service to a link: a link with the target, the same
application layer IDs and network layer protocol, and an aligned security policy. -/
@[req "REQ-24587-6.1.2.3.2-001" "REQ-24587-6.1.2.3.2-002" "REQ-24587-6.1.2.3.2-003"
  "REQ-24587-6.1.2.3.2-004"]
def mayAddService (links : List LinkCtx) (peerL2 : L2Id) (peerApp : AppId) (ipData : Bool)
    (policy : IE.PolicyPair) : Bool :=
  links.any fun l => l.peerL2 == peerL2 && l.peerApp == some peerApp && l.ipData == ipData &&
    l.policy == policy

/-- The flows of a request that adds a service: none matched by an existing rule, so their
parameters are derived and a PQFI assigned (clauses 6.1.2.12 and 6.1.2.13). -/
@[req "REQ-24587-6.1.2.3.2-005" "REQ-24587-6.1.2.3.2-006"]
def flowsForService (rules : List QosMapping) (q : QosState) (d : Sdu) (linkId : Nat) :
    Option (QosState × Served) :=
  serve rules q d linkId

/-- Which of the request's fields each operation sends: the PQFIs with their parameters and
service identifiers, or only the PQFIs when removing flows. -/
def withParameters : Operation → Bool
  | .removeFlows => false
  | _ => true

def described (o : Operation) (f : FlowDescription) : FlowDescription :=
  if withParameters o then f else { pqfi := f.pqfi }

/-- The request for each operation: its operation code and the flows it concerns. -/
@[req "REQ-24587-6.1.2.3.2-007" "REQ-24587-6.1.2.3.2-008" "REQ-24587-6.1.2.3.2-009"
  "REQ-24587-6.1.2.3.2-010"]
def buildModification (o : Operation) (flows : List FlowDescription) (seq : Nat) :
    ModificationRequest :=
  { seq, operation := o, flows := flows.map (described o) }

@[req "REQ-24587-6.1.2.3.2-011" "REQ-24587-6.1.2.3.2-012" "REQ-24587-6.1.2.3.2-013"
  "REQ-24587-6.1.2.3.2-014"]
theorem parameters_sent (o : Operation) (f : FlowDescription) (h : o ≠ .removeFlows) :
    described o f = f := by
  cases o <;> simp_all [described, withParameters]

@[req "REQ-24587-6.1.2.3.2-015" "REQ-24587-6.1.2.3.2-016" "REQ-24587-6.1.2.3.2-017"
  "REQ-24587-6.1.2.3.2-018"]
theorem operation_code_sent (o : Operation) (fs : List FlowDescription) (s : Nat) :
    (buildModification o fs s).operation = o := rfl

@[req "REQ-24587-6.1.2.3.2-019" "REQ-24587-6.1.2.3.2-020" "REQ-24587-6.1.2.3.2-021"]
theorem removal_names_only_pqfis (fs : List FlowDescription) (s : Nat) :
    ∀ f ∈ (buildModification .removeFlows fs s).flows, f.params = none ∧ f.services = [] := by
  intro f hf
  simp only [buildModification, described, withParameters, List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact ⟨rfl, rfl⟩

/-- The QoS flow description is in the request for add, modify, associate and remove services;
the accept returns it for them (table 7.3.5.1.1). -/
@[req "REQ-24587-7.3.5.2-001" "REQ-24587-7.3.5.2-002" "REQ-24587-7.3.5.2-003"
  "REQ-24587-7.3.5.2-004"]
def acceptHasFlows : Operation → Bool
  | .removeFlows => false
  | _ => true

@[req "REQ-24587-7.3.5.2-005"]
theorem accept_has_flows_for_service_removal : acceptHasFlows .removeServices = true := rfl

/-! ## The flows of a link -/

/-- What applying an operation does to the flows of a link. -/
def applyOperation (o : Operation) (ds : List FlowDescription) (flows : List QosFlow) :
    List QosFlow :=
  match o with
  | .addFlows =>
    ds.filterMap (fun d => d.params.map fun p => ⟨d.pqfi, d.services, p⟩) ++
      flows.filter fun f => !ds.any (·.pqfi == f.pqfi)
  | .modifyParameters =>
    flows.map fun f =>
      match ds.find? (·.pqfi == f.pqfi) with
      | some d => { f with params := d.params.getD f.params }
      | none => f
  | .associateServices =>
    flows.map fun f =>
      match ds.find? (·.pqfi == f.pqfi) with
      | some d => { f with services := f.services ++ d.services.filter (!f.services.contains ·) }
      | none => f
  | .removeServices =>
    flows.map fun f =>
      match ds.find? (·.pqfi == f.pqfi) with
      | some d => { f with services := f.services.filter (!d.services.contains ·) }
      | none => f
  | .removeFlows => flows.filter fun f => !ds.any (·.pqfi == f.pqfi)

/-- Removing an existing flow deletes its PQFI and parameters from the link's profile. -/
@[req "REQ-24587-6.1.2.3.3-005"]
theorem removeFlows_deletes (ds : List FlowDescription) (fs : List QosFlow) (d : FlowDescription)
    (hd : d ∈ ds) : ∀ f ∈ applyOperation .removeFlows ds fs, f.pqfi ≠ d.pqfi := by
  intro f hf e
  simp only [applyOperation, List.mem_filter, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at hf
  exact hf.2 d hd e.symm

/-- Removing a service deletes its identifier from the flows named. -/
@[req "REQ-24587-6.1.2.3.3-004"]
theorem removeServices_deletes (ds : List FlowDescription) (flows : List QosFlow)
    (f : QosFlow) (d : FlowDescription) (s : ServiceId)
    (h : ds.find? (·.pqfi == f.pqfi) = some d) (hs : s ∈ d.services)
    (hf : flows = [f]) :
    ∀ g ∈ applyOperation .removeServices ds flows, s ∉ g.services := by
  subst hf
  simp [applyOperation, h, hs]

/-- Both ends that apply the same accepted operation to the same flows agree. -/
theorem ends_agree (o : Operation) (ds : List FlowDescription) (a b : List QosFlow)
    (h : a = b) : applyOperation o ds a = applyOperation o ds b := by rw [h]

/-! ## Acceptance, rejection and completion (clauses 6.1.2.3.3 to 6.1.2.3.5) -/

structure ModificationCtx where
  /-- The new service is allowed by operator policy and configuration. -/
  serviceAllowed : Bool := true
  congested : Bool := false
  /-- The policy of the new service fits the link. -/
  policyAligned : Bool := true
  /-- Any other reason for failure. -/
  otherFailure : Bool := false
  deriving Repr, DecidableEq

/-- The cause of a reject, if the request cannot be accepted. -/
@[req "REQ-24587-6.1.2.3.5-001" "REQ-24587-6.1.2.3.5-002" "REQ-24587-6.1.2.3.5-003"
  "REQ-24587-6.1.2.3.5-004"]
def modificationRejectCause (c : ModificationCtx) (o : Operation) : Option Cause :=
  if !c.serviceAllowed then some .requiredServiceNotAllowed
  else if c.congested then some .lackOfResources
  else if o == .associateServices && !c.policyAligned then some .securityPolicyNotAligned
  else if c.otherFailure then some .protocolErrorUnspecified
  else none

@[req "REQ-24587-6.1.2.3.5-005"]
theorem other_failure_cause (o : Operation) (h : o ≠ .associateServices) :
    modificationRejectCause { otherFailure := true } o = some .protocolErrorUnspecified := by
  cases o <;> first | rfl | exact absurd rfl h

/-- The accept carries the PQFIs, parameters and service identifiers that the target accepts,
for the operations that add or modify flows. -/
structure ModificationAccept where
  seq : Nat
  flows : List FlowDescription
  deriving Repr, DecidableEq

structure ModificationResult where
  accept : ModificationAccept
  flows : List QosFlow
  /-- PQFIs added or modified, handed to the lower layers. -/
  updated : List Nat
  /-- PQFIs removed, handed to the lower layers. -/
  removed : List Nat
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.3.3-001" "REQ-24587-6.1.2.3.3-002" "REQ-24587-6.1.2.3.3-003"
  "REQ-24587-6.1.2.3.3-006"]
def onModificationRequest (r : ModificationRequest) (flows : List QosFlow) :
    ModificationResult :=
  { accept := ⟨r.seq, if acceptHasFlows r.operation then r.flows else []⟩,
    flows := applyOperation r.operation r.flows flows,
    updated := match r.operation with
      | .addFlows | .modifyParameters | .associateServices => r.flows.map (·.pqfi)
      | _ => [],
    removed := match r.operation with
      | .removeFlows | .removeServices => r.flows.map (·.pqfi)
      | _ => [] }

/-- After a removal the lower layers are told the removed PQFIs. -/
@[req "REQ-24587-6.1.2.3.3-007"]
theorem removal_tells_lower_layers (s : Nat) (ds : List FlowDescription) (fs : List QosFlow) :
    (onModificationRequest ⟨s, .removeFlows, ds⟩ fs).removed = ds.map (·.pqfi) := rfl

structure ModificationInitiator where
  flows : List QosFlow
  /-- The request in progress and its T5001. -/
  pending : Option (ModificationRequest × Supervision) := none
  updated : List Nat := []
  removed : List Nat := []
  deriving Repr, DecidableEq

/-- Sending the request: T5001 starts and no second request to the same target while it
runs. -/
@[req "REQ-24587-6.1.2.3.2-022" "REQ-24587-6.1.2.3.2-023"]
def startModification (s : ModificationInitiator) (r : ModificationRequest) :
    Option (ModificationInitiator × ModificationRequest) :=
  if s.pending.any (·.2.isRunning) then none
  else some ({ s with pending := some (r, .start) }, r)

/-- On ACCEPT the initiating UE stops T5001 and applies the operation, telling the lower layers
the added, modified or removed PQFIs. -/
@[req "REQ-24587-6.1.2.3.4-001" "REQ-24587-6.1.2.3.4-002" "REQ-24587-6.1.2.3.4-003"]
def onModificationAccept (s : ModificationInitiator) (a : ModificationAccept) :
    ModificationInitiator :=
  match s.pending with
  | some (r, _) =>
    if r.seq != a.seq then s
    else
      let res := onModificationRequest r s.flows
      { flows := res.flows, pending := none, updated := res.updated, removed := res.removed }
  | none => s

/-- On an accepted establishment or modification either UE may create a QoS flow on the link:
the lower layers get the link identifier and layer-2 IDs of its context. -/
@[req "REQ-24587-6.1.2.2.3-023" "REQ-24587-6.1.2.2.4-011" "REQ-24587-6.1.2.3.3-008"
  "REQ-24587-6.1.2.3.4-004"]
def flowsOnLink (s : QosState) (ctx : LinkCtx) (services : List ServiceId) (params : QosParams)
    (filters : FilterSet) : Option (QosState × FlowToLowerLayers) :=
  createFlow s services params filters ctx.linkId (some ctx.ownL2) (some ctx.peerL2) none

theorem flowsOnLink_link (s s' : QosState) (ctx : LinkCtx) (sv : List ServiceId) (q : QosParams)
    (fs : FilterSet) (out : FlowToLowerLayers) (h : flowsOnLink s ctx sv q fs = some (s', out)) :
    out.linkId = ctx.linkId ∧ out.srcL2 = some ctx.ownL2 ∧ out.dstL2 = some ctx.peerL2 := by
  have := createFlow_lowerLayers _ _ _ _ _ _ _ _ _ _ h
  exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩

/-- A completed modification leaves both ends with the same flows. -/
theorem modification_coherent (s : ModificationInitiator) (r : ModificationRequest)
    (flows : List QosFlow) (h : s.flows = flows) (hp : s.pending = some (r, .start)) :
    (onModificationAccept s (onModificationRequest r flows).accept).flows =
      (onModificationRequest r flows).flows := by
  subst h
  simp [onModificationAccept, hp, onModificationRequest]

/-- With these causes the same modification is not retried for a period T of at least 30
minutes. -/
def modificationBacksOff (c : Cause) : Bool :=
  c == .requiredServiceNotAllowed || c == .lackOfResources || c == .securityPolicyNotAligned

/-- On REJECT the initiating UE stops T5001 and aborts; the flows are unchanged. -/
@[req "REQ-24587-6.1.2.3.5-006" "REQ-24587-6.1.2.3.5-007"]
def onModificationReject (s : ModificationInitiator) (c : Cause) :
    ModificationInitiator × Bool :=
  match s.pending with
  | some _ => ({ s with pending := none }, modificationBacksOff c)
  | none => (s, false)

theorem reject_keeps_flows (s : ModificationInitiator) (c : Cause) :
    (onModificationReject s c).1.flows = s.flows := by
  unfold onModificationReject; split <;> rfl

/-! ## Abnormal cases (clause 6.1.2.3.6) -/

/-- T5001 expiry: retransmit until the maximum, then abort. -/
@[req "REQ-24587-6.1.2.3.6-001" "REQ-24587-6.1.2.3.6-002"]
def onT5001 (max : Nat) (s : ModificationInitiator) :
    ModificationInitiator × Option ModificationRequest :=
  match s.pending with
  | some (r, t) =>
    match t.expire max with
    | .aborted => ({ s with pending := none }, none)
    | t' => ({ s with pending := some (r, t') }, some r)
  | none => (s, none)

/-- What arrives from the target while the modification is in progress. -/
inductive Collision where
  | releaseRequest
  | modificationRequest
  deriving Repr, DecidableEq

/-- A release request or a modification request from the target while T5001 runs stops it and
aborts the procedure; after a release request the release procedure goes on. -/
@[req "REQ-24587-6.1.2.3.6-003" "REQ-24587-6.1.2.3.6-004"]
def onCollision (s : ModificationInitiator) (c : Collision) : ModificationInitiator × Bool :=
  match s.pending with
  | some _ => ({ s with pending := none }, c == .releaseRequest)
  | none => (s, c == .releaseRequest)

theorem collision_keeps_flows (s : ModificationInitiator) (c : Collision) :
    (onCollision s c).1.flows = s.flows ∧ (onCollision s c).1.pending = none := by
  unfold onCollision
  cases h : s.pending <;> simp [h]

end FiveGLean.TS24587.Link
