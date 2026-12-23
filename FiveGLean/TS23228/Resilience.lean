/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Ecn

/-!
# TS 23.228 clauses 4.23 to 4.26 and 5.0: load balancing, restoration, overload, trunking

Choice of an S-CSCF or Transit Function by load, rerouting after an S-CSCF failure, overload
control by next-hop feedback or filters, and business trunking modes.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 4.23 and 4.24: load balancing and restoration -/

/-- A serving node: a S-CSCF or Transit Function, available or not, suitable or not. -/
structure ServingNode where
  name : String
  available : Bool := true
  suitable : Bool := true
  load : Option Nat := none
  deriving DecidableEq, Repr

/-- Load balancing: pick, among available and suitable nodes, the least loaded; a node without
load information counts as unloaded. -/
def leastLoaded : List ServingNode → Option ServingNode
  | [] => none
  | n :: ns =>
    match leastLoaded ns with
    | some m => some (if n.load.getD 0 ≤ m.load.getD 0 then n else m)
    | none => some n

/-- An I-CSCF (or another IMS functional entity for the Transit Function) assigns a request to
an available and suitable node, using load information where available. Balancing may also be
done outside IMS entities, e.g. by DNS; load information comes from management or proprietary
interfaces. -/
@[req "REQ-23228-4.23.2-002" "REQ-23228-4.23.2-003" "REQ-23228-4.23.3-002"
  "REQ-23228-4.23.3-003"]
def assignNode (pool : List ServingNode) : Option ServingNode :=
  leastLoaded (pool.filter fun n => n.available && n.suitable)

theorem leastLoaded_mem : ∀ (l : List ServingNode) (n : ServingNode),
    leastLoaded l = some n → n ∈ l := by
  intro l
  induction l with
  | nil => simp [leastLoaded]
  | cons a l ih =>
    intro n h
    unfold leastLoaded at h
    split at h
    · rename_i m hm
      obtain rfl := Option.some.inj h
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih m hm)
    · obtain rfl := Option.some.inj h
      exact List.mem_cons_self

theorem assigned_available (pool : List ServingNode) (n : ServingNode)
    (h : assignNode pool = some n) : n ∈ pool ∧ n.available = true ∧ n.suitable = true := by
  have := List.mem_filter.1 (leastLoaded_mem _ n h)
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1, this.2⟩

/-- Load balancing of S-CSCFs applies to initial registrations, of Transit Functions to initial
service requests; it may be done by an IMS entity or outside, e.g. by DNS. -/
@[req "REQ-23228-4.23.1-001" "REQ-23228-4.23.1-002" "REQ-23228-4.23.1-003"
  "REQ-23228-4.23.2-001"]
inductive Balancer where
  | imsEntity | dns
  deriving DecidableEq, Repr

def balancedRequest (registration initialRegistration initialService : Bool) : Bool :=
  if registration then initialRegistration else initialService

/-- The Transit Function may be balanced by the immediate source of the request. -/
@[req "REQ-23228-4.23.3-001" "REQ-23228-4.23.2-004" "REQ-23228-4.23.3-004"]
def transitBalancer (sourceBalances : Bool) : Balancer :=
  if sourceBalances then .imsEntity else .dns

/-- How an I-CSCF learns that an S-CSCF failed. -/
inductive Failure where
  | timeout | failureResponse
  deriving DecidableEq, Repr

/-- On the failure of the S-CSCF for a registration request, detected implicitly or explicitly,
the I-CSCF reroutes it to another S-CSCF (TS 23.380 restoration). -/
@[req "REQ-23228-4.24-001"]
def reroute (pool : List ServingNode) (failed : String) (_f : Failure) : Option ServingNode :=
  assignNode (pool.filter (·.name != failed))

theorem rerouted_elsewhere (pool : List ServingNode) (f : String) (e : Failure) (n : ServingNode)
    (h : reroute pool f e = some n) : n.name ≠ f := by
  have := (List.mem_filter.1 (assigned_available _ n h).1).2
  simpa using this

/-! ## 4.25: overload control -/

/-- A request as overload control sees it. -/
structure LoadRequest where
  destination : String
  emergency : Bool := false
  mpsPriority : Bool := false
  deriving DecidableEq, Repr

/-- A node under overload tells its neighbours how much to reduce, in percent, in SIP
responses; the report is small, so it can be refreshed frequently. -/
@[req "REQ-23228-4.25.1-001" "REQ-23228-4.25.2-001" "REQ-23228-4.25.2-002"]
structure OverloadReport where
  reductionPercent : Nat
  validitySeconds : Nat := 5
  deriving DecidableEq, Repr

/-- The traffic a neighbour restricts in answer to a report: `seq` numbers the requests, and the
reported share of each hundred is dropped, except emergency calls; MPS priority traffic is
taken into account by not dropping it here. -/
@[req "REQ-23228-4.25.1-005" "REQ-23228-4.25.2-003"]
def admit (r : OverloadReport) (seq : Nat) (q : LoadRequest) : Bool :=
  q.emergency || q.mpsPriority || decide (r.reductionPercent ≤ seq % 100)

theorem emergency_never_restricted (r : OverloadReport) (s : Nat) (q : LoadRequest)
    (h : q.emergency = true) : admit r s q = true := by
  simp [admit, h]

theorem no_reduction_admits_all (s : Nat) (q : LoadRequest) :
    admit { reductionPercent := 0 } s q = true := by
  simp [admit]

theorem full_reduction_blocks (s : Nat) (q : LoadRequest) (he : q.emergency = false)
    (hm : q.mpsPriority = false) : admit { reductionPercent := 100 } s q = false := by
  have := Nat.mod_lt s (by decide : 0 < 100)
  simp [admit, he, hm, this]

/-- IMS networks may implement overload control, by next-hop monitoring or by filters that a
server sends to a node that subscribed for them. -/
@[req "REQ-23228-4.25.1-002" "REQ-23228-4.25.1-003" "REQ-23228-4.25.1-004"]
inductive OverloadMechanism where
  | nextHopFeedback | loadFilter
  deriving DecidableEq, Repr

/-- The interfaces that next-hop monitoring should at least cover: between core functions,
towards Application Servers, between networks and in transit. -/
@[req "REQ-23228-4.25.2-004" "REQ-23228-4.25.2-005" "REQ-23228-4.25.2-006"
  "REQ-23228-4.25.2-007"]
def monitoredScenarios : List (String × String) :=
  [("CSCF", "CSCF"), ("CSCF", "AS"), ("IBCF", "IBCF"), ("IBCF", "Transit Function")]

@[req "REQ-23228-4.25.2-008"]
theorem transit_scenario_covered : ("IBCF", "Transit Function") ∈ monitoredScenarios := by
  decide

/-- A traffic filter: a destination and the maximum number of requests per period. -/
structure TrafficFilter where
  destination : String
  maxPerPeriod : Nat
  deriving DecidableEq, Repr

/-- Where filters come from: a subscription to the destination server, a subscription to another
server, or configuration. -/
@[req "REQ-23228-4.25.3-001" "REQ-23228-4.25.3-002"]
inductive FilterSource where
  | subscriptionToDestination | subscriptionToProvider | configuration
  deriving DecidableEq, Repr

/-- Every request sent is matched against the filters received, and restricted past the limit of
its destination; emergency calls pass. -/
@[req "REQ-23228-4.25.3-003"]
def passFilters (filters : List TrafficFilter) (sentSoFar : Nat) (q : LoadRequest) : Bool :=
  q.emergency || filters.all fun f => f.destination != q.destination || decide (sentSoFar < f.maxPerPeriod)

theorem unfiltered_destination_passes (fs : List TrafficFilter) (n : Nat) (q : LoadRequest)
    (h : ∀ f ∈ fs, f.destination ≠ q.destination) : passFilters fs n q = true := by
  simp only [passFilters, Bool.or_eq_true]
  right
  refine List.all_eq_true.2 fun f hf => ?_
  simp [h f hf]

/-! ## 4.26 and 5.0 -/

/-- Business trunking for IP-PBXs runs in one of two modes. -/
@[req "REQ-23228-4.26-001"]
inductive TrunkingMode where
  | registration | peering
  deriving DecidableEq, Repr

/-- Enhanced multimedia procedures use, and fully comply with, the basic session mechanisms: a
session flow is one of them. -/
@[req "REQ-23228-5.0-001"]
structure SessionMechanisms where
  offerAnswer : Bool := true
  provisionalResponses : Bool := true
  deriving DecidableEq, Repr

end FiveGLean.TS23228
