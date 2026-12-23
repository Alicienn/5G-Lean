/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Eir

/-!
# TS 29.273 annexes B, C, D and F: overload control, message priority and load control

The annexes are informative recommendations about overload (RFC 7683) and load (RFC 8583)
control, and the normative Diameter message priority mechanism (RFC 7944) of annex D.
-/

namespace FiveGLean.TS29273.Overload

open FiveGLean.Spec FiveGLean.TS29273

/-! ## Overload control (annex B) -/

/-- A request with its priority: MPS and other priority traffic. -/
structure Message where
  name : String
  priority : Bool
  deriving DecidableEq, Repr

/-- The number of messages to drop, taken from the non-priority ones first. -/
def throttle (dropCount : Nat) (queue : List Message) : List Message :=
  let ordinary := queue.filter (fun m => !m.priority)
  let priority := queue.filter (·.priority)
  if dropCount ≤ ordinary.length then priority ++ ordinary.drop dropCount
  else priority.drop (dropCount - ordinary.length)

/-- As long as there are enough ordinary messages, every priority message survives. -/
@[req "REQ-29273-B.1-001"]
theorem priority_last (n : Nat) (q : List Message)
    (h : n ≤ (q.filter (fun m => !m.priority)).length) (m : Message) (hm : m ∈ q)
    (hp : m.priority = true) : m ∈ throttle n q := by
  simp only [throttle, h, ite_true, List.mem_append, List.mem_filter]
  exact Or.inl ⟨hm, hp⟩

/-- The roles of RFC 7683: the node which reports overload and the node which reacts. -/
structure OverloadRoles where
  reacting : Node
  reporting : Node
  deriving DecidableEq, Repr

def overloadRoles : Iface → OverloadRoles
  | .swx => ⟨.aaaServer, .hss⟩
  | .sta => ⟨.access, .aaaServer⟩
  | .s6b => ⟨.pgw, .aaaServer⟩
  | .swa => ⟨.access, .aaaServer⟩
  | .swm => ⟨.epdg, .aaaServer⟩
  | _ => ⟨.aaaProxy, .aaaServer⟩

/-- On SWx the server reacts and the HSS reports; on STa, S6b, SWa and SWm the access side
reacts and the server reports. -/
@[req "REQ-29273-B.2.1-001"]
theorem swx_roles : overloadRoles .swx = ⟨.aaaServer, .hss⟩ := rfl

@[req "REQ-29273-B.3.1-001"]
theorem sta_roles : overloadRoles .sta = ⟨.access, .aaaServer⟩ := rfl

@[req "REQ-29273-B.4.1-001"]
theorem s6b_roles : overloadRoles .s6b = ⟨.pgw, .aaaServer⟩ := rfl

@[req "REQ-29273-B.5.1-001"]
theorem swa_roles : overloadRoles .swa = ⟨.access, .aaaServer⟩ := rfl

@[req "REQ-29273-B.6.1-001"]
theorem swm_roles : overloadRoles .swm = ⟨.epdg, .aaaServer⟩ := rfl

/-- The reporting node measures its load: traffic, internal resources and external access. -/
structure LoadMeasure where
  traffic : Nat
  internal : Nat
  external : Nat
  deriving DecidableEq, Repr

def overloaded (threshold : Nat) (m : LoadMeasure) : Bool :=
  decide (threshold < m.traffic) || decide (threshold < m.internal) ||
    decide (threshold < m.external)

@[req "REQ-29273-B.2.2-001"]
theorem hss_overload_inputs (t : Nat) (m : LoadMeasure) (h : t < m.internal) :
    overloaded t m = true := by
  simp [overloaded, h]

@[req "REQ-29273-B.3.2-001"]
theorem server_overload_inputs_sta (t : Nat) (m : LoadMeasure) (h : t < m.traffic) :
    overloaded t m = true := by
  simp [overloaded, h]

@[req "REQ-29273-B.4.2-001"]
theorem server_overload_inputs_s6b (t : Nat) (m : LoadMeasure) (h : t < m.external) :
    overloaded t m = true := by
  simp [overloaded, h]

/-- A server asked to reduce SWx traffic may in turn ask the access nodes to reduce theirs. -/
def propagate (reductionOnSwx : Nat) (supported : List Iface) : List (Iface × Nat) :=
  supported.map (·, reductionOnSwx)

@[req "REQ-29273-B.2.3-001" "REQ-29273-B.2.3-002"]
theorem propagate_access (n : Nat) (l : List Iface) (i : Iface) (h : i ∈ l) :
    (i, n) ∈ propagate n l ∧ ∀ q, throttle 0 q = q.filter (·.priority) ++
      q.filter (fun m => !m.priority) := by
  refine ⟨List.mem_map.mpr ⟨i, h, rfl⟩, fun q => by simp [throttle]⟩

@[req "REQ-29273-B.3.2-002"]
theorem propagate_sta (n : Nat) : (Iface.sta, n) ∈ propagate n [.sta] := by
  simp [propagate]

@[req "REQ-29273-B.3.3-001"]
theorem access_throttles (n : Nat) (q : List Message)
    (h : n ≤ (q.filter (fun m => !m.priority)).length) (m : Message) (hm : m ∈ q)
    (hp : m.priority = true) : m ∈ throttle n q := priority_last n q h m hm hp

@[req "REQ-29273-B.4.2-002"]
theorem propagate_s6b (n : Nat) : (Iface.s6b, n) ∈ propagate n [.s6b] := by
  simp [propagate]

@[req "REQ-29273-B.4.3-001"]
theorem pgw_throttles (n : Nat) (q : List Message)
    (h : n ≤ (q.filter (fun m => !m.priority)).length) (m : Message) (hm : m ∈ q)
    (hp : m.priority = true) : m ∈ throttle n q := priority_last n q h m hm hp

/-! ## Message prioritisation (annex C) -/

/-- A level of priority; higher goes first. -/
inductive Level where
  | low
  | normal
  | high
  deriving DecidableEq, Repr

def Level.rank : Level → Nat
  | .low => 0
  | .normal => 1
  | .high => 2

/-- The priority of the requests of the server towards the HSS. -/
def swxPriority (registered pgwUpdateForAdditionalPdn restoration : Bool) : Level :=
  if pgwUpdateForAdditionalPdn then .low
  else if restoration then .low
  else if registered then .high
  else .normal

/-- MAR and SAR of registered users go first, except the PDN GW update of an additional PDN
connection; restoration traffic is lowered. -/
@[req "REQ-29273-C.2-001" "REQ-29273-C.2-002"]
theorem swx_priorities : swxPriority true false false = .high ∧
    swxPriority true true false = .low ∧ swxPriority false false true = .low := ⟨rfl, rfl, rfl⟩

/-- Where SWm and SWa overload control may be applied. -/
inductive OverloadScope where
  | swmOnly
  | swaOnly
  | both
  deriving DecidableEq, Repr

/-- AAR requests may be deferred; session terminations from the reacting node go first. -/
def accessPriority (termination reauthorizationAar : Bool) : Level :=
  if termination then .high else if reauthorizationAar then .low else .normal

@[req "REQ-29273-C.3-001" "REQ-29273-C.3-002" "REQ-29273-C.3-003"]
theorem sta_priorities : accessPriority false true = .low ∧ accessPriority true false = .high ∧
    ∀ s : OverloadScope, s = .swmOnly ∨ s = .swaOnly ∨ s = .both := by
  refine ⟨rfl, rfl, fun s => by cases s <;> simp⟩

/-- On S6b new authorizations are lowered, terminations initiated by the PDN GW raised. -/
def s6bPriority (terminationByUe newAuthorization : Bool) : Level :=
  if terminationByUe then .high else if newAuthorization then .low else .normal

@[req "REQ-29273-C.4-001" "REQ-29273-C.4-002"]
theorem s6b_priorities : (s6bPriority false true).rank < (s6bPriority true false).rank ∧
    s6bPriority false true = .low ∧ s6bPriority true false = .high := by decide

/-! ## Diameter message priority (annex D) -/

/-- DRMP priority: 0 is the highest, 15 the lowest (RFC 7944). -/
def Drmp := Nat

/-- A request carries DRMP when priority is required. -/
def requestDrmp (required : Option Nat) : Option Nat := required

/-- The priority applied to a response: its own DRMP, else that of the request. -/
def responsePriority (request response : Option Nat) : Option Nat := response.or request

/-- The DRMP of a response: included when it differs from that of the request. -/
def responseDrmp (requestLevel : Option Nat) (chosen : Nat) : Option Nat :=
  if requestLevel = some chosen then none else some chosen

/-- The mechanism is optional on SWa, STa, SWd, SWm, SWx and S6b, and follows RFC 7944. -/
def drmpInterfaces : List Iface := [.swa, .sta, .swd, .swm, .swx, .s6b]

@[req "REQ-29273-D.1-001"]
theorem routing_uses_priority (a b : Nat) (h : a < b) :
    (responsePriority none (some a)).getD 10 < (responsePriority none (some b)).getD 10 := h

@[req "REQ-29273-D.2-001" "REQ-29273-D.2-002"]
theorem drmp_interfaces : drmpInterfaces.length = 6 ∧ .eir ∉ drmpInterfaces := by decide

/-- A sender determines the priority by policy and includes DRMP; the response is handled by its
own DRMP, else by the request's. -/
@[req "REQ-29273-D.2-003" "REQ-29273-D.2-004" "REQ-29273-D.2-005"]
theorem sender_rules (p : Nat) (r : Option Nat) :
    requestDrmp (some p) = some p ∧ responsePriority (some p) none = some p ∧
      responsePriority (some p) r = r.or (some p) := ⟨rfl, rfl, rfl⟩

/-- The receiver follows the request's DRMP; it may change the level of the response and then
includes DRMP. -/
@[req "REQ-29273-D.2-006" "REQ-29273-D.2-007" "REQ-29273-D.2-008"]
theorem receiver_rules (req chosen : Nat) (h : req ≠ chosen) :
    responseDrmp (some req) chosen = some chosen ∧ responseDrmp (some req) req = none := by
  refine ⟨by simp [responseDrmp, h], by simp [responseDrmp]⟩

/-- The DSCP marking follows the required priority level. -/
@[req "REQ-29273-D.2-009"]
theorem dscp_from_priority (d p : Nat) : Swx.dscpFromDrmp (some p) d = p := rfl

/-- Requests of MPS or emergency traffic carry DRMP with a high priority chosen by the
operator. -/
def priorityDrmp (highPriorityTraffic : Bool) (operatorLevel : Nat) : Option Nat :=
  if highPriorityTraffic then some operatorLevel else none

@[req "REQ-29273-D.2-010"]
theorem high_priority_has_drmp (l : Nat) : priorityDrmp true l = some l := rfl

/-! ## Load control (annex F) -/

/-- The type of a Load AVP (RFC 8583). -/
inductive LoadType where
  | host
  | peer
  deriving DecidableEq, Repr

structure LoadReport where
  kind : LoadType
  source : String
  value : Nat
  deriving DecidableEq, Repr

/-- The reporting node puts its load of type HOST in its answers. -/
def answerLoad (node : String) (value : Nat) : LoadReport := ⟨.host, node, value⟩

/-- The next hop for a realm routed request: the candidate with the least reported PEER load. -/
def nextHop (reports : List LoadReport) : Option String :=
  ((reports.filter (·.kind == .peer)).mergeSort (fun a b => a.value ≤ b.value)).head?.map
    (·.source)

@[req "REQ-29273-F.2.1-001"]
theorem swx_load_roles : overloadRoles .swx = ⟨.aaaServer, .hss⟩ := rfl

@[req "REQ-29273-F.2.2-001" "REQ-29273-F.2.2-002"]
theorem hss_load_report (n : String) (v : Nat) : (answerLoad n v).kind = .host ∧
    (answerLoad n v).value = v := ⟨rfl, rfl⟩

/-- The next hop is one of the peers that reported a load. -/
@[req "REQ-29273-F.2.3-001"]
theorem next_hop_reported (r : List LoadReport) (s : String) (h : nextHop r = some s) :
    ∃ x ∈ r, x.kind = .peer ∧ x.source = s := by
  unfold nextHop at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hs⟩ := h
  have hm := List.mem_mergeSort.mp (List.mem_of_head? hx)
  rw [List.mem_filter, beq_iff_eq] at hm
  exact ⟨x, hm.1, hm.2, hs⟩

@[req "REQ-29273-F.3.1-001"]
theorem sta_load_roles : overloadRoles .sta = ⟨.access, .aaaServer⟩ := rfl

@[req "REQ-29273-F.3.2-001" "REQ-29273-F.3.2-002"]
theorem sta_server_load (n : String) (v : Nat) : (answerLoad n v).kind = .host := rfl

@[req "REQ-29273-F.3.3-001"]
theorem access_next_hop (r : List LoadReport) (s : String) (h : nextHop r = some s) :
    ∃ x ∈ r, x.kind = .peer ∧ x.source = s := next_hop_reported r s h

@[req "REQ-29273-F.4.1-001"]
theorem s6b_load_roles : overloadRoles .s6b = ⟨.pgw, .aaaServer⟩ := rfl

@[req "REQ-29273-F.4.2-001" "REQ-29273-F.4.2-002"]
theorem s6b_server_load (n : String) (v : Nat) : (answerLoad n v).source = n := rfl

@[req "REQ-29273-F.4.3-001"]
theorem pgw_next_hop (r : List LoadReport) (s : String) (h : nextHop r = some s) :
    ∃ x ∈ r, x.kind = .peer ∧ x.source = s := next_hop_reported r s h

@[req "REQ-29273-F.5.1-001"]
theorem swa_load_roles : overloadRoles .swa = ⟨.access, .aaaServer⟩ := rfl

@[req "REQ-29273-F.6.1-001"]
theorem swm_load_roles : overloadRoles .swm = ⟨.epdg, .aaaServer⟩ := rfl

end FiveGLean.TS29273.Overload
