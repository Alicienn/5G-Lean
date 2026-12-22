/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.3.6, 6.1.3.7 and 6.1.3.9: policy control of service data flows

The authorized QoS of a service data flow and of the PDU Session, the conflict handling
between services, and the traffic mapping information signalled to the UE.
-/

namespace FiveGLean.TS23503.Control

open FiveGLean.Spec

/-- The resource type of a 5QI. -/
inductive ResourceType where
  | gbr | delayCriticalGbr | nonGbr
  deriving DecidableEq, Repr

/-- Whether the 5QI is of a guaranteed bit rate type. -/
def ResourceType.isGbr : ResourceType → Bool
  | .nonGbr => false
  | _ => true

/-- A service data flow and a PDU Session are of IP, Ethernet or unstructured type. -/
@[req "REQ-23503-6.1.3.6-001" "REQ-23503-6.1.3.6-002"]
inductive SessionKind where
  | ip | ethernet | unstructured
  deriving DecidableEq, Repr

/-- Unstructured sessions have no service data flow filters. -/
def SessionKind.hasSdf : SessionKind → Bool
  | .unstructured => false
  | _ => true

/-- The authorized QoS of a service data flow template. -/
@[req "REQ-23503-6.1.3.6-004"]
structure FlowQos where
  fiveQi : Nat
  resourceType : ResourceType
  arp : Nat
  priorityLevel : Option Nat := none
  mbr : Option (Nat × Nat) := none
  gbr : Option (Nat × Nat) := none
  notificationControl : Bool := false
  reflective : Bool := false
  deriving DecidableEq, Repr

/-- A GBR or delay critical GBR 5QI has MBR and GBR, and may have QoS notification control;
a non-GBR 5QI may have MBR and reflective QoS control, but neither GBR nor notification
control. -/
@[req "REQ-23503-6.1.3.6-005" "REQ-23503-6.1.3.6-006"]
def FlowQos.valid (q : FlowQos) : Bool :=
  if q.resourceType.isGbr then q.mbr.isSome && q.gbr.isSome && !q.reflective
  else q.gbr.isNone && !q.notificationControl

theorem valid_gbr (q : FlowQos) (h : q.valid = true) (hg : q.resourceType.isGbr = true) :
    q.mbr.isSome = true ∧ q.gbr.isSome = true := by
  unfold FlowQos.valid at h
  rw [ite_eq_left hg] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

theorem valid_nonGbr (q : FlowQos) (h : q.valid = true) (hg : q.resourceType = .nonGbr) :
    q.gbr = none ∧ q.notificationControl = false := by
  unfold FlowQos.valid at h
  rw [hg] at h
  simp only [ResourceType.isGbr, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
  exact ⟨by simpa using h.1, by simpa using h.2⟩

/-- The information of the PDU Session: authorized Session-AMBR, default 5QI and ARP, and
priority level. -/
@[req "REQ-23503-6.1.3.6-007"]
structure SessionQos where
  sessionAmbr : Nat × Nat
  default5qi : Nat
  defaultArp : Nat
  priorityLevel : Option Nat := none
  deriving DecidableEq, Repr

/-- The constraints of the visited network in home routed roaming. -/
structure Constraints where
  maxAmbr : Nat × Nat
  allowed5qi : List Nat
  highestArp : Nat
  deriving DecidableEq, Repr

/-- The H-SMF gives the constraints of the VPLMN to the H-PCF, which respects them when it
sets the subsequent default QoS and Session-AMBR. -/
@[req "REQ-23503-6.1.3.6-008" "REQ-23503-6.1.3.6-009"]
def constrain (c : Option Constraints) (fallback5qi : Nat) (q : SessionQos) : SessionQos :=
  match c with
  | none => q
  | some c =>
    { q with sessionAmbr := (min q.sessionAmbr.1 c.maxAmbr.1, min q.sessionAmbr.2 c.maxAmbr.2),
             default5qi := if c.allowed5qi.contains q.default5qi then q.default5qi
                           else fallback5qi,
             defaultArp := max q.defaultArp c.highestArp }

theorem constrain_within (c : Constraints) (f : Nat) (q : SessionQos) :
    (constrain (some c) f q).sessionAmbr.1 ≤ c.maxAmbr.1 ∧
      (constrain (some c) f q).sessionAmbr.2 ≤ c.maxAmbr.2 ∧
      c.highestArp ≤ (constrain (some c) f q).defaultArp := by
  simp only [constrain]
  exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.le_max_right _ _⟩

/-- The PCF may also activate a predefined rule holding the authorized QoS. For certain
events the AF may instruct the PCF to act on the service information it already has. -/
@[req "REQ-23503-6.1.3.6-003" "REQ-23503-6.1.3.6-010"]
inductive AfInstruction where
  | actOnCurrentInformation | waitForNewInformation
  deriving DecidableEq, Repr

/-- The flow description given by the UE and AF, with the type of service or traffic class
value the application sets. -/
@[req "REQ-23503-6.1.3.6-011" "REQ-23503-6.1.3.6-012"]
structure FlowDescription where
  source : Option (String × Nat) := none
  destination : Option (String × Nat) := none
  protocol : Option Nat := none
  tos : Option Nat := none
  deriving DecidableEq, Repr

/-- The more of the description is given, the more the filters that may be generated say. -/
def FlowDescription.complete (d : FlowDescription) : Bool :=
  d.source.isSome && d.destination.isSome && d.protocol.isSome

/-- The AF application identifier: an AF identifier, an external application identifier or
an application identifier. -/
@[req "REQ-23503-6.1.3.6-013"]
inductive AfAppId where
  | afId (s : String) | externalAppId (s : String) | appId (s : String)
  deriving DecidableEq, Repr

/-- The NEF maps an external identifier, others are used as they are. -/
def resolveAppId (nefMap : String → Option String) : AfAppId → Option String
  | .externalAppId e => nefMap e
  | .afId s => some s
  | .appId s => some s

/-- A policy decision may take into account an NR satellite access or satellite backhaul,
with delay requirements of the AF. -/
@[req "REQ-23503-6.1.3.6-014"]
def delayBudgetAllows (satellite : Bool) (afMaxDelayMs satelliteDelayMs : Nat) : Bool :=
  !satellite || satelliteDelayMs ≤ afMaxDelayMs

/-- With dynamic satellite backhaul the PCF may use QoS monitoring of packet delay, and
decide from the reported delay together with the other criteria. -/
@[req "REQ-23503-6.1.3.6-015" "REQ-23503-6.1.3.6-016"]
def monitorsDelay (dynamicSatellite localPolicy : Bool) : Bool := dynamicSatellite && localPolicy

/-! ## Conflict handling (6.1.3.7) -/

/-- An authorized service with the pre-emption priority of its rule and its bit rate. -/
structure Service where
  id : Nat
  priority : Nat
  rate : Nat
  deriving DecidableEq, Repr

/-- When authorizing a new service exceeds the limit, the PCF may deactivate rules of lower
pre-emption priority (a smaller number is a higher priority) until the new one fits, and
otherwise rejects the service information. -/
@[req "REQ-23503-6.1.3.7-001" "REQ-23503-6.1.3.7-002"]
def admit (limit : Nat) (active : List Service) (new : Service) : Option (List Service) :=
  let keep := active.filter fun s => s.priority ≤ new.priority
  let used := (keep.map (·.rate)).sum
  if (active.map (·.rate)).sum + new.rate ≤ limit then some (new :: active)
  else if used + new.rate ≤ limit then some (new :: keep)
  else none

theorem admit_within {l a n r} (h : admit l a n = some r) : (r.map (·.rate)).sum ≤ l := by
  simp only [admit] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [List.map_cons, List.sum_cons]
    omega
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.sum_cons]
      omega
    · cases h

theorem admit_keeps_higher {l a n r} (h : admit l a n = some r) :
    ∀ s ∈ a, s.priority ≤ n.priority → s ∈ r := by
  intro s hs hp
  simp only [admit] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact List.mem_cons_of_mem _ hs
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hs, by simpa using hp⟩)
    · cases h

/-! ## Packet filters provided to the UE (6.1.3.9) -/

/-- A packet filter of a rule bound to a QoS flow. -/
structure MappedFilter where
  filter : Nat
  qfi : Nat
  beyondSignalling : Bool := false
  restrictsOnly : Bool := false
  signalExplicitly : Bool := false
  deriving DecidableEq, Repr

/-- The traffic mapping information signalled to the UE: the binding of the filters that can
be signalled, and any filter the PCF requires to be signalled explicitly. A rule may allow
less than what is signalled. -/
@[req "REQ-23503-6.1.3.9-001" "REQ-23503-6.1.3.9-002" "REQ-23503-6.1.3.9-003"]
def signalled (fs : List MappedFilter) : List (Nat × Nat) :=
  (fs.filter fun f => !f.beyondSignalling || f.signalExplicitly).map fun f => (f.filter, f.qfi)

theorem signalled_reflects_binding (fs : List MappedFilter) :
    ∀ p ∈ signalled fs, ∃ f ∈ fs, f.filter = p.1 ∧ f.qfi = p.2 := by
  intro p hp
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
  exact ⟨f, (List.mem_filter.1 hf).1, rfl, rfl⟩

theorem signalled_explicit (fs : List MappedFilter) (f : MappedFilter) (h : f ∈ fs)
    (he : f.signalExplicitly = true) : (f.filter, f.qfi) ∈ signalled fs :=
  List.mem_map.2 ⟨f, List.mem_filter.2 ⟨h, by simp [he]⟩, rfl⟩

end FiveGLean.TS23503.Control
