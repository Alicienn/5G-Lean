/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# Semantics of F1AP information elements (TS 38.473 clause 9.3)

The presence conditions of clause 9 are rule tables (`Rules/Ies.lean`). This module gives the
meaning of the values that carry behaviour: allocation and retention priority and
pre-emption, the lower layer presence status, capacity values and the values that are logical
errors.
-/

namespace FiveGLean.TS38473.Values

/-! ## Allocation and retention priority (9.3.1.20 and 9.3.1.48) -/

/-- Pre-emption Capability: may the bearer take resources from others. -/
inductive PreemptCapability where
  | shallNotTrigger
  | mayTrigger
  deriving DecidableEq, Repr, Inhabited

/-- Pre-emption Vulnerability: may resources be taken from the bearer. -/
inductive PreemptVulnerability where
  | notPreemptable
  | preemptable
  deriving DecidableEq, Repr, Inhabited

/-- Allocation and retention priority: 1 to 14 are priorities (1 highest), 15 is "no
priority" and 0 is a logical error. -/
structure Arp where
  level : Nat
  capability : PreemptCapability
  vulnerability : PreemptVulnerability
  deriving DecidableEq, Repr, Inhabited

/-- A priority level of 0 is a logical error. -/
@[req "REQ-38473-9.3.1.20-001" "REQ-38473-9.3.1.20-002"]
def arpLogicalError (a : Arp) : Bool := a.level == 0

/-- Whether an E-RAB `new` may pre-empt an E-RAB `old`: it must be allowed to, `old` must
be vulnerable, and `new` must have the higher priority (the smaller level). -/
@[req "REQ-38473-9.3.1.20-003" "REQ-38473-9.3.1.20-004" "REQ-38473-9.3.1.20-005"]
def erabMayPreempt (new old : Arp) : Bool :=
  new.capability == .mayTrigger && old.vulnerability == .preemptable &&
    new.level < old.level

/-- The same decision for QoS flows. -/
@[req "REQ-38473-9.3.1.48-001" "REQ-38473-9.3.1.48-002" "REQ-38473-9.3.1.48-003"]
def qosFlowMayPreempt (new old : Arp) : Bool := erabMayPreempt new old

theorem not_preempting_capability (new old : Arp) (h : new.capability = .shallNotTrigger) :
    erabMayPreempt new old = false := by
  simp [erabMayPreempt, h]

theorem not_preemptable_kept (new old : Arp) (h : old.vulnerability = .notPreemptable) :
    erabMayPreempt new old = false := by
  simp [erabMayPreempt, h]

/-- Pre-emption is never mutual. -/
theorem preempt_asymm (a b : Arp) (h : erabMayPreempt a b = true) :
    erabMayPreempt b a = false := by
  simp only [erabMayPreempt, Bool.and_eq_true, decide_eq_true_eq] at h
  have hl : ¬ b.level < a.level := by omega
  simp [erabMayPreempt, hl]

/-! ## Trace bit maps (9.3.1.88) -/

/-- Bit `i` of an interfaces-to-trace bit map: `1` is "should be traced", `0` is "should
not be traced". -/
@[req "REQ-38473-9.3.1.88-001" "REQ-38473-9.3.1.88-002"]
def traced (bitmap : Nat) (i : Nat) : Bool := bitmap.testBit i

/-- Where file based trace reports go. -/
inductive TraceTarget where
  | uri (u : String)
  | address (ip : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- The Trace Collection Entity IP Address is ignored when a URI is present. -/
@[req "REQ-38473-9.2.7.3-001" "REQ-38473-9.3.1.88-003"]
def traceTarget (ip : List UInt8) : Option String → TraceTarget
  | some u => .uri u
  | none => .address ip

theorem traceTarget_uri (ip ip' : List UInt8) (u : String) :
    traceTarget ip (some u) = traceTarget ip' (some u) := rfl

/-! ## MBS frequency selection areas (9.3.1.10) -/

/-- The Supported MBS FSA ID List of a cell: all the areas associated with its NR CGI. -/
@[req "REQ-38473-9.3.1.10-004"]
def supportedFsaList (associations : List (Nat × Nat)) (cgi : Nat) : List Nat :=
  (associations.filter (·.1 == cgi)).map (·.2)

theorem mem_supportedFsaList (a : List (Nat × Nat)) (cgi fsa : Nat) :
    fsa ∈ supportedFsaList a cgi ↔ (cgi, fsa) ∈ a := by
  simp only [supportedFsaList, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c, f⟩, ⟨h, hc⟩, hf⟩
    have h1 : c = cgi := by simpa using hc
    have h2 : f = fsa := hf
    subst h1 h2
    exact h
  · intro h
    exact ⟨(cgi, fsa), ⟨h, by simp⟩, rfl⟩

/-! ## Lower layer presence status (9.3.1.94) -/

/-- The values of the Lower Layer Presence Status Change IE. -/
inductive Presence where
  | suspend
  | resume
  deriving DecidableEq, Repr, Inhabited

/-- Whether the lower layers of the UE are suspended. -/
structure Lower where
  suspended : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A change of the presence status. "resume lower layers" is only set after "suspend
lower layers", so it is refused otherwise. -/
@[req "REQ-38473-9.3.1.94-001" "REQ-38473-9.3.1.94-002"]
def change (s : Lower) : Presence → Option Lower
  | .suspend => some ⟨true⟩
  | .resume => if s.suspended then some ⟨false⟩ else none

/-- A resume is only accepted on suspended lower layers, so it follows a suspend. -/
theorem resume_after_suspend (s s' : Lower) (h : change s .resume = some s') :
    s.suspended = true := by
  unfold change at h
  cases hs : s.suspended <;> simp_all

/-! ## Uniqueness and forbidden values -/

/-- The next-hop node value is unique in the whole list. -/
@[req "REQ-38473-9.3.1.114-001"]
def uniqueNextHops (hops : List Nat) : Bool := decide hops.Nodup

/-- Value 0 is a logical error for the receiving gNB-DU. -/
@[req "REQ-38473-9.3.1.118-001" "REQ-38473-9.3.1.119-001"]
def zeroIsLogicalError (v : Nat) : Bool := v == 0

/-! ## Capacity values (9.3.1.132 to 9.3.1.134) -/

/-- A Cell Capacity Class Value, between 1 (minimum) and 100 (maximum), linear in the
capacity of the cell relative to the largest capacity `top`. -/
@[req "REQ-38473-9.3.1.132-001" "REQ-38473-9.3.1.132-002"]
def capacityClass (capacity top : Nat) : Nat :=
  if top = 0 then 1 else max 1 (min 100 (capacity * 100 / top))

theorem capacityClass_range (c t : Nat) : 1 ≤ capacityClass c t ∧ capacityClass c t ≤ 100 := by
  unfold capacityClass
  split <;> omega

/-- The class value does not decrease when the capacity grows. -/
theorem capacityClass_mono {c d t : Nat} (h : c ≤ d) : capacityClass c t ≤ capacityClass d t := by
  unfold capacityClass
  split
  · exact Nat.le_refl _
  · have : c * 100 / t ≤ d * 100 / t := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
    omega

/-- Available capacity on a linear scale: 0 none, 100 the whole cell. The resources of the
existing services (`used`, at least the `reserved` minimum) are taken off first. -/
@[req "REQ-38473-9.3.1.133-001" "REQ-38473-9.3.1.133-002" "REQ-38473-9.3.1.133-003"]
def capacityValue (total used reserved : Nat) : Nat :=
  if total = 0 then 0 else (total - max used reserved) * 100 / total

/-- The capacity value of an SSB area, on the same linear scale. -/
@[req "REQ-38473-9.3.1.133-004" "REQ-38473-9.3.1.133-005"]
def ssbAreaCapacityValue (total used reserved : Nat) : Nat := capacityValue total used reserved

/-- The available capacity of a slice in the downlink, on the same linear scale. -/
@[req "REQ-38473-9.3.1.134-001" "REQ-38473-9.3.1.134-002"]
def sliceCapacityDl (total used reserved : Nat) : Nat := capacityValue total used reserved

/-- The available capacity of a slice in the uplink, on the same linear scale. -/
@[req "REQ-38473-9.3.1.134-003" "REQ-38473-9.3.1.134-004"]
def sliceCapacityUl (total used reserved : Nat) : Nat := capacityValue total used reserved

theorem capacityValue_le (total used reserved : Nat) : capacityValue total used reserved ≤ 100 := by
  unfold capacityValue
  split
  · omega
  · rename_i h
    have : (total - max used reserved) * 100 ≤ total * 100 :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact Nat.div_le_of_le_mul (by omega)

/-- A fully used cell has no available capacity. -/
theorem capacityValue_full (total reserved : Nat) : capacityValue total total reserved = 0 := by
  unfold capacityValue
  split
  · rfl
  · rw [Nat.sub_eq_zero_of_le (Nat.le_max_left _ _)]
    simp

end FiveGLean.TS38473.Values
