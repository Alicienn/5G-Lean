/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 4.3.3.3 and 6.1.1.4: policy decisions based on spending limits

The CHF keeps policy counters; the PCF subscribes to their status, holds current and pending
statuses, and keeps them in the UDR when the policy association ends.
-/

namespace FiveGLean.TS23503.Spending

open FiveGLean.Spec

/-- A pending status of a policy counter and the time at which it applies. -/
structure Pending where
  at_ : Nat
  status : String
  deriving DecidableEq, Repr

/-- A policy counter as the PCF holds it. -/
structure Counter where
  id : String
  current : String
  pending : List Pending := []
  deriving DecidableEq, Repr

/-- The status in force at time `now`: the latest pending status whose time is reached,
else the current one. A pending status becomes current on its own at its time. -/
@[req "REQ-23503-6.1.1.4-010"]
def Counter.statusAt (c : Counter) (now : Nat) : String :=
  match (c.pending.filter (·.at_ ≤ now)).getLast? with
  | some p => p.status
  | none => c.current

/-- A report of the CHF: the current status and optionally pending ones. -/
structure CounterReport where
  id : String
  status : String
  pending : Option (List Pending) := none
  deriving DecidableEq, Repr

/-- The PCF applies the reported current status at once, and new pending statuses replace
those received before. -/
@[req "REQ-23503-6.1.1.4-009" "REQ-23503-6.1.1.4-011"]
def applyReport (c : Counter) (r : CounterReport) : Counter :=
  if c.id == r.id then
    { c with current := r.status, pending := r.pending.getD c.pending }
  else c

theorem applyReport_current {c : Counter} {r : CounterReport} (h : c.id = r.id)
    (hp : r.pending = some []) (now : Nat) : (applyReport c r).statusAt now = r.status := by
  simp [applyReport, h, hp, Counter.statusAt]

theorem applyReport_overwrites {c : Counter} {r : CounterReport} {l} (h : c.id = r.id)
    (hp : r.pending = some l) : (applyReport c r).pending = l := by
  simp [applyReport, h, hp]

theorem statusAt_before (c : Counter) (now : Nat) (h : ∀ p ∈ c.pending, now < p.at_) :
    c.statusAt now = c.current := by
  have : c.pending.filter (·.at_ ≤ now) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simpa using h p hp
  simp [Counter.statusAt, this]

/-- The CHF keeps the counters of a subscription and may provide pending statuses with the
times they have to be applied. -/
@[req "REQ-23503-4.3.3.3-002" "REQ-23503-6.1.1.4-008"]
structure Chf where
  counters : List CounterReport
  /-- Counters for which the PCF subscribed to reports. -/
  subscribed : List String := []
  deriving Repr

/-- The retrieval procedures of the Nchf_SpendingLimitControl service. -/
inductive Retrieval where
  | initial (ids : List String)
  | intermediate (ids : List String)
  | finalRetrieval
  deriving DecidableEq, Repr

/-- The PCF retrieves status with the Initial or Intermediate Spending Limit Report
Retrieval procedure, which subscribes to the listed counters; the Intermediate one cancels
the others listed before, the Final one cancels all. -/
@[req "REQ-23503-6.1.1.4-007" "REQ-23503-6.1.1.4-012" "REQ-23503-6.1.1.4-014"]
def Chf.retrieve (f : Chf) : Retrieval → Chf × List CounterReport
  | .initial ids => ({ f with subscribed := ids }, f.counters.filter (ids.contains ·.id))
  | .intermediate ids => ({ f with subscribed := ids }, f.counters.filter (ids.contains ·.id))
  | .finalRetrieval => ({ f with subscribed := [] }, [])

theorem final_cancels_all (f : Chf) : (f.retrieve .finalRetrieval).1.subscribed = [] := rfl

theorem intermediate_cancels_others (f : Chf) (ids : List String) (i : String) (h : i ∉ ids) :
    i ∉ (f.retrieve (.intermediate ids)).1.subscribed := by
  simpa [Chf.retrieve] using h

/-- The PCF asks the CHF about the subscriber's spending by subscribing to spending limit
reports, and the CHF makes the information available in those reports. -/
@[req "REQ-23503-4.3.3.3-003" "REQ-23503-4.3.3.3-004"]
def requestSpending (f : Chf) (ids : List String) : Chf × List CounterReport :=
  f.retrieve (.initial ids)

theorem requestSpending_reports_subscribed (f : Chf) (ids : List String) :
    ∀ r ∈ (requestSpending f ids).2, r.id ∈ (requestSpending f ids).1.subscribed := by
  intro r hr
  simp only [requestSpending, Chf.retrieve, List.mem_filter, List.contains_iff_mem] at hr ⊢
  exact hr.2

/-- When reporting is enabled for a counter, the CHF notifies the PCF of changes of status,
with pending statuses and their activation times. -/
@[req "REQ-23503-6.1.1.4-013"]
def Chf.change (f : Chf) (r : CounterReport) : Chf × Option CounterReport :=
  ({ f with counters := r :: f.counters.filter (·.id != r.id) },
    if f.subscribed.contains r.id then some r else none)

theorem change_notifies_iff (f : Chf) (r : CounterReport) :
    (f.change r).2.isSome = f.subscribed.contains r.id := by
  unfold Chf.change
  split <;> simp_all

/-- When the CHF reports that the subscriber was removed, the PCF removes all counters. -/
@[req "REQ-23503-6.1.1.4-015"]
def onSubscriberRemoval (_cs : List Counter) : List Counter := []

/-- Policy decisions enforced from the counter statuses: an operator table from a counter
and its status to a restriction of the session. -/
@[req "REQ-23503-4.3.3.3-001"]
def restrictions (table : List ((String × String) × String)) (now : Nat) (cs : List Counter) :
    List String :=
  cs.filterMap fun c => table.lookup (c.id, c.statusAt now)

#guard restrictions [(("daily", "reached"), "throttle")] 10
  [{ id := "daily", current := "ok", pending := [⟨5, "reached"⟩] }] == ["throttle"]
#guard restrictions [(("daily", "reached"), "throttle")] 1
  [{ id := "daily", current := "ok", pending := [⟨5, "reached"⟩] }] == []

/-- Where the PCF keeps the identifiers of the counters relevant for a decision. -/
@[req "REQ-23503-6.1.1.4-006"]
inductive CounterIdStore where
  | pcf | udr
  deriving DecidableEq, Repr

/-- When the operator wants a counter to be available before the CHF is asked, the PCF stores
it in the UDR when the policy association ends. -/
@[req "REQ-23503-6.1.1.4-016"]
def storeAtTermination (keep : Counter → Bool) (udr held : List Counter) : List Counter :=
  held.filter keep ++ udr.filter fun c => !(held.filter keep).any (·.id == c.id)

theorem storeAtTermination_keeps (k : Counter → Bool) (u h : List Counter) :
    ∀ c ∈ h, k c = true → c ∈ storeAtTermination k u h := by
  intro c hc hk
  unfold storeAtTermination
  exact List.mem_append_left _ (List.mem_filter.2 ⟨hc, hk⟩)

/-! ## Selecting the same CHF -/

/-- The information about a selected CHF. -/
structure ChfInfo where
  address : String
  instanceId : Option String := none
  setId : Option String := none
  deriving DecidableEq, Repr

/-- The PCF gives the selected CHF to the SMF, or to the AMF for the PCF of the UE, only when
the home operator policy asks for the same CHF; otherwise the consumer selects one. -/
@[req "REQ-23503-6.1.1.4-001" "REQ-23503-6.1.1.4-002" "REQ-23503-6.1.1.4-005"]
def chfToConsumer (sameChfPolicy : Bool) (selected : ChfInfo) : Option ChfInfo :=
  if sameChfPolicy then some selected else none

/-- With the policy the consumer uses the PCF's choice, else its own selection. -/
def consumerChf (fromPcf : Option ChfInfo) (ownSelection : ChfInfo) : ChfInfo :=
  fromPcf.getD ownSelection

theorem same_chf_iff (p : Bool) (s o : ChfInfo) (h : o ≠ s) :
    consumerChf (chfToConsumer p s) o = s ↔ p = true := by
  cases p <;> simp [chfToConsumer, consumerChf, h]

/-- How the CHF information travels between the PCF for the UE and the AMF. -/
inductive ChfCarrier where
  | amPolicyInformation | uePolicySupplementary
  deriving DecidableEq, Repr

/-- Non roaming: in the access and mobility policy information or the UE policy
supplementary information; roaming: in the supplementary information, via the V-PCF. -/
@[req "REQ-23503-6.1.1.4-003" "REQ-23503-6.1.1.4-004"]
def carriers (roaming : Bool) : List ChfCarrier :=
  if roaming then [.uePolicySupplementary]
  else [.amPolicyInformation, .uePolicySupplementary]

theorem roaming_uses_supplementary : carriers true = [.uePolicySupplementary] := rfl

end FiveGLean.TS23503.Spending
