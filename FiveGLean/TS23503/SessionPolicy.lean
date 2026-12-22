/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clause 6.4: PDU Session related policy information

The policy information of the PDU Session that the PCF gives the SMF: revalidation, the
subsequent Session-AMBR and default 5QI/ARP with their time conditions, usage monitoring
keys and the attributes of the first interaction. The usage thresholds are in
`FiveGLean.TS23503.Usage`.
-/

namespace FiveGLean.TS23503.SessionPolicy

open FiveGLean.Spec

/-- The attributes given at the first interaction only. -/
@[req "REQ-23503-6.4-011" "REQ-23503-6.4-012" "REQ-23503-6.4-013"]
structure Initial where
  chfAddresses : Option (String × String) := none
  chfGroupId : Option String := none
  defaultChargingMethod : Option String := none
  deriving DecidableEq, Repr

/-- The values that apply from a time condition on. -/
structure Subsequent where
  time : Nat
  sessionAmbr : Option (Nat × Nat) := none
  default5qi : Option (Nat × Nat) := none
  priorityLevel : Option Nat := none
  deriving DecidableEq, Repr

/-- The policy of a session: re-request events, revalidation limit, the authorized values
and the subsequent ones. It may come with PCC rules or alone. -/
@[req "REQ-23503-6.4-001" "REQ-23503-6.4-002" "REQ-23503-6.4-003" "REQ-23503-6.4-016"]
structure Policy where
  revalidationEvents : List String := []
  revalidationLimit : Option Nat := none
  sessionAmbr : Option (Nat × Nat) := none
  default5qi : Option (Nat × Nat) := none
  priorityLevel : Option Nat := none
  subsequent : List Subsequent := []
  defaultChargingMethod : Option String := none
  deriving DecidableEq, Repr

/-- The default charging method applies to every rule that omits it, predefined ones
included. -/
@[req "REQ-23503-6.4-014"]
def chargingMethod (rule : Option String) (p : Policy) : Option String :=
  rule.or p.defaultChargingMethod

/-- At most four instances with different time conditions, each with the values that apply
from then; the standardized priority level is overridden only when a different value is
needed. -/
@[req "REQ-23503-6.4-019" "REQ-23503-6.4-020"]
def Policy.validSubsequent (p : Policy) : Bool :=
  decide (p.subsequent.length ≤ 4) && (p.subsequent.map (·.time)).eraseDups.length ==
    p.subsequent.length

/-- Any interaction may give the authorized values. An instruction to discard, or a new one
for subsequent values, discards those received before. -/
@[req "REQ-23503-6.4-015" "REQ-23503-6.4-017" "REQ-23503-6.4-018" "REQ-23503-6.4-021"]
def update (old new : Policy) (discard : Bool) : Policy :=
  { old with
    sessionAmbr := new.sessionAmbr.or old.sessionAmbr,
    default5qi := new.default5qi.or old.default5qi,
    priorityLevel := new.priorityLevel.or old.priorityLevel,
    subsequent := if discard || !new.subsequent.isEmpty then new.subsequent else old.subsequent }

theorem update_replaces_subsequent (old new : Policy) (d : Bool) (h : new.subsequent ≠ []) :
    (update old new d).subsequent = new.subsequent := by
  cases hn : new.subsequent with
  | nil => exact absurd hn h
  | cons x xs => simp [update, hn]

theorem update_discard (old new : Policy) : (update old new true).subsequent = new.subsequent := by
  simp [update]

/-- The subsequent values that apply at a time: those of the latest time condition reached. -/
@[req "REQ-23503-6.4-004" "REQ-23503-6.4-022"]
def applicable (p : Policy) (now : Nat) : Option Subsequent :=
  (p.subsequent.filter (·.time ≤ now)).foldl (fun best s =>
    match best with
    | none => some s
    | some b => if b.time ≤ s.time then some s else some b) none

theorem applicable_reached (l : List Subsequent) (init : Option Subsequent) (now : Nat)
    (hl : ∀ s ∈ l, s.time ≤ now) (hi : ∀ s, init = some s → s.time ≤ now) :
    ∀ s, l.foldl (fun best s =>
      match best with
      | none => some s
      | some b => if b.time ≤ s.time then some s else some b) init = some s → s.time ≤ now := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    refine ih _ (fun s hs => hl s (List.mem_cons_of_mem _ hs)) (fun s hs => ?_)
    have hx := hl x List.mem_cons_self
    cases hc : init with
    | none =>
      simp only [hc, Option.some.injEq] at hs
      rw [← hs]; exact hx
    | some b =>
      simp only [hc] at hs
      split at hs <;> simp only [Option.some.injEq] at hs <;> rw [← hs]
      · exact hx
      · exact hi b hc

theorem applicable_time (p : Policy) (now : Nat) (s : Subsequent)
    (h : applicable p now = some s) : s.time ≤ now :=
  applicable_reached _ none now
    (fun x hx => by simpa using (List.mem_filter.1 hx).2) (fun _ h => by cases h) s h

/-- The monitoring keys: operator configurable and shareable between rules; a key may also
stand for the PDU Session level, or for the access of a MA PDU Session. -/
@[req "REQ-23503-6.4-005" "REQ-23503-6.4-006" "REQ-23503-6.4-023" "REQ-23503-6.4-024"]
inductive MonitoringLevel where
  | session | threeGppAccess | nonThreeGppAccess | ruleKey (key : Nat)
  deriving DecidableEq, Repr

/-- The usage threshold of a monitoring key and its change at the monitoring time. -/
@[req "REQ-23503-6.4-025" "REQ-23503-6.4-026" "REQ-23503-6.4-027" "REQ-23503-6.4-028"]
structure UsageControl where
  level : MonitoringLevel
  volume : Option Nat := none
  time : Option Nat := none
  monitoringTime : Option Nat := none
  subsequentVolume : Option Nat := none
  subsequentTime : Option Nat := none
  inactivityDetection : Option Nat := none
  deriving DecidableEq, Repr

/-- The thresholds in force at a time: after the monitoring time the subsequent ones, where
given, measured from then. -/
@[req "REQ-23503-6.4-007" "REQ-23503-6.4-008" "REQ-23503-6.4-009" "REQ-23503-6.4-010"]
def thresholdsAt (u : UsageControl) (now : Nat) : Option Nat × Option Nat :=
  if u.monitoringTime.any (· ≤ now) then
    (u.subsequentVolume.or u.volume, u.subsequentTime.or u.time)
  else (u.volume, u.time)

/-- Before the monitoring time the first thresholds apply. -/
@[req "REQ-23503-6.4-029" "REQ-23503-6.4-030" "REQ-23503-6.4-031"]
theorem thresholds_before (u : UsageControl) (now t : Nat) (h : u.monitoringTime = some t)
    (hb : now < t) : thresholdsAt u now = (u.volume, u.time) := by
  have : ¬ t ≤ now := by omega
  simp [thresholdsAt, h, this]

/-- When HR-SBO is authorized, the H-SMF generates the VPLMN specific offloading
information for the V-SMF, which may use it for the V-EASDF and local user planes. -/
@[req "REQ-23503-6.4-032" "REQ-23503-6.4-033"]
def offloadingInfo (hrSbo : Bool) (policy : Option String) : Option String :=
  if hrSbo then policy else none

end FiveGLean.TS23503.SessionPolicy
