/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Andsp
import FiveGLean.TS24526.Policy

/-!
# TS 24.526 clauses 4.3 and 5.3: use of the ANDSP

Which WLANSP rule is active, where ANDSP parameters come from, which information a 5G-RG
ignores, and the checks on the N3AN node selection information.

The direction of the WLANSP rule priority is not given by the specification (AMB-2464): it
is the parameter `higher`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Spec

/-! ## WLANSP rules -/

/-- A WLANSP rule with the policy it comes from. -/
structure SourcedRule where
  rule : WlanRule
  /-- From a visited PLMN, or from the non-subscribed SNPN. -/
  visited : Bool

/-- What the validity conditions of a rule are checked against. -/
structure WlanCtx where
  roaming : Bool
  areaMatches : List LocEntry → Bool
  timeMatches : List (List TodField) → Bool

/-- A rule is valid when it has no validity condition or all match. The roaming bit only
counts for a rule of the home network (note 1 of table 5.3.2.1). -/
@[req "REQ-24526-4.3.2.1-001"]
def SourcedRule.valid (x : WlanCtx) (r : SourcedRule) : Bool :=
  (r.visited || r.rule.roaming == x.roaming) &&
  r.rule.validity.all x.areaMatches &&
  r.rule.timeOfDay.all x.timeMatches

/-- The rules considered: visited ones take precedence over home ones when both exist, and
the non-subscribed SNPN's over the subscribed SNPN's or the HPLMN's. -/
@[req "REQ-24526-4.3.2.1-005" "REQ-24526-4.3.2.1-006"]
def precedenceSet (x : WlanCtx) (l : List SourcedRule) : List SourcedRule :=
  if x.roaming && l.any (·.visited) && l.any (!·.visited) then l.filter (·.visited) else l

/-- The best of a list under `higher`, keeping the first of equals. -/
def best (higher : UInt8 → UInt8 → Bool) : List SourcedRule → Option SourcedRule
  | [] => none
  | r :: rest =>
    match best higher rest with
    | none => some r
    | some s => if higher s.rule.priority r.rule.priority then some s else some r

/-- The active rule: a valid rule of highest priority. The result type gives at most one. -/
@[req "REQ-24526-4.3.2.1-002" "REQ-24526-4.3.2.1-003" "REQ-24526-4.3.2.1-004"]
def activeRule (higher : UInt8 → UInt8 → Bool) (x : WlanCtx) (l : List SourcedRule) :
    Option SourcedRule :=
  best higher ((precedenceSet x l).filter (·.valid x))

theorem best_mem (higher : UInt8 → UInt8 → Bool) (l : List SourcedRule) (r : SourcedRule)
    (h : best higher l = some r) : r ∈ l := by
  induction l generalizing r with
  | nil => simp [best] at h
  | cons a t ih =>
    simp only [best] at h
    split at h
    · cases h; simp
    · rename_i s hs
      split at h
      · cases h; exact List.mem_cons_of_mem _ (ih _ hs)
      · cases h; simp

/-- The active rule is valid. -/
theorem activeRule_valid (higher : UInt8 → UInt8 → Bool) (x : WlanCtx) (l : List SourcedRule)
    (r : SourcedRule) (h : activeRule higher x l = some r) : r.valid x = true :=
  (List.mem_filter.mp (best_mem _ _ _ h)).2

/-- When roaming with both kinds of rules, the active rule is a visited one. -/
theorem activeRule_visited (higher : UInt8 → UInt8 → Bool) (x : WlanCtx) (l : List SourcedRule)
    (r : SourcedRule) (h : activeRule higher x l = some r) (hr : x.roaming = true)
    (hv : l.any (·.visited) = true) (hh : l.any (!·.visited) = true) : r.visited = true := by
  have m := (List.mem_filter.mp (best_mem _ _ _ h)).1
  simp only [precedenceSet, hr, hv, hh, Bool.and_self, ite_true] at m
  exact (List.mem_filter.mp m).2

/-- Home operator only entries carry neither a preferred SSID list nor a roaming partner
list (notes 4 and 5). -/
def Criteria.valid (c : Criteria) : Bool :=
  !c.homeOnly || c.sets.all fun s => s.typ != 1 && s.typ != 2

/-! ## Provisioning -/

/-- A 5G-RG or W-AGF acting for an FN-RG ignores ANDSP information, the WLAN selection
policy included. -/
@[req "REQ-24526-4.3.1-001" "REQ-24526-4.3.2.2-001"]
def andspFor (k : Kind) (received : List AndspInfo) : List AndspInfo :=
  if k == .ue then received else []

/-- ANDSP parameters in decreasing precedence: from the UE policy delivery service, from the
USIM, pre-configured in the ME. -/
@[req "REQ-24526-4.3.4-001" "REQ-24526-4.3.4-002" "REQ-24526-4.3.4-003"
  "REQ-24526-4.3.4-004"]
def andspParameter {α : Type} (delivered usim me : Option α) : Option α :=
  delivered.or (usim.or me)

/-- Signalled ANDSPs per network. -/
abbrev AndspStore := List (StoreKey × List AndspInfo)

/-- Adding or modifying the ANDSP of the HPLMN, a VPLMN or a subscribed SNPN. -/
@[req "REQ-24526-4.3.1A-001" "REQ-24526-4.3.1A-002"]
def AndspStore.put (s : AndspStore) (k : StoreKey) (v : List AndspInfo) : AndspStore :=
  (k, v) :: s.filter fun e => e.1 != k

/-- In a non-subscribed SNPN with PLMN credentials, the HPLMN's signalled ANDSP is the one
received outside SNPN access mode. -/
@[req "REQ-24526-4.3.1A-003"]
def composeHplmnAndsp (outsideSnpn : List AndspInfo) : List AndspInfo := outsideSnpn

/-! ## N3AN node selection information (clause 5.3.3.2) -/

/-- The PLMN field of "any_PLMN". -/
@[req "REQ-24526-5.3.3.2-001"]
def anyPlmn : Bytes := [0, 0, 0]

/-- The priority of an entry counts only for another PLMN than the HPLMN. -/
@[req "REQ-24526-5.3.3.2-005"]
def priorityOf (hplmn : Bytes) (e : SelectionEntry) : Option Nat :=
  if e.plmn == hplmn || e.plmn == anyPlmn then none else some e.priority.val

/-- Selection information from the HPLMN needs an entry for the HPLMN and one for
"any_PLMN"; otherwise it is syntactically incorrect. From a VPLMN it is empty. -/
def selectionCorrect (fromHplmn : Bool) (hplmn : Bytes) (l : List SelectionEntry) : Bool :=
  if fromHplmn then l.any (·.plmn == hplmn) && l.any (·.plmn == anyPlmn) else l.isEmpty

theorem priority_ignored_any (hplmn : Bytes) (e : SelectionEntry) (h : e.plmn = anyPlmn) :
    priorityOf hplmn e = none := by
  simp [priorityOf, h]

end FiveGLean.TS24526
