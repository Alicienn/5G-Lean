/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Selection

/-!
# TS 24.302 clauses 5.4 and 6.10: routing of IP flows and RAN or ANDSF controlled offload

The precedence of user preferences over the ANDSF rules (5.4), the measurements compared under
ANDSF control (6.10.3), and the PDN connections moved to or from WLAN under RAN control
(6.10.4).
-/

namespace FiveGLean.TS24302.Traffic

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Selection

/-! ## Precedence of user preferences (5.4) -/

/-- The sources of a routing decision for an IP flow, from the UE's point of view. -/
structure Sources (α : Type) where
  userPreference : Option α
  iarpNswo : Option α
  isrp : Option α
  localOperatingEnvironment : Option α
  iarp : Option α

/-- The decision: the user preference, else the ANDSF rules. -/
@[req "REQ-24302-5.4.2.1-001" "REQ-24302-5.4.2.1-004" "REQ-24302-5.4.2.1-005"]
def Sources.decide {α : Type} (s : Sources α) : Option α :=
  s.userPreference.or (s.iarpNswo.or (s.isrp.or (s.localOperatingEnvironment.or s.iarp)))

/-- User preferences override every rule. -/
theorem userPreference_wins {α : Type} (s : Sources α) (a : α) (h : s.userPreference = some a) :
    s.decide = some a := by simp [Sources.decide, h]

/-- A UE may leave out the accesses whose local operating environment does not meet its
criteria, when it has no user preference. -/
@[req "REQ-24302-5.4.2.1-002" "REQ-24302-5.4.2.1-003"]
def candidates (accesses : List String) (meetsCriteria : String → Bool) (userPreference : Bool) :
    List String :=
  if userPreference then accesses else accesses.filter meetsCriteria

theorem candidates_sublist (a : List String) (m : String → Bool) (u : Bool) :
    (candidates a m u).Sublist a := by
  unfold candidates; split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

/-! ## ANDSF control (6.10.3) -/

/-- The RAN assistance parameters kept by the UE. -/
structure Assistance where
  threshold : Nat
  opi : Nat
  deriving DecidableEq, Repr

/-- The traffic routing decision compares the received thresholds with the measurement and the
received OPI with the one provisioned by the ANDSF. -/
@[req "REQ-24302-6.10.3-001" "REQ-24302-6.10.3-002" "REQ-24302-6.10.3-003"]
def assistanceVerdict (a : Assistance) (measurement provisionedOpi : Nat) : Bool × Bool :=
  (decide (a.threshold ≤ measurement), a.opi == provisionedOpi)

/-! ## RAN control (6.10.4) -/

/-- A PDN connection of the UE. -/
structure Pdn where
  id : Nat
  offloadable : Bool
  multiAccess : Bool
  /-- UE-initiated NBIFOM mode is the selected mode. -/
  nbifomUeInitiated : Bool
  onWlan : Bool
  deriving DecidableEq, Repr

/-- Connections the UE may move: not multi-access, or multi-access with UE-initiated NBIFOM. -/
def movable (p : Pdn) : Bool := !p.multiAccess || p.nbifomUeInitiated

/-- The kind of selected WLAN and what UE and network support. -/
structure WlanAccess where
  trusted : Bool
  ueAndNetworkMcm : Bool
  ueUntrustedAccess : Bool
  deriving DecidableEq, Repr

/-- Connections handed over to WLAN on a move-traffic-to-WLAN indication: all offloadable
movable ones over a trusted WLAN with MCM or over untrusted WLAN, otherwise at most one. -/
@[req "REQ-24302-6.10.4-003" "REQ-24302-6.10.4-004" "REQ-24302-6.10.4-005" "REQ-24302-6.10.4-006"]
def toWlan (w : WlanAccess) (pdns : List Pdn) : List Pdn :=
  let el := pdns.filter fun p => !p.onWlan && p.offloadable && movable p
  if (w.trusted && w.ueAndNetworkMcm) || (!w.trusted && w.ueUntrustedAccess) then el
  else el.take 1

/-- Every connection handed over is offloadable and movable. -/
@[req "REQ-24302-6.10.4-007" "REQ-24302-6.10.4-008" "REQ-24302-6.10.4-010" "REQ-24302-6.10.4-011"]
theorem toWlan_eligible (w : WlanAccess) (pdns : List Pdn) (p : Pdn) (h : p ∈ toWlan w pdns) :
    p.offloadable = true ∧ (p.multiAccess = true → p.nbifomUeInitiated = true) := by
  have h' : p ∈ pdns.filter fun p => !p.onWlan && p.offloadable && movable p := by
    unfold toWlan at h
    dsimp only at h
    split at h
    · exact h
    · exact List.mem_of_mem_take h
  simp [movable, List.mem_filter] at h'
  refine ⟨h'.2.1.2, fun hm => ?_⟩
  simpa [hm] using h'.2.2

/-- With MCM, or over untrusted WLAN, all of them are handed over. -/
@[req "REQ-24302-6.10.4-009"]
theorem toWlan_all_untrusted (w : WlanAccess) (pdns : List Pdn) (ht : w.trusted = false)
    (hu : w.ueUntrustedAccess = true) :
    toWlan w pdns = pdns.filter fun p => !p.onWlan && p.offloadable && movable p := by
  simp [toWlan, ht, hu]

/-- Without MCM over a trusted WLAN at most one connection moves. -/
theorem toWlan_single (w : WlanAccess) (pdns : List Pdn) (ht : w.trusted = true)
    (hm : w.ueAndNetworkMcm = false) : (toWlan w pdns).length ≤ 1 := by
  simp [toWlan, ht, hm, List.length_take]; omega

/-- Steps before the handover: the selected WLAN and NAI are determined and the UE
authenticates if it has not done so. -/
inductive RanStep where
  | selectWlanAndNai | authenticate | handover
  deriving DecidableEq, Repr

@[req "REQ-24302-6.10.4-001" "REQ-24302-6.10.4-002" "REQ-24302-5.3.2-005"]
def ranSteps (authenticated : Bool) : List RanStep :=
  .selectWlanAndNai :: (if authenticated then [.handover] else [.authenticate, .handover])

/-- Connections handed back on a move-traffic-from-WLAN indication: those on WLAN that are
movable, unless user preferences are present. -/
@[req "REQ-24302-6.10.4-013" "REQ-24302-6.10.4-014" "REQ-24302-6.10.4-015"]
def fromWlan (userPreferences : Bool) (pdns : List Pdn) : List Pdn :=
  if userPreferences then [] else pdns.filter fun p => p.onWlan && movable p

theorem fromWlan_prefs (pdns : List Pdn) : fromWlan true pdns = [] := rfl

theorem fromWlan_onWlan (u : Bool) (pdns : List Pdn) (p : Pdn) (h : p ∈ fromWlan u pdns) :
    p.onWlan = true := by
  unfold fromWlan at h
  split at h
  · simp at h
  · simp [List.mem_filter] at h; exact h.2.1

end FiveGLean.TS24302.Traffic
