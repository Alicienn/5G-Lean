/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Selection
import FiveGLean.TS23122.SnpnData

/-!
# TS 23.122 clauses 4.9.3.1 to 4.9.4: SNPN selection

The automatic and manual selection of an SNPN, for normal services, for
localized services and for onboarding, the user reselection and the cases where
there is effectively no selected SNPN.

The order of clause 4.9.3.1.1 is modelled by `autoOrder`; the SNPNs broadcast are
`SnpnCell`s. A forbidden SNPN is never in it (except for emergency services,
which do not use this procedure).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (SnpnId Gin)

/-- What a cell broadcasts for one SNPN. -/
structure SnpnCell where
  snpn : SnpnId
  /-- Access using credentials from a credentials holder is supported. -/
  holderSupported : Bool := false
  gins : List Gin := []
  /-- Registration attempts from MSs not configured to select it are allowed. -/
  openRegistration : Bool := false
  onboardingAllowed : Bool := false
  matchesOnboardingInfo : Bool := true
  readableName : Option String := none
  deriving Repr

/-- The inputs of an automatic selection with one selected entry or PLMN
subscription (`key`). -/
structure SnpnContext where
  subscription : Subscription
  key : Nat := 0
  /-- Every configured entry or PLMN subscription, for bullet c) 4). -/
  allSubscriptions : List Subscription := []
  forbidden : SnpnForbidden := {}
  /-- The SNPN last registered. -/
  lastRegistered : Option SnpnId := none
  /-- It was selected for localized services. -/
  lastWasLocalized : Bool := false
  equivalents : List SnpnId := []
  localizedEnabled : Bool := false
  holderSupport : Bool := false
  n1Disabled : SnpnId → Bool := fun _ => false
  cells : List SnpnCell := []

namespace SnpnContext

variable (X : SnpnContext)

def purposeOk (p : Purpose) (s : SnpnId) : Bool := !X.forbidden.forKey X.key p s

/-- Available, and not forbidden for the general purpose. -/
def available (s : SnpnId) : Bool :=
  X.cells.any (·.snpn == s) && X.purposeOk .general s

/-- The SNPNs of `l` that are available with the credentials holder support
indication, in the order of `l`. -/
def holderListed (l : List SnpnId) (p : Purpose) : List SnpnId :=
  l.filter fun s => X.cells.any (fun c => c.snpn == s && c.holderSupported) && X.purposeOk p s

/-- The SNPNs broadcasting one of the GINs, in the order of the GINs. -/
def ginListed (gins : List Gin) (p : Purpose) : List SnpnId :=
  gins.flatMap fun g =>
    (X.cells.filter fun c => c.holderSupported && c.gins.contains g && X.purposeOk p c.snpn).map
      (·.snpn)

/-- Bullet a0): localized services. -/
@[req "REQ-23122-4.9.3.1.1-001" "REQ-23122-4.9.3.1.1-003" "REQ-23122-4.9.3.1.1-004"]
def bulletA0 : List SnpnId :=
  if X.localizedEnabled then
    let previous := (X.lastRegistered.toList ++ X.equivalents).filter fun s =>
      X.lastWasLocalized && (X.subscription.validSnpns.contains s) && X.available s &&
      X.purposeOk .localized s
    previous ++ X.holderListed X.subscription.validSnpns .localized ++
      X.ginListed X.subscription.validGins .localized
  else []

/-- Bullet a): the registered or an equivalent SNPN, unless it was selected for
localized services that are no longer valid or enabled. -/
def bulletA : List SnpnId :=
  let stale := X.lastWasLocalized &&
    !(X.localizedEnabled && X.lastRegistered.all (X.subscription.validSnpns.contains ·))
  if stale then [] else (X.lastRegistered.toList ++ X.equivalents).filter X.available

/-- Bullet b): the subscribed SNPN of the entry. -/
def bulletB : List SnpnId := X.subscription.subscribed.toList.filter X.available

/-- The SNPNs named in any selection parameter. -/
def configured : List SnpnId :=
  X.allSubscriptions.flatMap fun s =>
    s.subscribed.toList ++ s.userList ++ s.holderList ++ s.localSnpns.map (·.1)

/-- Bullet c) 4): SNPNs in no selection parameter, broadcasting no listed GIN and
allowing registration. -/
def openOthers : List SnpnId :=
  (X.cells.filter fun c => c.openRegistration && !X.configured.contains c.snpn &&
    !c.gins.any X.subscription.holderGins.contains && X.purposeOk .general c.snpn).map (·.snpn)

/-- Bullet c): SNPNs for credentials from a credentials holder. -/
def bulletC : List SnpnId :=
  if X.holderSupport then
    X.holderListed X.subscription.userList .general ++
      X.holderListed X.subscription.holderList .general ++
      X.ginListed X.subscription.holderGins .general ++ X.openOthers
  else []

/-- The order of registration attempts. -/
def autoOrder : List SnpnId :=
  withoutDisabled X.n1Disabled (X.bulletA0 ++ X.bulletA ++ X.bulletB ++ X.bulletC)

/-- The SNPN selected. -/
def select : Option SnpnId := X.autoOrder.head?

theorem holderListed_purpose {l : List SnpnId} {p : Purpose} {s : SnpnId}
    (h : s ∈ X.holderListed l p) : X.purposeOk p s = true := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem ginListed_purpose {g : List Gin} {p : Purpose} {s : SnpnId}
    (h : s ∈ X.ginListed g p) : X.purposeOk p s = true := by
  obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
  have := (List.mem_filter.mp hc).2
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem available_general {s : SnpnId} (h : X.available s = true) :
    X.purposeOk .general s = true := by
  simp only [available, Bool.and_eq_true] at h
  exact h.2

/-- Every attempt is on an SNPN not forbidden for its purpose: general for
bullets a) to c), localized or general for bullet a0). -/
theorem autoOrder_allowable {s : SnpnId} (h : s ∈ X.autoOrder) :
    X.purposeOk .general s = true ∨ X.purposeOk .localized s = true := by
  have h' := withoutDisabled_sub _ _ _ h
  simp only [List.mem_append] at h'
  rcases h' with ((ha0 | ha) | hb) | hc
  · unfold bulletA0 at ha0
    split at ha0
    · simp only [List.mem_append] at ha0
      rcases ha0 with (hp | hs) | hg
      · have := (List.mem_filter.mp hp).2
        simp only [Bool.and_eq_true] at this
        exact Or.inr this.2
      · exact Or.inr (X.holderListed_purpose hs)
      · exact Or.inr (X.ginListed_purpose hg)
    · simp at ha0
  · unfold bulletA at ha
    dsimp only at ha
    split at ha
    · simp at ha
    · exact Or.inl (X.available_general (List.mem_filter.mp ha).2)
  · exact Or.inl (X.available_general (List.mem_filter.mp hb).2)
  · unfold bulletC at hc
    split at hc
    · simp only [List.mem_append] at hc
      rcases hc with ((h1 | h2) | h3) | h4
      · exact Or.inl (X.holderListed_purpose h1)
      · exact Or.inl (X.holderListed_purpose h2)
      · exact Or.inl (X.ginListed_purpose h3)
      · obtain ⟨c, hc4, rfl⟩ := List.mem_map.mp h4
        have := (List.mem_filter.mp hc4).2
        simp only [Bool.and_eq_true] at this
        exact Or.inl this.2
    · simp at hc

/-- Without localized services, a permanently forbidden SNPN is never selected. -/
theorem select_not_permanent {s : SnpnId} (hl : X.localizedEnabled = false)
    (h : X.select = some s) :
    { key := X.key, purpose := .general, snpn := s } ∉ X.forbidden.permanent := by
  have hm : s ∈ X.autoOrder := List.mem_of_head? h
  have h' := withoutDisabled_sub _ _ _ hm
  have h0 : X.bulletA0 = [] := by simp [bulletA0, hl]
  have hg : X.purposeOk .general s = true := by
    simp only [h0, List.nil_append, List.mem_append] at h'
    rcases h' with (ha | hb) | hc
    · unfold bulletA at ha
      dsimp only at ha
      split at ha
      · simp at ha
      · exact X.available_general (List.mem_filter.mp ha).2
    · exact X.available_general (List.mem_filter.mp hb).2
    · unfold bulletC at hc
      split at hc
      · simp only [List.mem_append] at hc
        rcases hc with ((h1 | h2) | h3) | h4
        · exact X.holderListed_purpose h1
        · exact X.holderListed_purpose h2
        · exact X.ginListed_purpose h3
        · obtain ⟨c, hc4, rfl⟩ := List.mem_map.mp h4
          have := (List.mem_filter.mp hc4).2
          simp only [Bool.and_eq_true] at this
          exact this.2
      · simp at hc
  intro hp
  have : X.forbidden.forKey X.key .general s = true := by
    simp [SnpnForbidden.forKey, SnpnForbidden.listed, hp]
  simp [purposeOk, this] at hg

/-- The registered SNPN, when available, is the first attempt. -/
theorem select_registered (r : SnpnId) (hl : X.localizedEnabled = false)
    (hw : X.lastWasLocalized = false) (hr : X.lastRegistered = some r)
    (hav : X.available r = true) (hn : X.n1Disabled r = false) : X.select = some r := by
  have h0 : X.bulletA0 = [] := by simp [bulletA0, hl]
  have hA : X.bulletA = r :: X.equivalents.filter X.available := by
    simp [bulletA, hw, hr, hav]
  unfold select autoOrder withoutDisabled
  rw [h0, hA]
  simp [hn]

end SnpnContext

/-! ## At switch on and the end of an automatic selection -/

/-- The mode used before switching off is used again. -/
@[req "REQ-23122-4.9.3.1.0-001"]
def snpnModeAtSwitchOn (before : SelMode) : SelMode := before

/-- When the registered SNPN is unavailable on recovery, the MS may keep looking
for it; in automatic mode it may instead register on the subscribed SNPN. -/
@[req "REQ-23122-4.9.3.1.0-002" "REQ-23122-4.9.3.1.0-003"]
def mayTakeSubscribed (automatic subscribedCovered : Bool) : Bool := automatic && subscribedCovered

/-- Localized services are tried again when an entry is still valid and no
emergency service is in progress. -/
@[req "REQ-23122-4.9.3.1.1-003" "REQ-23122-4.9.3.1.1-004"]
def retryLocalized (selectedLocalized validityMet emergency : Bool) : Bool :=
  !selectedLocalized && validityMet && !emergency

/-- What the MS does when an SNPN leaves a forbidden list while it is in limited
service state. -/
inductive AfterRemoval where
  | reselect
  | reselectAfterEmergency
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-23122-4.9.3.1.1-005" "REQ-23122-4.9.3.1.1-006" "REQ-23122-4.9.3.1.1-007"
  "REQ-23122-4.9.3.1.1-008"]
def onRemovedFromForbidden (limited emergencyPdu : Bool) : AfterRemoval :=
  if !limited then .nothing
  else if emergencyPdu then .reselectAfterEmergency
  else .reselect

/-! ## Manual SNPN selection (clause 4.9.3.1.2) -/

/-- The bullet under which an SNPN is presented. -/
inductive ManualBullet where
  | a1 | a2 | a3 | a4 | a5
  | b1 | b2 | b3 | b4
  deriving DecidableEq, Repr

/-- The bullets that a presented SNPN falls under: validity decides between a1)
and a3), and between a2) and a4). -/
def bulletsOf (subs : List Subscription) (holderSupport : Bool) (c : SnpnCell) :
    List ManualBullet :=
  let anySnpn (f : Subscription → List SnpnId) := subs.any fun s => (f s).contains c.snpn
  let anyGin (f : Subscription → List Gin) := subs.any fun s => c.gins.any (f s).contains
  let local1 (s : Subscription) := s.localSnpns.map (·.1)
  let a1 := anySnpn (·.validSnpns)
  let a2 := anyGin (·.validGins)
  let a3 := anySnpn local1 && !a1
  let a4 := anyGin (fun s => s.localGins.map (·.1)) && !a2
  let a5 := anySnpn (fun s => s.subscribed.toList)
  let b1 := holderSupport && c.holderSupported && anySnpn (·.userList)
  let b2 := holderSupport && c.holderSupported && anySnpn (·.holderList)
  let b3 := holderSupport && c.holderSupported && anyGin (·.holderGins)
  let some := a1 || a2 || a3 || a4 || a5 || b1 || b2 || b3
  (if a1 then [.a1] else []) ++ (if a2 then [.a2] else []) ++ (if a3 then [.a3] else []) ++
    (if a4 then [.a4] else []) ++ (if a5 then [.a5] else []) ++ (if b1 then [.b1] else []) ++
    (if b2 then [.b2] else []) ++ (if b3 then [.b3] else []) ++
    (if holderSupport && c.holderSupported && !some then [.b4] else [])

/-- The SNPNs indicated to the user. The forbidden lists do not filter them; the
MS may say which are listed. The MS forwards the human readable name. -/
@[req "REQ-23122-4.9.3.1.2-001" "REQ-23122-4.9.3.1.2-002" "REQ-23122-4.9.3.1.2-003"
  "REQ-23122-4.9.3.1.2-004"]
def manualIndicated (subs : List Subscription) (holderSupport : Bool) (cells : List SnpnCell) :
    List (SnpnId × Option String) :=
  (cells.filter fun c => !(bulletsOf subs holderSupport c).isEmpty).map
    fun c => (c.snpn, c.readableName)

/-- Manual selection is not performed with an emergency PDU session, and only
searches NG-RAN. -/
@[req "REQ-23122-4.9.3.1.2-005" "REQ-23122-4.9.3.1.2-006"]
def manualSnpnAllowed (emergencyPdu : Bool) (t : AccessTech) : Bool :=
  !emergencyPdu && snpnAccessOk t

/-- On the user's choice the MS registers there, whatever the forbidden tracking
area and SNPN lists say. -/
@[req "REQ-23122-4.9.3.1.2-007" "REQ-23122-4.9.3.1.2-008"]
def manualSnpnCandidate (chosen : SnpnId) (cells : List SnpnCell) : Bool :=
  cells.any (·.snpn == chosen)

/-- Which subscription is considered selected: the ones whose relevant list
contains the chosen SNPN or one of its GINs (the choice among several being
implementation specific). -/
def subscriptionsFor (subs : List Subscription) (c : SnpnCell) : ManualBullet → List Subscription
  | .a1 => subs.filter fun s => s.validSnpns.contains c.snpn
  | .a2 => subs.filter fun s => c.gins.any s.validGins.contains
  | .a3 => subs.filter fun s => (s.localSnpns.map (·.1)).contains c.snpn &&
      !s.validSnpns.contains c.snpn
  | .a4 => subs.filter fun s => c.gins.any (s.localGins.map (·.1)).contains &&
      !c.gins.any s.validGins.contains
  | .a5 => subs.filter fun s => s.subscribed == some c.snpn
  | .b1 => subs.filter fun s => s.userList.contains c.snpn
  | .b2 => subs.filter fun s => s.holderList.contains c.snpn
  | .b3 => subs.filter fun s => c.gins.any s.holderGins.contains
  | .b4 => subs

@[req "REQ-23122-4.9.3.1.2-009" "REQ-23122-4.9.3.1.2-010" "REQ-23122-4.9.3.1.2-011"
  "REQ-23122-4.9.3.1.2-012"]
theorem subscriptionsFor_localized_valid (subs : List Subscription) (c : SnpnCell)
    (s : Subscription) (h : s ∈ subscriptionsFor subs c .a1) : c.snpn ∈ s.validSnpns := by
  have := (List.mem_filter.mp h).2
  simpa using this

@[req "REQ-23122-4.9.3.1.2-013" "REQ-23122-4.9.3.1.2-014" "REQ-23122-4.9.3.1.2-015"
  "REQ-23122-4.9.3.1.2-016"]
theorem subscriptionsFor_localized_invalid (subs : List Subscription) (c : SnpnCell)
    (s : Subscription) (h : s ∈ subscriptionsFor subs c .a3) : c.snpn ∉ s.validSnpns := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at this
  exact this.2

@[req "REQ-23122-4.9.3.1.2-017" "REQ-23122-4.9.3.1.2-018" "REQ-23122-4.9.3.1.2-019"
  "REQ-23122-4.9.3.1.2-020"]
theorem subscriptionsFor_subscribed (subs : List Subscription) (c : SnpnCell)
    (s : Subscription) (h : s ∈ subscriptionsFor subs c .a5) : s.subscribed = some c.snpn := by
  have := (List.mem_filter.mp h).2
  simpa using this

@[req "REQ-23122-4.9.3.1.2-021" "REQ-23122-4.9.3.1.2-022" "REQ-23122-4.9.3.1.2-023"
  "REQ-23122-4.9.3.1.2-024"]
theorem subscriptionsFor_sub (subs : List Subscription) (c : SnpnCell) (b : ManualBullet)
    (s : Subscription) (h : s ∈ subscriptionsFor subs c b) : s ∈ subs := by
  cases b <;> first | exact (List.mem_filter.mp h).1 | exact h

/-- The reasons for which the MS may leave a manually selected SNPN. -/
structure SnpnStay where
  userAutomatic : Bool := false
  /-- Emergency call in limited service, without support on the SNPN or after a
  rejection of the emergency registration. -/
  emergencyCannot : Bool := false
  equivalentNew : Bool := false
  deriving Repr

@[req "REQ-23122-4.9.3.1.2-025" "REQ-23122-4.9.3.1.2-026" "REQ-23122-4.9.3.1.2-027"
  "REQ-23122-4.9.3.1.2-028"]
def mayLeaveSnpn (s : SnpnStay) : Bool := s.userAutomatic || s.emergencyCannot || s.equivalentNew

theorem stays_snpn_by_default : mayLeaveSnpn {} = false := rfl

/-- Without a user choice the previous SNPN stays selected, when available. -/
@[req "REQ-23122-4.9.3.1.2-029" "REQ-23122-4.9.3.1.2-030"]
def noSnpnChoice (previous : Option SnpnId) (cells : List SnpnCell) : Option SnpnId :=
  previous.filter fun p => cells.any (·.snpn == p)

/-! ## Onboarding (clauses 4.9.3.1.3 and 4.9.3.1.4) -/

/-- The SNPNs that may be selected for onboarding. -/
@[req "REQ-23122-4.9.3.1.3-001" "REQ-23122-4.9.3.1.3-002" "REQ-23122-4.9.3.1.3-003"
  "REQ-23122-4.9.3.1.3-004"]
def onboardingCandidates (cells : List SnpnCell) (forbidden : SnpnId → Bool) : List SnpnId :=
  (cells.filter fun c => c.onboardingAllowed && c.matchesOnboardingInfo &&
    !forbidden c.snpn).map (·.snpn)

@[req "REQ-23122-4.9.3.1.3-005"]
theorem onboardingCandidates_allowed (cells : List SnpnCell) (f : SnpnId → Bool) (s : SnpnId)
    (h : s ∈ onboardingCandidates cells f) :
    ∃ c ∈ cells, c.snpn = s ∧ c.onboardingAllowed = true ∧ f s = false := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨c, hm, rfl, hp.1.1, hp.2⟩

/-- The onboarding SNPNs indicated to the user: forbidden ones included, each with
whether it matches the pre-configured information and its name. -/
@[req "REQ-23122-4.9.3.1.4-001" "REQ-23122-4.9.3.1.4-002" "REQ-23122-4.9.3.1.4-003"
  "REQ-23122-4.9.3.1.4-004"]
def onboardingIndicated (cells : List SnpnCell) : List (SnpnId × Bool × Option String) :=
  (cells.filter (·.onboardingAllowed)).map fun c =>
    (c.snpn, c.matchesOnboardingInfo, c.readableName)

@[req "REQ-23122-4.9.3.1.4-005" "REQ-23122-4.9.3.1.4-006" "REQ-23122-4.9.3.1.4-007"
  "REQ-23122-4.9.3.1.4-008"]
def onboardingUserChoice (chosen : SnpnId) (cells : List SnpnCell) : Bool :=
  cells.any fun c => c.snpn == chosen && c.onboardingAllowed

/-! ## User reselection (clause 4.9.3.2) -/

/-- The order of an automatic user reselection: the order of bullets a0) to b)
without the previous SNPN, which comes last. The equivalent SNPNs list is not
applied. -/
@[req "REQ-23122-4.9.3.2.0-001" "REQ-23122-4.9.3.2.1-001" "REQ-23122-4.9.3.2.1-002"
  "REQ-23122-4.9.3.2.1-003"]
def userReselectSnpn (X : SnpnContext) (previous : SnpnId) : List SnpnId :=
  let X' := { X with equivalents := [], lastRegistered := none }
  (X'.bulletA0 ++ X'.bulletB ++ X'.bulletC).filter (· != previous) ++ [previous]

theorem userReselectSnpn_last (X : SnpnContext) (p : SnpnId) :
    (userReselectSnpn X p).getLast? = some p := by
  simp [userReselectSnpn]

theorem userReselectSnpn_head_ne (X : SnpnContext) (p a : SnpnId) (rest : List SnpnId)
    (h : userReselectSnpn X p = a :: rest) (hr : rest ≠ []) : a ≠ p := by
  intro ha
  subst ha
  unfold userReselectSnpn at h
  dsimp only at h
  generalize hL : List.filter (· != a) _ = L at h
  cases L with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact hr h.2.symm
  | cons b t =>
    have hb : b ∈ b :: t := List.mem_cons_self
    rw [← hL] at hb
    have := (List.mem_filter.mp hb).2
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1] at this
    simp at this

/-! ## Additional conditions and abnormal cases (clauses 4.9.3.3 and 4.9.4) -/

/-- What follows a change of the validity or of the enabling of localized
services, in automatic mode. -/
inductive LocalizedChange where
  | mayReselect
  | releaseNonEmergency
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-23122-4.9.3.3-001" "REQ-23122-4.9.3.3-002" "REQ-23122-4.9.3.3-003"]
def onLocalizedChange (emergency selectedInvalid : Bool) : LocalizedChange :=
  if !emergency then .mayReselect
  else if selectedInvalid then .releaseNonEmergency
  else .nothing

theorem onLocalizedChange_emergency_no_reselect (b : Bool) :
    onLocalizedChange true b ≠ .mayReselect := by cases b <;> simp [onLocalizedChange]

/-- "No SIM" state: onboarding with default credentials stays possible, and an
emergency call may need to leave SNPN access operation mode. -/
@[req "REQ-23122-4.9.4-001" "REQ-23122-4.9.4-004"]
def noSimActions (defaultCredentials : Bool) : Bool := defaultCredentials

@[req "REQ-23122-4.9.4-002" "REQ-23122-4.9.4-003"]
def switchForSnpnEmergency (supportsPlmn snpnEmergencyAvailable : Bool) : ModeSwitch :=
  if supportsPlmn && !snpnEmergencyAvailable then .toPlmn else .stay

end FiveGLean.TS23122
