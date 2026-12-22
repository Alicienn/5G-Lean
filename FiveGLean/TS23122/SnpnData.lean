/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Service
import FiveGLean.TS23003.Plmn

/-!
# TS 23.122 clauses 3.9 and 4.9.3.0: SNPN configuration and lists

The configuration an MS enabled for SNPN holds (the "list of subscriber data" and
the PLMN subscription), the lists of temporarily and permanently forbidden SNPNs
with the events that change them, the lists of SNPNs where N1 mode was disabled
and the lists of equivalent SNPNs.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (SnpnId Gin PlmnId)

/-! ## Capabilities (clauses 3.9 and 4.9.1) -/

/-- What the MS supports of SNPN access. -/
structure SnpnCapability where
  enabled : Bool := false
  snpnMode : Bool := false
  onboarding : Bool := false
  credentialsHolder : Bool := false
  localized : Bool := false
  equivalents : Bool := false
  deriving Repr

/-- An MS in SNPN access operation mode is enabled for SNPN, and support of
localized services requires access with credentials from a credentials
holder. -/
@[req "REQ-23122-3.9-001" "REQ-23122-3.9-002" "REQ-23122-3.9-004" "REQ-23122-3.9-006"]
def SnpnCapability.wellFormed (c : SnpnCapability) : Bool :=
  (!c.snpnMode || c.enabled) && (!c.localized || c.credentialsHolder) &&
  (!c.credentialsHolder || c.enabled)

@[req "REQ-23122-3.9-003" "REQ-23122-3.9-005"]
theorem localized_implies_holder (c : SnpnCapability) (h : c.wellFormed = true)
    (hl : c.localized = true) : c.credentialsHolder = true ∧ c.enabled = true := by
  simp only [SnpnCapability.wellFormed, Bool.and_eq_true] at h
  obtain ⟨⟨_, h2⟩, h3⟩ := h
  have hch : c.credentialsHolder = true := by simpa [hl] using h2
  exact ⟨hch, by simpa [hch] using h3⟩

/-- Only an MS in SNPN access operation mode performs SNPN selection. -/
@[req "REQ-23122-4.9.1-001" "REQ-23122-4.9.1-002"]
def performsSnpnSelection (c : SnpnCapability) : Bool := c.snpnMode

/-- SNPN selection only considers NG-RAN. -/
@[req "REQ-23122-4.9.1-003" "REQ-23122-4.9.3.1.1-002"]
def snpnAccessOk (t : AccessTech) : Bool := t.isNgRan

/-- Registration on an SNPN, when the MS needs it, with a suitable cell and an
accepted LR. -/
@[req "REQ-23122-4.9.2-001"]
def registersOnSnpn (capable suitable accepted : Bool) : Bool := capable && suitable && accepted

/-! ## Configuration (clause 4.9.3.0) -/

/-- A validity information: time periods, and possibly locations. -/
structure Validity where
  timeMatches : Bool := true
  /-- `none` when there is no location validity information. -/
  locationMatches : Option Bool := none
  deriving DecidableEq, Repr

/-- Whether the validity information is met. -/
def Validity.met (v : Validity) : Bool := v.timeMatches && v.locationMatches.getD true

/-- An entry of the "list of subscriber data", or the SNPN selection parameters of
the PLMN subscription (`subscribed = none`). -/
structure Subscription where
  subscribed : Option SnpnId := none
  userList : List SnpnId := []
  holderList : List SnpnId := []
  holderGins : List Gin := []
  localSnpns : List (SnpnId × Validity) := []
  localGins : List (Gin × Validity) := []
  ignoreWarningsSubscribed : Bool := false
  ignoreWarningsOther : Bool := false
  deriving Repr

/-- The configuration of the ME. -/
structure SnpnConfig where
  entries : List Subscription := []
  plmnSubscription : Option Subscription := none
  /-- Default UE credentials, needed for onboarding. -/
  defaultCredentials : Bool := false
  deriving Repr

/-- The identity of a PLMN subscription is not a subscribed SNPN. -/
@[req "REQ-23122-4.9.3.0-004" "REQ-23122-4.9.3.0-005" "REQ-23122-4.9.3.0-006"
  "REQ-23122-4.9.3.0-007"]
def SnpnConfig.plmnSubscriptionWellFormed (c : SnpnConfig) : Bool :=
  c.plmnSubscription.all (·.subscribed.isNone)

/-- Localized services parameters are kept per SNPN and per GIN, each with its
validity information. -/
@[req "REQ-23122-4.9.3.0-008" "REQ-23122-4.9.3.0-009" "REQ-23122-4.9.3.0-010"
  "REQ-23122-4.9.3.0-011"]
def Subscription.validSnpns (s : Subscription) : List SnpnId :=
  (s.localSnpns.filter (·.2.met)).map (·.1)

@[req "REQ-23122-4.9.3.0-012" "REQ-23122-4.9.3.0-013"]
def Subscription.validGins (s : Subscription) : List Gin :=
  (s.localGins.filter (·.2.met)).map (·.1)

/-- Onboarding needs default UE credentials. -/
@[req "REQ-23122-4.9.3.0-003"]
def SnpnConfig.mayOnboard (c : SnpnConfig) (cap : SnpnCapability) : Bool :=
  cap.onboarding && c.defaultCredentials

/-- Warning messages are ignored as configured for the subscribed SNPN, and for a
non-subscribed one (or their equivalents). -/
@[req "REQ-23122-4.9.3.0-001" "REQ-23122-4.9.3.0-002"]
def Subscription.ignoresWarnings (s : Subscription) (subscribedOrEquivalent : Bool) : Bool :=
  if subscribedOrEquivalent then s.ignoreWarningsSubscribed else s.ignoreWarningsOther

/-! ## Forbidden SNPN lists -/

/-- The lists are kept per entry of the subscriber data or PLMN subscription
(`key`), and separately for localized services and onboarding. -/
inductive Purpose where
  | general
  | localized
  | onboarding
  deriving DecidableEq, Repr

/-- An entry of a forbidden SNPN list. -/
structure Forbidden where
  key : Nat
  purpose : Purpose
  snpn : SnpnId
  deriving DecidableEq, Repr

/-- The temporarily and permanently forbidden SNPNs. -/
structure SnpnForbidden where
  temporary : List Forbidden := []
  permanent : List Forbidden := []
  deriving Repr

/-- The causes that lead to a forbidden list. -/
inductive SnpnCause where
  /-- #74 "Temporarily not authorized for this SNPN". -/
  | temporarily
  /-- #75 "Permanently not authorized for this SNPN". -/
  | permanently
  /-- #3, #6 or #7, applicable in an onboarding SNPN only. -/
  | illegalOrNotAllowed
  deriving DecidableEq, Repr

namespace SnpnForbidden

/-- The entry is listed (in either list). -/
def listed (l : SnpnForbidden) (e : Forbidden) : Bool :=
  l.temporary.contains e || l.permanent.contains e

/-- The effect of a reject in response to an LR request. -/
@[req "REQ-23122-4.9.3.0-021" "REQ-23122-4.9.3.0-022" "REQ-23122-4.9.3.0-031"
  "REQ-23122-4.9.3.0-032"]
def reject (l : SnpnForbidden) (c : SnpnCause) (e : Forbidden) : SnpnForbidden :=
  match c with
  | .temporarily => { l with temporary := e :: l.temporary }
  | .permanently => { l with permanent := e :: l.permanent }
  | .illegalOrNotAllowed =>
    if e.purpose == .onboarding then { l with permanent := e :: l.permanent } else l

/-- The reject is listed for the same key and purpose. -/
@[req "REQ-23122-4.9.3.0-023" "REQ-23122-4.9.3.0-024" "REQ-23122-4.9.3.0-033"
  "REQ-23122-4.9.3.0-034"]
theorem reject_listed (l : SnpnForbidden) (c : SnpnCause) (e : Forbidden)
    (h : c ≠ .illegalOrNotAllowed ∨ e.purpose = .onboarding) : (l.reject c e).listed e = true := by
  cases c with
  | temporarily => simp [reject, listed]
  | permanently => simp [reject, listed]
  | illegalOrNotAllowed =>
    rcases h with h | h
    · exact absurd rfl h
    · simp [reject, listed, h]

/-- Events that remove entries. -/
inductive Removal where
  /-- Successful LR after a manual selection of the SNPN. -/
  | manualSuccess (e : Forbidden)
  /-- The implementation specific timer (at least 60 minutes) expires. -/
  | timer (e : Forbidden)
  | t3245
  /-- T3247, for an entry whose attempt counter is below the maximum. -/
  | t3247 (e : Forbidden)
  | switchOff
  /-- The entry of subscriber data is updated, or the USIM is removed. -/
  | subscriptionChanged (key : Nat)
  deriving Repr

/-- Removes entries; the switch off only clears the temporary list. -/
@[req "REQ-23122-4.9.3.0-026" "REQ-23122-4.9.3.0-027" "REQ-23122-4.9.3.0-035"
  "REQ-23122-4.9.3.0-036"]
def remove (l : SnpnForbidden) : Removal → SnpnForbidden
  | .manualSuccess e | .t3247 e =>
    { temporary := l.temporary.filter (· != e), permanent := l.permanent.filter (· != e) }
  | .timer e => { l with temporary := l.temporary.filter (· != e) }
  | .t3245 => {}
  | .switchOff => { l with temporary := [] }
  | .subscriptionChanged k =>
    { temporary := l.temporary.filter (·.key != k), permanent := l.permanent.filter (·.key != k) }

/-- The permanently forbidden SNPNs survive a switch off. -/
@[req "REQ-23122-4.9.3.0-028" "REQ-23122-4.9.3.0-029" "REQ-23122-4.9.3.0-037"
  "REQ-23122-4.9.3.0-038"]
theorem switchOff_keeps_permanent (l : SnpnForbidden) :
    (l.remove .switchOff).permanent = l.permanent ∧ (l.remove .switchOff).temporary = [] :=
  ⟨rfl, rfl⟩

/-- The lists of the selected entry or PLMN subscription are used. -/
@[req "REQ-23122-4.9.3.0-014" "REQ-23122-4.9.3.0-015" "REQ-23122-4.9.3.0-016"
  "REQ-23122-4.9.3.0-017"]
def forKey (l : SnpnForbidden) (key : Nat) (p : Purpose) (s : SnpnId) : Bool :=
  l.listed { key := key, purpose := p, snpn := s }

@[req "REQ-23122-4.9.3.0-018" "REQ-23122-4.9.3.0-019" "REQ-23122-4.9.3.0-020"]
theorem forKey_other_key (l : SnpnForbidden) (c : SnpnCause) (k k' : Nat) (p : Purpose)
    (s : SnpnId) (h : k ≠ k') (hl : l.forKey k' p s = false) :
    (l.reject c { key := k, purpose := p, snpn := s }).forKey k' p s = false := by
  have hne : ({ key := k', purpose := p, snpn := s } : Forbidden) ≠
      { key := k, purpose := p, snpn := s } := by
    intro e
    injection e with h1
    exact h h1.symm
  have hne' := beq_false_of_ne hne
  simp only [forKey, listed, List.contains_eq_mem, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at hl ⊢
  cases c <;> simp only [reject]
  · exact ⟨List.not_mem_cons_of_ne_of_not_mem hne hl.1, hl.2⟩
  · exact ⟨hl.1, List.not_mem_cons_of_ne_of_not_mem hne hl.2⟩
  · split
    · exact ⟨hl.1, List.not_mem_cons_of_ne_of_not_mem hne hl.2⟩
    · exact hl

/-- The implementation timer of a temporary entry is at least 60 minutes, is
started on an integrity protected reject or at the maximum attempt count, and
stops when the entry is removed. -/
@[req "REQ-23122-4.9.3.0-025" "REQ-23122-4.9.3.0-030"]
def timerOk (integrityProtected atMaximum : Bool) (minutes : Option Nat) : Bool :=
  if integrityProtected || atMaximum then minutes.any (60 ≤ ·) else true

/-- An MS registering or registered for emergency services may access listed
SNPNs, and does not remove entries by doing so. -/
@[req "REQ-23122-4.9.3.0-069" "REQ-23122-4.9.3.0-070"]
def allowableFor (l : SnpnForbidden) (emergency : Bool) (e : Forbidden) : Bool :=
  emergency || !l.listed e

end SnpnForbidden

/-! ## Forbidden tracking areas and shared networks -/

/-- The roaming lists per SNPN are kept when another SNPN is selected; they are
the same structure as the regional ones of clause 3.2. -/
@[req "REQ-23122-4.9.3.0-041" "REQ-23122-4.9.3.0-042" "REQ-23122-4.9.3.0-043"
  "REQ-23122-4.9.3.0-044"]
def recordForbiddenTa (cap : Nat) (k : Nat) (tac : Nat) (s : SnpnAreaLists Nat) :
    SnpnAreaLists Nat := s.add cap k tac

@[req "REQ-23122-4.9.3.0-045" "REQ-23122-4.9.3.0-046" "REQ-23122-4.9.3.0-047"
  "REQ-23122-4.9.3.0-048"]
theorem recordForbiddenTa_listed (cap k tac : Nat) (s : SnpnAreaLists Nat) :
    tac ∈ (recordForbiddenTa cap k tac s).current k :=
  SnpnAreaLists.current_add cap k tac s

/-- After "#15" the MS searches a cell of the same SNPN in a tracking area not
listed. -/
@[req "REQ-23122-4.9.3.0-049"]
def cellAfterNoSuitable (listed : List Nat) (cells : List Nat) : Option Nat :=
  cells.find? (!listed.contains ·)

/-- In a shared cell the MS takes one of the SNPNs, the registered one if it is
there. -/
@[req "REQ-23122-4.9.3.0-039" "REQ-23122-4.9.3.0-040"]
def sharedSnpn (registered : Option SnpnId) (broadcast : List SnpnId) : Option SnpnId :=
  match registered with
  | some r => if broadcast.contains r then some r else broadcast.head?
  | none => broadcast.head?

theorem sharedSnpn_keeps_registered (r : SnpnId) (l : List SnpnId) (h : r ∈ l) :
    sharedSnpn (some r) l = some r := by simp [sharedSnpn, h]

/-! ## N1 mode disabled lists -/

/-- The two lists of SNPNs where the N1 mode capability was disabled: after cause
#27 (timer TJ) and because of IMS voice (timer TK). -/
structure N1Lists where
  notAllowed : List SnpnId := []
  noVoice : List (Nat × SnpnId) := []
  deriving Repr

@[req "REQ-23122-4.9.3.0-050" "REQ-23122-4.9.3.0-051" "REQ-23122-4.9.3.0-052"]
def N1Lists.disableByReject (cap : Nat) (s : SnpnId) (l : N1Lists) : N1Lists :=
  { l with notAllowed := pushCapped cap s l.notAllowed }

/-- The SNPN is always recorded, the capacity being at least one. -/
theorem N1Lists.disableByReject_mem (cap : Nat) (s : SnpnId) (l : N1Lists) :
    s ∈ (l.disableByReject cap s).notAllowed := mem_pushCapped cap s l.notAllowed

@[req "REQ-23122-4.9.3.0-055" "REQ-23122-4.9.3.0-056" "REQ-23122-4.9.3.0-057"
  "REQ-23122-4.9.3.0-058"]
def N1Lists.disableVoice (cap : Nat) (key : Nat) (s : SnpnId) (l : N1Lists) : N1Lists :=
  { l with noVoice := pushCapped cap (key, s) l.noVoice }

@[req "REQ-23122-4.9.3.0-059"]
theorem N1Lists.disableVoice_mem (cap key : Nat) (s : SnpnId) (l : N1Lists) :
    (key, s) ∈ (l.disableVoice cap key s).noVoice := mem_pushCapped cap (key, s) l.noVoice

/-- The lists are deleted at switch off, USIM removal, update of the subscriber
data or expiry of the timer. -/
@[req "REQ-23122-4.9.3.0-054" "REQ-23122-4.9.3.0-061"]
def N1Lists.delete (_ : N1Lists) : N1Lists := {}

/-- In automatic selection a listed SNPN is only taken when no other one is
available. -/
@[req "REQ-23122-4.9.3.0-053" "REQ-23122-4.9.3.0-060"]
def withoutDisabled (disabled : SnpnId → Bool) (l : List SnpnId) : List SnpnId :=
  let kept := l.filter (!disabled ·)
  if kept.isEmpty then l else kept

theorem withoutDisabled_sub (d : SnpnId → Bool) (l : List SnpnId) (x : SnpnId)
    (h : x ∈ withoutDisabled d l) : x ∈ l := by
  unfold withoutDisabled at h
  dsimp only at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

/-! ## Equivalent SNPNs -/

/-- One list of equivalent SNPNs per entry of subscriber data or PLMN
subscription. -/
structure Equivalents where
  lists : List (Nat × List SnpnId) := []
  deriving Repr

namespace Equivalents

/-- The list of a key. -/
@[req "REQ-23122-4.9.3.0-062" "REQ-23122-4.9.3.0-063" "REQ-23122-4.9.3.0-064"
  "REQ-23122-4.9.3.0-065"]
def of (e : Equivalents) (k : Nat) : List SnpnId :=
  ((e.lists.find? (·.1 == k)).map (·.2)).getD []

/-- At the end of a registration the list is replaced by the one of the network
plus the registered SNPN. -/
@[req "REQ-23122-4.9.3.0-066"]
def update (e : Equivalents) (k : Nat) (registered : SnpnId) (provided : List SnpnId) :
    Equivalents :=
  { lists := (k, provided ++ [registered]) :: e.lists.filter (·.1 != k) }

/-- The list is kept at switch off. -/
@[req "REQ-23122-4.9.3.0-067"]
def switchOff (e : Equivalents) : Equivalents := e

/-- It is deleted on USIM removal, update of the entry, or deregistration after
emergency services. -/
@[req "REQ-23122-4.9.3.0-068"]
def delete (e : Equivalents) (k : Nat) : Equivalents :=
  { lists := e.lists.filter (·.1 != k) }

theorem update_contains_registered (e : Equivalents) (k : Nat) (r : SnpnId) (p : List SnpnId) :
    r ∈ (e.update k r p).of k := by
  simp [update, of]

end Equivalents

end FiveGLean.TS23122
