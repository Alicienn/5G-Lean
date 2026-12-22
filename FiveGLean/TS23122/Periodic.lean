/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.SelectionProofs

/-!
# TS 23.122 clauses 4.4.3.2 to 4.4.3.5: reselection and periodic searches

* user reselection (4.4.3.2);
* the periodic search for a higher priority PLMN while in a VPLMN (4.4.3.3), its
  timer T and the variant for disaster roaming;
* the investigation scan (4.4.3.4);
* the periodic attempts of signal level enhanced network selection (4.4.3.5).

The main result about the periodic search is `periodicSearch_higher`: it only
moves to a PLMN of strictly higher priority than the current one (and than the
equivalent PLMNs), so it cannot oscillate under an unchanged radio situation.

Status: verified. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

namespace SelContext

variable (X : SelContext) (ch : Choices)

/-! ## User reselection (clause 4.4.3.2.1) -/

/-- The order of user reselection in automatic mode: bullet i, the lists and the
other combinations without the previously selected one, then the previously
selected one. `takePrevious` is the alternative of choosing it in bullet v or v-0
regardless of its signal quality. The equivalent PLMN list is not used. -/
@[req "REQ-23122-4.4.3.2.0-001" "REQ-23122-4.4.3.2.1-001" "REQ-23122-4.4.3.2.1-002"
  "REQ-23122-4.4.3.2.1-003"]
def userReselect (previous : Combo) (takePrevious : Bool := false) : List Combo :=
  let notPrev (l : List Combo) := l.filter (· != previous)
  let prev := [previous].filter X.seen
  X.catI ch ++ notPrev X.catII ++ notPrev X.catIII ++ notPrev (X.catIV ch) ++
    (if takePrevious then prev else []) ++ notPrev (X.catV ch) ++ notPrev (X.catV0 ch) ++ prev

/-- Every combination tried by user reselection is a candidate, and so was
searched on all access technologies the MS supports. -/
@[req "REQ-23122-4.4.3.2.1-004"]
theorem seen_of_mem_userReselect (previous : Combo) (b : Bool) {c : Combo}
    (h : c ∈ X.userReselect ch previous b) : X.seen c = true := by
  unfold userReselect at h
  dsimp only at h
  have prev : c ∈ [previous].filter X.seen → X.seen c = true := fun h => (List.mem_filter.mp h).2
  simp only [List.mem_append, List.mem_filter] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact X.usable_seen (X.mem_catI_usable ch h)
  · exact X.usable_seen (List.mem_filter.mp h.1).2
  · exact X.usable_seen (List.mem_filter.mp h.1).2
  · exact X.seen_of_others (X.mem_catIV_others ch h.1)
  · split at h
    · exact prev h
    · simp at h
  · exact X.seen_of_others (X.mem_catV_others ch h.1)
  · exact X.usable_seen (X.mem_catV0_usable ch h.1)
  · exact prev (List.mem_filter.mpr h)

/-- Unless the home bullet offers it again, the previously selected combination is
not tried first while another listed one is a candidate. -/
theorem userReselect_head_ne (previous : Combo) (hI : X.catI ch = []) {c : Combo}
    (hc : c ∈ X.catII) (hne : c ≠ previous) :
    ∃ d, (X.userReselect ch previous).head? = some d ∧ d ≠ previous := by
  have hm : c ∈ X.catII.filter (· != previous) := List.mem_filter.mpr ⟨hc, by simpa using hne⟩
  cases hf : X.catII.filter (· != previous) with
  | nil => rw [hf] at hm; simp at hm
  | cons d ds =>
    have hd : d ∈ X.catII.filter (· != previous) := by rw [hf]; exact List.mem_cons_self
    refine ⟨d, ?_, by simpa using (List.mem_filter.mp hd).2⟩
    simp [userReselect, hI, hf]

end SelContext

/-! ## Periodic search in a VPLMN (clause 4.4.3.3) -/

/-- What the periodic search depends on, besides the selection context. -/
structure PeriodicContext where
  /-- The combination the MS is camped on. -/
  current : Combo
  equivalents : List PlmnId := []
  /-- "PLMNs where registration was aborted due to SOR". -/
  sorAborted : List PlmnId := []
  /-- MCC values that ITU-T shares between operators. -/
  sharedMccs : List Nat := []
  deriving Repr

/-- The MCC of the PLMN is shared (999 is not considered shared). -/
def PeriodicContext.shared (k : PeriodicContext) (p : PlmnId) : Bool :=
  p.mcc.value != 999 && k.sharedMccs.contains p.mcc.value

/-- The position of the first combination of a PLMN in a priority list, or the
length of the list when the PLMN is not in it. -/
def rank (l : List Combo) (p : PlmnId) : Nat := l.findIdx (·.plmn == p)

theorem rank_le_of_mem {l : List Combo} {i : Nat} {c : Combo} (h : l[i]? = some c) :
    rank l c.plmn ≤ i := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    unfold rank
    rw [List.findIdx_cons]
    by_cases hx : (x.plmn == c.plmn) = true
    · simp [hx]
    · rw [Bool.not_eq_true] at hx
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        rw [h] at hx
        simp at hx
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        simp only [hx]
        exact Nat.succ_le_succ (ih h)

namespace SelContext

variable (X : SelContext) (ch : Choices) (k : PeriodicContext)

/-- The MS is camped on a combination of the lower selection-priority list. -/
def inLower : Bool := X.lowerCombos.contains k.current

/-- The priority list that the periodic search scans: bullets i to iii; also iv
and v when the current combination is in the lower selection-priority list. In
bullet iii the PLMNs where registration was aborted due to SOR come last. -/
@[req "REQ-23122-4.4.3.3.1.1-001" "REQ-23122-4.4.3.3.1.1-002" "REQ-23122-4.4.3.3.1.1-012"
  "REQ-23122-4.4.3.3.1.1-039"]
def periodicList : List Combo :=
  let aborted (c : Combo) := k.sorAborted.contains c.plmn
  X.catI ch ++ X.catII ++ (X.catIII.filter (!aborted ·)) ++ (X.catIII.filter aborted) ++
    (if X.inLower k then X.catIV ch ++ X.catV ch else [])

/-- The country restriction: a PLMN of the same country as the current serving
VPLMN, with the exceptions for shared MCCs. -/
@[req "REQ-23122-4.4.3.3.1.1-029" "REQ-23122-4.4.3.3.1.1-030" "REQ-23122-4.4.3.3.1.1-031"
  "REQ-23122-4.4.3.3.1.1-032"]
def countryOk (c : Combo) : Bool :=
  let cur := k.current
  sameCountry c.plmn cur.plmn ||
  (cur.rat.isSatellite && k.shared cur.plmn) ||
  (X.inLower k && k.shared cur.plmn) ||
  (c.rat.isSatellite && k.shared c.plmn) ||
  (X.inLower k && X.lowerCombos.contains c && k.shared c.plmn)

/-- On a VPLMN of the lower selection-priority list, a combination of that list
with a shared MCC may be attempted. -/
@[req "REQ-23122-4.4.3.3.1.1-033"]
theorem countryOk_lower_shared (c : Combo) (h1 : X.inLower k = true)
    (h2 : c ∈ X.lowerCombos) (h3 : k.shared c.plmn = true) : X.countryOk k c = true := by
  simp [countryOk, h1, h2, h3]

/-- The equivalent PLMNs whose priority counts: those of the same country as the
current PLMN (or with a shared MCC on satellite access) and not aborted by SOR. -/
@[req "REQ-23122-4.4.3.3.1.1-034" "REQ-23122-4.4.3.3.1.1-035" "REQ-23122-4.4.3.3.1.1-036"
  "REQ-23122-4.4.3.3.1.1-037"]
def _root_.FiveGLean.TS23122.PeriodicContext.counted (k : PeriodicContext) : List PlmnId :=
  k.equivalents.filter fun p =>
    (sameCountry p k.current.plmn || (k.current.rat.isSatellite && k.shared k.current.plmn) ||
      k.shared p) && !k.sorAborted.contains p

/-- The priority to beat: the best rank of the current PLMN and of the counted
equivalent PLMNs. -/
def priorityBar : Nat :=
  ((k.counted).map (rank (X.periodicList ch k))).foldl min
    (rank (X.periodicList ch k) k.current.plmn)

/-- The result of one periodic attempt: the best combination of higher priority
than the current one that satisfies the country restriction, or `none` to stay on
the VPLMN. -/
@[req "REQ-23122-4.4.3.3.1.1-028" "REQ-23122-4.4.3.3.1.1-038" "REQ-23122-4.4.3.3.1.1-040"
  "REQ-23122-4.4.3.3.1.1-012"]
def periodicSearch : Option Combo :=
  ((X.periodicList ch k).take (X.priorityBar ch k)).find? (X.countryOk k)

private theorem foldl_min_le (l : List Nat) (a : Nat) :
    l.foldl min a ≤ a ∧ ∀ b ∈ l, l.foldl min a ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h := ih (min a x)
    refine ⟨Nat.le_trans h.1 (Nat.min_le_left _ _), fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_trans h.1 (Nat.min_le_right _ _)
    · exact h.2 b hb

/-- **The periodic search only moves up**: the selected PLMN has a strictly better
rank than the current PLMN and than every counted equivalent PLMN. -/
theorem periodicSearch_higher {c : Combo} (h : X.periodicSearch ch k = some c) :
    rank (X.periodicList ch k) c.plmn < rank (X.periodicList ch k) k.current.plmn ∧
      ∀ e ∈ k.counted,
        rank (X.periodicList ch k) c.plmn < rank (X.periodicList ch k) e := by
  have hm := List.mem_of_find?_eq_some h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  rw [List.getElem?_take] at hi
  split at hi
  · rename_i hlt
    have hr := Nat.lt_of_le_of_lt (rank_le_of_mem hi) hlt
    have hf := foldl_min_le ((k.counted).map (rank (X.periodicList ch k)))
      (rank (X.periodicList ch k) k.current.plmn)
    refine ⟨Nat.lt_of_lt_of_le hr hf.1, fun e he => Nat.lt_of_lt_of_le hr (hf.2 _ ?_)⟩
    exact List.mem_map_of_mem he
  · simp at hi

/-- In particular the MS does not reselect the PLMN it is on. -/
theorem periodicSearch_ne_current {c : Combo} (h : X.periodicSearch ch k = some c) :
    c.plmn ≠ k.current.plmn := by
  intro e
  have := (X.periodicSearch_higher ch k h).1
  rw [e] at this
  exact Nat.lt_irrefl _ this

/-- The selection satisfies the country restriction. -/
theorem periodicSearch_country {c : Combo} (h : X.periodicSearch ch k = some c) :
    X.countryOk k c = true :=
  List.find?_some h

end SelContext

/-! ## Timer T (clause 4.4.3.3.1) -/

/-- The interpretation of timer T, by the radio capabilities in use. -/
inductive TClass where
  /-- Neither EC-GSM-IoT, Category M1 nor NB1 in use. -/
  | normal
  /-- EC-GSM-IoT, Category M1 or NB1 in use. -/
  | reduced
  /-- Satellite access with a shared MCC, with multiplier `m`. -/
  | satellite (m : Nat)
  /-- Registered for disaster roaming services. -/
  | disaster
  deriving DecidableEq, Repr

namespace TClass

/-- The values (in minutes) that T may take for a class; T may also indicate that
no periodic attempts are made. -/
@[req "REQ-23122-4.4.3.3.1.1-004" "REQ-23122-4.4.3.3.1.1-005" "REQ-23122-4.4.3.3.1.1-006"
  "REQ-23122-4.4.3.3.1.1-007"]
def valid : TClass → Nat → Bool
  | .normal, t => 6 ≤ t && t ≤ 480 && t % 6 == 0
  | .reduced, t =>
    (120 ≤ t && t ≤ 4800 && t % 120 == 0) || (5040 ≤ t && t ≤ 14400 && t % 240 == 0)
  | .satellite m, t => 6 * m ≤ t && t ≤ 480 * m && t % (6 * m) == 0
  | .disaster, t => 30 ≤ t && t ≤ 2400 && t % 30 == 0

/-- The value used when none is stored in the SIM. -/
@[req "REQ-23122-4.4.3.3.1.1-003" "REQ-23122-4.4.3.3.1.1-008" "REQ-23122-4.4.3.3.1.2-002"]
def default : TClass → Nat
  | .normal | .satellite _ | .disaster => 60
  | .reduced => 72 * 60

theorem default_valid_normal : valid .normal (default .normal) = true := by decide
theorem default_valid_reduced : valid .reduced (default .reduced) = true := by decide
theorem default_valid_disaster : valid .disaster (default .disaster) = true := by decide

/-- With a shared satellite MCC the default value of 60 minutes is one of the
permitted values only when the multiplier divides ten (finding F23122-03). -/
theorem default_satellite_iff (m : Nat) :
    valid (.satellite m) (default (.satellite m)) = true ↔ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10 := by
  by_cases h : m < 11
  · have small : ∀ k < 11,
        (valid (.satellite k) (default (.satellite k)) = true ↔
          k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 10) := by decide
    exact small m h
  · have h6 : ¬6 * m ≤ 60 := by omega
    simp [valid, default, h6]
    omega

end TClass

/-- The value of T that the MS uses: the stored value (or the default), never
below the MinimumPeriodicSearchTimer; `none` for "no periodic attempts". -/
@[req "REQ-23122-4.4.3.3.1.1-009" "REQ-23122-4.4.3.3.1.1-010" "REQ-23122-4.4.3.3.1.2-003"
  "REQ-23122-4.4.3.3.1.2-004"]
def timerT (c : TClass) (stored : Option (Option Nat)) (minimum : Nat) : Option Nat :=
  match stored with
  | some none => none
  | some (some t) => some (max t minimum)
  | none => some (max c.default minimum)

theorem timerT_min (c : TClass) (stored : Option (Option Nat)) (m t : Nat)
    (h : timerT c stored m = some t) : m ≤ t := by
  unfold timerT at h
  split at h
  · cases h
  · cases h; exact Nat.le_max_right _ _
  · cases h; exact Nat.le_max_right _ _

/-- For a combination of the lower selection-priority list that is not in the
operator controlled list, T is PeriodicSearchTimerNonLSP during a window. -/
@[req "REQ-23122-4.4.3.3.1.1-011"]
def lowerPriorityT (t : Nat) (nonLsp : Option Nat) (inLowerOnly inWindow : Bool) : Nat :=
  if inLowerOnly && inWindow then nonLsp.getD t else t

/-! ## When the attempts are made -/

/-- The situation of the MS when a periodic attempt would be made. -/
structure AttemptContext where
  automatic : Bool := true
  roaming : Bool := true
  /-- Attached for emergency bearer services, registered for emergency services,
  or with an emergency PDU session or PDN connection. -/
  emergency : Bool := false
  idleOrInactive : Bool := true
  disasterRoaming : Bool := false
  deriving Repr

/-- Periodic attempts are only performed in automatic mode, while roaming, without
emergency services, in idle or RRC inactive. -/
@[req "REQ-23122-4.4.3.3.1.1-012" "REQ-23122-4.4.3.3.1.1-013" "REQ-23122-4.4.3.3.1.1-018"
  "REQ-23122-4.4.3.3.1.2-006"]
def mayAttempt (a : AttemptContext) : Bool :=
  a.automatic && (a.roaming || a.disasterRoaming) && !a.emergency && a.idleOrInactive

/-- The first attempt comes at least 2 minutes and at most T after switch on (or
after selecting a VPLMN with Fast First Higher Priority PLMN search). -/
@[req "REQ-23122-4.4.3.3.1.1-014" "REQ-23122-4.4.3.3.1.1-015" "REQ-23122-4.4.3.3.1.1-016"
  "REQ-23122-4.4.3.3.1.2-007"]
def firstDelayOk (delay t : Nat) : Bool := 2 ≤ delay && delay ≤ t

/-- Where the first attempt timer starts from. -/
@[req "REQ-23122-4.4.3.3.1.1-014"]
def firstAttemptTrigger (fastFirst switchOn selectedVplmn : Bool) : Bool :=
  switchOn || (fastFirst && selectedVplmn)

/-- Later attempts follow at T after the previous one, while in the VPLMN. -/
@[req "REQ-23122-4.4.3.3.1.1-017" "REQ-23122-4.4.3.3.1.2-008" "REQ-23122-4.4.3.3.1.2-009"]
def nextAttempt (last t : Nat) : Nat := last + t

/-- The conditions under which an attempt may be postponed. -/
inductive Postpone where
  | powerSaving
  | discontinuousCoverage
  | eMbms
  | broadcastMbs
  | eDrx
  | relaxedMonitoring
  | mico
  | unavailability
  | multicastMbsInactive
  | storeAndForwardWait
  deriving DecidableEq, Repr

/-- An attempt may be postponed while a listed condition holds; in disaster
roaming the two conditions of discontinuous coverage and the S&F wait timer are
not listed. -/
@[req "REQ-23122-4.4.3.3.1.1-019" "REQ-23122-4.4.3.3.1.1-020" "REQ-23122-4.4.3.3.1.1-021"
  "REQ-23122-4.4.3.3.1.1-022"]
def mayPostpone (disasterRoaming : Bool) : Postpone → Bool
  | .discontinuousCoverage | .storeAndForwardWait => !disasterRoaming
  | _ => true

@[req "REQ-23122-4.4.3.3.1.1-023" "REQ-23122-4.4.3.3.1.1-024" "REQ-23122-4.4.3.3.1.1-025"
  "REQ-23122-4.4.3.3.1.1-026"]
theorem mayPostpone_normal (p : Postpone) : mayPostpone false p = true := by cases p <;> rfl

@[req "REQ-23122-4.4.3.3.1.1-027" "REQ-23122-4.4.3.3.1.2-010" "REQ-23122-4.4.3.3.1.2-011"]
theorem mayPostpone_disaster (p : Postpone) (h1 : p ≠ .discontinuousCoverage)
    (h2 : p ≠ .storeAndForwardWait) : mayPostpone true p = true := by
  cases p <;> first | rfl | contradiction

/-! ## Disaster roaming (clause 4.4.3.3.1.2) -/

/-- A periodic attempt of an MS registered for disaster roaming: an allowable
candidate of the same country as the current PLMN, in automatic order. -/
@[req "REQ-23122-4.4.3.3.1.2-001" "REQ-23122-4.4.3.3.1.2-005" "REQ-23122-4.4.3.3.1.2-012"
  "REQ-23122-4.4.3.3.1.2-013"]
def disasterSearch (X : SelContext) (ch : Choices) (k : PeriodicContext) : Option Combo :=
  (X.order ch).find? fun c =>
    sameCountry c.plmn k.current.plmn ||
      (k.current.rat.isSatellite && k.shared k.current.plmn) ||
      (!k.current.rat.isSatellite && c.rat.isSatellite && k.shared c.plmn)

@[req "REQ-23122-4.4.3.3.1.2-014"]
theorem disasterSearch_seen (X : SelContext) (ch : Choices) (k : PeriodicContext) {c : Combo}
    (h : disasterSearch X ch k = some c) : X.seen c = true :=
  X.seen_of_mem_order ch (List.mem_of_find?_eq_some h)

/-! ## Investigation scan (clause 4.4.3.4) -/

/-- Conditions for the investigation scan. -/
structure ScanContext where
  voiceAndPacket : Bool := true
  indicatedOnSim : Bool := false
  automatic : Bool := true
  /-- The selected PLMN is already the highest prioritized one in the country. -/
  highestInCountry : Bool := false

/-- The scan is made by an MS capable of GSM voice and packet service, in
automatic mode, when the SIM indicates it and the selected PLMN is not already the
highest priority one. -/
@[req "REQ-23122-4.4.3.4-001" "REQ-23122-4.4.3.4-004" "REQ-23122-4.4.3.4-007"
  "REQ-23122-4.4.3.4-008"]
def mayInvestigate (c : ScanContext) : Bool :=
  c.voiceAndPacket && c.indicatedOnSim && c.automatic && !c.highestInCountry

/-- The combinations found by the scan: bullets i to iii without the GSM COMPACT
exclusion of voice capable MSs. -/
@[req "REQ-23122-4.4.3.4-002" "REQ-23122-4.4.3.4-003" "REQ-23122-4.4.3.4-005"
  "REQ-23122-4.4.3.4-006"]
def investigationList (X : SelContext) (ch : Choices) : List Combo :=
  let X' := { X with cfg := { X.cfg with voiceCapable := false } }
  X'.catI ch ++ X'.catII ++ X'.catIII

/-- What the scan results in: the higher priority PLMN is only shown to the user,
and the MS returns to the RPLMN. -/
structure ScanResult where
  indicated : Option PlmnId
  camped : PlmnId
  deriving Repr

@[req "REQ-23122-4.4.3.4-009" "REQ-23122-4.4.3.4-010" "REQ-23122-4.4.3.4-011"]
def investigate (rplmn : PlmnId) (higherWithoutVoice : Option PlmnId) : ScanResult :=
  { indicated := higherWithoutVoice, camped := rplmn }

theorem investigate_returns (rplmn : PlmnId) (p : Option PlmnId) :
    (investigate rplmn p).camped = rplmn := rfl

/-! ## Periodic attempts for signal level enhanced network selection (4.4.3.5) -/

/-- The value of TSENSE: at least 2 minutes and at most the largest T. -/
@[req "REQ-23122-4.4.3.5-001"]
def tsenseOk (tsense tMax : Nat) : Bool := 2 ≤ tsense && tsense ≤ tMax

/-- The averaging window is shorter than TSENSE. -/
@[req "REQ-23122-4.4.3.5-002"]
def windowOk (window tsense : Nat) : Bool := window < tsense

/-- The attempts are made in automatic mode without emergency services, in idle or
RRC inactive. -/
@[req "REQ-23122-4.4.3.5-003" "REQ-23122-4.4.3.5-004" "REQ-23122-4.4.3.5-009"]
def senseMayAttempt (a : AttemptContext) : Bool := a.automatic && !a.emergency && a.idleOrInactive

/-- The SENSE state: TSENSE running or not. -/
structure SenseState where
  tsenseRunning : Bool := false
  deriving DecidableEq, Repr

/-- What the MS observes. -/
inductive SenseEvent where
  /-- The current cell of the RPLMN is below the threshold. -/
  | belowThreshold
  /-- TSENSE expires; `ok` says the averaged quality reaches the threshold. -/
  | tsenseExpiry (ok : Bool)
  /-- Timer T expires while TSENSE runs; `ok` as above. -/
  | tExpiry (ok : Bool)
  /-- The RPLMN and every other allowable combination are below the threshold. -/
  | allBelow
  deriving DecidableEq, Repr

/-- What the MS then does. -/
inductive SenseAction where
  | stay
  /-- Attempt an allowable combination above the threshold. -/
  | search
  /-- Stop applying the threshold and repeat network selection. -/
  | stopAndReselect
  | performTExpiry
  | nothing
  deriving DecidableEq, Repr

/-- The behaviour of clause 4.4.3.5 b) to d). -/
@[req "REQ-23122-4.4.3.5-005" "REQ-23122-4.4.3.5-006" "REQ-23122-4.4.3.5-007"
  "REQ-23122-4.4.3.5-008"]
def senseStep (s : SenseState) : SenseEvent → SenseState × SenseAction
  | .belowThreshold => ({ tsenseRunning := true }, .nothing)
  | .tsenseExpiry true => ({ tsenseRunning := false }, .stay)
  | .tsenseExpiry false => ({ tsenseRunning := false }, .search)
  | .tExpiry false =>
    if s.tsenseRunning then ({ tsenseRunning := false }, .search) else (s, .performTExpiry)
  | .tExpiry true => (s, .performTExpiry)
  | .allBelow => ({ tsenseRunning := false }, .stopAndReselect)

/-- The attempts may be postponed, and are restricted to the same country with
the exceptions for shared MCCs. -/
@[req "REQ-23122-4.4.3.5-010" "REQ-23122-4.4.3.5-011"]
def sensePostpone (p : Postpone) : Bool := mayPostpone false p

@[req "REQ-23122-4.4.3.5-012" "REQ-23122-4.4.3.5-013" "REQ-23122-4.4.3.5-014"
  "REQ-23122-4.4.3.5-015"]
def senseCountryOk (X : SelContext) (k : PeriodicContext) (c : Combo) : Bool :=
  X.countryOk k c

@[req "REQ-23122-4.4.3.5-016"]
theorem senseCountryOk_lower (X : SelContext) (k : PeriodicContext) (c : Combo)
    (hl : X.inLower k = true) (hc : X.lowerCombos.contains c = true) (hs : k.shared c.plmn = true) :
    senseCountryOk X k c = true := by
  simp [senseCountryOk, SelContext.countryOk, hl, hs, List.contains_iff_mem.mp hc]

end FiveGLean.TS23122
