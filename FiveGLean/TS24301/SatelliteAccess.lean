/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 4.9 to 4.11.3: NB-IoT, satellite E-UTRAN disabling and satellite access

Computable model of the disabling of the NB-IoT and satellite E-UTRAN capabilities, the MUSIM
features, the lists of PLMNs not allowed at the present UE location and the TAI selection among
several TACs. Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Satellite

open FiveGLean.Spec

/-! ## Disabling the NB-IoT capability (clause 4.9) -/

/-- What the UE does after disabling NB-IoT. -/
inductive Plan where
  | selectEutraOfRegisteredOrEquivalent
  | otherRatOfPlmn
  | reenableAndStay
  deriving DecidableEq, Repr

/-- The preferred plan, with the two implementation options. -/
@[req "REQ-24301-4.9-001", req "REQ-24301-4.9-002", req "REQ-24301-4.9-003",
  req "REQ-24301-4.9-004"]
def plan (chooseOtherRat noCombination : Bool) : Plan :=
  if noCombination then .reenableAndStay
  else if chooseOtherRat then .otherRatOfPlmn else .selectEutraOfRegisteredOrEquivalent

/-- After re-enabling in place the UE may scan for non-EPS services at an implementation period. -/
@[req "REQ-24301-4.9-005", req "REQ-24301-4.9-006"]
def periodicScan (p : Plan) (interval : Option Nat) : Option Nat :=
  if p = .reenableAndStay then interval else none

/-- The occasions on which the capability comes back. -/
inductive Occasion where
  | plmnSelection (alreadyReenabled : Bool)
  | powerCycle
  | usimRemoved
  | timerExpiry
  deriving DecidableEq, Repr

/-- Re-enable on PLMN selection, power cycle, USIM removal, and optionally on timer expiry. -/
@[req "REQ-24301-4.9-007", req "REQ-24301-4.9-008", req "REQ-24301-4.9-009",
  req "REQ-24301-4.9-015"]
def reenables (timerUsed : Bool) : Occasion → Bool
  | .plmnSelection done => !done
  | .powerCycle | .usimRemoved => true
  | .timerExpiry => timerUsed

/-- A timer for enabling may be started on disabling. -/
@[req "REQ-24301-4.9-014"]
def enableTimer (disabled : Bool) (implementationValue : Option Nat) : Option Nat :=
  if disabled then implementationValue else none

/-- What the access stratum and the PLMN memory receive on cause #15 with "NB-IoT not allowed". -/
structure Memo where
  asLayersTold : Bool
  plmns : List Nat
  deriving DecidableEq, Repr

/-- The optional actions of the UE after that reject. -/
@[req "REQ-24301-4.9-010", req "REQ-24301-4.9-011", req "REQ-24301-4.9-012"]
def onNbNotAllowed (cause : Nat) (extendedNbNotAllowed : Bool) (m : Memo) (plmn : Nat) : Memo :=
  if cause = 15 && extendedNbNotAllowed then ⟨true, plmn :: m.plmns⟩ else m

/-- A connected UE releases the NAS signalling locally before selecting E-UTRAN. -/
@[req "REQ-24301-4.9-013"]
def releaseBeforeSelecting (connected : Bool) : Bool := connected

/-! ## Disabling the satellite E-UTRAN capability (clause 4.9A) -/

/-- Disabling only in EMM-IDLE mode, with the PLMN memorised for later PLMN selections. -/
@[req "REQ-24301-4.9A-001", req "REQ-24301-4.9A-002", req "REQ-24301-4.9A-003",
  req "REQ-24301-4.9A-004"]
def disableSatellite (idle : Bool) (memory : List Nat) (plmn : Nat) : Option (List Nat) :=
  if idle then some (plmn :: memory) else none

/-- On expiry of the enabling timer the PLMN leaves the memory. -/
@[req "REQ-24301-4.9A-005"]
def onSatelliteTimer (memory : List Nat) (plmn : Nat) : List Nat := memory.filter (· ≠ plmn)

/-! ## MUSIM and satellite support (clauses 4.10 and 4.11.1) -/

/-- The MUSIM features. -/
inductive Feature where
  | connectionRelease
  | pagingIndication
  | rejectPaging
  | pagingRestriction
  | pagingTiming
  deriving DecidableEq, Repr

/-- The supported features; a UE no longer a MUSIM UE that negotiated any sends a tracking area
update saying none is supported. -/
@[req "REQ-24301-4.10-001", req "REQ-24301-4.10-002"]
def onStopBeingMusim (negotiated : List Feature) : Option (List Feature) :=
  if negotiated.isEmpty then none else some []

/-- Satellite access in WB-S1 or NB-S1 mode, with mobility restrictions enforced by the MME. -/
@[req "REQ-24301-4.11.1-001", req "REQ-24301-4.11.1-002"]
def mmeRestricts (satellite restrictionPolicy : Bool) : Bool := satellite && restrictionPolicy

/-! ## PLMNs not allowed at the present UE location (clause 4.11.2) -/

/-- An entry: PLMN, access technology (0 for the PLMN list) and the running timer. -/
structure Entry where
  plmn : Nat
  rat : Nat
  remaining : Nat
  deriving DecidableEq, Repr

/-- Each list holds three or more entries. -/
@[req "REQ-24301-4.11.2-010"]
def capacity : Nat := 3

/-- The timer of a new entry: at least the lower bound given by the network, else the
implementation value. -/
@[req "REQ-24301-4.11.2-004", req "REQ-24301-4.11.2-005", req "REQ-24301-4.11.2-008",
  req "REQ-24301-4.11.2-009"]
def timerFor (lowerBound : Option Nat) (chosen : Nat) : Nat := max (lowerBound.getD 0) chosen

/-- Insert into the PLMN list: replace the entry of the same PLMN, drop the oldest when full. -/
@[req "REQ-24301-4.11.2-002", req "REQ-24301-4.11.2-003", req "REQ-24301-4.11.2-006",
  req "REQ-24301-4.11.2-007"]
def insert (byRat : Bool) (l : List Entry) (e : Entry) : List Entry :=
  let rest := l.filter fun x => !(x.plmn = e.plmn && (!byRat || x.rat = e.rat))
  (if rest.length < capacity then rest else rest.drop 1) ++ [e]

@[req "REQ-24301-4.11.2-011"]
theorem insert_length_le (byRat : Bool) (l : List Entry) (e : Entry) (h : l.length ≤ capacity) :
    (insert byRat l e).length ≤ capacity := by
  have hf := List.length_filter_le (fun x => !(x.plmn = e.plmn && (!byRat || x.rat = e.rat))) l
  unfold insert
  simp only [capacity] at h ⊢
  generalize (l.filter fun x => !(x.plmn = e.plmn && (!byRat || x.rat = e.rat))) = r at hf ⊢
  by_cases hc : r.length < 3 <;> simp [hc] <;> omega

/-- EMM cause #78 in a reject or detach request. -/
@[req "REQ-24301-4.11.2-001"]
def stores (cause : Nat) : Bool := cause = 78

/-- An entry leaves on successful registration with its PLMN (except emergency) or expiry. -/
@[req "REQ-24301-4.11.2-012", req "REQ-24301-4.11.2-013", req "REQ-24301-4.11.2-014"]
def removes (e : Entry) (registered : Option Nat) (emergency : Bool) : Bool :=
  e.remaining = 0 || (registered = some e.plmn && !emergency)

/-- An entry may leave when the UE is far enough from where the cause was received. -/
@[req "REQ-24301-4.11.2-015", req "REQ-24301-4.11.2-016"]
def mayRemoveFar (locationKnown entryHasLocation : Bool) (distance threshold : Nat) : Bool :=
  locationKnown && entryHasLocation && threshold < distance

/-- Removal in EMM-DEREGISTERED.LIMITED-SERVICE starts a PLMN selection. -/
@[req "REQ-24301-4.11.2-017"]
def selectionAfterRemoval (limitedService removed : Bool) : Bool := limitedService && removed

/-- Lists survive switch off with the IMSI, and go with the USIM. -/
@[req "REQ-24301-4.11.2-018", req "REQ-24301-4.11.2-019"]
def atEvent (l : List Entry) (usimRemoved : Bool) : List Entry := if usimRemoved then [] else l

/-- After switch on, the timer of an entry resumes: `t1` left and `t` elapsed if known. -/
@[req "REQ-24301-4.11.2-020", req "REQ-24301-4.11.2-021", req "REQ-24301-4.11.2-022"]
def resume (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-! ## TAI selection among several TACs (clause 4.11.3) -/

/-- Pick the one best representing the location if known, else the implementation choice (the
first one). -/
@[req "REQ-24301-4.11.3-005", req "REQ-24301-4.11.3-006", req "REQ-24301-4.11.3-009",
  req "REQ-24301-4.11.3-010"]
def pick (best : Option Nat) (l : List Nat) : Option Nat :=
  match best with
  | some b => if b ∈ l then some b else l.head?
  | none => l.head?

/-- Construct the TAIs and prefer the TAI list, then the not forbidden ones, then any. -/
@[req "REQ-24301-4.11.3-002", req "REQ-24301-4.11.3-003", req "REQ-24301-4.11.3-004",
  req "REQ-24301-4.11.3-007"]
def select (tacs : List Nat) (inList forbidden : Nat → Bool) (best : Option Nat) : Option Nat :=
  if tacs.any inList then pick best (tacs.filter inList)
  else if tacs.any (fun t => !forbidden t) then pick best (tacs.filter fun t => !forbidden t)
  else pick best tacs

/-- The rules for TAIs that are all forbidden or among several allowed ones, and the current
TAI. -/
@[req "REQ-24301-4.11.3-008", req "REQ-24301-4.11.3-011", req "REQ-24301-4.11.3-012",
  req "REQ-24301-4.11.3-013"]
def selectAllForbidden (tacs : List Nat) (best : Option Nat) : Option Nat := pick best tacs

/-- When the selection runs. -/
@[req "REQ-24301-4.11.3-001", req "REQ-24301-4.11.3-015", req "REQ-24301-4.11.3-016",
  req "REQ-24301-4.11.3-017"]
def reselects (received listsUpdated campedWithSeveral : Bool) : Bool :=
  received || (campedWithSeveral && listsUpdated)

/-- The selected TAI is the current one. -/
@[req "REQ-24301-4.11.3-014"]
def currentTai (selected : Option Nat) (previous : Nat) : Nat := selected.getD previous

end FiveGLean.TS24301.Satellite
