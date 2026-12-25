/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AreaLists

/-!
# TS 24.301 clauses 4.9 to 4.11.3: NB-IoT, satellite E-UTRAN disabling and satellite access

Computable model of the disabling of the NB-IoT and satellite E-UTRAN capabilities, the MUSIM
features, the lists of PLMNs not allowed at the present UE location and the TAI selection among
several TACs. Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Satellite

open FiveGLean.Spec
open FiveGLean.TS24301.Areas (Tai)

/-! ## Disabling the NB-IoT capability (clause 4.9) -/

/-- The UE that is disabling its NB-IoT capability. -/
structure NbUe where
  supportsDisabling : Bool
  nbS1Mode : Bool
  disabling : Bool
  deriving DecidableEq, Repr

/-- What can be found. -/
structure Found where
  /-- E-UTRAN, or satellite E-UTRAN via "WB-E-UTRAN(LEO)", "(MEO)" or "(GEO)", of the registered
  or an equivalent PLMN. -/
  eutraOfRegisteredOrEquivalent : Bool
  /-- GERAN, UTRAN, or NG-RAN with N1 mode not disabled, of the registered or an equivalent
  PLMN. -/
  otherRatOfRegisteredOrEquivalent : Bool
  registeredPlmn : Bool
  otherAllowedCombination : Bool
  deriving DecidableEq, Repr

/-- A step of the UE after disabling NB-IoT. -/
inductive Step where
  | selectEutra
  | selectOtherRat
  | performPlmnSelection
  | selectOtherRatOfChosenPlmn
  | stayWithNbIotDisabled
  | reenableAndStayInNbIot
  deriving DecidableEq, Repr

/-- The steps open to the UE, in the order of the list; an empty list when the rule does not
apply. -/
@[req "REQ-24301-4.9-001", req "REQ-24301-4.9-002", req "REQ-24301-4.9-003",
  req "REQ-24301-4.9-004"]
def nbDisablingSteps (u : NbUe) (f : Found) : List Step :=
  if !(u.supportsDisabling && u.nbS1Mode && u.disabling) then []
  else if f.eutraOfRegisteredOrEquivalent then [.selectEutra]
  else if f.otherRatOfRegisteredOrEquivalent && f.registeredPlmn then [.selectOtherRat]
  else if f.otherAllowedCombination then [.performPlmnSelection, .selectOtherRatOfChosenPlmn]
  else [.stayWithNbIotDisabled, .reenableAndStayInNbIot]

/-- A PLMN and RAT combination that could be selected. -/
structure Combination where
  plmn : Nat
  rat : Nat
  providesNonEps : Bool
  deriving DecidableEq, Repr

/-- After re-enabling in place, the combinations that the UE may periodically attempt to select:
the other ones that can provide non-EPS services. -/
@[req "REQ-24301-4.9-005"]
def periodicScan (s : Step) (current : Combination) (available : List Combination) :
    List Combination :=
  if s = .reenableAndStayInNbIot then
    available.filter fun c => c.providesNonEps && c != current
  else []

/-- The occasions on which the capability must come back. -/
inductive Occasion where
  | plmnSelection (alreadyReenabledByTheSteps : Bool)
  | powerOffAndOn
  | usimRemoved
  deriving DecidableEq, Repr

/-- A disabled NB-IoT capability is re-enabled on a PLMN selection, power off and on, or USIM
removal. -/
@[req "REQ-24301-4.9-007", req "REQ-24301-4.9-008", req "REQ-24301-4.9-009"]
def mustReenable (nbIotDisabled : Bool) (o : Occasion) : Bool :=
  nbIotDisabled &&
    match o with
    | .plmnSelection done => !done
    | .powerOffAndOn | .usimRemoved => true

/-- A timer for enabling may be started on disabling. -/
@[req "REQ-24301-4.9-014"]
def enableTimer (disabled : Bool) (implementationValue : Option Nat) : Option Nat :=
  if disabled then implementationValue else none

/-- On expiry of that timer the UE may enable the capability. -/
@[req "REQ-24301-4.9-015"]
def mayReenableOnExpiry (timerStarted expired : Bool) : Bool := timerStarted && expired

/-- The reject messages. -/
inductive Reject where
  | attachReject
  | tauReject
  | serviceReject
  deriving DecidableEq, Repr

/-- After an ATTACH or TRACKING AREA UPDATE REJECT with #15 and "NB-IoT not allowed" that
answers an access to NB-IoT, the UE may disable the capability. -/
@[req "REQ-24301-4.9-010"]
def mayDisableNbAfterReject (nbS1Mode : Bool) (m : Reject) (cause : Nat)
    (nbIotNotAllowed requestedNbIot : Bool) : Bool :=
  nbS1Mode && (m == .attachReject || m == .tauReject) && cause == 15 && nbIotNotAllowed &&
    requestedNbIot

/-- What disabling does. -/
structure Disabled where
  asLayersIndicated : Bool
  memorized : List Nat
  deriving DecidableEq, Repr

/-- Disabling after such a reject, for a UE that takes the option: the access stratum is told and
the PLMN is memorized for later PLMN selections. -/
@[req "REQ-24301-4.9-011", req "REQ-24301-4.9-012"]
def disableNbAfterReject (nbS1Mode : Bool) (m : Reject) (cause : Nat)
    (nbIotNotAllowed requestedNbIot takesOption : Bool) (memory : List Nat) (plmn : Nat) :
    Option Disabled :=
  if mayDisableNbAfterReject nbS1Mode m cause nbIotNotAllowed requestedNbIot && takesOption then
    some ⟨true, plmn :: memory⟩
  else none

/-- The memorized identities that later PLMN selections take as input. -/
def plmnSelectionInput (memory : List Nat) : List Nat := memory

/-! ## Disabling the satellite E-UTRAN capability (clause 4.9A) -/

/-- The satellite state of the UE. -/
structure SatelliteState where
  accessEnabled : Bool
  memory : List Nat
  timerFor : Option Nat := none
  deriving DecidableEq, Repr

/-- Disabling, only in EMM-IDLE mode: the PLMN is memorized and the access capability may be
disabled. -/
@[req "REQ-24301-4.9A-001", req "REQ-24301-4.9A-002", req "REQ-24301-4.9A-003"]
def disableSatellite (idle : Bool) (plmn : Nat) (s : SatelliteState) : List SatelliteState :=
  if idle then
    [{ s with memory := plmn :: s.memory, accessEnabled := false },
      { s with memory := plmn :: s.memory }]
  else []

/-- Every way of disabling leaves the PLMN as input of later PLMN selections. -/
@[req "REQ-24301-4.9A-004"]
theorem satellite_memory_used (plmn : Nat) (s : SatelliteState) :
    ∀ t ∈ disableSatellite true plmn s, plmn ∈ plmnSelectionInput t.memory := by
  intro t ht
  simp [disableSatellite] at ht
  rcases ht with rfl | rfl <;> simp [plmnSelectionInput]

/-- The UE may start the enabling timer for a memorized PLMN. -/
def satelliteTimerChoices (plmn : Nat) (s : SatelliteState) : List SatelliteState :=
  [s, { s with timerFor := some plmn }]

/-- On expiry the PLMN of the timer leaves the memory. -/
def onSatelliteTimer (s : SatelliteState) : SatelliteState :=
  match s.timerFor with
  | some p => { s with memory := s.memory.filter (· ≠ p), timerFor := none }
  | none => s

/-- The timer is optional, and once it expires the PLMN is removed. -/
@[req "REQ-24301-4.9A-005"]
theorem satellite_timer (plmn : Nat) (s : SatelliteState) :
    s ∈ satelliteTimerChoices plmn s ∧
      plmn ∉ (onSatelliteTimer { s with timerFor := some plmn }).memory := by
  simp [satelliteTimerChoices, onSatelliteTimer]

/-! ## MUSIM and satellite support (clauses 4.10 and 4.11.1) -/

/-- The MUSIM features. -/
inductive Feature where
  | connectionRelease
  | pagingIndication
  | rejectPaging
  | pagingRestriction
  | pagingTiming
  deriving DecidableEq, Repr

/-- A normal tracking area updating with the MUSIM features that the UE indicates. -/
structure NormalTau where
  indicated : List Feature
  deriving DecidableEq, Repr

/-- A UE that stops being a MUSIM UE and had negotiated features initiates an update indicating
none. -/
@[req "REQ-24301-4.10-002"]
def onMusimCondition (stillMusimUe : Bool) (negotiated : List Feature) : Option NormalTau :=
  if !stillMusimUe && !negotiated.isEmpty then some ⟨[]⟩ else none

/-! ## PLMNs not allowed at the present UE location (clause 4.11.2) -/

/-- An entry: PLMN, access technology and the running timer. -/
structure Entry where
  plmn : Nat
  rat : Nat
  remaining : Nat
  deriving DecidableEq, Repr

/-- The two accesses and the two lists. -/
inductive Access where
  | satelliteEutra
  | eutra
  deriving DecidableEq, Repr

/-- "PLMNs not allowed to operate at the present UE location" and its "LSP" counterpart. -/
inductive ListKind where
  | plmnList
  | lspList
  deriving DecidableEq, Repr

/-- The number of entries that a list accommodates: the implementation choice, and never fewer than
three. -/
@[req "REQ-24301-4.11.2-010"]
def listCapacity (implementation : Nat) : Nat := max 3 implementation

/-- The timer of a new entry: at least the lower bound given by the network, else the
implementation value. -/
@[req "REQ-24301-4.11.2-005", req "REQ-24301-4.11.2-009"]
def timerFor (lowerBound : Option Nat) (chosen : Nat) : Nat := max (lowerBound.getD 0) chosen

/-- Whether an entry is replaced by a new one of the same list. -/
def sameEntry (k : ListKind) (new old : Entry) : Bool :=
  old.plmn == new.plmn && (k == .plmnList || old.rat == new.rat)

/-- Insert: delete the entry of the same PLMN, or PLMN and access technology, then the oldest
when the list is still full. -/
@[req "REQ-24301-4.11.2-003", req "REQ-24301-4.11.2-007"]
def insert (k : ListKind) (capacity : Nat) (l : List Entry) (e : Entry) : List Entry :=
  let rest := l.filter fun x => !sameEntry k e x
  (if rest.length < capacity then rest else rest.drop 1) ++ [e]

/-- A full list without an entry to replace loses its oldest entry, the first one. -/
@[req "REQ-24301-4.11.2-011"]
theorem insert_full (k : ListKind) (capacity : Nat) (l : List Entry) (e : Entry)
    (hfull : l.length = capacity) (hnew : ∀ x ∈ l, sameEntry k e x = false) :
    insert k capacity l e = l.tail ++ [e] := by
  have h : l.filter (fun x => !sameEntry k e x) = l :=
    List.filter_eq_self.2 (by simpa using hnew)
  simp [insert, h, hfull]

/-- The two lists that the UE stores. -/
structure NotAllowedLists where
  plmnList : List Entry := []
  lspList : List Entry := []
  deriving DecidableEq, Repr

/-- The UE stores a new entry, in the list of the access over which #78 was received, and starts
its timer with a value not below the lower bound that the network gave. -/
@[req "REQ-24301-4.11.2-002", req "REQ-24301-4.11.2-006", req "REQ-24301-4.11.2-004",
  req "REQ-24301-4.11.2-008"]
def storeEntry (access : Access) (implementationSize : Nat) (lists : NotAllowedLists)
    (plmn rat : Nat) (lowerBound : Option Nat) (chosen : Nat) : NotAllowedLists :=
  let e : Entry := ⟨plmn, rat, timerFor lowerBound chosen⟩
  let capacity := listCapacity implementationSize
  match access with
  | .satelliteEutra => { lists with plmnList := insert .plmnList capacity lists.plmnList e }
  | .eutra => { lists with lspList := insert .lspList capacity lists.lspList e }

/-- The messages that can carry EMM cause #78. -/
inductive Cause78Message where
  | attachReject
  | tauReject
  | serviceReject
  | detachRequest
  | other
  deriving DecidableEq, Repr

/-- The UE may be rejected with #78 in the four messages. -/
@[req "REQ-24301-4.11.2-001"]
def mayCarryCause78 (m : Cause78Message) : Bool := m != .other

/-- A successful registration, and whether it is on a 4G PLMN and access technology combination
with specific satellite features. -/
structure Registration where
  plmn : Nat
  satelliteFeatures4g : Bool
  deriving DecidableEq, Repr

/-- An entry leaves on expiry of its timer, or on successful registration with its PLMN over such a
4G combination, unless the UE is attached for emergency bearer services. -/
@[req "REQ-24301-4.11.2-012", req "REQ-24301-4.11.2-013", req "REQ-24301-4.11.2-014"]
def removes (e : Entry) (registered : Option Registration) (emergency : Bool) : Bool :=
  e.remaining = 0 ||
    (registered.any (fun r => r.satelliteFeatures4g && r.plmn == e.plmn) && !emergency)

/-- An entry may leave when the UE is far enough from where the cause was received. -/
@[req "REQ-24301-4.11.2-015", req "REQ-24301-4.11.2-016"]
def mayRemoveFar (locationKnown entryHasLocation : Bool) (distance threshold : Nat) : Bool :=
  locationKnown && entryHasLocation && threshold < distance

/-- Removal in EMM-DEREGISTERED.LIMITED-SERVICE starts a PLMN selection. -/
@[req "REQ-24301-4.11.2-017"]
def selectionAfterRemoval (limitedService removed : Bool) : Bool := limitedService && removed

/-- Lists survive switch off with the IMSI, and go with the USIM. -/
@[req "REQ-24301-4.11.2-019"]
def atEvent (l : List Entry) (usimRemoved : Bool) : List Entry := if usimRemoved then [] else l

/-- What the UE keeps in non-volatile memory. -/
structure NonVolatile where
  imsi : Nat
  plmnList : List Entry
  lspList : List Entry
  deriving DecidableEq, Repr

/-- At switch off both lists are kept together with the IMSI. -/
@[req "REQ-24301-4.11.2-018"]
def keptAtSwitchOff (switchedOff : Bool) (imsi : Nat) (plmnList lspList : List Entry) :
    Option NonVolatile :=
  if switchedOff then some ⟨imsi, plmnList, lspList⟩ else none

/-- A timer that ran at switch off, at switch on with the same USIM: restarted with `t1 - t`, or
with `t1` when `t` is unknown. -/
@[req "REQ-24301-4.11.2-020", req "REQ-24301-4.11.2-021", req "REQ-24301-4.11.2-022"]
def resumeAtSwitchOn (runningAtSwitchOff : Option Nat) (sameUsim : Bool) (elapsed : Option Nat) :
    Option Nat :=
  match runningAtSwitchOff with
  | none => none
  | some t1 =>
    if !sameUsim then none
    else match elapsed with
      | none => some t1
      | some t => if t < t1 then some (t1 - t) else none

/-! ## TAI selection among several TACs (clause 4.11.3) -/

/-- The TAIs of the current PLMN with each of the TACs. -/
def constructTais (plmn : Nat) (tacs : List Nat) : List Tai := tacs.map (⟨plmn, ·⟩)

/-- The TAIs among which the UE selects, all equal: those of the TAI list, else those in neither
forbidden list, else all. -/
@[req "REQ-24301-4.11.3-003", req "REQ-24301-4.11.3-004", req "REQ-24301-4.11.3-007",
  req "REQ-24301-4.11.3-008"]
def candidates (tais : List Tai) (inList forbidden : Tai → Bool) : List Tai :=
  if tais.any inList then tais.filter inList
  else if tais.any (fun t => !forbidden t) then tais.filter fun t => !forbidden t
  else tais

/-- The TAIs that the UE may select: the one best representing its location when it can tell,
else any candidate. -/
def selectable (best : Option Tai) (c : List Tai) : List Tai :=
  match best with
  | some b => if b ∈ c then [b] else c
  | none => c

/-- The UE constructs the TAIs from the TACs and selects among the candidates. -/
@[req "REQ-24301-4.11.3-002"]
def selectFromTacs (plmn : Nat) (tacs : List Nat) (inList forbidden : Tai → Bool)
    (best : Option Tai) : List Tai :=
  selectable best (candidates (constructTais plmn tacs) inList forbidden)

/-- With a TAI in the TAI list: the best one if the UE can tell, else any of the list. -/
@[req "REQ-24301-4.11.3-005", req "REQ-24301-4.11.3-006"]
theorem select_in_tai_list (tais : List Tai) (inList forbidden : Tai → Bool)
    (h : tais.any inList = true) :
    (∀ b ∈ tais, inList b = true →
        selectable (some b) (candidates tais inList forbidden) = [b]) ∧
      selectable none (candidates tais inList forbidden) = tais.filter inList := by
  refine ⟨fun b hb hl => ?_, by simp [selectable, candidates, h]⟩
  simp [selectable, candidates, h, List.mem_filter, hb, hl]

/-- No TAI in the list but some not forbidden: the best of those if the UE can tell, else any of
them. -/
@[req "REQ-24301-4.11.3-009", req "REQ-24301-4.11.3-010"]
theorem select_not_forbidden (tais : List Tai) (inList forbidden : Tai → Bool)
    (hl : tais.any inList = false) (h : tais.any (fun t => !forbidden t) = true) :
    (∀ b ∈ tais, forbidden b = false →
        selectable (some b) (candidates tais inList forbidden) = [b]) ∧
      selectable none (candidates tais inList forbidden) = tais.filter fun t => !forbidden t := by
  refine ⟨fun b hb hf => ?_, by simp [selectable, candidates, hl, h]⟩
  simp [selectable, candidates, hl, h, List.mem_filter, hb, hf]

/-- All TAIs forbidden: all are equal, the best one if the UE can tell, else any. -/
@[req "REQ-24301-4.11.3-011", req "REQ-24301-4.11.3-012", req "REQ-24301-4.11.3-013"]
theorem select_all_forbidden (tais : List Tai) (inList forbidden : Tai → Bool)
    (hl : tais.any inList = false) (h : tais.any (fun t => !forbidden t) = false) :
    candidates tais inList forbidden = tais ∧
      (∀ b ∈ tais, selectable (some b) (candidates tais inList forbidden) = [b]) ∧
      selectable none (candidates tais inList forbidden) = tais := by
  have hc : candidates tais inList forbidden = tais := by simp [candidates, hl, h]
  refine ⟨hc, fun b hb => by simp [selectable, hc, hb], by simp [selectable, hc]⟩

/-- When the selection runs. -/
@[req "REQ-24301-4.11.3-015", req "REQ-24301-4.11.3-016", req "REQ-24301-4.11.3-017"]
def reselects (received listsUpdated campedWithSeveral : Bool) : Bool :=
  received || (campedWithSeveral && listsUpdated)

/-- The selected TAI is the current one. -/
@[req "REQ-24301-4.11.3-014"]
def currentTai (selected : Option Tai) (previous : Tai) : Tai := selected.getD previous

end FiveGLean.TS24301.Satellite
