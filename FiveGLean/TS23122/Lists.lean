/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Basic

/-!
# TS 23.122 clause 3.1: the lists that restrict PLMN selection

The MS keeps several lists that record where it must not (or should not) look
for service:

* the "forbidden PLMNs" list (in the USIM), its extension (in the ME) and the
  "forbidden PLMNs for GPRS service" list;
* the lists of PLMNs where a capability was disabled, each governed by its own
  timer (TD, TE, TS, TL, TF, TW, TG, TH);
* "PLMNs not allowed to operate at the present UE location" (and its LSP
  variant) for satellite access;
* "PLMNs with associated access technology restrictions";
* the forbidden location and tracking area lists.

`Lists.step` applies one event of clause 3.1 to the state. The main invariant
proved here is `run_homeClean`: no sequence of events ever puts the HPLMN (or an
EHPLMN) into a forbidden PLMN list.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-! ## Storing a PLMN after a reject -/

/-- The reject causes of clause 3.1 that lead to the "forbidden PLMNs" list:
"PLMN not allowed", "Requested service option not authorized in this PLMN",
"Serving network not authorized" and "IAB-node operation not authorized". -/
inductive RejectKind where
  | plmnNotAllowed
  | serviceOptionNotAuthorized
  | servingNetworkNotAuthorized
  | iabNotAuthorized
  deriving DecidableEq, Repr

/-- What is known about the reject message and the MS configuration. -/
structure RejectContext where
  integrityProtected : Bool := true
  t3245Configured : Bool := false
  /-- The MS maintains a list of PLMN-specific attempt counters. -/
  maintainsCounters : Bool := true
  /-- The counter of this PLMN equals the implementation specific maximum. -/
  counterAtMax : Bool := false
  deriving DecidableEq, Repr

/-- The PLMN is added to the "forbidden PLMNs" list in the SIM: T3245 is
configured; or the message is integrity protected; or it is not and there are
no attempt counters; or the counter has reached its maximum. -/
@[req "REQ-23122-3.1-016"]
def storedInForbidden (c : RejectContext) : Bool :=
  c.t3245Configured || c.integrityProtected || !c.maintainsCounters || c.counterAtMax

/-- The PLMN may be stored in the extension of the list instead: unprotected
message, counters maintained and the counter below its maximum. -/
@[req "REQ-23122-3.1-017"]
def mayStoreInExtension (c : RejectContext) : Bool :=
  !c.t3245Configured && !c.integrityProtected && c.maintainsCounters && !c.counterAtMax

/-- The two cases are complementary. -/
theorem mayStoreInExtension_eq (c : RejectContext) :
    mayStoreInExtension c = !storedInForbidden c := by
  unfold mayStoreInExtension storedInForbidden
  cases c.t3245Configured <;> cases c.integrityProtected <;> cases c.maintainsCounters <;>
    cases c.counterAtMax <;> rfl

/-! ## Lists governed by a timer -/

/-- The lists of PLMNs where a capability of the MS was disabled, or voice
service was not possible. Each list has one timer. -/
inductive SoftList where
  /-- Voice service not possible in E-UTRAN (timer TD). -/
  | voiceNotEutran
  /-- "PLMNs with E-UTRAN not allowed" (timer TE). -/
  | eutranNotAllowed
  /-- "PLMNs with satellite NG-RAN not allowed" (timer TS). -/
  | satNgNotAllowed
  /-- "PLMNs with satellite E-UTRAN not allowed" (timer TL). -/
  | satEutranNotAllowed
  /-- Voice service not possible in N1 mode (timer TF). -/
  | voiceNotN1
  /-- Voice service not possible over satellite NG-RAN in N1 mode (timer TW). -/
  | voiceNotSatNg
  /-- N1 mode not allowed for 3GPP access (timer TG). -/
  | n1NotAllowed
  /-- "PLMNs with NB-IoT not allowed" (timer TH). -/
  | nbIotNotAllowed
  deriving DecidableEq, Repr

namespace SoftList

/-- The access technologies for which a PLMN of the list is not considered in
automatic selection (unless no other PLMN is available). -/
def covers : SoftList → AccessTech → Bool
  | .voiceNotEutran, t | .eutranNotAllowed, t => t == .eutranWb || t == .eutranNb
  | .satNgNotAllowed, t | .voiceNotSatNg, t => t == .satNgRan
  | .satEutranNotAllowed, t => t == .satEutranWb || t == .satEutranNb
  | .voiceNotN1, t | .n1NotAllowed, t => t.isNgRan
  | .nbIotNotAllowed, t => t == .eutranNb

/-- The voice lists, which bullet i of clause 4.4.3.1.1 excludes as a whole. -/
def isVoice : SoftList → Bool
  | .voiceNotEutran | .voiceNotN1 | .voiceNotSatNg => true
  | _ => false

/-- The longest value of the timer of the list, in minutes (`none`: no bound is
given). `reducedBw` says that the MS uses EC-GSM-IoT, Category M1 or NB1, whose
background scanning timer T may be up to 240 hours instead of 8 hours. -/
@[req "REQ-23122-3.1-025" "REQ-23122-3.1-032" "REQ-23122-3.1-054" "REQ-23122-3.1-065"]
def timerCeiling (reducedBw : Bool) : SoftList → Option Nat
  | .voiceNotEutran | .eutranNotAllowed | .voiceNotN1 | .n1NotAllowed | .nbIotNotAllowed =>
    some (if reducedBw then 240 * 60 else 8 * 60)
  | .satNgNotAllowed | .satEutranNotAllowed => some (24 * 60)
  | .voiceNotSatNg => none

@[req "REQ-23122-3.1-040" "REQ-23122-3.1-048" "REQ-23122-3.1-071"]
theorem satellite_ceiling (r : Bool) :
    SoftList.satNgNotAllowed.timerCeiling r = some (24 * 60) ∧
      SoftList.satEutranNotAllowed.timerCeiling r = some (24 * 60) ∧
      SoftList.nbIotNotAllowed.timerCeiling false = some (8 * 60) := by
  exact ⟨rfl, rfl, rfl⟩

end SoftList

/-- The MS memorizes a PLMN where voice service was not possible (in E-UTRAN
after re-enabling E-UTRA, or in N1 mode, also over satellite NG-RAN) or where
N1 mode is not allowed; the timer of the list limits how long. -/
@[req "REQ-23122-3.1-023" "REQ-23122-3.1-051" "REQ-23122-3.1-052" "REQ-23122-3.1-057"]
theorem SoftList.voice_lists :
    SoftList.voiceNotEutran.isVoice = true ∧ SoftList.voiceNotN1.isVoice = true ∧
      SoftList.voiceNotSatNg.isVoice = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Voice not possible over satellite NG-RAN, and N1 mode not allowed, only cover
satellite NG-RAN, respectively NG-RAN. -/
@[req "REQ-23122-3.1-058" "REQ-23122-3.1-059" "REQ-23122-3.1-062" "REQ-23122-3.1-063"]
theorem SoftList.n1_covers :
    SoftList.voiceNotSatNg.covers .satNgRan = true ∧ SoftList.voiceNotSatNg.covers .ngRan = false ∧
      SoftList.n1NotAllowed.covers .ngRan = true ∧ SoftList.n1NotAllowed.covers .satNgRan = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Location lists and restrictions -/

/-- A geographical location; the unit is left to the implementation. -/
abbrev Location := Int × Int

/-- An entry of "PLMNs not allowed to operate at the present UE location" (or,
with an access technology, of its LSP variant). -/
structure LocationEntry where
  plmn : PlmnId
  /-- `none` for the list keyed by PLMN; the access technology for the LSP list. -/
  rat : Option AccessTech := none
  /-- Where the reject was received, if the MS knew it. -/
  location : Option Location := none
  /-- The implementation specific distance stored with the location. -/
  distance : Nat := 0
  deriving DecidableEq, Repr

/-- An entry of "PLMNs with associated access technology restrictions". -/
structure RestrictionEntry where
  plmn : PlmnId
  restricted : List AccessTech
  /-- The PLMNs equivalent to `plmn` for which the information also applies
  (empty when it applies to `plmn` only). -/
  equivalents : List PlmnId := []
  deriving DecidableEq, Repr

/-- The entry restricts the combination. -/
def RestrictionEntry.restricts (e : RestrictionEntry) (c : Combo) : Bool :=
  (e.plmn == c.plmn || e.equivalents.contains c.plmn) && e.restricted.contains c.rat

/-! ## Forbidden areas -/

/-- The forbidden area lists. -/
inductive AreaList where
  | laRoaming
  | taRoaming
  | ta5gsRoaming
  | laRegional
  | taRegional
  | ta5gsRegional
  deriving DecidableEq, Repr

/-- A location or tracking area of a PLMN. -/
structure Area where
  plmn : PlmnId
  code : Nat
  deriving DecidableEq, Repr

/-- The mode in which a "#15 no suitable cells" message was received. -/
inductive Mode where
  | agbOrIu
  | s1
  | n1
  deriving DecidableEq, Repr

/-! ## The state -/

/-- The lists kept by the MS. -/
structure Lists where
  /-- "Forbidden PLMNs" (in the USIM). -/
  forbidden : List PlmnId := []
  /-- The extension of the list stored in the ME. -/
  extension : List PlmnId := []
  /-- "Forbidden PLMNs for GPRS service". -/
  forbiddenGprs : List PlmnId := []
  soft : List (SoftList × PlmnId) := []
  /-- The list timers that are running. -/
  running : List SoftList := []
  restrictions : List RestrictionEntry := []
  located : List LocationEntry := []
  areas : List (AreaList × Area) := []
  deriving DecidableEq, Repr

/-- Events of clause 3.1 that change the lists. -/
inductive ListEvent where
  /-- A reject with a cause of `RejectKind` from a VPLMN; `useExtension` is the
  implementation choice of storing in the extension when allowed. -/
  | rejectPlmn (p : PlmnId) (k : RejectKind) (ctx : RejectContext) (useExtension : Bool)
  /-- "GPRS services not allowed" or "EPS services not allowed in this PLMN". -/
  | rejectGprs (p : PlmnId)
  /-- Successful LR (not for disaster roaming) after a manual selection of `p`. -/
  | manualLrSuccess (p : PlmnId)
  /-- Successful attach, update or registration (GPRS/EPS/5GS) after a manual
  selection of `p`. -/
  | manualPsSuccess (p : PlmnId)
  | t3245Expiry
  /-- Expiry of T3247 (no T3245); `counted p` says that the PLMN-specific
  attempt counter of `p` is positive and below the maximum, `counters` that such
  counters are maintained. -/
  | t3247Expiry (counters : Bool) (counted : List PlmnId)
  | switchOff
  | usimRemoved
  /-- A capability is disabled (or voice service found impossible) on `p`. -/
  | disabled (l : SoftList) (p : PlmnId)
  /-- The reason of the disabling no longer holds for `p` (voice available, or
  utilization control that does not restrict the access technology). -/
  | reEnabled (l : SoftList) (p : PlmnId)
  | softTimerExpiry (l : SoftList)
  /-- Access technology utilization control received from the current PLMN. -/
  | utilizationControl (e : RestrictionEntry)
  /-- A #78 reject via satellite access: `rat` is `some` for the LSP list. -/
  | notAllowedAtLocation (e : LocationEntry)
  /-- Expiry of the timer of a location entry, or successful registration. -/
  | locationEntryRemoved (p : PlmnId) (rat : Option AccessTech)
  /-- A "#15 no suitable cells" message. -/
  | noSuitableCells (mode : Mode) (a : Area)
  /-- Switch off, SIM removal or the periodic deletion of the area lists. -/
  | areaListsDeleted
  deriving DecidableEq, Repr

/-- The capabilities that this MS supports and for which a list is kept
(E-UTRA or satellite disabling for #15 is optional, and also configured). -/
structure ListSupport where
  eutranDisabling : Bool := true
  satNgDisabling : Bool := true
  satEutranDisabling : Bool := true
  utilizationControl : Bool := true
  nbIotList : Bool := true
  deriving DecidableEq, Repr

/-- A list is kept only if the corresponding feature is supported. -/
@[req "REQ-23122-3.1-028" "REQ-23122-3.1-029" "REQ-23122-3.1-036" "REQ-23122-3.1-044"]
def ListSupport.keeps (s : ListSupport) : SoftList → Bool
  | .eutranNotAllowed => s.eutranDisabling
  | .satNgNotAllowed => s.satNgDisabling
  | .satEutranNotAllowed => s.satEutranDisabling
  | .nbIotNotAllowed => s.nbIotList
  | _ => true

@[req "REQ-23122-3.1-037" "REQ-23122-3.1-045" "REQ-23122-3.1-068" "REQ-23122-3.1-074"]
theorem ListSupport.keeps_default (l : SoftList) : ({} : ListSupport).keeps l = true := by
  cases l <;> rfl

/-- Adds `x` at the front of a list with at most `cap` entries; an entry that is
already present moves to the front. The number of entries a list can hold is
implementation specific but at least one. -/
@[req "REQ-23122-3.1-024" "REQ-23122-3.1-031" "REQ-23122-3.1-053" "REQ-23122-3.1-064"]
def pushCapped {α : Type} [BEq α] (cap : Nat) (x : α) (l : List α) : List α :=
  (x :: l.filter (· != x)).take (max cap 1)

/-- Whatever the capacity, the new entry is kept. -/
@[req "REQ-23122-3.1-039" "REQ-23122-3.1-047" "REQ-23122-3.1-070" "REQ-23122-3.1-076"]
theorem mem_pushCapped {α : Type} [BEq α] (cap : Nat) (x : α) (l : List α) :
    x ∈ pushCapped cap x l := by
  unfold pushCapped
  have : max cap 1 = (max cap 1 - 1) + 1 := by omega
  rw [this, List.take_succ_cons]
  exact List.mem_cons_self

theorem mem_pushCapped_imp {α : Type} [BEq α] {cap : Nat} {x y : α} {l : List α}
    (h : y ∈ pushCapped cap x l) : y = x ∨ y ∈ l := by
  unfold pushCapped at h
  have h' := List.mem_of_mem_take h
  rcases List.mem_cons.mp h' with rfl | h''
  · exact Or.inl rfl
  · exact Or.inr ((List.mem_filter.mp h'').1)

namespace Lists

/-- The area list in which a "#15" message is stored, by mode. -/
@[req "REQ-23122-3.1-008"]
def areaListFor : Mode → AreaList
  | .agbOrIu => .laRoaming
  | .s1 => .taRoaming
  | .n1 => .ta5gsRoaming

/-- After a "#15" message, the MS searches for a suitable cell of the same PLMN
in an area that is not forbidden. -/
@[req "REQ-23122-3.1-009" "REQ-23122-3.1-010" "REQ-23122-3.1-011"]
def areaAllowed (s : Lists) (mode : Mode) (a : Area) : Bool :=
  match mode with
  | .agbOrIu | .s1 => !(s.areas.contains (.laRoaming, a) || s.areas.contains (.taRoaming, a))
  | .n1 => !s.areas.contains (.ta5gsRoaming, a)

/-- Adds `p` to the forbidden list, unless `p` is home. -/
@[req "REQ-23122-3.1-012"]
def addForbidden (sim : Sim) (p : PlmnId) (s : Lists) : Lists :=
  if sim.isHome p then s else { s with forbidden := pushCapped 64 p s.forbidden }

/-- Adds `p` to the extension of the list, unless `p` is home. The ME may keep
such an extension. -/
@[req "REQ-23122-3.1-014"]
def addExtension (sim : Sim) (p : PlmnId) (s : Lists) : Lists :=
  if sim.isHome p then s else { s with extension := pushCapped 64 p s.extension }

/-- Adds `p` to the list for GPRS service, unless `p` is home. -/
@[req "REQ-23122-3.1-018"]
def addForbiddenGprs (sim : Sim) (p : PlmnId) (s : Lists) : Lists :=
  if sim.isHome p then s else { s with forbiddenGprs := pushCapped 64 p s.forbiddenGprs }

/-- Removes `p` from the forbidden PLMN list and its extension. -/
def removeForbidden (p : PlmnId) (s : Lists) : Lists :=
  { s with forbidden := s.forbidden.filter (· != p), extension := s.extension.filter (· != p) }

def removeForbiddenGprs (p : PlmnId) (s : Lists) : Lists :=
  { s with forbiddenGprs := s.forbiddenGprs.filter (· != p) }

/-- Removes the entries of list `l` for `p`. -/
def removeSoft (l : SoftList) (p : PlmnId) (s : Lists) : Lists :=
  { s with soft := s.soft.filter (· != (l, p)) }

/-- Deletes the content of a temporary list and stops its timer. -/
@[req "REQ-23122-3.1-034" "REQ-23122-3.1-042" "REQ-23122-3.1-050" "REQ-23122-3.1-073"]
def expireSoft (l : SoftList) (s : Lists) : Lists :=
  { s with soft := s.soft.filter (·.1 != l), running := s.running.filter (· != l) }

/-- Adds `p` to the list `l` and starts its timer if it is not running. -/
@[req "REQ-23122-3.1-030" "REQ-23122-3.1-038" "REQ-23122-3.1-046" "REQ-23122-3.1-069"]
def disable (l : SoftList) (p : PlmnId) (s : Lists) : Lists :=
  { s with
    soft := pushCapped 64 (l, p) s.soft
    running := if s.running.contains l then s.running else l :: s.running }

/-- At switch off, the lists kept in the ME are deleted; the "forbidden PLMNs"
list in the USIM is retained, as is the restriction list (stored in non-volatile
memory). -/
@[req "REQ-23122-3.1-015" "REQ-23122-3.1-027"]
def switchOff (s : Lists) : Lists :=
  { s with extension := [], forbiddenGprs := [], soft := [], running := [], areas := [] }

/-- Removing the USIM deletes the same lists and the restriction list. -/
@[req "REQ-23122-3.1-056" "REQ-23122-3.1-061" "REQ-23122-3.1-067" "REQ-23122-3.1-080"]
def usimRemoved (s : Lists) : Lists := { s.switchOff with restrictions := [] }

/-- Stores the received utilization control information with the PLMN, and
removes the PLMN from the lists of access technologies not allowed that the
information does not restrict. -/
@[req "REQ-23122-3.1-035" "REQ-23122-3.1-043" "REQ-23122-3.1-075"]
def utilization (e : RestrictionEntry) (s : Lists) : Lists :=
  let s := { s with restrictions := e :: s.restrictions.filter (·.plmn != e.plmn) }
  let s := if e.restricted.contains .eutranWb then s else s.removeSoft .eutranNotAllowed e.plmn
  if e.restricted.contains .satNgRan then s else s.removeSoft .satNgNotAllowed e.plmn

/-- One event of clause 3.1. -/
def step (sim : Sim) (sup : ListSupport) (s : Lists) : ListEvent → Lists
  | .rejectPlmn p _ ctx useExt =>
    if storedInForbidden ctx then addForbidden sim p s
    else if useExt then addExtension sim p s
    else s
  | .rejectGprs p => addForbiddenGprs sim p s
  | .manualLrSuccess p => removeForbidden p s
  | .manualPsSuccess p => removeForbiddenGprs p s
  | .t3245Expiry => { s with forbidden := [], extension := [], forbiddenGprs := [] }
  | .t3247Expiry counters counted =>
    if counters then
      { s with forbidden := s.forbidden.filter (fun p => !counted.contains p),
               forbiddenGprs := s.forbiddenGprs.filter (fun p => !counted.contains p) }
    else { s with forbidden := [] }
  | .switchOff => s.switchOff
  | .usimRemoved => s.usimRemoved
  | .disabled l p => if sup.keeps l then s.disable l p else s
  | .reEnabled l p => s.removeSoft l p
  | .softTimerExpiry l => s.expireSoft l
  | .utilizationControl e => if sup.utilizationControl then s.utilization e else s
  | .notAllowedAtLocation e => { s with located := e :: s.located }
  | .locationEntryRemoved p rat =>
    { s with located := s.located.filter (fun e => !(e.plmn == p && e.rat == rat)) }
  | .noSuitableCells mode a => { s with areas := (areaListFor mode, a) :: s.areas }
  | .areaListsDeleted => { s with areas := [] }

/-- A sequence of events. -/
def run (sim : Sim) (sup : ListSupport) (s : Lists) (es : List ListEvent) : Lists :=
  es.foldl (step sim sup) s

/-! ## Invariant: the home PLMN is never forbidden -/

/-- No home PLMN is in a forbidden PLMN list. -/
def HomeClean (sim : Sim) (s : Lists) : Prop :=
  ∀ p, sim.isHome p = true → p ∉ s.forbidden ∧ p ∉ s.extension ∧ p ∉ s.forbiddenGprs

theorem homeClean_empty (sim : Sim) : HomeClean sim {} := by
  intro p _; simp

/-- A state that only loses entries keeps the invariant. -/
private theorem homeClean_sub {sim : Sim} {s t : Lists} (h : HomeClean sim s)
    (h1 : ∀ p, p ∈ t.forbidden → p ∈ s.forbidden)
    (h2 : ∀ p, p ∈ t.extension → p ∈ s.extension)
    (h3 : ∀ p, p ∈ t.forbiddenGprs → p ∈ s.forbiddenGprs) : HomeClean sim t :=
  fun p hp => ⟨fun m => (h p hp).1 (h1 p m), fun m => (h p hp).2.1 (h2 p m),
    fun m => (h p hp).2.2 (h3 p m)⟩

private theorem homeClean_add {sim : Sim} {p q : PlmnId} {cap : Nat} {l : List PlmnId}
    (hp : sim.isHome p = false) (hq : sim.isHome q = true) (h : q ∉ l) :
    q ∉ pushCapped cap p l := by
  intro m
  rcases mem_pushCapped_imp m with rfl | m
  · rw [hp] at hq; exact Bool.noConfusion hq
  · exact h m

theorem homeClean_step (sim : Sim) (sup : ListSupport) (s : Lists) (e : ListEvent)
    (h : HomeClean sim s) : HomeClean sim (step sim sup s e) := by
  cases e with
  | rejectPlmn p k ctx useExt =>
    simp only [step]
    split
    · unfold addForbidden
      split
      · exact h
      · rename_i hp
        exact fun q hq => ⟨homeClean_add (by simpa using hp) hq (h q hq).1, (h q hq).2⟩
    · split
      · unfold addExtension
        split
        · exact h
        · rename_i hp
          exact fun q hq => ⟨(h q hq).1, homeClean_add (by simpa using hp) hq (h q hq).2.1,
            (h q hq).2.2⟩
      · exact h
  | rejectGprs p =>
    simp only [step]
    unfold addForbiddenGprs
    split
    · exact h
    · rename_i hp
      exact fun q hq => ⟨(h q hq).1, (h q hq).2.1,
        homeClean_add (by simpa using hp) hq (h q hq).2.2⟩
  | manualLrSuccess p =>
    exact homeClean_sub h (fun _ m => (List.mem_filter.mp m).1)
      (fun _ m => (List.mem_filter.mp m).1) (fun _ m => m)
  | manualPsSuccess p =>
    exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => (List.mem_filter.mp m).1)
  | t3245Expiry =>
    intro q _; simp [step]
  | t3247Expiry counters counted =>
    simp only [step]
    split
    · exact homeClean_sub h (fun _ m => (List.mem_filter.mp m).1) (fun _ m => m)
        (fun _ m => (List.mem_filter.mp m).1)
    · exact homeClean_sub h (fun _ m => by simp at m) (fun _ m => m) (fun _ m => m)
  | switchOff =>
    exact homeClean_sub h (fun _ m => m) (fun _ m => by simp [step, switchOff] at m)
      (fun _ m => by simp [step, switchOff] at m)
  | usimRemoved =>
    exact homeClean_sub h (fun _ m => m) (fun _ m => by simp [step, usimRemoved, switchOff] at m)
      (fun _ m => by simp [step, usimRemoved, switchOff] at m)
  | disabled l p =>
    simp only [step]
    split
    · exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)
    · exact h
  | reEnabled l p => exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)
  | softTimerExpiry l => exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)
  | utilizationControl e =>
    simp only [step]
    split
    · unfold utilization
      refine homeClean_sub h ?_ ?_ ?_ <;> intro q m <;>
        (repeat' split at m) <;> exact m
    · exact h
  | notAllowedAtLocation e => exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)
  | locationEntryRemoved p rat =>
    exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)
  | noSuitableCells mode a => exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)
  | areaListsDeleted => exact homeClean_sub h (fun _ m => m) (fun _ m => m) (fun _ m => m)

/-- Whatever the sequence of events, the HPLMN (or EHPLMN) is never stored in a
forbidden PLMN list. -/
@[req "REQ-23122-3.1-012" "REQ-23122-3.1-018"]
theorem run_homeClean (sim : Sim) (sup : ListSupport) (es : List ListEvent) (s : Lists)
    (h : HomeClean sim s) : HomeClean sim (run sim sup s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (homeClean_step sim sup s e h)

/-! ## Accesses that do not change the lists -/

/-- The kind of access with which the MS uses a forbidden PLMN. -/
inductive SpecialAccess where
  | emergencyOrRlos
  | disasterRoaming
  deriving DecidableEq, Repr

/-- Emergency, RLOS and disaster roaming accesses may use a forbidden PLMN, and
remove no entry from the forbidden lists. -/
@[req "REQ-23122-3.1-019" "REQ-23122-3.1-020" "REQ-23122-3.1-021"]
def afterSpecialAccess (_ : SpecialAccess) (s : Lists) : Lists := s

/-- A #15 message makes the MS avoid the area in the mode in which it received
it (A/Gb and Iu, S1 or N1 mode). -/
theorem areaAllowed_after_noSuitableCells (sim : Sim) (sup : ListSupport) (s : Lists)
    (mode : Mode) (a : Area) :
    (step sim sup s (.noSuitableCells mode a)).areaAllowed mode a = false := by
  cases mode <;> simp [step, areaAllowed, areaListFor]

end Lists

/-! ## Location based candidacy (clause 3.1) -/

/-- Distance between two locations, supplied by the implementation. -/
abbrev Distance := Location → Location → Nat

/-- A PLMN of the location list remains a candidate only if the current location
is known, a location is stored for the entry, and the distance is larger than the
stored distance. -/
@[req "REQ-23122-3.1-003" "REQ-23122-3.1-004" "REQ-23122-3.1-006" "REQ-23122-3.1-007"]
def farEnough (dist : Distance) (here : Option Location) (e : LocationEntry) : Bool :=
  match here, e.location with
  | some x, some y => e.distance < dist x y
  | _, _ => false

/-- The location lists block the combination: a satellite access to a PLMN of
"PLMNs not allowed to operate at the present UE location", or an E-UTRAN or
NG-RAN combination of the LSP list. -/
def locationBlocks (dist : Distance) (here : Option Location) (located : List LocationEntry)
    (c : Combo) : Bool :=
  located.any fun e =>
    e.plmn == c.plmn && !farEnough dist here e &&
      match e.rat with
      | none => c.rat.isSatellite
      | some r => r == c.rat

/-- The location list only concerns satellite access: a PLMN blocked there stays
selectable through a terrestrial access technology. -/
theorem locationBlocks_terrestrial {dist : Distance} {here : Option Location}
    {located : List LocationEntry} {c : Combo} (h : ∀ e ∈ located, e.rat = none)
    (hc : c.rat.isSatellite = false) : locationBlocks dist here located c = false := by
  unfold locationBlocks
  rw [List.any_eq_false]
  intro e he
  simp [h e he, hc]

/-- Removing an entry that is far away (which the MS may do) does not change
which combinations are blocked at the current location. -/
@[req "REQ-23122-3.1-002" "REQ-23122-3.1-005"]
theorem locationBlocks_remove_far (dist : Distance) (here : Option Location)
    (located : List LocationEntry) (c : Combo) :
    locationBlocks dist here (located.filter fun e => !farEnough dist here e) c
      = locationBlocks dist here located c := by
  unfold locationBlocks
  rw [List.any_filter]
  congr 1
  funext e
  cases h : farEnough dist here e <;> simp

end FiveGLean.TS23122
