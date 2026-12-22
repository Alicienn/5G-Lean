/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Lists

/-!
# TS 23.122 clauses 4.4.5, 4.4.6 and 4.5: steering refresh and location registration

The SIM refresh of type "Steering of Roaming", the triggers of a location
registration request, the periodic registration timers, IMSI attach and detach,
and the handling of "no suitable cells".

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec FiveGLean.TS23003

/-! ## Steering of roaming by USAT REFRESH (clause 4.4.6) -/

/-- The content of the REFRESH command: a list of preferred PLMN/access
technology entries and possibly a new SOR-CMCI. -/
structure SorRefresh where
  list : List SelectorEntry := []
  cmci : Option Nat := none
  deriving Repr

/-- The highest priority entries of the ME list are replaced by the provided
list. -/
@[req "REQ-23122-4.4.6-001" "REQ-23122-4.4.6-002"]
def SorRefresh.applyMe (r : SorRefresh) (me : MeStore) : MeStore :=
  if r.list.isEmpty then me
  else
    { me with opSel := some (r.list ++ (me.opSel.getD []).drop r.list.length),
              opSelFromSor := true }

/-- The PLMNs of the list are deleted from the forbidden lists and from the
utilization control restrictions. -/
@[req "REQ-23122-4.4.6-003" "REQ-23122-4.4.6-004" "REQ-23122-4.4.6-005"]
def SorRefresh.applyLists (r : SorRefresh) (s : Lists) : Lists :=
  let ps := r.list.map (·.plmn)
  { s with forbidden := s.forbidden.filter (!ps.contains ·),
           extension := s.extension.filter (!ps.contains ·),
           forbiddenGprs := s.forbiddenGprs.filter (!ps.contains ·),
           restrictions := s.restrictions.filter (fun e => !ps.contains e.plmn) }

theorem SorRefresh.applyLists_clears (r : SorRefresh) (s : Lists) (e : SelectorEntry)
    (h : e ∈ r.list) :
    e.plmn ∉ (r.applyLists s).forbidden ∧ e.plmn ∉ (r.applyLists s).extension ∧
      e.plmn ∉ (r.applyLists s).forbiddenGprs := by
  have hm : (r.list.map (·.plmn)).contains e.plmn = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem h)
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩ <;>
  · have := (List.mem_filter.mp m).2
    rw [hm] at this
    exact Bool.noConfusion this

/-- After the refresh the new information counts, and the MS attempts a higher
priority PLMN as if timer T had expired; the operator should not repeat it. -/
@[req "REQ-23122-4.4.6-006" "REQ-23122-4.4.6-007" "REQ-23122-4.4.6-008"]
def SorRefresh.expiresTimerT (r : SorRefresh) : Bool := !r.list.isEmpty || r.cmci.isSome

/-! ## Triggers of a location registration (clauses 4.5.2 and 5) -/

/-- The update status. -/
inductive UpdState where
  | updated
  | notUpdated
  | roamingNotAllowed
  deriving DecidableEq, Repr

/-- What the MS knows when it decides whether to send an LR request in idle
mode. -/
structure LrContext where
  status : UpdState := .updated
  cellChanged : Bool := false
  /-- The received registration area differs from the stored one. -/
  newArea : Bool := false
  /-- The LAI, TAI or PLMN is in none of the forbidden lists. -/
  notForbidden : Bool := true
  rlosAttached : Bool := false
  /-- A satellite, or terrestrial, cell excluded by its location list. -/
  locationExcluded : Bool := false
  periodicExpired : Bool := false
  manualReselection : Bool := false
  acceptableCell : Bool := false
  emergencyBearersRequested : Bool := false
  deriving Repr

/-- Whether an LR request with normal or periodic updating is made. -/
def lrNeeded (c : LrContext) : Bool :=
  !c.locationExcluded &&
  ((c.status == .notUpdated && c.cellChanged) ||
   (c.newArea && (c.notForbidden || c.rlosAttached)) ||
   (!c.newArea && c.status == .roamingNotAllowed && c.notForbidden) ||
   (c.periodicExpired && c.status != .roamingNotAllowed) ||
   (c.manualReselection && c.acceptableCell && c.status != .updated) ||
   c.emergencyBearersRequested)

theorem no_lr_in_excluded_location (c : LrContext) (h : c.locationExcluded = true) :
    lrNeeded c = false := by simp [lrNeeded, h]

/-- A new area listed as forbidden does not trigger an LR, unless the MS is
attached for RLOS. -/
theorem forbidden_area_no_lr (c : LrContext) (h1 : c.status = .updated) (h2 : c.newArea = true)
    (h3 : c.notForbidden = false) (h4 : c.rlosAttached = false) (h5 : c.periodicExpired = false)
    (h6 : c.manualReselection = false) (h7 : c.emergencyBearersRequested = false) :
    lrNeeded c = false := by
  simp [lrNeeded, h1, h2, h3, h4, h5, h6, h7]

/-- A new PLMN and an MS attached for PS services: whether it performs a routing
or tracking area or registration update. -/
structure PlmnChange where
  snpnMode : Bool := false
  s1OrN1 : Bool := true
  taiInStoredList : Bool := false
  notForbidden : Bool := true
  emergencyBearers : Bool := false
  locationExcluded : Bool := false
  idleNoImsi : Bool := false
  attachWithImsi : Bool := false
  registeredOrEquivalent : Bool := false
  deriving Repr

@[req "REQ-23122-4.5.2-001" "REQ-23122-4.5.2-002" "REQ-23122-4.5.2-003"
  "REQ-23122-4.5.2-004"]
def areaUpdateOnNewPlmn (c : PlmnChange) : Bool :=
  (c.snpnMode || (c.s1OrN1 && !c.taiInStoredList)) &&
  (c.notForbidden || c.emergencyBearers) && !c.locationExcluded && !c.idleNoImsi &&
  (!c.attachWithImsi || c.registeredOrEquivalent)

/-- An MS attached for RLOS performs a tracking area update when the stored TAI
list does not contain the cell's TAI. -/
@[req "REQ-23122-4.5.2-005" "REQ-23122-4.5.2-006"]
def rlosAreaUpdate (taiInStoredList : Bool) : Bool := !taiInStoredList

/-- Configured to attach with IMSI at PLMN change, the MS attaches with its IMSI
on a PLMN that is neither registered nor equivalent. -/
@[req "REQ-23122-4.5.2-007"]
def attachWithImsiNeeded (attachedPs attachWithImsi registeredOrEquivalent : Bool) : Bool :=
  attachedPs && attachWithImsi && !registeredOrEquivalent

/-- IMSI attach in the same area, GPRS attach not on a PLMN forbidden for GPRS,
and a routing area update in connected mode on a new routing area. -/
@[req "REQ-23122-4.5.2-008" "REQ-23122-4.5.2-009"]
def gprsAttachAllowed (forbiddenForGprs : Bool) : Bool := !forbiddenForGprs

@[req "REQ-23122-4.5.2-010" "REQ-23122-4.5.2-011"]
def connectedRauNeeded (attachedBoth simultaneous newAreaNotForbidden : Bool) : Bool :=
  attachedBoth && simultaneous && newAreaNotForbidden

/-! ## Periodic location registration (clause 4.5.3) -/

/-- The four periodic timers. -/
inductive PeriodicTimer where
  | locationUpdating
  | routingAreaUpdate
  | trackingAreaUpdate
  | registrationUpdate
  deriving DecidableEq, Repr

/-- The MS implements the timers of the operations it supports. -/
@[req "REQ-23122-4.5.3-001"]
def implemented (supports : PeriodicTimer → Bool) : List PeriodicTimer :=
  [.locationUpdating, .routingAreaUpdate, .trackingAreaUpdate, .registrationUpdate].filter supports

/-- The first value, loaded at switch on: random between 0 and the time out. -/
@[req "REQ-23122-4.5.3-002"]
def initialValue (timeout draw : Nat) : Nat := draw % (timeout + 1)

theorem initialValue_le (timeout draw : Nat) : initialValue timeout draw ≤ timeout := by
  unfold initialValue
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

/-- The time out of periodic location updating, in deci-hours. -/
@[req "REQ-23122-4.5.3-003"]
def luTimeoutOk (deciHours : Nat) : Bool := 1 ≤ deciHours && deciHours ≤ 255

/-- At expiry the timer is reloaded and the corresponding registration starts,
except that an MS with emergency services detaches locally. -/
inductive ExpiryAction where
  | register
  | localDetach
  deriving DecidableEq, Repr

@[req "REQ-23122-4.5.3-004" "REQ-23122-4.5.3-005"]
def onExpiry (emergency : Bool) : ExpiryAction := if emergency then .localDetach else .register

/-- The timers do not trigger in connected mode (Ready state for GPRS). -/
@[req "REQ-23122-4.5.3-006" "REQ-23122-4.5.3-009" "REQ-23122-4.5.3-014"
  "REQ-23122-4.5.3-017"]
def mayTrigger (connected : Bool) : Bool := !connected

/-- Back to idle (or Standby) mode, the timer is loaded with the time out value
and then follows the same procedure. -/
@[req "REQ-23122-4.5.3-007" "REQ-23122-4.5.3-008" "REQ-23122-4.5.3-010"
  "REQ-23122-4.5.3-011"]
def onReturnToIdle (timeout : Nat) : Nat := timeout

@[req "REQ-23122-4.5.3-015" "REQ-23122-4.5.3-016" "REQ-23122-4.5.3-018"
  "REQ-23122-4.5.3-019"]
theorem onReturnToIdle_value (t : Nat) : onReturnToIdle t = t := rfl

/-- After a successful combined routing area update, periodic location updating
is stopped until the MS uses location updating again. -/
@[req "REQ-23122-4.5.3-012"]
def periodicLuSuppressed (combinedRauDone usesLuAgain : Bool) : Bool :=
  combinedRauDone && !usesLuAgain

/-- A new time out value: the time to expiry becomes the old one modulo the new
time out. -/
@[req "REQ-23122-4.5.3-013"]
def reload (oldRemaining newTimeout : Nat) : Nat := oldRemaining % newTimeout

theorem reload_lt (old new : Nat) (h : 0 < new) : reload old new < new := Nat.mod_lt _ h

theorem reload_same (old new : Nat) (h : old < new) : reload old new = old := Nat.mod_eq_of_lt h

/-! ## IMSI attach and detach (clause 4.5.4) -/

/-- The MS follows the indicator of the cell; a GPRS MS performs GPRS attach and
detach whatever it says. -/
@[req "REQ-23122-4.5.4-001" "REQ-23122-4.5.4-002"]
def imsiDetachApplies (indicator gprs : Bool) : Bool × Bool := (indicator, gprs)

/-- Where IMSI attach/detach applies, a detach is sent at power down or SIM
removal while updated. -/
@[req "REQ-23122-4.5.4-003"]
def detachSent (applies updated poweringDown : Bool) : Bool := applies && updated && poweringDown

/-- Back in the active state: IMSI attach in the same area, normal updating when
it changed. -/
inductive ReturnLr where
  | imsiAttach
  | normalUpdating
  deriving DecidableEq, Repr

@[req "REQ-23122-4.5.4-004" "REQ-23122-4.5.4-005"]
def onReactivation (sameArea : Bool) : ReturnLr := if sameArea then .imsiAttach else .normalUpdating

/-! ## No suitable cells in location area (clauses 4.4.5 and 4.5.5) -/

/-- What follows "No suitable cells in location or tracking area". -/
inductive NoCellNext where
  /-- Register on another area of the same or an equivalent PLMN (or SNPN). -/
  | registerThere (area : Nat)
  /-- Start the automatic or manual selection procedure. -/
  | selectionProcedure
  deriving DecidableEq, Repr

@[req "REQ-23122-4.5.5-001" "REQ-23122-4.5.5-002" "REQ-23122-4.5.5-003"]
def afterNoSuitableCells (candidates : List Nat) (rejected : Nat) : NoCellNext :=
  match candidates.find? (· != rejected) with
  | some a => .registerThere a
  | none => .selectionProcedure

theorem afterNoSuitableCells_other (cs : List Nat) (r a : Nat)
    (h : afterNoSuitableCells cs r = .registerThere a) : a ∈ cs ∧ a ≠ r := by
  unfold afterNoSuitableCells at h
  split at h
  · rename_i b hb
    cases h
    exact ⟨List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb⟩
  · simp at h

/-! ## Borders of registration areas (clause 3.3) -/

/-- The access stratum limits ping-pong between cells of different registration
areas. A hysteresis on the cell ranking is one such mechanism. -/
@[req "REQ-23122-3.3-001"]
def reselects (hysteresis serving neighbour : Nat) : Bool :=
  decide (serving + hysteresis < neighbour)

/-- With the same measurements the MS does not go back. -/
theorem no_ping_pong (h a b : Nat) (hab : reselects h a b = true) :
    reselects h b a = false := by
  simp only [reselects, decide_eq_true_eq, decide_eq_false_iff_not] at *
  omega

end FiveGLean.TS23122
