/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Warning message transmission (clause 8.12)

WRITE-REPLACE WARNING and KILL at the eNB: what is broadcast in which cell. The radio side of
broadcasting is TS 36.331.
-/

namespace FiveGLean.TS36413

/-- A cell of the eNB. -/
abbrev CellId := Nat

/-- A warning message being broadcast in one cell. -/
structure Broadcast where
  cell : CellId
  messageId : Nat
  serial : Nat
  deriving DecidableEq, Repr

/-- The WRITE-REPLACE WARNING REQUEST. -/
structure WriteReplace where
  messageId : Nat
  serial : Nat
  /-- `Warning Area List`, as cells; `none` when absent. -/
  area : Option (List CellId) := none
  concurrent : Bool := false
  numberOfBroadcasts : Nat := 1
  repetitionPeriod : Nat := 1
  extendedRepetitionPeriod : Option Nat := none
  warningType : Option Nat := none
  securityInfo : Option Nat := none
  dataCodingScheme : Option Nat := none
  contents : Option Nat := none
  coordinates : Option Nat := none
  deriving Repr

/-- Without a Warning Area List the message goes to all cells of the eNB. -/
@[req "REQ-36413-8.12.1.2-007"]
def WriteReplace.cells (all : List CellId) (w : WriteReplace) : List CellId := w.area.getD all

/-- The repetition period: the extended one replaces the plain one. -/
@[req "REQ-36413-8.12.1.2-013"]
def WriteReplace.period (w : WriteReplace) : Nat := w.extendedRepetitionPeriod.getD w.repetitionPeriod

theorem extended_period_wins (w : WriteReplace) (p : Nat)
    (h : w.extendedRepetitionPeriod = some p) : w.period = p := by simp [WriteReplace.period, h]

/-- How the message (the secondary notification) is broadcast. -/
inductive BroadcastPlan where
  | times (n : Nat)
  | indefinitely
  | notBroadcast
  deriving DecidableEq, Repr

/-- "0" broadcasts requested: without the Concurrent Warning Message Indicator nothing is
broadcast, with it the message is broadcast until stopped. A repetition period "0" broadcasts
nothing unless exactly one broadcast is requested. -/
@[req "REQ-36413-8.12.1.3-001" "REQ-36413-8.12.1.3-002"
  "REQ-36413-8.12.1.3-003" "REQ-36413-8.12.1.2-005"]
def plan (w : WriteReplace) : BroadcastPlan :=
  if w.period = 0 ∧ w.numberOfBroadcasts ≠ 1 then .notBroadcast
  else if w.numberOfBroadcasts = 0 then
    if w.concurrent then .indefinitely else .notBroadcast
  else .times w.numberOfBroadcasts

theorem zero_without_concurrent (w : WriteReplace) (h : w.numberOfBroadcasts = 0)
    (hc : w.concurrent = false) : plan w = .notBroadcast := by
  unfold plan
  split
  · rfl
  · simp [hc]

theorem period_zero_once (w : WriteReplace) (h : w.period = 0) (hn : w.numberOfBroadcasts = 1) :
    plan w = .times 1 := by simp [plan, h, hn]

/-- The messages broadcast in a cell. -/
def inCell (s : List Broadcast) (c : CellId) : List Broadcast := s.filter (·.cell == c)

/-- Whether the same message (identifier and serial number) is already broadcast in the cell. -/
def ongoingIn (s : List Broadcast) (c : CellId) (m n : Nat) : Bool :=
  s.any fun b => b.cell == c && b.messageId == m && b.serial == n

/-- Whether the request puts anything on air: a Primary Notification, or a secondary one that
the number of broadcasts and the repetition period do not suppress. -/
def WriteReplace.onAir (w : WriteReplace) : Bool :=
  w.warningType.isSome || decide (plan w ≠ .notBroadcast)

/-- The effect of the request in one cell: nothing new for a message already broadcast there;
otherwise it replaces the ongoing ones unless the Concurrent Warning Message Indicator asks to
schedule it in addition. A message that puts nothing on air is not recorded as broadcast
(see AMB-3641304). -/
@[req "REQ-36413-8.12.1.2-002" "REQ-36413-8.12.1.2-003"
  "REQ-36413-8.12.1.2-004" "REQ-36413-8.12.1.2-006"]
def writeCell (w : WriteReplace) (s : List Broadcast) (c : CellId) : List Broadcast :=
  if ongoingIn s c w.messageId w.serial then s
  else
    let new : List Broadcast :=
      if w.onAir then [{ cell := c, messageId := w.messageId, serial := w.serial }] else []
    if w.concurrent then s ++ new else s.filter (·.cell != c) ++ new

/-- The request over all cells of the warning area. -/
def writeReplace (all : List CellId) (w : WriteReplace) (s : List Broadcast) : List Broadcast :=
  (w.cells all).foldl (writeCell w) s

theorem ongoing_not_restarted (w : WriteReplace) (s : List Broadcast) (c : CellId)
    (h : ongoingIn s c w.messageId w.serial = true) : writeCell w s c = s := by
  simp [writeCell, h]

/-- Without the concurrent indicator the new message replaces the previous one in the cell. -/
theorem replaced_in_cell (w : WriteReplace) (s : List Broadcast) (c : CellId)
    (hc : w.concurrent = false) (h : ongoingIn s c w.messageId w.serial = false)
    (ha : w.onAir = true) :
    inCell (writeCell w s c) c = [{ cell := c, messageId := w.messageId, serial := w.serial }] := by
  have e : writeCell w s c = s.filter (·.cell != c) ++
      [{ cell := c, messageId := w.messageId, serial := w.serial }] := by
    simp [writeCell, h, hc, ha]
  have gone : (s.filter (·.cell != c)).filter (·.cell == c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  simp [inCell, e, List.filter_append, gone]

/-- A message that puts nothing on air is never listed as broadcast, so that a later KILL does
not report it as stopped. -/
theorem silent_not_recorded (w : WriteReplace) (s : List Broadcast) (c : CellId)
    (h : w.onAir = false) : ∀ b ∈ writeCell w s c, b ∈ s := by
  intro b hb
  unfold writeCell at hb
  split at hb
  · exact hb
  · simp only [h, Bool.false_eq_true, ite_false, List.append_nil] at hb
    split at hb
    · exact hb
    · exact (List.mem_filter.mp hb).1

/-- The Primary Notification, broadcast irrespective of the repetition period and number of
broadcasts, carries the warning type and security information; the secondary notification needs
both the data coding scheme and the contents. -/
structure Notifications where
  primary : Option (Nat × Option Nat)
  secondary : Option (Nat × Nat × BroadcastPlan)
  coordinates : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36413-8.12.1.2-008" "REQ-36413-8.12.1.2-009"
  "REQ-36413-8.12.1.2-010" "REQ-36413-8.12.1.2-011"]
def notifications (w : WriteReplace) : Notifications :=
  { primary := w.warningType.map (·, w.securityInfo),
    secondary := match w.dataCodingScheme, w.contents with
      | some d, some c => some (d, c, plan w)
      | _, _ => none,
    coordinates := w.coordinates }

theorem primary_independent (w : WriteReplace) (n p : Nat) :
    (notifications { w with numberOfBroadcasts := n, repetitionPeriod := p }).primary =
      (notifications w).primary := rfl

/-- The MME treats a response without Broadcast Completed Area List as a failed broadcast in all
cells of the eNB. -/
@[req "REQ-36413-8.12.1.2-012"]
def completedCells (completed : Option (List CellId)) : List CellId := completed.getD []

/-- The eNB gives priority to processing the warning message. -/
@[req "REQ-36413-8.12.1.2-001"]
def schedulerOrder {α : Type} (warnings other : List α) : List α := warnings ++ other

/-! ## Kill -/

/-- The KILL REQUEST. -/
structure Kill where
  messageId : Nat
  serial : Nat
  area : Option (List CellId) := none
  killAll : Bool := false
  deriving Repr

/-- Whether a broadcast is stopped by the request. -/
def stops (all : List CellId) (k : Kill) (b : Broadcast) : Bool :=
  (k.area.getD all).contains b.cell &&
    (k.killAll || (b.messageId == k.messageId && b.serial == k.serial))

/-- The KILL RESPONSE: identifier and serial number copied, and the cells in which an ongoing
broadcast was stopped, omitted when there is none. -/
structure KillResponse where
  messageId : Nat
  serial : Nat
  cancelled : Option (List (CellId × Nat))
  deriving DecidableEq, Repr

/-- The eNB stops and discards the indicated message (all messages with the Kill-all Warning
Messages Indicator) in the indicated area, or in all cells, and acknowledges. With Kill-all the
cancelled area entries have "Number of Broadcasts" 0. -/
@[req "REQ-36413-8.12.2.2-001" "REQ-36413-8.12.2.2-002"
  "REQ-36413-8.12.2.2-003" "REQ-36413-8.12.2.2-006"]
def kill (all : List CellId) (k : Kill) (s : List Broadcast) : List Broadcast × KillResponse :=
  let stopped := (dedup ((s.filter (stops all k)).map (·.cell))).map (·, if k.killAll then 0 else 1)
  (s.filter (!stops all k ·),
    { messageId := k.messageId, serial := k.serial,
      cancelled := if stopped.isEmpty then none else some stopped })

theorem kill_stops (all : List CellId) (k : Kill) (s : List Broadcast) :
    ∀ b ∈ (kill all k s).1, stops all k b = false := by
  intro b hb
  simpa using (List.mem_filter.mp hb).2

theorem kill_all_stops_every_message (all : List CellId) (m n : Nat) (s : List Broadcast)
    (b : Broadcast) (hb : b.cell ∈ all) :
    b ∉ (kill all { messageId := m, serial := n, killAll := true } s).1 := by
  intro h
  have := kill_stops all _ s b h
  simp [stops, hb] at this

/-- The response copies the Message Identifier and Serial Number; broadcasts stopped with
Kill-all are reported with zero broadcasts. -/
@[req "REQ-36413-8.12.2.2-007"]
theorem kill_response_copies (all : List CellId) (k : Kill) (s : List Broadcast) :
    (kill all k s).2.messageId = k.messageId ∧ (kill all k s).2.serial = k.serial ∧
      (k.killAll = true → ∀ l, (kill all k s).2.cancelled = some l → ∀ x ∈ l, x.2 = 0) := by
  refine ⟨rfl, rfl, fun h l hl x hx => ?_⟩
  have key : (kill all k s).2.cancelled.getD [] =
      (dedup ((s.filter (stops all k)).map (·.cell))).map (·, 0) := by
    simp only [kill, h, ite_true]
    split
    · rename_i he
      simp only [List.isEmpty_iff] at he
      simp [he]
    · rfl
  rw [hl, Option.getD_some] at key
  subst key
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  rfl

/-- The MME considers that there was no ongoing broadcast to stop in an area missing from the
Broadcast Cancelled Area List, or anywhere without that list. -/
@[req "REQ-36413-8.12.2.2-004" "REQ-36413-8.12.2.2-005"]
def mmeHadNoBroadcast (r : KillResponse) (c : CellId) : Bool :=
  match r.cancelled with
  | none => true
  | some l => !l.any (·.1 == c)

/-! ## PWS Restart and Failure Indication -/

/-- A PWS RESTART INDICATION lists the emergency area IDs when available. -/
@[req "REQ-36413-8.12.3.2-001" "REQ-36413-8.12.3.2-002"]
def pwsRestart (cells : List CellId) (emergencyAreas : List Nat) : List CellId × Option (List Nat) :=
  (cells, if emergencyAreas.isEmpty then none else some emergencyAreas)

/-- On PWS FAILURE INDICATION the MME acts as TS 23.041 defines: it records the failed cells. -/
@[req "REQ-36413-8.12.4.2-001"]
def pwsFailure (known failed : List CellId) : List CellId :=
  known ++ failed.filter fun c => !known.contains c

end FiveGLean.TS36413
