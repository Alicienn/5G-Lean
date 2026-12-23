/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 4: synchronisation procedures

* Cell search: the quasi co-location the UE may assume (4.1).
* Radio link monitoring: monitored cells, assessment occasions, out-of-sync and in-sync
  indications (4.2.1).
* Transmission timing adjustments: which channels a timing advance command moves, the common
  offset of a mixed TAG, the subframe from which the adjustment applies and the handling of
  overlapping subframes (4.2.3).
* Timing of secondary cell activation and deactivation actions (4.3).

Time is an absolute subframe number; transmission times inside a subframe are sample counts.
-/

namespace FiveGLean.TS36213.Sync

/-! ### Cell search (clause 4.1) -/

/-- The antenna ports of one serving cell that clause 4.1 relates. -/
inductive SyncPort where
  | crs (p : Fin 4)
  | syncSignals
deriving DecidableEq, Repr

/-- The quasi co-location the UE may assume between the CRS ports 0 to 3 and the port of the
synchronisation signals: only Doppler shift and average delay. -/
@[req "REQ-36213-4.1-001"]
def syncQcl (a b : SyncPort) : List QclParam :=
  match a, b with
  | .syncSignals, .crs _ | .crs _, .syncSignals => [.dopplerShift, .averageDelay]
  | _, _ => []

/-- The relation between a CRS port and the synchronisation signals is symmetric. -/
theorem syncQcl_symm (a b : SyncPort) : syncQcl a b = syncQcl b a := by
  cases a <;> cases b <;> rfl

/-! ### Radio link monitoring (clause 4.2.1) -/

/-- A cell group role that radio link monitoring can target. -/
inductive MonitoredCell where
  | pcell
  | pscell
deriving DecidableEq, Repr

/-- The state of `rlf-TimersAndConstantsSCG`. -/
inductive ScgRlfConfig where
  | absent
  | release
  | setup
deriving DecidableEq, Repr

/-- The cells whose downlink radio link quality the UE monitors: always the primary cell,
and the PSCell when an SCG is configured with `rlf-TimersAndConstantsSCG` present and not set
to release. -/
@[req "REQ-36213-4.2.1-001" "REQ-36213-4.2.1-002"]
def monitoredCells (scg : Bool) (rlf : ScgRlfConfig) : List MonitoredCell :=
  if scg ∧ rlf = .setup then [.pcell, .pscell] else [.pcell]

/-- The primary cell is always monitored. -/
theorem pcell_mem_monitoredCells (scg : Bool) (rlf : ScgRlfConfig) :
    MonitoredCell.pcell ∈ monitoredCells scg rlf := by
  unfold monitoredCells; split <;> simp

/-- In non-DRX mode the assessment schedule covers every radio frame. -/
@[req "REQ-36213-4.2.1-003"]
def NonDrxSchedule (assessed : Nat → Bool) : Prop := ∀ frame, assessed frame = true

/-- In DRX mode the assessment schedule, given over subframes, has at least one assessment in
every DRX period of `period` subframes. -/
@[req "REQ-36213-4.2.1-004"]
def DrxSchedule (period : Nat) (assessed : Nat → Bool) : Prop :=
  ∀ i, ∃ k < period, assessed (i * period + k) = true

/-- A schedule that assesses the first subframe of every DRX period satisfies the DRX rule. -/
theorem drxSchedule_of_first (period : Nat) (hp : 0 < period) :
    DrxSchedule period (fun sf => sf % period == 0) := by
  intro i
  exact ⟨0, hp, by simp⟩

/-- Restricted radio link monitoring: when higher layers indicate a set of subframes, the
quality is monitored in no other subframe. `none` means no restriction. -/
@[req "REQ-36213-4.2.1-005"]
def mayMonitor (restricted : Option (List Nat)) (subframe : Nat) : Bool :=
  match restricted with
  | none => true
  | some s => s.contains subframe

/-- A status indication sent to higher layers. -/
inductive SyncIndication where
  | outOfSync
  | inSync
  | none
deriving DecidableEq, Repr

/-- The indication of one radio frame: nothing outside assessed frames, out-of-sync when the
quality is worse than `qOut`, in-sync when it is better than `qIn` (values in a unit where
greater is better). -/
@[req "REQ-36213-4.2.1-006" "REQ-36213-4.2.1-007"]
def indication (qOut qIn : Int) (assessed : Bool) (quality : Int) : SyncIndication :=
  if assessed then
    if quality < qOut then .outOfSync
    else if qIn < quality then .inSync
    else .none
  else .none

/-- When the thresholds are ordered, a frame is never both out-of-sync and in-sync, and the
two indications characterise the two quality regions exactly. -/
theorem indication_iff (qOut qIn quality : Int) (h : qOut ≤ qIn) :
    (indication qOut qIn true quality = .outOfSync ↔ quality < qOut) ∧
      (indication qOut qIn true quality = .inSync ↔ qIn < quality) := by
  unfold indication
  constructor <;> split <;> simp_all <;> split <;> simp_all <;> omega

/-- No indication is given in a frame that is not assessed. -/
theorem indication_not_assessed (qOut qIn quality : Int) :
    indication qOut qIn false quality = .none := rfl

/-! ### Transmission timing adjustments (clause 4.2.3) -/

/-- An uplink channel or signal whose transmission timing a command moves. -/
inductive UlSignal where
  | pucch
  | pusch
  | srs
deriving DecidableEq, Repr

/-- The signals whose timing a timing advance command (or timing adjustment indication) for a
TAG moves in one serving cell of the TAG: PUCCH, PUSCH and SRS of the primary cell (PCell or
PSCell) when the TAG contains it, and PUSCH and SRS of the secondary cells when it does not. -/
@[req "REQ-36213-4.2.3-001" "REQ-36213-4.2.3-003"]
def adjustedSignals (tagHasPrimary cellIsPrimary : Bool) : List UlSignal :=
  if tagHasPrimary then
    if cellIsPrimary then [.pucch, .pusch, .srs] else []
  else [.pusch, .srs]

/-- PUCCH timing is only moved by a command for the TAG of the primary cell. -/
theorem pucch_adjusted_iff (tagHasPrimary cellIsPrimary : Bool) :
    UlSignal.pucch ∈ adjustedSignals tagHasPrimary cellIsPrimary ↔
      tagHasPrimary = true ∧ cellIsPrimary = true := by
  cases tagHasPrimary <;> cases cellIsPrimary <;> simp [adjustedSignals]

/-- `N_TA` of a primary cell of frame structure type 1 is assumed at least 624 (in `T_s`)
when a secondary cell of the same TAG uses frame structure type 2 or 3. -/
@[req "REQ-36213-4.2.3-002"]
def assumedMinNta (primary : FrameStructure) (secondaries : List FrameStructure) : Nat :=
  if primary = .type1 ∧ secondaries.any (fun f => f != .type1) then 624 else 0

/-- `N_TAoffset` of one serving cell in `T_s`: the common value 624 for every cell of a TAG
that mixes frame structure types (a TAG without the primary cell), and otherwise the value of
the cell's own frame structure (0 for type 1 and 624 for type 2, TS 36.211 clause 8.1; 624 is
also used for type 3, which that clause does not name). -/
@[req "REQ-36213-4.2.3-004"]
def ntaOffset (tag : List FrameStructure) (cell : FrameStructure) : Nat :=
  if tag.any (fun f => tag.any (fun g => f != g)) then 624
  else if cell = .type1 then 0 else 624

/-- All cells of a mixed TAG use the same offset, so their uplink timing is the same. -/
theorem ntaOffset_mixed (tag : List FrameStructure) (f g c c' : FrameStructure)
    (hf : f ∈ tag) (hg : g ∈ tag) (hne : f ≠ g) : ntaOffset tag c = ntaOffset tag c' := by
  have h : (tag.any fun f => tag.any fun g => f != g) = true := by
    rw [List.any_eq_true]
    exact ⟨f, hf, List.any_eq_true.2 ⟨g, hg, by simpa using hne⟩⟩
  simp [ntaOffset, h]

/-- The new `N_TA` after a 6-bit timing advance command `T_A` in `0..63`:
`N_TA,old + (T_A − 31) · 16`, never negative. -/
def applyCommand (ntaOld : Nat) (tA : Fin 64) : Nat :=
  ((ntaOld : Int) + ((tA.val : Int) - 31) * 16).toNat

/-- The index `T_A = 31` leaves the timing advance unchanged. -/
theorem applyCommand_31 (nta : Nat) : applyCommand nta 31 = nta := by
  unfold applyCommand
  have : ((31 : Fin 64).val : Int) = 31 := rfl
  omega

/-- The command granularity is `16 T_s`: an advance of `T_A − 31 ≥ 0` steps is exact. -/
theorem applyCommand_advance (nta : Nat) (tA : Fin 64) (h : 31 ≤ tA.val) :
    applyCommand nta tA = nta + (tA.val - 31) * 16 := by
  unfold applyCommand; omega

/-- The `N_TA` of the 11-bit command of a random access response: `T_A · 16`, with `T_A` in
`0..256` for a UE with an SCG and `0..1282` otherwise. -/
def ntaFromRar (scg : Bool) (tA : Nat) (_h : tA ≤ if scg then 256 else 1282) : Nat := tA * 16

/-- Subframe from which the adjustment of a command received in subframe `n` applies:
`n + 5` with short processing time and a UE-specific search space PDCCH scrambled by C-RNTI,
`n + 6` otherwise. -/
@[req "REQ-36213-4.2.3-005"]
def applySubframe (n : Nat) (shortProcessing ussCrnti : Bool) : Nat :=
  if shortProcessing ∧ ussCrnti then n + 5 else n + 6

/-- For a command received in slot `n`: the first subframe whose boundary is not earlier than
slot `n + 8`. -/
@[req "REQ-36213-4.2.3-006"]
def applySubframeSlot (slot : Nat) : Nat := firstSubframeFrom slotsPerSubframe (slot + 8)

/-- The values of `proc-TimeAdv-r15`. -/
inductive ProcTimeAdv where
  | nplus4set1
  | nplus6set1
  | nplus6set2
  | nplus8set2
deriving DecidableEq, Repr

/-- The number of subslots between a command and its application, per `proc-TimeAdv`. -/
def ProcTimeAdv.subslots : ProcTimeAdv → Nat
  | .nplus4set1 => 16
  | .nplus6set1 | .nplus6set2 => 18
  | .nplus8set2 => 20

/-- For a command received in subslot `n`: the first subframe whose boundary is not earlier
than subslot `n + k`, `k` given by `proc-TimeAdv-r15`. -/
@[req "REQ-36213-4.2.3-007"]
def applySubframeSubslot (subslot : Nat) (p : ProcTimeAdv) : Nat :=
  firstSubframeFrom subslotsPerSubframe (subslot + p.subslots)

/-- The application subframe of a slot command starts no earlier than slot `n + 8`. -/
theorem applySubframeSlot_late_enough (slot : Nat) :
    slot + 8 ≤ slotsPerSubframe * applySubframeSlot slot :=
  le_firstSubframeFrom _ _ (by decide)

/-- And it is the first such subframe. -/
theorem applySubframeSlot_first (slot m : Nat) (h : slot + 8 ≤ slotsPerSubframe * m) :
    applySubframeSlot slot ≤ m :=
  firstSubframeFrom_least _ _ _ (by decide) h

/-- A time interval `[start, stop)` in samples. -/
structure Interval where
  start : Nat
  stop : Nat
deriving DecidableEq, Repr

/-- The part of subframe `n + 1` that a UE transmits when its timing adjustment makes it
overlap subframe `n` of the same TAG: subframe `n` is sent completely, the overlapped head of
subframe `n + 1` is not. -/
@[req "REQ-36213-4.2.3-008"]
def transmittedOfNext (curr next : Interval) : Interval :=
  ⟨max next.start curr.stop, next.stop⟩

/-- The kept part of subframe `n + 1` does not overlap subframe `n` and is a part of it. -/
theorem transmittedOfNext_no_overlap (curr next : Interval) :
    curr.stop ≤ (transmittedOfNext curr next).start ∧
      next.start ≤ (transmittedOfNext curr next).start := by
  unfold transmittedOfNext
  exact ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩

/-- Without overlap nothing is dropped. -/
theorem transmittedOfNext_eq (curr next : Interval) (h : curr.stop ≤ next.start) :
    transmittedOfNext curr next = next := by
  unfold transmittedOfNext
  rw [Nat.max_eq_left h]

/-- A BL/CE UE applies a command received in subframe `n` to the transmissions of subframe
`n + 6 + K_offset`. -/
@[req "REQ-36213-4.2.3-009"]
def applySubframeBlCe (n kOffset : Nat) : Nat := n + 6 + kOffset

/-- On the same narrowband, a BL/CE UE resumes in subframe `n + 1` at the first symbol (given
by its start time) that does not overlap subframe `n`. -/
@[req "REQ-36213-4.2.3-010"]
def firstSymbolBlCe (currStop : Nat) (symbolStarts : List Nat) : Option Nat :=
  symbolStarts.find? (fun s => decide (currStop ≤ s))

/-- The symbol at which a BL/CE UE resumes does not overlap subframe `n`. -/
theorem firstSymbolBlCe_spec (stop s : Nat) (syms : List Nat)
    (h : firstSymbolBlCe stop syms = some s) : stop ≤ s := by
  have := List.find?_some h
  simpa using this

/-- CB-Msg3 early data transmission of a BL/CE UE over NTN with CEModeA: the PUSCH start
uses `N_TA = 0`, so it is aligned with the start of the uplink subframe at the UE. -/
@[req "REQ-36213-4.2.3-011"]
def cbMsg3Nta : Nat := 0

/-! ### Secondary cell activation and deactivation (clause 4.3) -/

/-- How a secondary cell came to be activated: a MAC activation command or an RRC
configuration that configures the cell as activated. -/
inductive ActivationCause where
  | command
  | rrc
deriving DecidableEq, Repr

/-- The smallest delay, in subframes, of the actions of an activation: 8 for a command and
20 for an RRC configuration. -/
def activationDelay : ActivationCause → Nat
  | .command => 8
  | .rrc => 20

/-- The kinds of action an activation starts. -/
inductive ActivationAction where
  /-- CSI reporting on a serving cell that is active in subframe `n + delay`. -/
  | csiActiveCell
  /-- CSI reporting on a serving cell that is not active in subframe `n + delay`. -/
  | csiInactiveCell
  /-- Actions related to `sCellDeactivationTimer`. -/
  | deactivationTimer
  | other
deriving DecidableEq, Repr

/-- A subframe in which the actions of kind `a` may be applied, for an activation received in
subframe `n`, with `latest` the latest subframe allowed by TS 36.133 and `active` telling in
which subframes the reporting cell is active. Ordinary actions are applied between
`n + delay` and `latest`; CSI reporting of an active cell and the deactivation timer in
subframe `n + delay`; CSI reporting of a cell that is not active then, in the first later
subframe in which it is active. -/
@[req "REQ-36213-4.3-001" "REQ-36213-4.3-002" "REQ-36213-4.3-003" "REQ-36213-4.3-004"]
def AllowedActivation (cause : ActivationCause) (n latest : Nat) (active : Nat → Bool)
    (a : ActivationAction) (t : Nat) : Prop :=
  match a with
  | .other => n + activationDelay cause ≤ t ∧ t ≤ latest
  | .csiActiveCell => t = n + activationDelay cause
  | .deactivationTimer => t = n + activationDelay cause
  | .csiInactiveCell =>
    n + activationDelay cause < t ∧ active t = true ∧
      ∀ u, n + activationDelay cause < u → u < t → active u = false

/-- The same rules for an RRC configuration that activates the cell, with delay 20. -/
@[req "REQ-36213-4.3-006" "REQ-36213-4.3-007" "REQ-36213-4.3-008" "REQ-36213-4.3-009"]
theorem allowed_rrc_csi_and_timer (n latest t : Nat) (active : Nat → Bool)
    (a : ActivationAction) (ha : a = .csiActiveCell ∨ a = .deactivationTimer) :
    AllowedActivation .rrc n latest active a t ↔ t = n + 20 := by
  rcases ha with rfl | rfl <;> rfl

/-- CSI reporting of a cell that is not active in subframe `n + delay` starts in the earliest
later subframe in which it is active, hence at a unique subframe. -/
@[req "REQ-36213-4.3-005" "REQ-36213-4.3-010"]
theorem csiInactive_unique (cause : ActivationCause) (n latest t t' : Nat) (active : Nat → Bool)
    (h : AllowedActivation cause n latest active .csiInactiveCell t)
    (h' : AllowedActivation cause n latest active .csiInactiveCell t') : t = t' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h2 (by simp [h3' t h1 hlt])
  · exact heq
  · exact absurd h2' (by simp [h3 t' h1' hgt])

/-- A subframe allowed for the actions of a deactivation command (or the expiry of
`sCellDeactivationTimer`) in subframe `n`: CSI reporting of an active cell in `n + 8`, every
other action no later than `latest`. -/
@[req "REQ-36213-4.3-011"]
def AllowedDeactivation (n latest : Nat) (csiOfActiveCell : Bool) (t : Nat) : Prop :=
  if csiOfActiveCell then t = n + 8 else t ≤ latest

end FiveGLean.TS36213.Sync
