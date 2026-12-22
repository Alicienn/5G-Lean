/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 37.213 clauses 4.0, 4.1.1 and 4.1.2: sensing and channel access

* Sensing slots, occupancies, bursts and Channel Occupancy Time (clause 4.0).
* The channel access priority class tables for DL, UL and SL
  (Tables 4.1.1-1, 4.2.1-1, 4.5-1).
* The Type 1 (random back-off) procedure as an executable state machine over
  sensing slot outcomes, shared by DL (4.1.1), UL (4.2.1.1), SL (4.5.1) and
  FR2-2 (4.4.1). Proofs: termination on an idle channel, the number of counted
  down slots, no transmission after a busy slot.
* The deterministic sensing checks of Type 2A, 2B and 2C (4.1.2) and the
  Japanese continuation rule (4.1.1.1).

Durations are in microseconds unless a name says otherwise. The channel sensing
itself is an input: a sensing slot outcome is a measured amount of time below
the energy detection threshold.
-/

namespace FiveGLean.TS37213

/-! ## Sensing slots (clause 4.0) -/

/-- Sensing slot duration `T_sl` of clause 4, in microseconds. -/
@[req "REQ-37213-4.0-004"]
def tsl : Nat := 9

/-- A sensing slot is idle when the detected power stays below the energy
detection threshold for at least 4 µs of it; otherwise it is busy. -/
@[req "REQ-37213-4.0-003" "REQ-37213-4.0-005" "REQ-37213-4.0-006"]
def slotIdle (quietUs : Nat) : Bool := decide (4 ≤ quietUs)

/-- A channel: a carrier or part of a carrier made of contiguous resource
blocks on which the channel access procedure is performed. -/
@[req "REQ-37213-4.0-002"]
structure Channel where
  /-- First resource block of the channel. -/
  firstRb : Nat
  /-- Number of contiguous resource blocks. -/
  numRb : Nat
  deriving DecidableEq, Repr

/-! ## Transmissions, occupancy time and bursts (clause 4.0) -/

/-- One transmission on a channel: `[start, stop)` in microseconds. -/
@[req "REQ-37213-4.0-007"]
structure Tx where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- Largest gap that is still counted in the Channel Occupancy Time. -/
@[req "REQ-37213-4.0-009"]
def cotGapMax : Nat := 25

/-- Largest gap inside a DL, UL or SL transmission burst. -/
@[req "REQ-37213-4.0-011" "REQ-37213-4.0-014" "REQ-37213-4.0-017"]
def burstGapMax : Nat := 16

/-- Channel Occupancy Time of transmissions sorted by start: the durations plus
every gap of at most `gapMax`. The occupancy may be shared by several nodes,
so the transmissions of all of them are listed. -/
@[req "REQ-37213-4.0-008" "REQ-37213-4.0-010"]
def occupancyTime (gapMax : Nat) : List Tx → Nat
  | [] => 0
  | [a] => a.stop - a.start
  | a :: b :: rest =>
    let gap := b.start - a.stop
    (a.stop - a.start) + (if gap ≤ gapMax then gap else 0)
      + occupancyTime gapMax (b :: rest)

/-- Splits transmissions sorted by start into bursts: a gap larger than
`burstGapMax` starts a new burst. -/
@[req "REQ-37213-4.0-012" "REQ-37213-4.0-015" "REQ-37213-4.0-018"]
def bursts : List Tx → List (List Tx)
  | [] => []
  | a :: rest =>
    match bursts rest with
    | (b :: bs) :: more =>
      if b.start - a.stop ≤ burstGapMax then (a :: b :: bs) :: more
      else [a] :: (b :: bs) :: more
    | other => [a] :: other

/-- A transmission that continues a burst needs no sensing: the gap to the
previous transmission is at most `burstGapMax`. -/
@[req "REQ-37213-4.0-013" "REQ-37213-4.0-016" "REQ-37213-4.0-019"]
def mayContinueBurstWithoutSensing (prevStop start : Nat) : Bool :=
  decide (start - prevStop ≤ burstGapMax)

/-- A signal or channel of a discovery burst. -/
inductive DiscoverySignal
  | pss | sss | crs | csiRs | pbch | pbchDmrs | coresetSib1 | pdschSib1
  deriving DecidableEq, Repr

/-- Who initiates a discovery burst. -/
inductive Node | eNB | gNB
  deriving DecidableEq, Repr

/-- The signals that every discovery burst of a node includes. -/
@[req "REQ-37213-4.0-022" "REQ-37213-4.0-023"]
def discoveryRequired : Node → List DiscoverySignal
  | .eNB => [.pss, .sss, .crs]
  | .gNB => [.pss, .sss, .pbch, .pbchDmrs]

/-- The signals a discovery burst of a node may additionally include. -/
def discoveryOptional : Node → List DiscoverySignal
  | .eNB => [.csiRs]
  | .gNB => [.coresetSib1, .pdschSib1, .csiRs]

/-- A set of signals is a discovery burst of `node`, confined within a window
and associated with a duty cycle. -/
@[req "REQ-37213-4.0-020" "REQ-37213-4.0-021"]
def isDiscoveryBurst (node : Node) (signals : List DiscoverySignal) : Bool :=
  (discoveryRequired node).all signals.contains &&
  signals.all (fun s => (discoveryRequired node ++ discoveryOptional node).contains s)

/-! ## Channel access priority classes (Tables 4.1.1-1, 4.2.1-1, 4.5-1) -/

/-- Channel access priority class `p` in {1,2,3,4}. -/
inductive Capc | p1 | p2 | p3 | p4
  deriving DecidableEq, Repr

/-- The numeric value of `p`. -/
def Capc.val : Capc → Nat
  | .p1 => 1 | .p2 => 2 | .p3 => 3 | .p4 => 4

/-- The four classes. -/
def Capc.all : List Capc := [.p1, .p2, .p3, .p4]

/-- One row of a priority class table. -/
structure CapcRow where
  /-- Number of sensing slots of the defer duration, `m_p`. -/
  mp : Nat
  cwMin : Nat
  cwMax : Nat
  /-- Allowed contention window sizes, increasing. -/
  sizes : List Nat
  deriving DecidableEq, Repr

/-- Table 4.1.1-1: DL. -/
@[req "REQ-37213-4.1.1-025" "REQ-37213-4.1.1-035" "REQ-37213-4.1.1-036"]
def dlRow : Capc → CapcRow
  | .p1 => ⟨1, 3, 7, [3, 7]⟩
  | .p2 => ⟨1, 7, 15, [7, 15]⟩
  | .p3 => ⟨3, 15, 63, [15, 31, 63]⟩
  | .p4 => ⟨7, 15, 1023, [15, 31, 63, 127, 255, 511, 1023]⟩

/-- Table 4.2.1-1: UL, rows 1 and 2 (and the common column layout). -/
@[req "REQ-37213-4.2.1-024"]
def ulRow : Capc → CapcRow
  | .p1 => ⟨2, 3, 7, [3, 7]⟩
  | .p2 => ⟨2, 7, 15, [7, 15]⟩
  | .p3 => ⟨3, 15, 1023, [15, 31, 63, 127, 255, 511, 1023]⟩
  | .p4 => ⟨7, 15, 1023, [15, 31, 63, 127, 255, 511, 1023]⟩

/-- Table 4.5-1: SL, the same values as the UL table. -/
@[req "REQ-37213-4.5-010"]
def slRow : Capc → CapcRow := ulRow

/-- Maximum occupancy time `T_mcot,p` of the DL, in milliseconds. For classes
3 and 4 it is 10 ms when the absence of other technologies is guaranteed. -/
@[req "REQ-37213-4.1.1-023" "REQ-37213-4.1.1-037" "REQ-37213-4.1.1-038"]
def dlMcotMs (p : Capc) (noOtherTech : Bool) : Nat :=
  match p with
  | .p1 => 2
  | .p2 => 3
  | .p3 | .p4 => if noOtherTech then 10 else 8

/-- Maximum occupancy time `T_ulmcot,p`, in milliseconds. -/
@[req "REQ-37213-4.2.1-031" "REQ-37213-4.2.1-032" "REQ-37213-4.2.1-033" "REQ-37213-4.2.1-034"]
def ulMcotMs (p : Capc) (noOtherTech : Bool) : Nat :=
  match p with
  | .p1 => 2
  | .p2 => 4
  | .p3 | .p4 => if noOtherTech then 10 else 6

/-- Maximum occupancy time `T_slmcot,p`, in milliseconds. -/
@[req "REQ-37213-4.5-017" "REQ-37213-4.5-018" "REQ-37213-4.5-019" "REQ-37213-4.5-020"]
def slMcotMs (p : Capc) (noOtherTech : Bool) : Nat := ulMcotMs p noOtherTech

/-- A 6 ms UL or SL occupancy may be extended to 8 ms by inserting gaps of at
least 100 µs, with at most 6 ms before any such gap. `gaps` lists
`(msBeforeGap·1000, gapUs)` pairs. -/
@[req "REQ-37213-4.2.1-035" "REQ-37213-4.5-021"]
def extendedMcotOk (totalUs : Nat) (gaps : List (Nat × Nat)) : Bool :=
  decide (totalUs ≤ 6000) ||
  (decide (totalUs ≤ 8000) && !gaps.isEmpty &&
    gaps.all (fun (before, gap) => decide (100 ≤ gap) && decide (before ≤ 6000)))

/-- A table is well formed when `cwMin` and `cwMax` are the ends of the allowed
sizes, the sizes increase, and each size is `2^k - 1`. -/
def CapcRow.wellFormed (r : CapcRow) : Bool :=
  r.sizes.head? == some r.cwMin && r.sizes.getLast? == some r.cwMax &&
  (r.sizes.zip (r.sizes.drop 1)).all (fun (a, b) => decide (a < b)) &&
  r.sizes.all (fun s => (List.range 11).any (fun k => s + 1 == 2 ^ k))

theorem dlRow_wellFormed (p : Capc) : (dlRow p).wellFormed = true := by
  cases p <;> decide

theorem ulRow_wellFormed (p : Capc) : (ulRow p).wellFormed = true := by
  cases p <;> decide

/-! ## Type 1 channel access (clauses 4.1.1, 4.2.1.1, 4.5.1, 4.4.1) -/

/-- Defer duration `T_d`: `T_f = 16 µs` (which starts with an idle sensing slot)
followed by `m_p` sensing slots, in microseconds. -/
@[req "REQ-37213-4.1.1-015" "REQ-37213-4.2.1.1-016" "REQ-37213-4.5.1-013"]
def deferUs (mp : Nat) : Nat := 16 + mp * tsl

/-- Number of sensing slots inside `T_d`: the one in `T_f` plus `m_p`. -/
def deferSlots (mp : Nat) : Nat := mp + 1

/-- What the node observes, and chooses, during one sensing slot. -/
structure Obs where
  /-- The slot was sensed idle. -/
  idle : Bool
  /-- The node chooses to decrement the counter (step 2). -/
  decrement : Bool := true
  /-- The slot overlaps a discovery burst (or, on SL, an S-SSB) that the node
  transmits: the counter is then not decremented. -/
  ownDiscovery : Bool := false
  deriving DecidableEq, Repr

/-- State of the procedure. `deferring r n`: `r` more idle slots of a defer
duration are needed before step 4 with counter `n`. -/
inductive LbtState
  | deferring (remaining counter : Nat)
  | counting (counter : Nat)
  | granted
  deriving DecidableEq, Repr

/-- Step 4: with a zero counter the node stops and may transmit. -/
@[req "REQ-37213-4.1.1-010" "REQ-37213-4.2.1.1-011" "REQ-37213-4.5.1-008"]
def step4 (n : Nat) : LbtState := if n = 0 then .granted else .counting n

/-- Step 2: decrement the counter if it is positive and the node chooses to,
never during its own discovery burst. -/
@[req "REQ-37213-4.1.1-008" "REQ-37213-4.1.1-020" "REQ-37213-4.2.1.1-009" "REQ-37213-4.5.1-006"]
def step2 (n : Nat) (o : Obs) : Nat :=
  if o.decrement && !o.ownDiscovery then n - 1 else n

/-- One sensing slot. In the counting state step 2 runs and then step 3 senses
the slot: idle goes to step 4, busy to step 5. In the deferring state (steps 5
and 6) a busy slot restarts the defer duration and `dl` idle slots in a row
finish it. -/
@[req "REQ-37213-4.1.1-009" "REQ-37213-4.1.1-011" "REQ-37213-4.1.1-012"]
def lbtStep (dl : Nat) (s : LbtState) (o : Obs) : LbtState :=
  match s with
  | .granted => .granted
  | .counting n =>
    let n' := step2 n o
    if o.idle then step4 n' else .deferring dl n'
  | .deferring r n =>
    if o.idle then
      (if r ≤ 1 then step4 n else .deferring (r - 1) n)
    else .deferring dl n

/-- Step 1 after the initial defer duration: the counter starts at `N_init` and
the channel must first be idle for a defer duration. -/
@[req "REQ-37213-4.1.1-005" "REQ-37213-4.2.1.1-006" "REQ-37213-4.5.1-003"]
def lbtStart (dl nInit : Nat) : LbtState := .deferring dl nInit

/-- Runs the procedure over a sequence of sensing slots. -/
@[req "REQ-37213-4.1.1-006" "REQ-37213-4.2.1.1-007" "REQ-37213-4.5.1-004"]
def lbtRun (dl : Nat) (s : LbtState) (os : List Obs) : LbtState :=
  os.foldl (lbtStep dl) s

/-- `N_init` is drawn uniformly between 0 and `CW_p`; the random draw is an
input reduced to that range. -/
@[req "REQ-37213-4.1.1-007" "REQ-37213-4.2.1.1-008" "REQ-37213-4.5.1-005"]
def drawCounter (cw random : Nat) : Nat := random % (cw + 1)

theorem drawCounter_le (cw random : Nat) : drawCounter cw random ≤ cw := by
  unfold drawCounter
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

/-- Every value of `0 .. CW` can be drawn. -/
theorem drawCounter_surjective (cw v : Nat) (h : v ≤ cw) : ∃ r, drawCounter cw r = v :=
  ⟨v, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)⟩

theorem lbtStep_granted (dl : Nat) (o : Obs) : lbtStep dl .granted o = .granted := rfl

/-- Access is never granted by a busy slot. -/
theorem busy_never_grants (dl : Nat) (s : LbtState) (o : Obs)
    (hs : s ≠ .granted) (hbusy : o.idle = false) : lbtStep dl s o ≠ .granted := by
  cases s with
  | granted => exact absurd rfl hs
  | counting n => simp [lbtStep, hbusy]
  | deferring r n => simp [lbtStep, hbusy]

/-- On an idle channel a counting node decrements once per slot and is granted
after exactly `n` slots. -/
theorem counting_idle (dl n : Nat) :
    lbtRun dl (step4 n) (List.replicate n { idle := true }) = .granted := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : lbtStep dl (.counting (n + 1)) { idle := true } = step4 n := by
      simp [lbtStep, step2]
    simp only [lbtRun, List.replicate_succ, List.foldl_cons] at *
    rw [show step4 (n + 1) = .counting (n + 1) by simp [step4], this]
    exact ih

/-- On an idle channel the defer duration takes `r` slots and leads to step 4. -/
theorem deferring_idle (dl r n : Nat) :
    lbtRun dl (.deferring (r + 1) n) (List.replicate (r + 1) { idle := true }) = step4 n := by
  induction r with
  | zero => simp [lbtRun, lbtStep]
  | succ r ih =>
    have : lbtStep dl (.deferring (r + 2) n) { idle := true } = .deferring (r + 1) n := by
      simp [lbtStep]
    rw [List.replicate_succ]
    simp only [lbtRun, List.foldl_cons] at *
    rw [this]; exact ih

/-- Termination: on an idle channel access is granted after the `m_p + 1` slots
of the defer duration plus `N_init` back-off slots. -/
theorem lbt_idle_terminates (mp nInit : Nat) :
    lbtRun (deferSlots mp) (lbtStart (deferSlots mp) nInit)
      (List.replicate (deferSlots mp) { idle := true }
        ++ List.replicate nInit { idle := true }) = .granted := by
  unfold lbtStart lbtRun
  rw [List.foldl_append]
  have h := deferring_idle (deferSlots mp) mp nInit
  unfold lbtRun at h
  unfold deferSlots at *
  rw [h]
  exact counting_idle (mp + 1) nInit

/-- The counter held by a state. -/
def LbtState.counterVal : LbtState → Nat
  | .deferring _ n => n
  | .counting n => n
  | .granted => 0

/-- The counter never increases and drops by at most one per sensing slot, so
granting access needs at least `N_init` sensing slots. -/
theorem counterVal_step (dl : Nat) (s : LbtState) (o : Obs) :
    s.counterVal ≤ (lbtStep dl s o).counterVal + 1 ∧
      (lbtStep dl s o).counterVal ≤ s.counterVal := by
  have hs4 : ∀ m, (step4 m).counterVal = m := by
    intro m; unfold step4; split <;> simp_all [LbtState.counterVal]
  have h2 : ∀ m, m ≤ step2 m o + 1 ∧ step2 m o ≤ m := by
    intro m; unfold step2; split <;> omega
  cases s with
  | granted => exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  | counting n =>
    have h := h2 n
    have e : (lbtStep dl (.counting n) o).counterVal = step2 n o := by
      cases hi : o.idle
      · simp [lbtStep, hi, LbtState.counterVal]
      · simp [lbtStep, hi, hs4]
    rw [e]; exact h
  | deferring r n =>
    have e : (lbtStep dl (.deferring r n) o).counterVal = n := by
      cases hi : o.idle
      · simp [lbtStep, hi, LbtState.counterVal]
      · by_cases hr : r ≤ 1
        · simp [lbtStep, hi, hr, hs4]
        · simp [lbtStep, hi, hr, LbtState.counterVal]
    rw [e]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩

theorem counterVal_run (dl : Nat) (os : List Obs) (s : LbtState) :
    s.counterVal ≤ (lbtRun dl s os).counterVal + os.length := by
  induction os generalizing s with
  | nil => simp [lbtRun]
  | cons o os ih =>
    have h1 := (counterVal_step dl s o).1
    have h2 := ih (lbtStep dl s o)
    simp only [lbtRun, List.foldl_cons, List.length_cons] at *
    omega

/-- A node with counter `N_init` cannot be granted access in fewer than
`N_init` sensing slots. -/
theorem grant_needs_slots (dl nInit : Nat) (os : List Obs)
    (h : lbtRun dl (lbtStart dl nInit) os = .granted) : nInit ≤ os.length := by
  have := counterVal_run dl os (lbtStart dl nInit)
  rw [h] at this
  simpa [lbtStart, LbtState.counterVal] using this

/-! ### Transmitting after the counter reached zero -/

/-- What a node with a finished back-off and no transmission yet may do when it
becomes ready to transmit. -/
inductive ReadyAction
  /-- Transmit on the channel. -/
  | transmit
  /-- Go back to step 1 after an idle defer duration. -/
  | restartAfterDefer
  deriving DecidableEq, Repr

/-- After step 4 the node transmits if the slot sensed when it is ready is idle
and the defer duration immediately before the transmission was idle throughout;
otherwise it restarts from step 1 after an idle defer duration. -/
@[req "REQ-37213-4.1.1-013" "REQ-37213-4.2.1.1-014" "REQ-37213-4.5.1-011"]
def readyAfterStop (readySlotIdle : Bool) (deferBefore : List Bool) : ReadyAction :=
  if readySlotIdle && deferBefore.all id then .transmit else .restartAfterDefer

/-- The restart half of `readyAfterStop`. -/
@[req "REQ-37213-4.1.1-014" "REQ-37213-4.2.1.1-015" "REQ-37213-4.5.1-012"]
def mustRestart (readySlotIdle : Bool) (deferBefore : List Bool) : Bool :=
  readyAfterStop readySlotIdle deferBefore == .restartAfterDefer

theorem transmit_iff_idle (r : Bool) (d : List Bool) :
    readyAfterStop r d = .transmit ↔ r = true ∧ ∀ x ∈ d, x = true := by
  unfold readyAfterStop
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true, List.all_eq_true, id_eq] at h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => ReadyAction.noConfusion h', fun h' => absurd h' h⟩

/-- `CW_min,p` and `CW_max,p` are chosen before step 1 from the class table,
with `CW_p` between them. -/
@[req "REQ-37213-4.1.1-016" "REQ-37213-4.1.1-017" "REQ-37213-4.2.1.1-017" "REQ-37213-4.2.1.1-018"]
def cwBounds (row : CapcRow) : Nat × Nat := (row.cwMin, row.cwMax)

/-- `m_p`, `CW_min,p` and `CW_max,p` come from the table row of the priority
class signalled or selected. -/
@[req "REQ-37213-4.1.1-018" "REQ-37213-4.2.1.1-019" "REQ-37213-4.5.1-016"]
def lbtParams (table : Capc → CapcRow) (p : Capc) : Nat × (Nat × Nat) :=
  (deferSlots (table p).mp, cwBounds (table p))

/-- A node does not transmit for longer than the maximum occupancy time of its
priority class. -/
@[req "REQ-37213-4.1.1-019" "REQ-37213-4.2.1-022" "REQ-37213-4.5-007"]
def withinMcot (mcotMs occupancyUs : Nat) : Bool := decide (occupancyUs ≤ 1000 * mcotMs)

/-- A gNB may use any class for transmissions, including discovery bursts, that
meet the conditions of clause 4.1.1, but must use the class of the unicast user
plane data multiplexed in PDSCH when there is such data. -/
@[req "REQ-37213-4.1.1-021" "REQ-37213-4.1.1-022"]
def gnbClassAllowed (unicastDataClass : Option Capc) (chosen : Capc) : Bool :=
  match unicastDataClass with
  | none => true
  | some p => chosen == p

/-! ## Regional limitation in Japan (clause 4.1.1.1) -/

/-- Sensing interval `T_js = 34 µs`: `T_f` and two sensing slots. -/
@[req "REQ-37213-4.1.1.1-002"]
def tjs : Nat := 16 + 2 * tsl

/-- `T_js` is idle when all its sensing slots are (the one in `T_f` and the two
after it). -/
@[req "REQ-37213-4.1.1.1-003"]
def japanIdle (slots : List Bool) : Bool := decide (slots.length = 3) && slots.all id

/-- After a transmission following step 4 the node may continue with a further
transmission of at most `T_j = 4 ms` after an idle `T_js`, as long as sensing
plus transmission stay within `1000 T_mcot + ⌈T_mcot/T_j - 1⌉ T_js` µs
(`T_mcot` in milliseconds). -/
@[req "REQ-37213-4.1.1.1-001"]
def japanMayContinue (mcotMs nextMs totalUs : Nat) (slots : List Bool) : Bool :=
  japanIdle slots && decide (nextMs ≤ 4) &&
  decide (totalUs ≤ 1000 * mcotMs + ((mcotMs + 3) / 4 - 1) * tjs)

/-! ## Deterministic sensing: Type 2 (clauses 4.1.2, 4.2.1.2, 4.5.2) -/

/-- The kinds of deterministic sensing. -/
inductive Type2 | a | b | c
  deriving DecidableEq, Repr

/-- Sensing interval of Type 2A: `T_f = 16 µs` then one sensing slot. -/
@[req "REQ-37213-4.1.2.1-001" "REQ-37213-4.2.1.2.1-002" "REQ-37213-4.5.2.1-001" "REQ-37213-4.5.2.1-002"]
def type2aUs : Nat := 16 + tsl

/-- Type 2A is idle when both of its sensing slots (the one starting `T_f` and
the one after `T_f`) are idle. -/
@[req "REQ-37213-4.1.2.1-002" "REQ-37213-4.2.1.2.1-003" "REQ-37213-4.5.2.1-003"]
def type2aIdle (firstSlot secondSlot : Bool) : Bool := firstSlot && secondSlot

/-- Sensing window of Type 2B, `T_f = 16 µs`. -/
@[req "REQ-37213-4.1.2.2-001" "REQ-37213-4.2.1.2.2-002" "REQ-37213-4.5.2.2-001"]
def type2bUs : Nat := 16

/-- Type 2B: idle for at least 5 µs in total, of which at least 4 µs fall in the
sensing slot (the last 9 µs of `T_f`). -/
@[req "REQ-37213-4.1.2.2-002" "REQ-37213-4.2.1.2.2-003" "REQ-37213-4.5.2.2-002"]
def type2bIdle (totalQuietUs slotQuietUs : Nat) : Bool :=
  decide (5 ≤ totalQuietUs) && decide (4 ≤ slotQuietUs)

/-- Type 2C does not sense; the transmission is at most 584 µs long. -/
@[req "REQ-37213-4.1.2.3-001" "REQ-37213-4.1.2.3-002" "REQ-37213-4.2.1.2.3-002" "REQ-37213-4.5.2.3-002"]
def type2cAllowed (durationUs : Nat) : Bool := decide (durationUs ≤ 584)

/-- Type 2C never senses (UL and SL). -/
@[req "REQ-37213-4.2.1.2.3-001" "REQ-37213-4.5.2.3-001"]
def type2Senses : Type2 → Bool
  | .c => false
  | _ => true

/-- Type 1 sensing is random, Type 2 deterministic. -/
@[req "REQ-37213-4.1.2-001" "REQ-37213-4.2.1.2-001" "REQ-37213-4.5.2-001" "REQ-37213-4.1.1-001"]
def isDeterministic : Option Type2 → Bool
  | some _ => true
  | none => false

end FiveGLean.TS37213
