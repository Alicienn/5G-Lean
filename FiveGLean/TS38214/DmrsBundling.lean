/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 6.1.7: DM-RS bundling

The nominal time domain windows (TDW) of PUSCH and PUCCH repetitions, the events
that break power consistency and phase continuity, and the actual TDWs.
-/

namespace FiveGLean.TS38214

/-! ### Nominal windows -/

/-- The length of every nominal TDW but the last: the configured window length, else
`min(maxDuration, M)`. -/
@[req "REQ-38214-6.1.7-002" "REQ-38214-6.1.7-003" "REQ-38214-6.1.7-004"]
def nominalTdwLength (configured : Option Nat) (maxDuration m : Nat) : Nat :=
  configured.getD (min maxDuration m)

/-- The PUCCH rule is the same with its parameters. -/
@[req "REQ-38214-6.1.7-008" "REQ-38214-6.1.7-009" "REQ-38214-6.1.7-010"]
def pucchNominalTdwLength (configured : Option Nat) (maxDuration m : Nat) : Nat :=
  nominalTdwLength configured maxDuration m

/-- `N` and `K` of the repetition type: `N` slots for the TBS of TB processing over
multiple slots, `1` otherwise. -/
@[req "REQ-38214-6.1.7-005" "REQ-38214-6.1.7-006" "REQ-38214-6.1.7-007"]
def bundlingSlots (tboms : Bool) (n k : Nat) : Nat := if tboms then n * k else k

/-- Splits the slots of the transmissions into windows of `len` entries. -/
def chunk (len : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, s :: ss =>
    (s :: ss.takeWhile (· < s + len)) :: chunk len fuel (ss.dropWhile (· < s + len))

/-- The nominal TDWs over the slots of the transmissions (the slots determined with
available slot counting, else every slot): the first starts at the first slot, each
next one at the first slot after the previous, the last ends at the last slot. -/
@[req "REQ-38214-6.1.7-001" "REQ-38214-6.1.7-011" "REQ-38214-6.1.7-012" "REQ-38214-6.1.7-013"]
def nominalTdws (len : Nat) (slots : List Nat) : List (List Nat) := chunk len slots.length slots

theorem chunk_flatten (len fuel : Nat) (l : List Nat) (h : l.length ≤ fuel) :
    (chunk len fuel l).flatten = l := by
  induction fuel generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons a l => simp at h
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons s ss =>
      have hd : (ss.dropWhile (· < s + len)).length ≤ n := by
        have := (List.dropWhile_sublist (l := ss) (fun x => decide (x < s + len))).length_le
        simp only [List.length_cons] at h
        omega
      simp only [chunk, List.flatten_cons, ih _ hd, List.cons_append, List.takeWhile_append_dropWhile]

/-- Every slot of the transmissions is in exactly one nominal TDW, in order. -/
@[req "REQ-38214-6.1.7-014" "REQ-38214-6.1.7-015" "REQ-38214-6.1.7-016" "REQ-38214-6.1.7-017"]
theorem nominalTdws_flatten (len : Nat) (s : List Nat) : (nominalTdws len s).flatten = s :=
  chunk_flatten len _ _ (Nat.le_refl _)

/-- Without available slot counting (and type B) a window starts at the first slot
after the previous one. -/
@[req "REQ-38214-6.1.7-018"]
def consecutiveTdwStart (previousLast : Nat) : Nat := previousLast + 1

/-- PUCCH windows follow the same construction over the PUCCH slots. -/
@[req "REQ-38214-6.1.7-019" "REQ-38214-6.1.7-020" "REQ-38214-6.1.7-021" "REQ-38214-6.1.7-022"]
theorem pucchTdws_flatten (len : Nat) (s : List Nat) : (nominalTdws len s).flatten = s :=
  nominalTdws_flatten len s

/-! ### Events -/

/-- The events that stop power consistency and phase continuity. -/
inductive TdwEvent where
  | downlinkSlot
  | sbfdTransition
  | gapOver13Symbols
  | nonZeroGapWithoutCapability
  | otherUplinkBetween
  | dropOrCancel
  | srsSetChange
  | spatialRelationChange
  | timingAdjustment
  | frequencyHopping
  | redCapOverlap
  deriving DecidableEq, Repr

/-- Downlink slots and SBFD transitions. -/
@[req "REQ-38214-6.1.7-037" "REQ-38214-6.1.7-038" "REQ-38214-6.1.7-039"]
def dlEvent (downlink sbfdTransition : Bool) : List TdwEvent :=
  (if downlink then [.downlinkSlot] else []) ++ if sbfdTransition then [.sbfdTransition] else []

/-- A gap between consecutive transmissions: over 13 symbols with the capability, any
non-zero gap without it, or other uplink between them. -/
@[req "REQ-38214-6.1.7-040" "REQ-38214-6.1.7-041" "REQ-38214-6.1.7-042"]
def gapEvent (capable otherUplink : Bool) (gap : Nat) : Option TdwEvent :=
  if capable then
    if 13 < gap then some .gapOver13Symbols else if otherUplink then some .otherUplinkBetween else none
  else if gap ≠ 0 then some .nonZeroGapWithoutCapability else none

theorem gapEvent_back_to_back (c : Bool) : gapEvent c false 0 = none := by cases c <;> rfl

/-- Drops and cancellations, two SRS resource sets or two spatial relations without
multipanel schemes, timing advance and frequency hopping are events. -/
@[req "REQ-38214-6.1.7-043" "REQ-38214-6.1.7-044" "REQ-38214-6.1.7-045" "REQ-38214-6.1.7-046"]
def txEvent (dropped srsSetChanged relationChanged : Bool) : Bool :=
  dropped || srsSetChanged || relationChanged

@[req "REQ-38214-6.1.7-047" "REQ-38214-6.1.7-048" "REQ-38214-6.1.7-049" "REQ-38214-6.1.7-050"]
def otherEvent (timingAdvance hopping redCapDrop : Bool) : Bool :=
  timingAdvance || hopping || redCapDrop

/-- A reduced capability half-duplex UE also sees gaps overlapping a DL symbol. -/
@[req "REQ-38214-6.1.7-051"]
def redCapGapEvent (redCapHd gapOverlapsDl : Bool) : Bool := redCapHd && gapOverlapsDl

/-! ### Actual windows -/

/-- Cuts a nominal TDW at events: `event t` tells that an event precedes the
transmission `t`; with window restart a new window starts after it, else the
window ends for good. -/
@[req "REQ-38214-6.1.7-023" "REQ-38214-6.1.7-024" "REQ-38214-6.1.7-025" "REQ-38214-6.1.7-026"]
def actualTdws (restart : Bool) (event : Nat → Bool) : List Nat → List (List Nat)
  | [] => []
  | t :: ts =>
    match _h : ts.dropWhile (fun x => !event x) with
    | [] => [t :: ts.takeWhile (fun x => !event x)]
    | r :: rs =>
      (t :: ts.takeWhile (fun x => !event x)) ::
        (if restart then actualTdws restart event (r :: rs) else [])
  termination_by l => l.length
  decreasing_by
    have := (List.dropWhile_sublist (l := ts) (fun x => !event x)).length_le
    rw [_h] at this
    simp only [List.length_cons] at this ⊢
    omega

/-- Without window restart there is one actual TDW, ending at the last transmission
before the first event. -/
@[req "REQ-38214-6.1.7-027" "REQ-38214-6.1.7-028"]
theorem actualTdws_noRestart (e : Nat → Bool) (t : Nat) (ts : List Nat) :
    actualTdws false e (t :: ts) = [t :: ts.takeWhile (fun x => !e x)] := by
  rw [actualTdws]
  split <;> rfl

/-- With `pusch-WindowRestart` the next window starts at the first transmission after
the event. -/
@[req "REQ-38214-6.1.7-029"]
theorem actualTdws_restart (e : Nat → Bool) (t r : Nat) (ts rs : List Nat)
    (h : ts.dropWhile (fun x => !e x) = r :: rs) :
    actualTdws true e (t :: ts) =
      (t :: ts.takeWhile (fun x => !e x)) :: actualTdws true e (r :: rs) := by
  rw [actualTdws]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i r' rs' h'
    rw [h] at h'
    cases h'
    rfl

/-- PUCCH actual windows follow the same rules inside a nominal window. -/
@[req "REQ-38214-6.1.7-030" "REQ-38214-6.1.7-031" "REQ-38214-6.1.7-032" "REQ-38214-6.1.7-033"]
def pucchActualTdws (restart : Bool) (event : Nat → Bool) (window : List Nat) : List (List Nat) :=
  actualTdws restart event window

/-- Without events the whole nominal window is one actual window, ending at its last
transmission. -/
@[req "REQ-38214-6.1.7-034" "REQ-38214-6.1.7-035" "REQ-38214-6.1.7-036"]
theorem actualTdws_noEvent (r : Bool) (t : Nat) (ts : List Nat) :
    actualTdws r (fun _ => false) (t :: ts) = [t :: ts] := by
  have htw : ts.takeWhile (fun _ => true) = ts := by induction ts <;> simp_all
  have hdw : ts.dropWhile (fun _ => true) = [] := by induction ts <;> simp_all
  rw [actualTdws]
  split
  · simp [htw]
  · rename_i h'
    rw [show ts.dropWhile (fun x => !(fun _ => false) x) = [] from hdw] at h'
    cases h'

/-- The UE keeps power and phase across the transmissions of one actual window, within
it even without a gap. -/
@[req "REQ-38214-6.1.7-052" "REQ-38214-6.1.7-053"]
def samePhase (windows : List (List Nat)) (a b : Nat) : Bool :=
  windows.any fun w => w.contains a && w.contains b

/-! ### Checks -/

#guard nominalTdws 2 [3, 4, 5, 9] = [[3, 4], [5], [9]]
#guard actualTdws true (· == 3) [1, 2, 3, 4] = [[1, 2], [3, 4]]
#guard actualTdws false (· == 3) [1, 2, 3, 4] = [[1, 2]]

end FiveGLean.TS38214
