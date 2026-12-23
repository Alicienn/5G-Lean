/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchMux

/-!
# TS 38.213 clauses 9.2.5.0 and 9.2.5.4: SL priority and SPS HARQ-ACK deferral
-/

namespace FiveGLean.TS38213.SpsDefer

/-! ### Sidelink HARQ-ACK against DL UCI (clause 9.2.5.0) -/

/-- With a second PUCCH of priority 1 and no URLLC threshold the second PUCCH wins; otherwise
the first PUCCH wins only below the threshold that applies. -/
@[req "REQ-38213-9.2.5.0-003" "REQ-38213-9.2.5.0-004" "REQ-38213-9.2.5.0-006"
  "REQ-38213-9.2.5.0-008"]
theorem slWins_cases (p u t : Nat) :
    PucchMux.slWins p true none (some t) = false ∧
    PucchMux.slWins p true (some u) (some t) = decide (p < u) ∧
    PucchMux.slWins p false (some u) (some t) = decide (p < t) := by
  refine ⟨rfl, rfl, rfl⟩

/-- When the DL PUCCH wins, a single resource multiplexes its UCI. -/
@[req "REQ-38213-9.2.5.0-010"]
def singleResource (slWinsFirst : Bool) : Nat := if slWinsFirst then 2 else 1

/-! ### Deferral of SPS HARQ-ACK (clause 9.2.5.4) -/

/-- The first-slot PUCCH: its resource, priority and overlaps. -/
structure FirstPucch where
  fromSpsList : Bool
  cancelledByHigher : Bool
  overlapsDownlink : Bool
  deriving Repr

/-- SPS HARQ-ACK is deferred when `sps-HARQ-Deferral` is provided and the PUCCH of the SPS list
or of `n1PUCCH-AN`, not cancelled by a higher priority, overlaps a downlink or SS/PBCH or
Type0 CORESET symbol. -/
@[req "REQ-38213-9.2.5.4-001" "REQ-38213-9.2.5.4-002" "REQ-38213-9.2.5.4-003"
  "REQ-38213-9.2.5.4-004"]
def defers (provided : Bool) (p : FirstPucch) : Bool :=
  provided && p.fromSpsList && !p.cancelledByHigher && p.overlapsDownlink

/-- Where the deferred bits can go in a candidate slot. -/
inductive Carrier
  | none_
  | type3Trigger
  | pusch
  | otherPucch
  | spsPucch (smallerPriority dropped downlinkOverlap : Bool)
  deriving Repr, DecidableEq

/-- The search stops at a slot with a Type-3 trigger, a PUSCH or another PUCCH for the bits, an
SPS PUCCH of smaller priority that is dropped, or an SPS PUCCH that is not dropped and has no
downlink symbol. -/
@[req "REQ-38213-9.2.5.4-007" "REQ-38213-9.2.5.4-009" "REQ-38213-9.2.5.4-010"
  "REQ-38213-9.2.5.4-011"]
def stops : Carrier → Bool
  | .none_ => false
  | .type3Trigger | .pusch | .otherPucch => true
  | .spsPucch smaller dropped dl => (smaller && dropped) || (!dropped && !dl)

/-- The earliest second slot after `first` whose carrier ends the search, within the slots
`first + 1 .. first + maxDefer`. -/
@[req "REQ-38213-9.2.5.4-005" "REQ-38213-9.2.5.4-006"]
def secondSlot (carrier : Nat → Carrier) (first maxDefer : Nat) : Option Nat :=
  ((List.range maxDefer).map (first + 1 + ·)).find? fun s => stops (carrier s)

theorem secondSlot_gt (c : Nat → Carrier) (first m s : Nat) (h : secondSlot c first m = some s) :
    first < s ∧ s ≤ first + m ∧ stops (c s) = true := by
  have hm := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  simp only [List.mem_map, List.mem_range] at hm
  obtain ⟨k, hk, rfl⟩ := hm
  exact ⟨by omega, by omega, hs⟩

/-- With a periodic cell switching pattern the second slot and its cell follow it (clause
9.A). -/
@[req "REQ-38213-9.2.5.4-008"]
def secondCell (pattern : Option (Nat → Nat)) (pcell slot : Nat) : Nat :=
  match pattern with
  | some f => f slot
  | none => pcell

/-- The deferred bits are those of the configurations whose deferral value reaches the distance
to the second slot, and not of a HARQ process receiving a new transport block first. -/
@[req "REQ-38213-9.2.5.4-013"]
def keptBit (deferral distance : Nat) (processReused : Bool) : Bool :=
  decide (distance ≤ deferral) && !processReused

/-- The deferred bits are appended to the bits of the second slot. -/
@[req "REQ-38213-9.2.5.4-012" "REQ-38213-9.2.5.4-015"]
def thirdBits (fourth second : List Bool) : List Bool := fourth ++ second

/-- Deferral is not provided together with repetitions on PUCCH resources of the same
priority. -/
@[req "REQ-38213-9.2.5.4-014"]
def configOk (deferral repetition : Bool) : Bool := !(deferral && repetition)

/-- Up to 11 UCI bits, `n_HARQ-ACK` is that of the fourth bits plus that of the deferred
ones. -/
@[req "REQ-38213-9.2.5.4-016" "REQ-38213-9.2.5.4-017" "REQ-38213-9.2.5.4-018"]
def nHarq (n0 n1 oAck oSr oCsi : Nat) : Option Nat :=
  if oAck + oSr + oCsi ≤ 11 then some (n0 + n1) else none

end FiveGLean.TS38213.SpsDefer
