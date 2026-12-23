/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchMux
import FiveGLean.TS38213.PucchUci

/-!
# TS 38.213 clause 9.2.3: PUCCH slot and resource for HARQ-ACK

The slot of the HARQ-ACK feedback, the timing and resource indicator tables, the multiplexing
timeline `N3` and the format 0 cyclic shifts.
-/

namespace FiveGLean.TS38213.PucchHarqRes

/-! ### Which HARQ-ACK is generated -/

/-- HARQ-ACK is assumed for a disabled HARQ process too, except for multicast G-RNTIs and
G-CS-RNTIs with disabled feedback. -/
@[req "REQ-38213-9.2.3-002" "REQ-38213-9.2.3-003"]
def assumesAck (multicastRnti feedbackDisabled : Bool) : Bool := !(multicastRnti && feedbackDisabled)

theorem assumesAck_unicast (d : Bool) : assumesAck false d = true := rfl

/-- Without the separate feedback mode there is one PUCCH with HARQ-ACK per slot and priority. -/
@[req "REQ-38213-9.2.3-006"]
def harqPucchOk (separate : Bool) (perPriority : Nat) : Bool := separate || decide (perPriority ≤ 1)

/-! ### The slot -/

/-- The values of `k` of the DCI format 4_1 when none are configured. -/
@[req "REQ-38213-9.2.3-010"]
def multicastDefault41 (configured : Option (List Nat)) : List Nat :=
  configured.getD [1, 2, 3, 4, 5, 6, 7, 8]

/-- DCI format 4_2 takes the multicast configuration if provided, else `pucch-Config`. -/
@[req "REQ-38213-9.2.3-011"]
def multicastValues42 (multicast : Option (List Nat)) (pucchConfig : List Nat) : List Nat :=
  multicast.getD pucchConfig

/-- The values of a unicast DCI format other than 1_0 are those configured. -/
@[req "REQ-38213-9.2.3-008"]
def unicastValue (configured : List Nat) (field : Nat) : Option Nat := configured[field]?

/-- The timing value counts slots of the cell the DCI indicates, else of the PCell. -/
@[req "REQ-38213-9.2.3-009"]
def timingCell (indicated : Option Nat) (pcell : Nat) : Nat := indicated.getD pcell

/-- With `pucch-sSCellPattern` the rules below apply to the PCell, else to the PUCCH cell. -/
@[req "REQ-38213-9.2.3-012"]
def ruleCell (pattern : Bool) (pcell pucchCell : Nat) : Nat := if pattern then pcell else pucchCell

/-- The UL slot of the feedback is `n + k`, `n` being the last UL slot overlapping the
reception. -/
@[req "REQ-38213-9.2.3-013"]
def ackSlot (n k : Nat) : Nat := n + k

theorem ackSlot_ge (n k : Nat) : n ≤ ackSlot n k := by unfold ackSlot; omega

/-- `k` comes from the DCI timing field when present, else from the configuration; it is the
value of the activating DCI for an SPS PDSCH. -/
@[req "REQ-38213-9.2.3-015" "REQ-38213-9.2.3-016"]
def timingK (field : Option Nat) (configured : Nat) : Nat := field.getD configured

/-! ### Table 9.2.3-1: PDSCH-to-HARQ_feedback timing indicator -/

/-- The row of a field value: the number of slots is the value at that index of the configured
list. -/
@[req "REQ-38213-9.2.3-024" "REQ-38213-9.2.3-025" "REQ-38213-9.2.3-026" "REQ-38213-9.2.3-027"]
def timingRowLow (configured : List Nat) (field : Fin 4) : Option Nat := configured[field.val]?

/-- The rows that need a three-bit field. -/
@[req "REQ-38213-9.2.3-028" "REQ-38213-9.2.3-029" "REQ-38213-9.2.3-030" "REQ-38213-9.2.3-031"]
def timingRowHigh (configured : List Nat) (field : Fin 4) : Option Nat := configured[4 + field.val]?

/-- The table columns: one, two and three bits, with a header over the slot numbers. -/
@[req "REQ-38213-9.2.3-019" "REQ-38213-9.2.3-021" "REQ-38213-9.2.3-022" "REQ-38213-9.2.3-023"]
def fieldRows (bits : Nat) : Nat := 2 ^ bits

/-! ### PUCCH resource indicator -/

/-- The index of the resource in the set: the field value, or the first resource without a
field. -/
@[req "REQ-38213-9.2.3-036"]
def priIndex (field : Option Nat) : Nat := field.getD 0

/-- Table 9.2.3-2: the resource of a field value is that value of `resourceList`. -/
@[req "REQ-38213-9.2.3-053" "REQ-38213-9.2.3-054" "REQ-38213-9.2.3-055" "REQ-38213-9.2.3-056"]
def priRowLow (resourceList : List Nat) (field : Fin 4) : Option Nat := resourceList[field.val]?

@[req "REQ-38213-9.2.3-057" "REQ-38213-9.2.3-058" "REQ-38213-9.2.3-059" "REQ-38213-9.2.3-060"]
def priRowHigh (resourceList : List Nat) (field : Fin 4) : Option Nat :=
  resourceList[4 + field.val]?

/-- The set is chosen after the number of bits, then the resource by the indicator. -/
@[req "REQ-38213-9.2.3-004" "REQ-38213-9.2.3-032"]
def harqResource (cfg : Nat → Option (Option Nat)) (o : Nat) (resourceLists : Nat → List Nat)
    (pri : Option Nat) : Option Nat :=
  (PucchUci.selectSet cfg o).bind fun set => (resourceLists set)[priIndex pri]?

/-- The linked candidate case of clause 9.2.3 uses levels 8 and 16. -/
@[req "REQ-38213-9.2.3-039" "REQ-38213-9.2.3-041" "REQ-38213-9.2.3-042" "REQ-38213-9.2.3-044"]
def linkedLevel16 (set1 set2 : Nat) (l1 l3 cce2 cce4 : Nat) : Bool :=
  decide (set2 < set1) && ((l1 == 8 && l3 == 16) || (l1 == 16 && l3 == 8)) && cce2 != cce4

/-! ### Multiplexing a later DCI -/

/-- `N3` in symbols times two (to keep halves), for SCS configuration `mu`; `fast` is
`processingType2Enabled`. -/
@[req "REQ-38213-9.2.3-062"]
def n3x2 (fast : Bool) (mu : Nat) : Option Nat :=
  if fast then
    match mu with
    | 0 => some 6 | 1 => some 9 | 2 => some 18 | _ => none
  else
    match mu with
    | 0 => some 16 | 1 => some 20 | 2 => some 34 | 3 => some 40 | 5 => some 160 | 6 => some 320
    | _ => none

/-- The UE does not expect to multiplex the second HARQ-ACK when its PDCCH is not earlier than
the deadline before the first resource. -/
@[req "REQ-38213-9.2.3-061"]
def lateDci (pdcchStart resourceStart deadline : Nat) : Bool :=
  decide (resourceStart ≤ pdcchStart + deadline)

/-- With fast processing the deadline is never longer. -/
theorem n3x2_fast_le (mu a b : Nat) (ha : n3x2 true mu = some a) (hb : n3x2 false mu = some b) :
    a ≤ b := by
  match mu with
  | 0 | 1 | 2 => simp [n3x2] at ha hb; omega
  | _ + 3 => simp [n3x2] at ha

/-- A first SPS PDSCH reception without an SPS PUCCH list uses `n1PUCCH-AN`. -/
@[req "REQ-38213-9.2.3-063"]
def spsFirstResource (n1PucchAn : Nat) (spsList : Option (List Nat)) : Option Nat :=
  if spsList.isNone then some n1PucchAn else none

/-! ### PUCCH format 0 cyclic shifts and format 1 initial shift -/

/-- Table 9.2.3-3: the shifts for one bit. -/
@[req "REQ-38213-9.2.3-067" "REQ-38213-9.2.3-068" "REQ-38213-9.2.3-069" "REQ-38213-9.2.3-070"]
theorem mcs1_table : PucchMux.mcs1 false = 0 ∧ PucchMux.mcs1 true = 6 := ⟨rfl, rfl⟩

/-- Table 9.2.3-4: the shifts for the pairs `(0,0)`, `(0,1)`, `(1,1)` and `(1,0)`. -/
@[req "REQ-38213-9.2.3-074" "REQ-38213-9.2.3-075" "REQ-38213-9.2.3-076" "REQ-38213-9.2.3-077"]
theorem mcs2_table : PucchMux.mcs2 false false = 0 ∧ PucchMux.mcs2 false true = 3 ∧
    PucchMux.mcs2 true true = 6 ∧ PucchMux.mcs2 true false = 9 := ⟨rfl, rfl, rfl, rfl⟩

/-- Format 1 takes `initialCyclicShift`, or else the initial shift of clause 9.2.1. -/
@[req "REQ-38213-9.2.3-083"]
def format1Shift (configured : Option Nat) (initial : Nat) : Nat := configured.getD initial

/-! ### SR transmission (clause 9.2.4) -/

/-- The SR configurations: for SR, LRR of an SCell, one or two BFR configurations and LBT
failure recovery, each on PUCCH format 0 or 1. -/
inductive SrConfig
  | sr | lrrSCell | bfr (second : Bool) | lbtSCell
  deriving Repr, DecidableEq

/-- An SR configuration uses format 0 or 1; the second BFR one needs `twoLRRcapability`. -/
@[req "REQ-38213-9.2.4-001" "REQ-38213-9.2.4-002" "REQ-38213-9.2.4-003" "REQ-38213-9.2.4-004"]
def srConfigOk (twoLrr : Bool) (config : SrConfig) (format : Nat) : Bool :=
  decide (format ≤ 1) && (config != .bfr true || twoLrr)

/-- Periodicity (in symbols or slots) and offset (in slots) of the SR. -/
@[req "REQ-38213-9.2.4-007"]
structure SrTiming where
  periodicity : Nat
  offset : Nat

/-- The PUCCH is sent only for a positive SR: with format 0 `m_cs = 0`, with format 1
`b(0) = 0`. -/
@[req "REQ-38213-9.2.4-014" "REQ-38213-9.2.4-015"]
def srPayload (positive : Bool) (format : Nat) : Option (Nat × Nat) :=
  if !positive then none else if format = 0 then some (0, 0) else some (1, 0)

theorem srPayload_negative (f : Nat) : srPayload false f = none := rfl

end FiveGLean.TS38213.PucchHarqRes
