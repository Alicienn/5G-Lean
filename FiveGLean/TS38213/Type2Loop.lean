/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck

/-!
# TS 38.213 clause 9.1.3.1: the loops of the Type-2 codebook

The loops over PDCCH monitoring occasions and serving cells around the DAI step of the
pseudocode (`HarqAck.t2Step`), the choice of `V_temp2`, the final padding and the SPS bits.
-/

namespace FiveGLean.TS38213.Type2Loop

open FiveGLean.TS38213.HarqAck

/-- What the UE has for one monitoring occasion on one serving cell: the DCI format, if any,
and whether the occasion is before a BWP change. -/
structure CellOccasion where
  detection : Option Detection
  beforeBwpChange : Bool

/-- An occasion is skipped when it is before the BWP change on the cell or on the PUCCH cell,
or when it has neither a PDSCH with enabled HARQ-ACK nor a DCI with HARQ-ACK. -/
@[req "REQ-38213-9.1.3.1-038" "REQ-38213-9.1.3.1-039" "REQ-38213-9.1.3.1-041"
  "REQ-38213-9.1.3.1-044"]
def step (nTB tD : Nat) (s : T2State) (o : CellOccasion) : T2State :=
  if o.beforeBwpChange then s
  else match o.detection with
    | none => s
    | some d => t2Step nTB s d tD

theorem step_skip (nTB tD : Nat) (s : T2State) (o : CellOccasion) (h : o.beforeBwpChange = true) :
    step nTB tD s o = s := by
  simp [step, h]

/-- `V_temp = V_temp2 = 0`, `j = 0`, `V_s = ∅` before the loop. -/
@[req "REQ-38213-9.1.3.1-027" "REQ-38213-9.1.3.1-028" "REQ-38213-9.1.3.1-029"
  "REQ-38213-9.1.3.1-030"]
def initial : T2State := {}

/-- The loop over serving cells of one occasion, lower cell indices first. -/
@[req "REQ-38213-9.1.3.1-036" "REQ-38213-9.1.3.1-037" "REQ-38213-9.1.3.1-064"
  "REQ-38213-9.1.3.1-065"]
def occasionLoop (nTB tD : Nat) (s : T2State) (cells : List CellOccasion) : T2State :=
  cells.foldl (step nTB tD) s

/-- The loop over the `M` monitoring occasions, earlier ones first. -/
@[req "REQ-38213-9.1.3.1-026" "REQ-38213-9.1.3.1-034" "REQ-38213-9.1.3.1-035"
  "REQ-38213-9.1.3.1-067"]
def run (nTB tD : Nat) (occasions : List (List CellOccasion)) : T2State :=
  occasions.foldl (occasionLoop nTB tD) initial

/-- Running two groups of occasions is running the first and then the second on its state. -/
@[req "REQ-38213-9.1.3.1-063" "REQ-38213-9.1.3.1-066" "REQ-38213-9.1.3.1-068"]
theorem run_append (nTB tD : Nat) (a b : List (List CellOccasion)) :
    run nTB tD (a ++ b) = b.foldl (occasionLoop nTB tD) (run nTB tD a) := by
  simp [run, List.foldl_append]

/-- Occasions without any DCI leave the state unchanged. -/
theorem occasionLoop_empty (nTB tD : Nat) (s : T2State) (cells : List CellOccasion)
    (h : ∀ c ∈ cells, c.detection = none) : occasionLoop nTB tD s cells = s := by
  induction cells generalizing s with
  | nil => rfl
  | cons c t ih =>
    have hc := h c (List.mem_cons_self ..)
    have hs : step nTB tD s c = s := by simp [step, hc]
    simp only [occasionLoop, List.foldl_cons, hs]
    exact ih s fun d hd => h d (List.mem_cons_of_mem _ hd)

/-! ### `V_temp2` and the end of the codebook -/

/-- `V_temp2` is the total DAI when the DCI format has one, else the counter DAI. -/
@[req "REQ-38213-9.1.3.1-046" "REQ-38213-9.1.3.1-047" "REQ-38213-9.1.3.1-048"
  "REQ-38213-9.1.3.1-049"]
def vTemp2 (counter : Nat) (total : Option Nat) : Nat := total.getD counter

/-- With a one bit counter DAI and no UL total DAI, `V_temp2` is `V_temp`. -/
@[req "REQ-38213-9.1.3.1-070" "REQ-38213-9.1.3.1-072" "REQ-38213-9.1.3.1-075"
  "REQ-38213-9.1.3.1-076"]
def finalVTemp2 (usesUlTotal : Bool) (tD vTemp v2 : Nat) : Nat :=
  if !usesUlTotal && tD == 2 then vTemp else v2

/-- Two bits per DAI value with two transport blocks and no spatial bundling, else one. -/
@[req "REQ-38213-9.1.3.1-051" "REQ-38213-9.1.3.1-077" "REQ-38213-9.1.3.1-079"
  "REQ-38213-9.1.3.1-081"]
def bitsPerDai (spatialBundling twoCodeWords : Bool) : Nat :=
  if !spatialBundling && twoCodeWords then 2 else 1

/-- With spatial bundling an occasion of a DCI supporting two blocks yields the AND of both. -/
@[req "REQ-38213-9.1.3.1-056" "REQ-38213-9.1.3.1-057" "REQ-38213-9.1.3.1-058"
  "REQ-38213-9.1.3.1-060"]
def occasionValue (bundled : Bool) (first second : Bool) : Bool :=
  if bundled then first && second else first

/-- With one transport block received and two code words configured, the second block is NACK
without spatial bundling and ACK with it. -/
@[req "REQ-38213-9.1.3.1-086"]
def missingSecond (spatialBundling : Bool) : Bool := spatialBundling

/-- One SPS bit is appended for one activated SPS reception; several are appended as in
clause 9.1.2. -/
@[req "REQ-38213-9.1.3.1-083" "REQ-38213-9.1.3.1-084"]
def appendSps (codebook sps : List Bool) : List Bool := codebook ++ sps

/-- The number of SPS receptions multiplexed with the codebook. -/
@[req "REQ-38213-9.1.3.1-118"]
def nSps (received : List Bool) : Nat := (received.filter id).length

theorem nSps_le (l : List Bool) : nSps l ≤ l.length := List.length_filter_le _ _

/-! ### Occasions -/

/-- The UE determines the monitoring occasions of clause 10.1 whose DCI formats schedule
receptions indicating this PUCCH slot: the set of the values of the indicator field or of
`dl-DataToUL-ACK`, together with the `K_0` slot offsets and the repetition of the PDSCH. -/
@[req "REQ-38213-9.1.3.1-002" "REQ-38213-9.1.3.1-003" "REQ-38213-9.1.3.1-004"]
def pointsToSlot (dlSlot k0 repetitions k1 ulSlot : Nat) : Bool :=
  dlSlot + k0 + (repetitions - 1) + k1 == ulSlot

/-- The number of bits is obtained per G-RNTI for multicast codebooks. -/
@[req "REQ-38213-9.1.3.1-001"]
def perRnti {α : Type} (codebook : Nat → α) (rntis : List Nat) : List α := rntis.map codebook

/-- The numbers of serving cells and of monitoring occasions, for unicast and per G-RNTI: a
multicast codebook counts the cells and occasions of its G-RNTI. -/
@[req "REQ-38213-9.1.3.1-098" "REQ-38213-9.1.3.1-099" "REQ-38213-9.1.3.1-101"
  "REQ-38213-9.1.3.1-102"]
structure Counts where
  cells : Nat
  multicastCells : List Nat
  occasions : Nat
  multicastOccasions : List Nat
  deriving Repr, DecidableEq

/-- The number `G` of G-RNTIs configured to the UE. -/
@[req "REQ-38213-9.1.3.1-100"]
def countRntis (c : Counts) : Nat := c.multicastCells.length

/-- The number of monitoring occasions of unicast (`none`) or of a G-RNTI. -/
def occasionsFor (c : Counts) (g : Option Nat) : Nat :=
  match g with
  | none => c.occasions
  | some i => c.multicastOccasions.getD i 0

/-- With `O_ACK + O_SR + O_CSI ≤ 11` the UE also determines `n_HARQ-ACK` for the PUCCH
power. -/
@[req "REQ-38213-9.1.3.1-095"]
def needsNHarq (oAck oSr oCsi : Nat) : Bool := oAck + oSr + oCsi ≤ 11

end FiveGLean.TS38213.Type2Loop
