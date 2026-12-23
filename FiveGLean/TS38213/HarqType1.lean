/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 9.1 to 9.1.2.2: codebook general rules, CBG bits and the Type-1 codebook

* HARQ-ACK bit values, and the codebook per priority index (clause 9.1).
* Code block group bits of a transport block (clause 9.1.1).
* The semi-static codebook: the fallback report of a single occasion, the SPS part, the set of
  slot timing values, multi-SLIV rows, the bits of an occasion, the power bit count and the
  codebook multiplexed in a PUSCH (clauses 9.1.2, 9.1.2.1, 9.1.2.2).

A HARQ-ACK bit is a `Bool`, `true` for ACK.
-/

namespace FiveGLean.TS38213.Type1

/-! ### General (clause 9.1) -/

/-- The priority index a codebook collects: one codebook takes priority 0, two codebooks take
priority 0 then 1. -/
@[req "REQ-38213-9.1-002" "REQ-38213-9.1-003" "REQ-38213-9.1-005" "REQ-38213-9.1-008"]
def codebookPriorities (two : Bool) : List Nat := if two then [0, 1] else [0]

/-- The HARQ-ACK information of one priority. -/
def codebookOf (items : List (Nat × Bool)) (priority : Nat) : List Bool :=
  (items.filter (·.1 == priority)).map (·.2)

theorem codebooks_partition (items : List (Nat × Bool)) (h : ∀ i ∈ items, i.1 < 2) :
    (codebookOf items 0).length + (codebookOf items 1).length = items.length := by
  induction items with
  | nil => rfl
  | cons a l ih =>
    have ha : a.1 < 2 := h a (by simp)
    have := ih fun i hi => h i (by simp [hi])
    have : a.1 = 0 ∨ a.1 = 1 := by omega
    rcases this with h0 | h1
    · simp [codebookOf, h0] at *; omega
    · simp [codebookOf, h1] at *; omega

/-- The bit 1 is ACK, 0 is NACK. -/
@[req "REQ-38213-9.1-023"]
def bitValue (ack : Bool) : Nat := if ack then 1 else 0

/-- `maxNrofCodeWordsScheduledByDCI` defaults to one. -/
@[req "REQ-38213-9.1-025"]
def maxCodeWords (configured : Option Nat) : Nat := configured.getD 1

/-! ### Code block groups (clause 9.1.1) -/

/-- The bit of each code block group: ACK when all its code blocks were received correctly,
or it was correctly decoded in a previous transmission of the same HARQ process. -/
@[req "REQ-38213-9.1.1-004" "REQ-38213-9.1.1-007"]
def cbgBits (cbOk : List (List Bool)) (previous : List Bool) : List Bool :=
  cbOk.mapIdx fun i cbs => cbs.all id || previous.getD i false

/-- With all CBGs correct and the transport block wrong, every CBG is NACK. -/
@[req "REQ-38213-9.1.1-008"]
def tbCheck (bits : List Bool) (tbOk : Bool) : List Bool :=
  if bits.all id && !tbOk then bits.map fun _ => false else bits

/-- The `N_max` bits of a transport block: NACK for the CBGs it does not have. -/
@[req "REQ-38213-9.1.1-006"]
def padCbg (nMax : Nat) (bits : List Bool) : List Bool :=
  (bits ++ List.replicate nMax false).take nMax

/-- Two transport blocks: the CBG bits of the second follow those of the first. -/
@[req "REQ-38213-9.1.1-005"]
def twoTbCbg (nMax : Nat) (first second : List Bool) : List Bool :=
  padCbg nMax first ++ padCbg nMax second

theorem padCbg_length (n : Nat) (b : List Bool) : (padCbg n b).length = n := by
  simp [padCbg, List.length_take]

theorem twoTbCbg_length (n : Nat) (a b : List Bool) : (twoTbCbg n a b).length = 2 * n := by
  simp [twoTbCbg, padCbg_length, Nat.two_mul]

theorem tbCheck_length (b : List Bool) (ok : Bool) : (tbCheck b ok).length = b.length := by
  unfold tbCheck; split <;> simp

/-! ### Fallback to a single report (clause 9.1.2) -/

/-- What the UE would report in a PUCCH. -/
inductive Item
  /-- SPS PDSCH release by DCI format 1_0 or 4_1, with its counter DAI -/
  | spsRelease (counterDai : Nat)
  /-- PDSCH scheduled by DCI format 1_0 or 4_1 -/
  | pdsch10 (counterDai : Nat) (onPCell : Bool)
  /-- SPS PDSCH reception -/
  | spsPdsch
  /-- anything else -/
  | other
  deriving Repr, DecidableEq

/-- The semi-static codebook shrinks to a report of the items themselves: only one SPS release
or one DCI 1_0/4_1 PDSCH on the PCell with counter DAI 1, or only SPS receptions. -/
@[req "REQ-38213-9.1.2-023" "REQ-38213-9.1.2-024" "REQ-38213-9.1.2-025"
  "REQ-38213-9.1.2-026"]
def fallback (items : List Item) : Bool :=
  (!items.isEmpty && items.all (· == .spsPdsch)) || items == [.spsRelease 1] ||
    items == [.pdsch10 1 true]

theorem fallback_other (items : List Item) (h : .other ∈ items) : fallback items = false := by
  unfold fallback
  have h1 : items.all (· == .spsPdsch) = false := by
    rw [List.all_eq_false]; exact ⟨_, h, by decide⟩
  have h2 : ¬ items = [.spsRelease 1] := by
    intro e; rw [e] at h; simp at h
  have h3 : ¬ items = [.pdsch10 1 true] := by
    intro e; rw [e] at h; simp at h
  simp [h1, h2, h3]

/-- A single SPS release falls back exactly when its counter DAI is 1. -/
@[req "REQ-38213-9.1.2.2-005" "REQ-38213-9.1.2.2-018" "REQ-38213-9.1.2.2-027"]
theorem fallback_release (c : Nat) : fallback [.spsRelease c] = true ↔ c = 1 := by
  by_cases h : c = 1 <;> simp [fallback, h]

/-- Any number of SPS receptions alone falls back. -/
@[req "REQ-38213-9.1.2.2-006" "REQ-38213-9.1.2.2-019" "REQ-38213-9.1.2.2-028"]
theorem fallback_spsOnly (n : Nat) : fallback (List.replicate (n + 1) .spsPdsch) = true := by
  simp [fallback]

/-- A single PDSCH scheduled by DCI format 1_0 or 4_1 falls back exactly when it is on the
PCell with counter DAI 1. -/
@[req "REQ-38213-9.1.2.2-007" "REQ-38213-9.1.2.2-020" "REQ-38213-9.1.2.2-029"]
theorem fallback_single (c : Nat) (onPCell : Bool) :
    fallback [.pdsch10 c onPCell] = true ↔ c = 1 ∧ onPCell = true := by
  by_cases h : c = 1 <;> cases onPCell <;> simp [fallback, h]

/-! ### SPS receptions (clause 9.1.2) -/

/-- The SPS part: serving cells in order, then SPS configurations, then slots; a slot contributes
when the UE is configured to receive in it (not uplink, not in a cell DTX non-active period). -/
@[req "REQ-38213-9.1.2-028" "REQ-38213-9.1.2-034" "REQ-38213-9.1.2-045"
  "REQ-38213-9.1.2-046"]
def spsCodebook (cells : List (List (List (Option Bool)))) : List Bool :=
  cells.flatMap fun configs => configs.flatMap fun slots => slots.filterMap id

/-- Its size is the number of receiving occasions. -/
theorem spsCodebook_length (cells : List (List (List (Option Bool)))) :
    (spsCodebook cells).length =
      (cells.map fun cfgs => (cfgs.map fun s => s.countP (·.isSome)).sum).sum := by
  have key : ∀ s : List (Option Bool), (s.filterMap id).length = s.countP (·.isSome) := by
    intro s; induction s with
    | nil => rfl
    | cons a l ih => cases a <;> simp [ih]
  simp [spsCodebook, List.length_flatMap, key]

/-- The PDSCH repetitions of a reception ending in DL slot `nD` occupy `nD − N + 1 .. nD`; the
HARQ-ACK is reported only in slot `n + k`, elsewhere the bit is NACK. -/
@[req "REQ-38213-9.1.2-013" "REQ-38213-9.1.2-016" "REQ-38213-9.1.2-022"]
def reportedBit (n k slot : Nat) (ack : Bool) : Bool := ack && slot == n + k

theorem reportedBit_elsewhere (n k s : Nat) (a : Bool) (h : s ≠ n + k) :
    reportedBit n k s a = false := by
  simp [reportedBit, h]

/-! ### Slot timing values (clause 9.1.2.1) -/

/-- `K₁` is the union of the value lists of the monitored DCI formats without inapplicable
values (`none`). -/
@[req "REQ-38213-9.1.2.1-006" "REQ-38213-9.1.2.1-007" "REQ-38213-9.1.2.1-008"
  "REQ-38213-9.1.2.1-009"]
def k1Set (lists : List (List (Option Nat))) : List Nat :=
  (lists.flatMap fun l => l.filterMap id).eraseDups

/-- With `type1CodebookGenerationMode = 'mode1'`: the common values, the unicast only values and
the multicast only values. -/
@[req "REQ-38213-9.1.2.1-016" "REQ-38213-9.1.2.1-017"]
def mode1Sets (k1 k1m : List Nat) : List Nat × List Nat × List Nat :=
  (k1.filter k1m.contains, k1.filter (!k1m.contains ·), k1m.filter (!k1.contains ·))

theorem mode1Sets_cover (k1 k1m : List Nat) (x : Nat) (h : x ∈ k1) :
    x ∈ (mode1Sets k1 k1m).1 ∨ x ∈ (mode1Sets k1 k1m).2.1 := by
  by_cases hm : x ∈ k1m <;> simp [mode1Sets, h, hm]

/-! ### Rows with several SLIVs (clause 9.1.2.1) -/

/-- A TDRA entry: slot offset `K₀` and SLIV. -/
structure Entry where
  k0 : Nat
  start : Nat
  len : Nat
  deriving Repr, DecidableEq

/-- With `timeDomainHARQ-BundlingType1` a row is represented by its last SLIV. -/
@[req "REQ-38213-9.1.2.1-049" "REQ-38213-9.1.2.1-050" "REQ-38213-9.1.2.1-051"]
def lastSlivRows (rows : List (List Entry)) : List (List Entry) :=
  rows.filterMap fun r => r.getLast?.map fun e => [e]

/-- Without bundling, the slot timing values `K₁,T` add `ΔK₀ = max K₀ − K₀` scaled by
`2^{μUL − μDL}`, rounded both ways. -/
@[req "REQ-38213-9.1.2.1-052" "REQ-38213-9.1.2.1-061" "REQ-38213-9.1.2.1-066"
  "REQ-38213-9.1.2.1-070"]
def k1T (muUl muDl : Nat) (k1 : List Nat) (row : List Entry) : List Nat :=
  let maxK0 := (row.map (·.k0)).max?.getD 0
  (row.flatMap fun e =>
    let d := (maxK0 - e.k0) * 2 ^ muUl
    k1.flatMap fun k => [k + (d + 2 ^ muDl - 1) / 2 ^ muDl, k + d / 2 ^ muDl]).eraseDups

/-- The values of `K₁` themselves come from the entries with the largest `K₀`. -/
theorem k1T_of_single (muUl muDl : Nat) (k1 : List Nat) (e : Entry) (k : Nat) (h : k ∈ k1) :
    k ∈ k1T muUl muDl k1 [e] := by
  have hp : 0 < 2 ^ muDl := Nat.pow_pos (by omega)
  have h0 : (2 ^ muDl - 1) / 2 ^ muDl = 0 := Nat.div_eq_of_lt (by omega)
  simp [k1T, List.mem_eraseDups, List.mem_flatMap, h0, h]

/-! ### Bits of an occasion (clause 9.1.2.1) -/

/-- The configuration of a serving cell. -/
structure CellCfg where
  twoTb : Bool := false
  spatialBundling : Bool := false
  /-- `N_max` CBG bits per transport block when CBG transmission is configured -/
  cbg : Option Nat := none
  deriving Repr, DecidableEq

/-- What the UE got in an occasion: the transport block results and their CBG bits. -/
structure Rx where
  tb1 : Bool
  tb2 : Option Bool := none
  cbg1 : List Bool := []
  cbg2 : List Bool := []
  /-- scheduled by a DCI format that supports CBG based PDSCH receptions -/
  byCbgDci : Bool := false
  deriving Repr, DecidableEq

/-- The number of bits of one occasion, whatever is received. -/
def width (c : CellCfg) : Nat :=
  if c.spatialBundling && c.twoTb then 1 else
    match c.cbg with
    | some n => (if c.twoTb then 2 else 1) * n
    | none => if c.twoTb then 2 else 1

/-- The bits of an occasion: NACK when nothing was received; two transport blocks bundle by a
binary AND, a missing second one counting as ACK; CBG bits of each block; else one bit. -/
@[req "REQ-38213-9.1.2.1-253" "REQ-38213-9.1.2.1-258" "REQ-38213-9.1.2.1-262"
  "REQ-38213-9.1.2.1-273"]
def occasionBits (c : CellCfg) (r : Option Rx) : List Bool :=
  if c.spatialBundling && c.twoTb then
    [r.any fun x => x.tb1 && x.tb2.getD true]
  else
    match c.cbg with
    | some n =>
      let a := padCbg n ((r.map (·.cbg1)).getD [])
      let b := padCbg n ((r.map (·.cbg2)).getD [])
      if c.twoTb then a ++ b else a
    | none =>
      let a := (r.map (·.tb1)).getD false
      let b := (r.bind (·.tb2)).getD false
      if c.twoTb then [a, b] else [a]

theorem occasionBits_length (c : CellCfg) (r : Option Rx) :
    (occasionBits c r).length = width c := by
  unfold occasionBits width
  split
  · rfl
  · cases c.cbg with
    | none => cases c.twoTb <;> rfl
    | some n => cases h : c.twoTb <;> simp [padCbg_length, Nat.two_mul]

/-- The Type-1 codebook of the serving cells: each cell has the occasions of its set `M_{A,c}`,
in order. -/
@[req "REQ-38213-9.1.2.1-215" "REQ-38213-9.1.2.1-216" "REQ-38213-9.1.2.1-218"
  "REQ-38213-9.1.2.1-221"]
def codebook (cells : List (CellCfg × List (Option Rx))) : List Bool :=
  cells.flatMap fun c => c.2.flatMap (occasionBits c.1)

/-- The codebook size depends on the configuration and the number of occasions, not on what was
received. -/
theorem codebook_length (cells : List (CellCfg × List (Option Rx))) :
    (codebook cells).length = (cells.map fun c => c.2.length * width c.1).sum := by
  have key : ∀ (c : CellCfg) (l : List (Option Rx)),
      (l.flatMap (occasionBits c)).length = l.length * width c := by
    intro c l
    induction l with
    | nil => simp
    | cons r t ih =>
      simp [List.flatMap_cons, occasionBits_length, ih, Nat.succ_mul, Nat.add_comm]
  simp [codebook, List.length_flatMap, key]

/-- A PDSCH of a time-domain bundled row: the AND of the PDSCHs outside uplink symbols, only when
the PDSCH with the last SLIV is received, else NACK. -/
@[req "REQ-38213-9.1.2.1-226" "REQ-38213-9.1.2.1-238" "REQ-38213-9.1.2.1-239"
  "REQ-38213-9.1.2.1-246"]
def bundledRow (lastReceived : Bool) (pdschs : List Rx) : Bool :=
  lastReceived && pdschs.all fun x => x.tb1 && x.tb2.getD true

theorem bundledRow_nack (pdschs : List Rx) : bundledRow false pdschs = false := rfl

/-- The second transport block bit of a non bundled, two block configuration when only one
block, a release or a TCI update was received: NACK. -/
@[req "REQ-38213-9.1.2.1-214"]
def secondTbBit (r : Option Rx) : Bool := (r.bind (·.tb2)).getD false

/-- A PDSCH that cannot carry CBG feedback repeats its bit `N_max` times, except with one
serving cell and a single occasion. -/
@[req "REQ-38213-9.1.2.1-206" "REQ-38213-9.1.2.1-207" "REQ-38213-9.1.2.1-208"
  "REQ-38213-9.1.2.1-211"]
def nonCbgBits (cells occasions nMax : Nat) (ack : Bool) : List Bool :=
  if cells = 1 ∧ occasions = 1 then [ack] else List.replicate nMax ack

/-! ### Serving cells in two sets (clause 9.1.2.1) -/

/-- With two CORESET pools and joint feedback, or unicast and multicast, a codebook is built per
set of serving cells and the second follows the first. -/
@[req "REQ-38213-9.1.2.1-035" "REQ-38213-9.1.2.1-038" "REQ-38213-9.1.2.1-039"
  "REQ-38213-9.1.2.1-045"]
def concatSets (first second : List (CellCfg × List (Option Rx))) : List Bool :=
  codebook first ++ codebook second

theorem concatSets_eq (a b : List (CellCfg × List (Option Rx))) :
    concatSets a b = codebook (a ++ b) := by
  simp [concatSets, codebook]

/-- `N^{received}` counts the transport blocks received in the occasions, or, with CBG
transmission and a DCI format that supports it, the CBGs received; with spatial bundling a PDSCH
reception counts once. -/
@[req "REQ-38213-9.1.2.1-284" "REQ-38213-9.1.2.1-286"]
def nHarq (cells : List (CellCfg × List (Option Rx))) : Nat :=
  (cells.map fun c => (c.2.map fun r =>
    match r with
    | none => 0
    | some x =>
      if c.1.cbg.isSome && x.byCbgDci then x.cbg1.length + x.cbg2.length
      else if x.tb2.isSome && c.1.twoTb && !c.1.spatialBundling then 2 else 1).sum).sum

/-- For up to 11 UCI bits the PUCCH power uses `n_HARQ-ACK`, the sum of the received counts. -/
@[req "REQ-38213-9.1.2.1-281"]
def nHarqPower (oUci : Nat) (cells : List (CellCfg × List (Option Rx))) : Option Nat :=
  if oUci ≤ 11 then some (nHarq cells) else none

theorem nHarq_le_bits (cells : List (CellCfg × List (Option Rx)))
    (h : ∀ c ∈ cells, c.1.cbg = none) : nHarq cells ≤ (codebook cells).length := by
  rw [codebook_length]
  unfold nHarq
  induction cells with
  | nil => simp
  | cons c t ih =>
    have hc := h c (by simp)
    have key : ∀ l : List (Option Rx), (l.map fun r =>
        match r with
        | none => 0
        | some x =>
          if c.1.cbg.isSome && x.byCbgDci then x.cbg1.length + x.cbg2.length
          else if x.tb2.isSome && c.1.twoTb && !c.1.spatialBundling then 2 else 1).sum
        ≤ l.length * width c.1 := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ihr =>
        have hw : (match r with
          | none => 0
          | some x =>
            if c.1.cbg.isSome && x.byCbgDci then x.cbg1.length + x.cbg2.length
            else if x.tb2.isSome && c.1.twoTb && !c.1.spatialBundling then 2 else 1)
            ≤ width c.1 := by
          unfold width
          rw [hc]
          cases r with
          | none => exact Nat.zero_le _
          | some x =>
            cases hx : x.tb2.isSome <;> cases ht : c.1.twoTb <;>
              cases hs : c.1.spatialBundling <;> simp [hx]
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    have := key c.2
    have := ih fun d hd => h d (by simp [hd])
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ### On a PUSCH (clause 9.1.2.2) -/

/-- `V_T-DAI^UL` is 0 for a DAI field set to '0', else 1. -/
@[req "REQ-38213-9.1.2.2-022" "REQ-38213-9.1.2.2-031"]
def ulDai (field : Bool) : Nat := if field then 1 else 0

/-- A codebook is multiplexed in a PUSCH when its DAI value is 1, or when the report is one of
the single items. -/
@[req "REQ-38213-9.1.2.2-016" "REQ-38213-9.1.2.2-017" "REQ-38213-9.1.2.2-026"]
def onPusch (vDai : Nat) (items : List Item) : Bool := vDai == 1 || fallback items

/-- HARQ-ACK information detected after the PDCCH that scheduled the PUSCH is NACK. -/
@[req "REQ-38213-9.1.2.2-009" "REQ-38213-9.1.2.2-010" "REQ-38213-9.1.2.2-011"]
def puschBit (detectedOccasion puschDciOccasion : Nat) (ack : Bool) : Bool :=
  ack && decide (detectedOccasion ≤ puschDciOccasion)

/-- Without a DAI field in the scheduling of the PUSCH, a codebook is multiplexed only when the
semi-static codebook is configured and something with enabled feedback was received for that
PUSCH. -/
@[req "REQ-38213-9.1.2.2-001" "REQ-38213-9.1.2.2-002" "REQ-38213-9.1.2.2-003"]
def noDaiMultiplexes (semiStatic receivedForPusch : Bool) : Bool :=
  semiStatic && receivedForPusch

/-- A DCI format switching the DL BWP is too late when it is within `N2` symbols before the
first symbol of the PUSCH that carries the HARQ-ACK. -/
@[req "REQ-38213-9.1.2.2-012"]
def bwpSwitchTooLate (dciLast puschStart n2 : Nat) : Bool := decide (puschStart ≤ dciLast + n2)

end FiveGLean.TS38213.Type1
