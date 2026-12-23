/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.HarqAckTdd

/-!
# TS 36.213 clauses 8 and 8.0: uplink HARQ processes and PUSCH timing

The number of uplink HARQ processes, the subframe offsets `k` of the TDD tables and the checks
that they land in uplink subframes, the UL index of TDD configurations 0 and 6, the slot rules
of short TTI, the UL-reference UL/DL configuration of Table 8-0A, subframe bundling and the
HARQ process identity of DCI format 0 in the common search space.
-/

namespace FiveGLean.TS36213.Ul

open FiveGLean.TS36213.HarqAck (ulDlConfig isUplink SubframeKind)

/-! ### Uplink HARQ processes (clause 8) -/

/-- The serving cell and UE configuration that fixes the number of uplink HARQ processes. -/
structure HarqSetup where
  fdd : Bool := true
  laa : Bool := false
  /-- Uplink transmission mode 1 or 2. -/
  mode : Nat := 1
  /-- `ul-STTI-Length`. -/
  stti : Bool := false
  /-- `shortProcessingTime`. -/
  shortProcessing : Bool := false

/-- FDD and LAA process counts for normal HARQ operation of non-BL/CE UEs. -/
def fddHarqProcesses (s : HarqSetup) : Nat :=
  let one := if s.laa then 16 else if s.stti then 16 else 8
  if s.mode = 2 then
    (if s.laa then 32 else if s.stti && s.shortProcessing then 32 else 16)
  else one

/-- FDD transmission mode 1: 16 processes with `ul-STTI-Length`, else 8. -/
@[req "REQ-36213-8-003"]
theorem fddHarqProcesses_mode1 (s p : Bool) :
    fddHarqProcesses { stti := s, shortProcessing := p } = if s then 16 else 8 := by
  cases s <;> rfl

/-- FDD transmission mode 2: 32 with both short TTI and short processing, else 16. -/
@[req "REQ-36213-8-004"]
theorem fddHarqProcesses_mode2 (s p : Bool) :
    fddHarqProcesses { mode := 2, stti := s, shortProcessing := p }
      = if s && p then 32 else 16 := by cases s <;> cases p <;> rfl

/-- A LAA SCell has 16 processes in mode 1 and 32 in mode 2. -/
@[req "REQ-36213-8-008" "REQ-36213-8-009"]
theorem fddHarqProcesses_laa (s p : Bool) :
    fddHarqProcesses { laa := true, stti := s, shortProcessing := p } = 16 ∧
      fddHarqProcesses { laa := true, mode := 2, stti := s, shortProcessing := p } = 32 := by
  cases s <;> cases p <;> exact ⟨rfl, rfl⟩

/-- Bundling processes: 3 with `e-HARQ-Pattern-r12`, else 4. -/
def fddBundlingProcesses (eHarqPattern : Bool) : Nat := if eHarqPattern then 3 else 4

/-- BL/CE FDD: at most 8 processes in CEModeA; in CEModeB 4 with multi-TB scheduling, else
2. -/
@[req "REQ-36213-8-005" "REQ-36213-8-006"]
def blceMaxHarq (ceModeB multiTb : Bool) : Nat :=
  if ceModeB then (if multiTb then 4 else 2) else 8

/-- One process for transmissions using preconfigured uplink resources. -/
@[req "REQ-36213-8-007"]
def purHarqProcesses : Nat := 1

/-- TDD with `ul-STTI-Length`: 16 processes. -/
@[req "REQ-36213-8-010"]
def tddSttiHarqProcesses : Nat := 16

/-- LAA cells follow the frame structure type 1 rules, unless stated otherwise. -/
@[req "REQ-36213-8-002"]
def procedureFrameStructure (laaSCell : Bool) (configured : Nat) : Nat :=
  if laaSCell then 1 else configured

/-- With a SCG the clause applies to both cell groups. -/
@[req "REQ-36213-8-001"]
def clauseGroups (scg : Bool) : List String := if scg then ["MCG", "SCG"] else ["MCG"]

/-- Table 8-1 and 8-1a: synchronous HARQ processes of TDD configurations, for normal
operation, without and with `symPUSCH-UpPts`. -/
def tddHarqProcesses (upPts : Bool) (c : Fin 7) : Nat :=
  if upPts then [9, 6, 4, 4, 3, 2, 8].getD c.val 0 else [7, 4, 2, 3, 2, 1, 6].getD c.val 0

/-- Table 8-1a has at least one process more than Table 8-1. -/
theorem tddHarqProcesses_upPts (c : Fin 7) : tddHarqProcesses false c < tddHarqProcesses true c
    := by revert c; decide

/-- Mode 1 uses the table, mode 2 twice as many, two processes per subframe. -/
@[req "REQ-36213-8.0-018" "REQ-36213-8.0-019"]
def tddHarqCount (upPts : Bool) (mode : Nat) (c : Fin 7) : Nat :=
  if mode = 2 then 2 * tddHarqProcesses upPts c else tddHarqProcesses upPts c

/-- A BL/CE UE in CEModeA has at most the normal TDD number. -/
@[req "REQ-36213-8.0-020"]
def blceTddMaxHarq (c : Fin 7) : Nat := tddHarqProcesses false c

/-! ### TDD offsets `k` (Tables 8-2, 8-2g, 8-2i, 8-2j) -/

/-- The subframe tables of `k`. -/
inductive KTable where
  | t2
  | t2g
  | t2i
  | t2j
deriving DecidableEq, Repr

/-- The entries of a table for configuration `c`: (subframe `n`, `k`). -/
def kRow (t : KTable) (c : Fin 7) : List (Nat × Nat) :=
  match t, c.val with
  | .t2, 0 => [(0, 4), (1, 6), (5, 4), (6, 6)]
  | .t2, 1 => [(1, 6), (4, 4), (6, 6), (9, 4)]
  | .t2, 2 => [(3, 4), (8, 4)]
  | .t2, 3 => [(0, 4), (8, 4), (9, 4)]
  | .t2, 4 => [(8, 4), (9, 4)]
  | .t2, 5 => [(8, 4)]
  | .t2, _ => [(0, 7), (1, 7), (5, 7), (6, 7), (9, 5)]
  | .t2g, 0 => [(0, 4), (1, 5), (5, 4), (6, 5)]
  | .t2g, 1 => [(0, 6), (1, 6), (4, 4), (5, 6), (6, 6), (9, 4)]
  | .t2g, 2 => [(1, 5), (3, 4), (6, 5), (8, 4)]
  | .t2g, 3 => [(0, 4), (7, 4), (8, 4), (9, 4)]
  | .t2g, 4 => [(7, 4), (8, 4), (9, 4)]
  | .t2g, 5 => [(7, 4), (8, 4)]
  | .t2g, _ => [(0, 7), (1, 7), (5, 7), (6, 7), (9, 5)]
  | .t2i, 0 => [(0, 3), (1, 3), (5, 3), (6, 3)]
  | .t2i, 1 => [(0, 3), (4, 3), (5, 3), (9, 3)]
  | .t2i, 2 => [(4, 3), (9, 3)]
  | .t2i, 3 => [(0, 3), (1, 3), (9, 3)]
  | .t2i, 4 => [(0, 3), (9, 3)]
  | .t2i, 5 => [(9, 3)]
  | .t2i, _ => [(0, 4), (1, 6), (5, 3), (6, 6), (9, 4)]
  | .t2j, 0 => [(0, 3), (1, 3), (5, 3), (6, 3)]
  | .t2j, 1 => [(0, 3), (1, 5), (4, 3), (5, 3), (6, 5), (9, 3)]
  | .t2j, 2 => [(3, 3), (4, 3), (8, 3), (9, 3)]
  | .t2j, 3 => [(0, 3), (1, 3), (8, 3), (9, 3)]
  | .t2j, 4 => [(0, 3), (8, 3), (9, 3)]
  | .t2j, 5 => [(8, 3), (9, 3)]
  | .t2j, _ => [(0, 3), (1, 5), (5, 3), (6, 5), (9, 3)]

/-- `k` of a grant or PHICH in subframe `n`. -/
def kOf (t : KTable) (c : Fin 7) (n : Nat) : Option Nat := (kRow t c).lookup n

/-- A grant subframe `n` is downlink or special, and `n + k` is uplink, or special for the
tables with UpPTS transmission (`symPUSCH-UpPts`). -/
theorem kRow_uplink (t : KTable) (c : Fin 7) : ∀ e ∈ kRow t c,
    isUplink c e.1 = false ∧
      (isUplink c (e.1 + e.2) = true ∨
        ((t = .t2g ∨ t = .t2j) ∧ (ulDlConfig c)[(e.1 + e.2) % 10]? = some .s)) := by
  cases t <;> revert c <;> decide

/-- TDD configurations 1 to 6 with a UL grant or PHICH in subframe `n`: PUSCH in `n + k`, `k`
from the table of the configured features. -/
@[req "REQ-36213-8.0-021" "REQ-36213-8.0-039"]
def tddPuschSubframe (upPts shortProcessing : Bool) (c : Fin 7) (n : Nat) : Option Nat :=
  let t : KTable := if shortProcessing then (if upPts then .t2j else .t2i)
    else if upPts then .t2g else .t2
  (kOf t c n).map (n + ·)

/-! ### UL index (TDD configurations 0 and 6, and slot grants) -/

/-- The offsets of the transmissions scheduled by the UL index: MSB gives `k`, LSB the second
offset, both give both. -/
def ulIndexOffsets (msb lsb : Bool) (k second : Nat) : List Nat :=
  (if msb then [k] else []) ++ (if lsb then [second] else [])

/-- `k_p` of the second transmission in configuration 0. -/
def kp0 (upPts shortProcessing : Bool) (n : Nat) : Nat :=
  if shortProcessing && (upPts || n % 10 == 1 || n % 10 == 6) then 6 else 7

/-- In configuration 0 the second transmission, in `n + k_p` from a downlink or special
subframe, is uplink. -/
theorem kp0_uplink (short : Bool) (n : Nat) (h : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 5 ∨
    n % 10 = 6) : isUplink 0 (n + kp0 false short n) = true ∨
      (short = true ∧ (n % 10 = 0 ∨ n % 10 = 5)) := by
  have hmod : ∀ k, (n + k) % 10 = (n % 10 + k) % 10 := fun k => by omega
  rcases h with h | h | h | h <;> cases short <;> simp [isUplink, kp0, hmod, h, ulDlConfig]

/-- Configuration 0: the MSB or a PHICH in subframe 0 or 5 gives `n + k`, the LSB gives
`n + k_p`, both give both. -/
@[req "REQ-36213-8.0-025" "REQ-36213-8.0-026" "REQ-36213-8.0-027"]
def config0Subframes (msb lsb upPts shortProcessing : Bool) (n k : Nat) : List Nat :=
  (ulIndexOffsets msb lsb k (kp0 upPts shortProcessing n)).map (n + ·)

/-- Configuration 6 with `symPUSCH-UpPts`: the MSB gives `n + k`, the LSB `n + k_p`. -/
def kp6 (shortProcessing : Bool) (n : Nat) : Nat :=
  if shortProcessing && (n % 10 == 0 || n % 10 == 9) then 4 else 6

/-- The configuration 6 rule. -/
@[req "REQ-36213-8.0-040" "REQ-36213-8.0-041" "REQ-36213-8.0-042"]
def config6Subframes (msb lsb shortProcessing : Bool) (n k : Nat) : List Nat :=
  (ulIndexOffsets msb lsb k (kp6 shortProcessing n)).map (n + ·)

/-- A slot grant with UL index: MSB schedules slot `n + k`, LSB slot `n + k + 1`, both both,
the second HARQ process being the next one modulo 16. -/
def slotGrant (msb lsb : Bool) (n k harq : Nat) : List (Nat × Nat) :=
  (if msb then [(n + k, harq)] else []) ++
    (if lsb then [(n + k + 1, if msb then (harq + 1) % 16 else harq)] else [])

/-- Configurations 1 to 6, subframe and slot grants: MSB, LSB and both. -/
@[req "REQ-36213-8.0-022" "REQ-36213-8.0-023" "REQ-36213-8.0-024"]
theorem slotGrant_cases (n k h : Nat) :
    slotGrant true false n k h = [(n + k, h)] ∧ slotGrant false true n k h = [(n + k + 1, h)] ∧
      slotGrant true true n k h = [(n + k, h), (n + k + 1, (h + 1) % 16)] := ⟨rfl, rfl, rfl⟩

/-- The 7-0A/7-0B grants of configuration 0 use the same rule with `k` from Tables 8-2m and
8-2n. -/
@[req "REQ-36213-8.0-028" "REQ-36213-8.0-029" "REQ-36213-8.0-030" "REQ-36213-8.0-031"]
def config0SlotGrant (msb lsb : Bool) (n k harq : Nat) := slotGrant msb lsb n k harq

/-- Both scheduled slots use different HARQ processes. -/
theorem slotGrant_distinct (n k h : Nat) (_hh : h < 16) :
    ((slotGrant true true n k h).map Prod.snd).Nodup := by
  have : h ≠ (h + 1) % 16 := by omega
  simp [slotGrant, this]

/-- The 2-bit UL index of the grants with `symPUSCH-UpPts`: slots relative to `n + k` with their
HARQ process offsets. In the slots `n = 2` or `12` `early`, in slots 0, 1, 10, 11 not. -/
def upPtsSlots (early : Bool) (index : Fin 4) : List (Nat × Nat) :=
  match index.val with
  | 2 => [(0, 0)]
  | 1 => [(1, 0)]
  | 3 => if early then [(5, 0)] else [(0, 0), (1, 1)]
  | _ => if early then [(0, 0), (1, 1), (5, 2)] else []

/-- Early slots: '10' gives `n + k`, '01' `n + k + 1`, '11' `n + k + 5`, '00' all three with
consecutive HARQ processes. -/
@[req "REQ-36213-8.0-032" "REQ-36213-8.0-033" "REQ-36213-8.0-034" "REQ-36213-8.0-035"]
theorem upPtsSlots_early : upPtsSlots true 2 = [(0, 0)] ∧ upPtsSlots true 1 = [(1, 0)] ∧
    upPtsSlots true 3 = [(5, 0)] ∧ upPtsSlots true 0 = [(0, 0), (1, 1), (5, 2)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Other slots: '10', '01', and '11' for both `n + k` and `n + k + 1`. -/
@[req "REQ-36213-8.0-036" "REQ-36213-8.0-037" "REQ-36213-8.0-038"]
theorem upPtsSlots_late : upPtsSlots false 2 = [(0, 0)] ∧ upPtsSlots false 1 = [(1, 0)] ∧
    upPtsSlots false 3 = [(0, 0), (1, 1)] := ⟨rfl, rfl, rfl⟩

/-- Configuration 6 with `symPUSCH-UpPts` and a slot grant: in slot 2 the early rules. -/
@[req "REQ-36213-8.0-043" "REQ-36213-8.0-044" "REQ-36213-8.0-045" "REQ-36213-8.0-046"]
def config6UpPtsEarly (slot : Nat) (index : Fin 4) : List (Nat × Nat) :=
  upPtsSlots (slot == 2) index

/-- Configuration 6, slots 0, 1, 10, 11, 12 and 19: the late rules. -/
@[req "REQ-36213-8.0-047" "REQ-36213-8.0-048" "REQ-36213-8.0-049" "REQ-36213-8.0-050"]
theorem config6UpPts_slot2 : config6UpPtsEarly 2 0 = [(0, 0), (1, 1), (5, 2)] ∧
    config6UpPtsEarly 12 2 = [(0, 0)] ∧ config6UpPtsEarly 12 1 = [(1, 0)] ∧
      config6UpPtsEarly 12 3 = [(0, 0), (1, 1)] := ⟨rfl, rfl, rfl, rfl⟩

/-! ### UL-reference UL/DL configuration (Table 8-0A) -/

/-- The sets of Table 8-0A, by (other serving cell configuration, serving cell
configuration). -/
def ulReferenceRows : List (Nat × List (Fin 7 × Fin 7) × Fin 7) :=
  [(1, [(1, 1), (1, 2), (1, 4), (1, 5)], 1), (1, [(2, 2), (2, 5)], 2),
    (1, [(3, 3), (3, 4), (3, 5)], 3), (1, [(4, 4), (4, 5)], 4), (1, [(5, 5)], 5),
    (2, [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0)], 0), (2, [(2, 1), (4, 1), (5, 1)], 1),
    (2, [(5, 2)], 2), (2, [(4, 3), (5, 3)], 3), (2, [(5, 4)], 4),
    (2, [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], 6),
    (3, [(3, 1)], 1), (3, [(3, 2), (4, 2)], 2), (3, [(1, 3), (2, 3)], 3), (3, [(2, 4)], 4),
    (4, [(0, 0), (6, 0)], 0), (4, [(0, 1), (0, 2), (0, 4), (0, 5), (6, 1), (6, 2), (6, 5)], 1),
    (4, [(0, 3), (6, 3)], 3), (4, [(6, 4)], 4), (4, [(0, 6), (6, 6)], 6)]

/-- The UL-reference configuration of a pair, when the serving cell is scheduled from another
serving cell. -/
def ulReference (other serving : Fin 7) : Option (Fin 7) :=
  (ulReferenceRows.find? fun r => r.2.1.contains (other, serving)).map fun r => r.2.2

/-- Table 8-0A covers all 49 pairs. -/
theorem ulReference_total : ∀ a b : Fin 7, (ulReference a b).isSome = true := by decide

/-- Every uplink subframe of the serving cell is uplink in its UL-reference configuration, so
the reference timing can schedule all of them. -/
theorem ulReference_covers (a b r : Fin 7) (h : ulReference a b = some r) (n : Nat) (hn : n < 10)
    (hu : isUplink b n = true) : isUplink r n = true := by
  have key : ∀ a b : Fin 7, (ulReference a b).all (fun r =>
      (List.range 10).all fun n => !isUplink b n || isUplink r n) = true := by decide
  have := key a b
  rw [h] at this
  simp only [Option.all_some, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at this
  rcases this n hn with h' | h'
  · rw [hu] at h'; exact absurd h' (by simp)
  · exact h'

/-- With an UL-reference configuration, the timing rules of the configurations apply to it:
configurations 1 to 6 use `k` of the table and configuration 0 the UL index. -/
@[req "REQ-36213-8.0-051" "REQ-36213-8.0-052" "REQ-36213-8.0-055" "REQ-36213-8.0-056"]
def referencePuschSubframe (upPts shortProcessing : Bool) (reference : Fin 7) (n : Nat) :
    Option Nat := tddPuschSubframe upPts shortProcessing reference n

/-- UL-reference configuration 0 and 6 use the UL index rules above. -/
@[req "REQ-36213-8.0-053" "REQ-36213-8.0-054" "REQ-36213-8.0-057" "REQ-36213-8.0-058"]
def referenceIndexSubframes (config6 msb lsb upPts shortProcessing : Bool) (n k : Nat) :
    List Nat :=
  if config6 then config6Subframes msb lsb shortProcessing n k
  else config0Subframes msb lsb upPts shortProcessing n k

/-! ### Subframe bundling -/

/-- FDD bundling: the first transmission of a bundle is in `n + 4`, after a PHICH in `n - 5`,
or `n - 1` with `e-HARQ-Pattern-r12`. -/
@[req "REQ-36213-8.0-015" "REQ-36213-8.0-016"]
def fddBundle (eHarqPattern : Bool) (n : Nat) : Nat × Nat :=
  (n - (if eHarqPattern then 1 else 5), n + 4)

/-- TDD bundling (Table 8-2a): the PHICH of subframe `n - l`. -/
def bundlingL (c : Fin 7) (n : Nat) : Option Nat :=
  (match c.val with
    | 0 => [(0, 9), (1, 6), (5, 9), (6, 6)]
    | 1 => [(1, 2), (4, 3), (6, 2), (9, 3)]
    | 2 => [(3, 3), (8, 3)]
    | 3 => [(0, 1), (8, 0), (9, 1)]
    | 6 => [(0, 5), (1, 5), (5, 6), (6, 6), (9, 8)]
    | _ => []).lookup n

/-- TDD bundling uses `k` of Table 8-2 (or 8-2g) and, in configuration 0, subframe `n + 7` for
the LSB of the UL index. -/
@[req "REQ-36213-8.0-059" "REQ-36213-8.0-060" "REQ-36213-8.0-061"]
def tddBundleStart (upPts lsb0 : Bool) (c : Fin 7) (n : Nat) : Option Nat :=
  if c = 0 ∧ lsb0 then some (n + 7) else (kOf (if upPts then .t2g else .t2) c n).map (n + ·)

/-! ### Slot and subslot timing -/

/-- FDD: PUSCH follows a grant or PHICH by `k_p` subframes, 3 with short processing time and 4
otherwise, plus `K_offset`. -/
def fddKp (shortProcessing : Bool) : Nat := if shortProcessing then 3 else 4

/-- FDD normal HARQ operation, also for the frame structure type 1 cells of FDD-TDD. -/
@[req "REQ-36213-8.0-010" "REQ-36213-8.0-011"]
def fddPuschSubframe (shortProcessing : Bool) (kOffset n : Nat) : Nat :=
  n + fddKp shortProcessing + kOffset

/-- Short processing time is one subframe shorter. -/
theorem fddPuschSubframe_short (o n : Nat) :
    fddPuschSubframe true o n + 1 = fddPuschSubframe false o n := by
  simp [fddPuschSubframe, fddKp]; omega

/-- With spatial multiplexing and only a PHICH, the retransmission keeps the layers and
precoder of the last grant; when some blocks are acknowledged, with the layers of those not. -/
@[req "REQ-36213-8.0-012" "REQ-36213-8.0-013"]
def phichRetransmissionLayers (lastLayers : Nat) (nacked scheduled : Nat) : Nat :=
  if nacked = scheduled then lastLayers else lastLayers * nacked / scheduled

/-- A retransmission never uses more layers than the grant. -/
theorem phichRetransmissionLayers_le (l n s : Nat) (h : n ≤ s) :
    phichRetransmissionLayers l n s ≤ l := by
  unfold phichRetransmissionLayers
  split
  · exact Nat.le_refl l
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm s l]; exact Nat.mul_le_mul_left l h)

/-- With a carrier indicator, the PUSCH goes on the indicated serving cell. -/
@[req "REQ-36213-8.0-014"]
def puschServingCell (cif : Option Nat) (schedulingCell : Nat) : Nat := cif.getD schedulingCell

/-- A UE with `shortTTI` discards a subslot grant for subslot `n` when the grant of subslot
`n - 1` put its DMRS in the first symbol of subslot `n` and the two grants differ. -/
@[req "REQ-36213-8.0-006"]
def discardSubslotGrant (previousDmrsInNext currentDmrsFirst sameAllocation : Bool) : Bool :=
  previousDmrsInNext && !(currentDmrsFirst && sameAllocation)

/-- The HARQ-ACK of a subframe or slot channel that collides with a shorter one moves to the
shorter one. -/
@[req "REQ-36213-8.0-001" "REQ-36213-8.0-003" "REQ-36213-8.0-005"]
def movedAckChannel (shorterPusch : Bool) : String :=
  if shorterPusch then "slot/subslot-PUSCH" else "slot/subslot-PUCCH"

/-- Spatial bundling applies to HARQ-ACK moved to a subslot channel, and to a slot channel if
configured. -/
@[req "REQ-36213-8.0-002" "REQ-36213-8.0-004"]
def movedAckBundled (subslot slotBundlingConfigured : Bool) : Bool :=
  subslot || slotBundlingConfigured

/-- An SPS activation with NDI 0 and `k` repetitions occupies `k` consecutive uplink
occasions: any subframes or slots in FDD, uplink subframes (and UpPTS with
`symPUSCH-UpPts`) of the assigned configuration in TDD. -/
def spsOccasions (usable : Nat → Bool) (start k horizon : Nat) : List Nat :=
  ((List.range' start horizon).filter usable).take k

/-- FDD, TDD without and with UpPTS transmission. -/
@[req "REQ-36213-8.0-007" "REQ-36213-8.0-008" "REQ-36213-8.0-009"]
def spsUsable (fdd upPts : Bool) (c : Fin 7) (n : Nat) : Bool :=
  fdd || isUplink c n || (upPts && (ulDlConfig c)[n % 10]? == some .s)

/-- Never more than `k` occasions, all usable. -/
theorem spsOccasions_spec (u : Nat → Bool) (s k h : Nat) :
    (spsOccasions u s k h).length ≤ k ∧ ∀ n ∈ spsOccasions u s k h, u n = true ∧ s ≤ n := by
  refine ⟨by simp [spsOccasions, List.length_take, Nat.min_le_left], fun n hn => ?_⟩
  have hf := List.mem_of_mem_take hn
  rw [List.mem_filter, List.mem_range'_1] at hf
  exact ⟨hf.2, hf.1.1⟩

/-! ### HARQ process identity for DCI format 0 in the common search space -/

/-- Table 8-2q: `x_HARQ(n)` numbers the uplink subframes of a frame. -/
def xHarqRows (c : Fin 7) : List (Nat × Nat) :=
  match c.val with
  | 0 => [(2, 0), (3, 1), (4, 2), (7, 3), (8, 4), (9, 5)]
  | 1 => [(2, 0), (3, 1), (7, 2), (8, 3)]
  | 2 => [(2, 0), (7, 1)]
  | 3 => [(2, 0), (3, 1), (4, 2)]
  | 4 => [(2, 0), (3, 1)]
  | 5 => [(2, 0)]
  | _ => [(2, 0), (3, 1), (4, 2), (7, 3), (8, 4)]

/-- Table 8-2q lists exactly the uplink subframes, numbered in order from 0. -/
theorem xHarqRows_uplink (c : Fin 7) :
    (xHarqRows c).map Prod.fst = (List.range 10).filter (isUplink c) ∧
      (xHarqRows c).map Prod.snd = List.range (xHarqRows c).length := by
  revert c; decide

/-- `n_HARQ` in a normal uplink subframe `n` of frame `nf`:
`(x(n) + (x_max + 1) n_f) mod M`. -/
def harqId (x xMax processes nf : Nat) : Nat := (x + (xMax + 1) * nf) % processes

/-- FDD (`x(n) = n`, `x_max = 9`, `M = 8`) and TDD (Table 8-2q, `M` of Table 8-1); a special
subframe uses `M` for the first of the frame and `M + 1` otherwise. -/
@[req "REQ-36213-8.0-086" "REQ-36213-8.0-087"]
def commonSearchHarqId (tdd : Option (Fin 7)) (n nf : Nat) (special : Option Bool) :
    Option Nat :=
  match tdd with
  | none => some (harqId n 9 8 nf)
  | some c =>
    match special with
    | some first =>
      some (if first then tddHarqProcesses false c else tddHarqProcesses false c + 1)
    | none => ((xHarqRows c).lookup n).map fun x =>
        harqId x ((xHarqRows c).length - 1) (tddHarqProcesses false c) nf

/-- Consecutive FDD uplink subframes use consecutive processes. -/
theorem commonSearchHarqId_fdd (n nf : Nat) (_h : n < 9) :
    commonSearchHarqId none (n + 1) nf none = (commonSearchHarqId none n nf none).map
      fun i => (i + 1) % 8 := by
  simp only [commonSearchHarqId, harqId, Option.map_some, Option.some.injEq]
  omega

/-- For handover the UE may assume less than 5 ms (`153600 T_s`) between the frames of both
cells. -/
@[req "REQ-36213-8.0-088"]
def handoverOffsetBound : Nat := 153600

end FiveGLean.TS36213.Ul
