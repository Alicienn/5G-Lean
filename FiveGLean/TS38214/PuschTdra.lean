/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Alloc
import FiveGLean.TS38214.Pusch

/-!
# TS 38.214 clause 6.1.2.1: PUSCH time domain resource allocation

The slot of the PUSCH, valid symbol allocations, the number of repetitions of
repetition type A and TB processing over multiple slots, the slots that count,
redundancy versions, the segmentation of nominal into actual repetitions of type
B, multi-PUSCH grants and the mapping of SRS resource sets to repetitions.
-/

namespace FiveGLean.TS38214

/-! ### Row contents and the PUSCH slot -/

/-- One row of the PUSCH time domain resource allocation table. -/
@[req "REQ-38214-6.1.2.1-003" "REQ-38214-6.1.2.1-027" "REQ-38214-6.1.2.1-028"
  "REQ-38214-6.1.2.1-185"]
structure PuschTdRow where
  k2 : Nat
  start : Nat
  length : Nat
  mappingTypeB : Bool
  tbomsSlots : Option Nat := none
  repetitions : Option Nat := none
  deriving DecidableEq, Repr

/-- A CSI-only DCI (no transport block) uses row `m + 1` for the field value `m`. -/
@[req "REQ-38214-6.1.2.1-004"]
def csiOnlyRowIndex (m : Nat) : Nat := m + 1

/-- A CSI-only PUSCH takes `K2` from the report slot offset list of its DCI format;
entry `m + 1` of the list of each triggered setting, `m + 1 ≤ 16`, omitted settings
included. -/
@[req "REQ-38214-6.1.2.1-005" "REQ-38214-6.1.2.1-009"]
def csiOnlyK2 (offsetLists : List (List Nat)) (m : Nat) : Option Nat :=
  if m + 1 ≤ 16 then (offsetLists.filterMap (·[m]?)).max? else none

/-- Which report slot offset list a format uses. -/
inductive OffsetListKind where
  | dci02
  | dci01
  | common
  deriving DecidableEq, Repr

/-- The list of a DCI format when configured, else `reportSlotOffsetList`. -/
@[req "REQ-38214-6.1.2.1-006" "REQ-38214-6.1.2.1-007" "REQ-38214-6.1.2.1-008"]
def csiOffsetListKind (f : PuschDciFormat) (dci01Configured dci02Configured : Bool) :
    OffsetListKind :=
  if f == .f02 && dci02Configured then .dci02
  else if (f == .f01 || f == .f03) && dci01Configured then .dci01
  else .common

/-- Numerology quantities of the PUSCH slot. -/
structure PuschSlotContext where
  muPusch : Nat
  muPdcch : Nat
  muKoffset : Nat
  kOffset : Nat
  /-- `ca-SlotOffset` of the PDCCH and PUSCH cells: `(N^CA_slot,offset, μ_offset)`. -/
  caOffset : Option ((Int × Nat) × (Int × Nat)) := none
  deriving Repr

/-- `K_s`: the PUSCH slot for a DCI in slot `n` and offset `K2`. -/
@[req "REQ-38214-6.1.2.1-010" "REQ-38214-6.1.2.1-013"]
def puschSlot (c : PuschSlotContext) (n k2 : Nat) : Int :=
  let base : Int := (n * 2 ^ c.muPusch / 2 ^ c.muPdcch + k2 : Nat)
  match c.caOffset with
  | some ((nP, mP), (nU, mU)) =>
    base + Int.fdiv ((nP * 2 ^ mU - nU * 2 ^ mP) * 2 ^ c.muPusch) (2 ^ mP * 2 ^ mU)
  | none => base + (c.kOffset * 2 ^ c.muPusch / 2 ^ c.muKoffset : Nat)

/-- `K_offset` of a TC-RNTI DCI 0_0 is `cellSpecificKoffset` or 0; otherwise the
configured one. -/
@[req "REQ-38214-6.1.2.1-011" "REQ-38214-6.1.2.1-012"]
def puschKoffset (tcRnti00 : Bool) (cellSpecific configured : Option Nat) : Nat :=
  if tcRnti00 then cellSpecific.getD 0 else configured.getD 0

/-! ### Procedures and valid allocations -/

/-- The time domain allocation procedure of a PUSCH. -/
inductive PuschTdraProcedure where
  | repetitionTypeA
  | repetitionTypeB
  | tboms
  deriving DecidableEq, Repr

/-- Type B with `pusch-RepTypeIndicator` of DCI 0_1 or 0_2; TB processing over multiple
slots when `numberOfSlotsTBoMS > 1` in DCI 0_1 to 0_3; else type A. -/
@[req "REQ-38214-6.1.2.1-014" "REQ-38214-6.1.2.1-015" "REQ-38214-6.1.2.1-016"
  "REQ-38214-6.1.2.1-017"]
def puschProcedure (f : Option PuschDciFormat) (typeB01 typeB02 : Bool) (tbomsSlots : Nat) :
    PuschTdraProcedure :=
  if (f == some .f01 && typeB01) || (f == some .f02 && typeB02) then .repetitionTypeB
  else if (f == some .f01 || f == some .f02 || f == some .f03) && decide (1 < tbomsSlots) then
    .tboms
  else .repetitionTypeA

/-- For type A and TBoMS, `(S, L)` come from the SLIV. -/
@[req "REQ-38214-6.1.2.1-018" "REQ-38214-6.1.2.1-020" "REQ-38214-6.1.2.1-023"
  "REQ-38214-6.1.2.1-025"]
def puschSliv (s l : Nat) : Nat := sliv s l

/-- Valid `(S, L)` of Table 6.1.2.1-1, per mapping type, cyclic prefix and repetition
type. -/
@[req "REQ-38214-6.1.2.1-029" "REQ-38214-6.1.2.1-026" "REQ-38214-6.1.2.1-031"]
def puschSlValid (extendedCp mappingTypeB repTypeB : Bool) (s l : Nat) : Bool :=
  let n := if extendedCp then 12 else 14
  if !mappingTypeB then
    !repTypeB && s == 0 && decide (4 ≤ l ∧ l ≤ n)
  else
    decide (s < n ∧ 1 ≤ l ∧ l ≤ n) && decide (s + l ≤ if repTypeB then 2 * n - 1 else n)

/-! ### Number of repetitions -/

/-- Type A with C-RNTI, MCS-C-RNTI or CS-RNTI (NDI=1): `numberOfRepetitions` of the row,
else `pusch-AggregationFactor`, else 1; one slot for the TBS. -/
@[req "REQ-38214-6.1.2.1-051" "REQ-38214-6.1.2.1-052" "REQ-38214-6.1.2.1-053"
  "REQ-38214-6.1.2.1-054"]
def puschRepetitions (row : PuschTdRow) (aggregationFactor : Option Nat) : Nat :=
  row.repetitions.getD (aggregationFactor.getD 1)

/-- TB processing over multiple slots: `N` slots and `K` repetitions from the row. -/
@[req "REQ-38214-6.1.2.1-045" "REQ-38214-6.1.2.1-046" "REQ-38214-6.1.2.1-047"
  "REQ-38214-6.1.2.1-048"]
def tbomsNK (row : PuschTdRow) : Nat × Nat := (row.tbomsSlots.getD 1, row.repetitions.getD 1)

/-- `N · K ≤ 32` when TBoMS repetition is supported. -/
@[req "REQ-38214-6.1.2.1-049" "REQ-38214-6.1.2.1-044"]
def tbomsNkOk (row : PuschTdRow) : Bool := decide ((tbomsNK row).1 * (tbomsNK row).2 ≤ 32)

/-- Msg3 repetitions from the 2 MSBs of the MCS field (Table 6.1.2.1-1A): the
entries of `numberOfMsg3-RepetitionsList`, or 1 to 4. -/
@[req "REQ-38214-6.1.2.1-056" "REQ-38214-6.1.2.1-058" "REQ-38214-6.1.2.1-060"
  "REQ-38214-6.1.2.1-061"]
def msg3Repetitions (list : Option (List Nat)) (msbs : Nat) : Option Nat :=
  match list with
  | some l => l[msbs]?
  | none => if msbs < 4 then some (msbs + 1) else none

/-- RAR and TC-RNTI grants use one slot for the TBS. -/
@[req "REQ-38214-6.1.2.1-055" "REQ-38214-6.1.2.1-057" "REQ-38214-6.1.2.1-059"]
def tbsSlotsOfTypeA : Nat := 1

/-- At `μ` 5 or 6 one PUSCH per slot, unless the DCIs are on different pools. -/
@[req "REQ-38214-6.1.2.1-050"]
def onePuschPerSlotOk (mu puschInSlot : Nat) (differentPools : Bool) : Bool :=
  !(mu == 5 || mu == 6) || differentPools || decide (puschInSlot ≤ 1)

/-! ### Slots of a multi-slot PUSCH -/

/-- One slot as seen by the counting rule: the symbol types of the allocation. -/
structure PuschSlotSymbols where
  /-- Some allocated symbol is DL or an SS/PBCH symbol, or too close to one for a
  half duplex RedCap UE. -/
  blocked : Bool
  deriving DecidableEq, Repr

/-- The slots counted for `N · K` when counting available slots: unblocked slots only,
starting from the first one; otherwise consecutive slots. -/
@[req "REQ-38214-6.1.2.1-076" "REQ-38214-6.1.2.1-077" "REQ-38214-6.1.2.1-078"
  "REQ-38214-6.1.2.1-079"]
def puschSlots (countAvailable : Bool) (slots : List (Nat × PuschSlotSymbols)) (nk : Nat) :
    List Nat :=
  if countAvailable then ((slots.filter (!·.2.blocked)).take nk).map (·.1)
  else (slots.take nk).map (·.1)

theorem puschSlots_length_le (a : Bool) (s : List (Nat × PuschSlotSymbols)) (nk : Nat) :
    (puschSlots a s nk).length ≤ nk := by
  cases a <;> simp [puschSlots] <;> omega

theorem puschSlots_available_unblocked (s : List (Nat × PuschSlotSymbols)) (nk : Nat) :
    ∀ x ∈ puschSlots true s nk, ∃ b, (x, b) ∈ s ∧ b.blocked = false := by
  intro x hx
  simp only [puschSlots, ite_true, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have := List.mem_of_mem_take hp
  rw [List.mem_filter] at this
  exact ⟨p.2, this.1, by simpa using this.2⟩

/-- When slots are counted by availability: TBoMS in unpaired spectrum, RAR and
TC-RNTI grants in unpaired spectrum, and RedCap half duplex. -/
@[req "REQ-38214-6.1.2.1-080" "REQ-38214-6.1.2.1-081" "REQ-38214-6.1.2.1-083"
  "REQ-38214-6.1.2.1-087"]
def puschCountsAvailable (unpaired redCapHd tboms availableSlotCounting rarOrTc : Bool)
    (k : Nat) : Bool :=
  (unpaired || redCapHd) && (tboms || rarOrTc || (availableSlotCounting && decide (1 < k)))

/-- In paired spectrum and SUL the slots are consecutive for every grant kind. -/
@[req "REQ-38214-6.1.2.1-086" "REQ-38214-6.1.2.1-089" "REQ-38214-6.1.2.1-090"
  "REQ-38214-6.1.2.1-105"]
theorem puschCountsAvailable_paired (t a r : Bool) (k : Nat) :
    puschCountsAvailable false false t a r k = false := rfl

/-- The same symbol allocation is used in every one of the `N · K` slots, with one
layer. -/
@[req "REQ-38214-6.1.2.1-095" "REQ-38214-6.1.2.1-097" "REQ-38214-6.1.2.1-099"
  "REQ-38214-6.1.2.1-104"]
def puschMultiSlot (row : PuschTdRow) (slots : List Nat) : List (Nat × Nat × Nat) :=
  slots.map fun s => (s, row.start, row.length)

/-- One layer for multi-slot type A and TBoMS, and for type B with DM-RS
bundling. -/
@[req "REQ-38214-6.1.2.1-094" "REQ-38214-6.1.2.1-096" "REQ-38214-6.1.2.1-101"
  "REQ-38214-6.1.2.1-103"]
def puschLayersLimit (multiSlot tboms typeBBundling : Bool) : Option Nat :=
  if multiSlot || tboms || typeBBundling then some 1 else none

/-- A slot of a multi-slot PUSCH can be dropped; the others are still sent. -/
@[req "REQ-38214-6.1.2.1-136"]
def puschTransmittedSlots (slots : List Nat) (dropped : Nat → Bool) : List Nat :=
  slots.filter (!dropped ·)

/-! ### Orthogonal cover codes -/

/-- OCC is enabled with `L_OCC > 1`; `K` repetitions form `K / L_OCC` groups, group `m`
having repetitions `m L_OCC` to `(m+1) L_OCC − 1`. -/
@[req "REQ-38214-6.1.2.1-109" "REQ-38214-6.1.2.1-110"]
def occGroups (k lOcc : Nat) : List (List Nat) :=
  (List.range (k / lOcc)).map fun m => List.range' (m * lOcc) lOcc

theorem occGroups_flatten (k l : Nat) (h : l ∣ k) : (occGroups k l).flatten = List.range k := by
  have key : ∀ q, ((List.range q).map fun m => List.range' (m * l) l).flatten =
      List.range (q * l) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [Nat.add_mul, Nat.one_mul, List.range_eq_range', List.range_eq_range']
      have := List.range'_append (s := 0) (m := q * l) (n := l) (step := 1)
      rwa [Nat.zero_add, Nat.one_mul] at this
  obtain ⟨q, rfl⟩ := h
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [occGroups]
  · rw [occGroups, Nat.mul_div_cancel_left q hl, key, Nat.mul_comm]

/-- A dropped repetition drops its whole group, judged from the group's first
repetition. -/
@[req "REQ-38214-6.1.2.1-112" "REQ-38214-6.1.2.1-113"]
def occGroupSent (group : List Nat) (dropped : Nat → Bool) : Bool := group.all (!dropped ·)

/-- The orthogonal sequence index comes from the 'Antenna Port(s)' field; phase
continuity and power consistency hold within a group. -/
@[req "REQ-38214-6.1.2.1-111" "REQ-38214-6.1.2.1-116"]
def occSequence (w : Nat → Nat → Int) (portFieldIndex rep : Nat) : Int := w portFieldIndex rep

/-! ### Redundancy versions -/

/-- The rows of Tables 6.1.2.1-2 and 6.1.2.1-2A: the redundancy versions from `rv_id`. -/
@[req "REQ-38214-6.1.2.1-124" "REQ-38214-6.1.2.1-131"]
def puschRvRow : Nat → List Nat
  | 0 => [0, 2, 3, 1]
  | 2 => [2, 3, 1, 0]
  | 3 => [3, 1, 0, 2]
  | 1 => [1, 0, 2, 3]
  | _ => []

/-- The redundancy version of transmission occasion `n` (or actual repetition), with `N`
slots per TB. -/
@[req "REQ-38214-6.1.2.1-114" "REQ-38214-6.1.2.1-121" "REQ-38214-6.1.2.1-122"
  "REQ-38214-6.1.2.1-123"]
def puschRv (rvId n bigN : Nat) : Option Nat := (puschRvRow rvId)[(n / bigN) % 4]?

/-- With OCC the version changes per OCC group `m` (Table 6.1.2.1-2A, same rows). -/
@[req "REQ-38214-6.1.2.1-115" "REQ-38214-6.1.2.1-128" "REQ-38214-6.1.2.1-129"
  "REQ-38214-6.1.2.1-130"]
def puschRvOcc (rvId m : Nat) : Option Nat := (puschRvRow rvId)[m % 4]?

/-- A RAR grant uses the first row. -/
@[req "REQ-38214-6.1.2.1-117"]
def msg3Rv (n : Nat) : Option Nat := puschRv 0 n 1

theorem puschRvRow_perm : ∀ r < 4, (puschRvRow r).length = 4 ∧ (puschRvRow r).Nodup := by decide

/-- Four consecutive occasions of one slot use all four redundancy versions. -/
theorem puschRv_lt (r n bigN v : Nat) (h : puschRv r n bigN = some v) : v < 4 := by
  have key : ∀ x ∈ puschRvRow r, x < 4 := by
    intro x hx
    unfold puschRvRow at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> omega
  exact key v (List.mem_of_getElem? h)

/-- The other SRS resource set (Table 6.1.2.1-3) shifts each version by
`sequenceOffsetforRV`. -/
@[req "REQ-38214-6.1.2.1-217" "REQ-38214-6.1.2.1-218" "REQ-38214-6.1.2.1-219"
  "REQ-38214-6.1.2.1-220"]
def puschRvOtherSet (rvId n rvOffset : Nat) : Option Nat :=
  (puschRv rvId n 1).map fun v => (v + rvOffset) % 4

/-! ### MsgA -/

/-- MsgA PUSCH: `startSymbolAndLengthMsgA-PO`, else the indicated entry of the common or
default list. -/
@[req "REQ-38214-6.1.2.1-132" "REQ-38214-6.1.2.1-133" "REQ-38214-6.1.2.1-134"]
def msgAPuschSl (msgAPo : Option (Nat × Nat)) (common : Option (List (Nat × Nat)))
    (default : List (Nat × Nat)) (allocation : Nat) : Option (Nat × Nat) :=
  msgAPo <|> (common.getD default)[allocation]?

/-! ### Repetition type B (clause 6.1.2.1) -/

/-- The start and end of nominal repetition `n`, as `(slot, symbol)`. -/
@[req "REQ-38214-6.1.2.1-139" "REQ-38214-6.1.2.1-140" "REQ-38214-6.1.2.1-141"
  "REQ-38214-6.1.2.1-138"]
def nominalRepetition (ks s l n nSymb : Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((ks + (s + n * l) / nSymb, (s + n * l) % nSymb),
   (ks + (s + (n + 1) * l - 1) / nSymb, (s + (n + 1) * l - 1) % nSymb))

/-- The absolute symbols (from slot `K_s`) of nominal repetition `n`. -/
def nominalSymbols (s l n : Nat) : List Nat := List.range' (s + n * l) l

/-- A symbol configuration: DL, SS/PBCH, CORESET#0, switching gap, idle period and
invalid symbol pattern. -/
structure InvalidSymbolSources where
  dl : Nat → Bool
  ssb : Nat → Bool
  coreset0 : Nat → Bool
  switching : Nat → Bool
  idle : Nat → Bool
  pattern : Nat → Bool
  unpaired : Bool

/-- Invalid symbols of type B: DL (not SBFD), and in unpaired spectrum SS/PBCH, CORESET
of `Type0-PDCCH` and switching symbols; idle symbols of semi-static channel access
and the configured invalid pattern when applied. -/
@[req "REQ-38214-6.1.2.1-143" "REQ-38214-6.1.2.1-144" "REQ-38214-6.1.2.1-146"
  "REQ-38214-6.1.2.1-147"]
def invalidSymbol (c : InvalidSymbolSources) (applyPattern : Bool) (x : Nat) : Bool :=
  c.dl x || (c.unpaired && (c.ssb x || c.coreset0 x || c.switching x)) || c.idle x ||
    (applyPattern && c.pattern x)

/-- The pattern applies when the indicator field of DCI 0_1 or 0_2, if configured, is 1;
otherwise always. -/
@[req "REQ-38214-6.1.2.1-156" "REQ-38214-6.1.2.1-157" "REQ-38214-6.1.2.1-160"
  "REQ-38214-6.1.2.1-163"]
def invalidPatternApplies (configuredIndicator : Option Bool) : Bool := configuredIndicator.getD true

/-- The bitmap spans one or two slots; bit 1 marks an invalid symbol; with
`periodicityAndPattern` a unit is the bitmap span. -/
@[req "REQ-38214-6.1.2.1-150" "REQ-38214-6.1.2.1-151" "REQ-38214-6.1.2.1-152"
  "REQ-38214-6.1.2.1-155"]
def invalidByPattern (bitmap : List Bool) (periodicity : Option (List Bool)) (symbol : Nat) : Bool :=
  let unit := symbol / bitmap.length
  bitmap.getD (symbol % bitmap.length) false &&
    match periodicity with
    | none => true
    | some p => p.getD (unit % p.length) false

/-- The pattern length is one of `{1, 2, 4, 5, 8, 10, 20, 40}` units. -/
@[req "REQ-38214-6.1.2.1-153" "REQ-38214-6.1.2.1-154"]
def invalidPeriodicityOk (units : Nat) : Bool := [1, 2, 4, 5, 8, 10, 20, 40].contains units

/-- Append a symbol to the last run when it follows it in the same slot, else start a
run. -/
def addSymbol (nSymb x : Nat) : List (List Nat) → List (List Nat)
  | [] => [[x]]
  | run :: rest =>
    match run.getLast? with
    | some y => if x == y + 1 && x / nSymb == y / nSymb then (run ++ [x]) :: rest
      else [x] :: run :: rest
    | none => [x] :: rest

/-- The maximal runs of consecutive symbols within a slot. -/
def symbolRuns (nSymb : Nat) (xs : List Nat) : List (List Nat) :=
  (xs.foldl (fun acc x => addSymbol nSymb x acc) []).reverse

/-- The actual repetitions of a nominal one: runs of the potentially valid symbols,
single symbol runs dropped unless `L = 1`. -/
@[req "REQ-38214-6.1.2.1-173" "REQ-38214-6.1.2.1-174" "REQ-38214-6.1.2.1-175"
  "REQ-38214-6.1.2.1-142"]
def actualRepetitions (nSymb : Nat) (invalid : Nat → Bool) (s l n : Nat) : List (List Nat) :=
  (symbolRuns nSymb ((nominalSymbols s l n).filter (!invalid ·))).filter
    fun r => l == 1 || r.length != 1

theorem addSymbol_flatten (nSymb x : Nat) (acc : List (List Nat)) :
    (addSymbol nSymb x acc).reverse.flatten = acc.reverse.flatten ++ [x] := by
  cases acc with
  | nil => simp [addSymbol]
  | cons run rest =>
    unfold addSymbol
    cases h : run.getLast? with
    | none =>
      have : run = [] := by simpa using h
      simp [this]
    | some y =>
      simp only [h]
      split <;> simp

/-- The runs hold exactly the input symbols, in order. -/
theorem symbolRuns_flatten (nSymb : Nat) (xs : List Nat) : (symbolRuns nSymb xs).flatten = xs := by
  have key : ∀ acc : List (List Nat),
      (xs.foldl (fun a x => addSymbol nSymb x a) acc).reverse.flatten =
        acc.reverse.flatten ++ xs := by
    induction xs with
    | nil => simp
    | cons x t ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, addSymbol_flatten, List.append_assoc, List.singleton_append]
  simpa [symbolRuns] using key []

/-- Every transmitted symbol is valid. -/
theorem actualRepetitions_valid (nSymb : Nat) (inv : Nat → Bool) (s l n : Nat) :
    ∀ r ∈ actualRepetitions nSymb inv s l n, ∀ x ∈ r, inv x = false := by
  intro r hr x hx
  have hr' : r ∈ symbolRuns nSymb ((nominalSymbols s l n).filter (!inv ·)) :=
    (List.mem_filter.mp hr).1
  have : x ∈ (symbolRuns nSymb ((nominalSymbols s l n).filter (!inv ·))).flatten :=
    List.mem_flatten.mpr ⟨r, hr', hx⟩
  rw [symbolRuns_flatten] at this
  simpa using (List.mem_filter.mp this).2

/-- Type B repeats the TB over the actual repetitions, each counted (also omitted ones)
for the redundancy version with `N = 1`. -/
@[req "REQ-38214-6.1.2.1-177" "REQ-38214-6.1.2.1-178" "REQ-38214-6.1.2.1-137"]
def typeBTransmissions (rvId : Nat) (actual : List (List Nat)) : List (List Nat × Option Nat) :=
  actual.zipIdx.map fun p => (p.1, puschRv rvId p.2 1)

/-- A CSI-only PUSCH of type B has one nominal repetition, equal to its actual one. -/
@[req "REQ-38214-6.1.2.1-179" "REQ-38214-6.1.2.1-180"]
def csiOnlyNominalRepetitions (actualOfFirst : List (List Nat)) : Nat × Bool :=
  (1, actualOfFirst.length == 1)

/-- A semi-persistent CSI-only type B PUSCH without PDCCH omits the first nominal
repetition when it differs from the first actual one. -/
@[req "REQ-38214-6.1.2.1-181"]
def spCsiFirstRepetitionSent (nominal actual : List Nat) : Bool := nominal == actual

/-- With a transport block and aperiodic CSI the CSI goes on the first actual repetition,
which has more than one symbol. -/
@[req "REQ-38214-6.1.2.1-182" "REQ-38214-6.1.2.1-183"]
def csiOnFirstActual (actual : List (List Nat)) : Option (List Nat) :=
  actual.head?.filter fun r => r.length != 1

/-! ### Multi-PUSCH grants and minimum scheduling offset -/

/-- Without `extendedK2` the row `K2` gives the first slot and the PUSCHs are in
consecutive slots; with it each PUSCH has its own `K2`. -/
@[req "REQ-38214-6.1.2.1-184" "REQ-38214-6.1.2.1-187" "REQ-38214-6.1.2.1-188"
  "REQ-38214-6.1.2.1-071"]
def multiPuschSlots (k2 : Nat) (extendedK2 : Option (List Nat)) (count : Nat) : List Nat :=
  match extendedK2 with
  | some l => l
  | none => List.range' k2 count

/-- The number of scheduled PUSCHs is the number of (valid) SLIVs of the row, up to 8
contiguous ones without `extendedK2`. -/
@[req "REQ-38214-6.1.2.1-186" "REQ-38214-6.1.2.1-189"]
def multiPuschCount (validSlivs : List Nat) : Nat := validSlivs.length

/-- Multi-SLIV rows with `extendedK2`: `pusch-AggregationFactor` is not applied and
`numberOfRepetitions` is not configured. -/
@[req "REQ-38214-6.1.2.1-072" "REQ-38214-6.1.2.1-073"]
def multiSlivAggregation (multiSlivExtended : Bool) (aggregation : Option Nat) : Option Nat :=
  if multiSlivExtended then none else aggregation

/-- With multi-SLIV rows, DCIs ending in the same symbol do not give PUSCH allocations
that interleave; one DCI schedules all its PUSCHs in distinct slots. -/
@[req "REQ-38214-6.1.2.1-074" "REQ-38214-6.1.2.1-190" "REQ-38214-6.1.2.1-191"]
def multiPuschOrderOk (a b : List Nat) : Bool :=
  a.all (fun x => b.all fun y => x != y) &&
    (a.all (fun x => b.all fun y => decide (x < y)) ||
      a.all fun x => b.all fun y => decide (y < x))

/-- `multiPUSCH` rows of DCI 0_1 and `-DCI-0-3` are not mixed in a PUCCH group. -/
@[req "REQ-38214-6.1.2.1-192"]
def multiPuschFormatsOk (list01 list03 : Bool) : Bool := !(list01 && list03)

/-- The minimum offset restriction applies from the indication, or the first configured
value when none is received. -/
@[req "REQ-38214-6.1.2.1-193" "REQ-38214-6.1.2.1-194"]
def minK2Offset (indicated : Option Nat) (configured : List Nat) : Option Nat :=
  indicated <|> configured.head?

/-- A DCI in slot `n` gives `K2 ≥ ⌈K2min · 2^μ' / 2^μ⌉`, except for RAR, fallbackRAR and
TC-RNTI grants. -/
@[req "REQ-38214-6.1.2.1-195" "REQ-38214-6.1.2.1-196"]
def minK2Ok (rachOrTc : Bool) (k2 k2Min muPrime mu : Nat) : Bool :=
  rachOrTc || decide ((k2Min * 2 ^ muPrime + 2 ^ mu - 1) / 2 ^ mu ≤ k2)

/-! ### SRS resource sets over repetitions -/

/-- The SRS resource set of repetition `i` of `K` for the SRS resource set indicator
codepoint: `00` first, `01` second, `10`/`11` alternating, starting with the first or
second set, cyclically (per slot) or sequentially (per pair of slots). -/
@[req "REQ-38214-6.1.2.1-200" "REQ-38214-6.1.2.1-201" "REQ-38214-6.1.2.1-203"
  "REQ-38214-6.1.2.1-204"]
def srsSetOfRepetition (codepoint k : Nat) (cyclic : Bool) (i : Nat) : Fin 2 :=
  let phase : Fin 2 := if k == 2 || cyclic then Fin.ofNat 2 i else Fin.ofNat 2 (i / 2)
  match codepoint with
  | 0 => 0
  | 1 => 1
  | 2 => phase
  | _ => phase + 1

/-- Sequential mapping applies the first set to the first two slots and the second to
the next two; codepoint `11` swaps the order. -/
@[req "REQ-38214-6.1.2.1-205" "REQ-38214-6.1.2.1-207" "REQ-38214-6.1.2.1-208"
  "REQ-38214-6.1.2.1-209"]
theorem srsSetOfRepetition_patterns :
    (List.range 8).map (srsSetOfRepetition 2 8 false) = [0, 0, 1, 1, 0, 0, 1, 1] ∧
      (List.range 8).map (srsSetOfRepetition 3 8 false) = [1, 1, 0, 0, 1, 1, 0, 0] ∧
      (List.range 4).map (srsSetOfRepetition 3 4 true) = [1, 0, 1, 0] ∧
      (List.range 2).map (srsSetOfRepetition 3 2 false) = [1, 0] := by decide

/-- With two indicated TCI states the state of a repetition follows its SRS set; with
codepoint `00`/`01` the first or second state everywhere. -/
@[req "REQ-38214-6.1.2.1-212" "REQ-38214-6.1.2.1-213" "REQ-38214-6.1.2.1-214"
  "REQ-38214-6.1.2.1-216"]
def tciOfRepetition (codepoint k : Nat) (cyclic : Bool) (i : Nat) : Fin 2 :=
  srsSetOfRepetition codepoint k cyclic i

/-- The occasions a CSI report is sent on with a transport block: the first of the
first set and the first of the second set with `ap-CSI-MultiplexingMode` and no other
UCI, the whole first OCC group with OCC, else the first occasion. -/
@[req "REQ-38214-6.1.2.1-245" "REQ-38214-6.1.2.1-246" "REQ-38214-6.1.2.1-247"
  "REQ-38214-6.1.2.1-248"]
def csiOccasions (multiplexingMode otherUci : Bool) (occ : Option Nat) (firstOfSet2 : Nat) :
    List Nat :=
  if multiplexingMode && !otherUci then [0, firstOfSet2]
  else
    match occ with
    | some l => List.range l
    | none => [0]

/-- Without a transport block: the two first occasions, or only the first. -/
@[req "REQ-38214-6.1.2.1-254" "REQ-38214-6.1.2.1-255" "REQ-38214-6.1.2.1-261"
  "REQ-38214-6.1.2.1-262"]
def csiOnlyOccasions (multiplexingMode otherUci : Bool) : List Nat :=
  if multiplexingMode && !otherUci then [0, 1] else [0]

/-- Type B: two actual repetitions of the two sets get CSI only with equal symbol
counts, and then the same number of PT-RS ports. -/
@[req "REQ-38214-6.1.2.1-250" "REQ-38214-6.1.2.1-251" "REQ-38214-6.1.2.1-252"
  "REQ-38214-6.1.2.1-259"]
def typeBCsiSplit (multiplexingMode otherUci : Bool) (len1 len2 : Nat) : Bool :=
  multiplexingMode && !otherUci && len1 == len2

/-- Without a transport block and with two SRS resource sets, the number of repetitions is
taken as 2 whatever is configured. -/
@[req "REQ-38214-6.1.2.1-253" "REQ-38214-6.1.2.1-256" "REQ-38214-6.1.2.1-260"
  "REQ-38214-6.1.2.1-263"]
def csiOnlyRepetitions (_configured : Nat) : Nat := 2

/-- Type B without a transport block: CSI on both actual repetitions with the multiplexing mode
and no other UCI, else on the first. -/
@[req "REQ-38214-6.1.2.1-257" "REQ-38214-6.1.2.1-258"]
def typeBCsiOnlyRepetitions (multiplexingMode otherUci : Bool) : List Nat :=
  if multiplexingMode && !otherUci then [0, 1] else [0]

/-- Semi-persistent CSI on type B repetitions without a PDCCH: `same1`, `same2` say whether the
nominal repetition equals its actual one. A repetition that differs is omitted when the other
one does not. -/
@[req "REQ-38214-6.1.2.1-264" "REQ-38214-6.1.2.1-265" "REQ-38214-6.1.2.1-266"]
def spCsiTypeBRepetitions (multiplexingMode otherUci same1 same2 : Bool) : List Nat :=
  if multiplexingMode && (same1 != same2) then (if same1 then [0] else [1])
  else if multiplexingMode && same1 && same2 && !otherUci then [0, 1]
  else [0]

/-- CSI is always sent on one or two repetitions. -/
theorem spCsiTypeBRepetitions_length (m u a b : Bool) :
    1 ≤ (spCsiTypeBRepetitions m u a b).length ∧
      (spCsiTypeBRepetitions m u a b).length ≤ 2 := by
  cases m <;> cases u <;> cases a <;> cases b <;> decide

/-- The conditions of directional collision handling among serving cells. -/
structure DirectionalContext where
  /-- `directionalCollisionHandling-r16` is enabled for a set of cells. -/
  handlingEnabled : Bool
  halfDuplexCapability : Bool
  monitorsDci20 : Bool
  simultaneousRxTx : Bool
  sameBandAsSsbCell : Bool
  deriving DecidableEq, Repr

/-- A symbol of an SS/PBCH block of one cell is invalid for type B configured grant repetitions
in another cell: in all cells without simultaneous transmission and reception, and always in the
cells of the same band. -/
@[req "REQ-38214-6.1.2.1-165" "REQ-38214-6.1.2.1-169" "REQ-38214-6.1.2.1-170"
  "REQ-38214-6.1.2.1-172"]
def invalidByOtherCellSsb (c : DirectionalContext) (ssbSymbol : Bool) : Bool :=
  ssbSymbol && c.handlingEnabled && c.halfDuplexCapability && !c.monitorsDci20 &&
    (!c.simultaneousRxTx || c.sameBandAsSsbCell)

/-- A symbol of an SS/PBCH block of the first cell is invalid for type B repetitions on a
cell of the same band of a half duplex UE handling directional collisions. -/
@[req "REQ-38214-6.1.2.1-168"]
theorem invalidByOtherCellSsb_sameBand (c : DirectionalContext) (h1 : c.handlingEnabled = true)
    (h2 : c.halfDuplexCapability = true) (h3 : c.monitorsDci20 = false)
    (h4 : c.sameBandAsSsbCell = true) : invalidByOtherCellSsb c true = true := by
  simp [invalidByOtherCellSsb, h1, h2, h3, h4]

/-! ### Checks -/

#guard puschRepetitions ⟨1, 0, 14, false, none, none⟩ (some 4) = 4
#guard puschSlValid false false false 0 14 && !puschSlValid false false true 0 14
#guard puschRv 2 5 1 = some 3
#guard puschRvOtherSet 0 1 3 = some 1
#guard actualRepetitions 14 (fun x => x == 3) 2 6 0 = [[4, 5, 6, 7]]
#guard actualRepetitions 14 (fun _ => false) 10 6 0 = [[10, 11, 12, 13], [14, 15]]
#guard nominalRepetition 5 10 6 1 14 = ((6, 2), (6, 7))
#guard occGroups 8 4 = [[0, 1, 2, 3], [4, 5, 6, 7]]

end FiveGLean.TS38214
