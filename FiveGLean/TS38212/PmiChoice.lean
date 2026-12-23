/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci01

/-!
# TS 38.212 clauses 7.3.1.1.2 and 7.3.1.1.3: which precoding table applies

The "Precoding information and number of layers" and "Second Precoding information" fields of
DCI formats 0_1 and 0_2 take their width from one column of one of the tables of
`PrecodingTables.lean`. This file models the choice: `txConfig`, the number of antenna ports,
`ul-FullPowerTransmission`, transform precoding, `maxRank` with `maxRankSDM` or `maxRankSFN`,
`codebookSubset` and, for 8 antenna ports, `CodebookTypeUL` and `codebook1`. The ranks a table
serves are those of its caption.

Format 0_2 reads its own parameters (`maxRankDCI-0-2`, `codebookSubsetDCI-0-2`, ...); the
flag `f` below is `true` for format 0_2. Clause 7.3.1.1.3 says nothing about the second field
with `multipanelSchemeSDM`, so no table is chosen for that case. The sentences about Table
7.3.1.1.2-5L are not linked: they state at most 10 bits and the table needs 11 (F38212-3).
-/

namespace FiveGLean.TS38212.PmiChoice

open FiveGLean.TS38212.Dci01 (columnSize)
open FiveGLean.TS38212.Fallback (clog)

/-! ## Configuration -/

/-- `ul-FullPowerTransmission`. -/
inductive FullPower
  | absent
  | fullpower
  | mode1
  | mode2
  deriving DecidableEq, Repr

/-- `codebookSubset`: `fullyAndPartialAndNonCoherent`, `partialAndNonCoherent` or
`nonCoherent`. -/
inductive Subset
  | fully
  | partialNon
  | nonCoherent
  deriving DecidableEq, Repr

/-- `CodebookTypeUL`, used for 8 antenna ports. -/
inductive UlCodebook
  | codebook1
  | codebook2
  | codebook3
  | codebook4
  deriving DecidableEq, Repr

/-- The parameters that formats 0_1 and 0_2 configure separately. `sdm` is `maxRankSDM` when
`multipanelSchemeSDM` is configured, `sfn` is `maxRankSFN` when `multipanelSchemeSFN` is. -/
structure RankParams where
  maxRank : Nat
  sdm : Option Nat := none
  sfn : Option Nat := none
  subset : Subset

/-- The configuration that selects a precoding table. -/
structure Config where
  /-- `txConfig = nonCodeBook`. -/
  nonCodebook : Bool
  fp : FullPower
  /-- Transform precoding is enabled. -/
  tp : Bool
  dci01 : RankParams
  dci02 : RankParams
  codebook : UlCodebook := .codebook1
  /-- `codebook1 = ng1n4n1`, otherwise `ng1n2n2`. -/
  ng1n4n1 : Bool := true

/-- The parameters of the DCI format (`f = true` for format 0_2). -/
def Config.params (c : Config) (f : Bool) : RankParams := cond f c.dci02 c.dci01

/-- `maxRank`, or its maximum with `maxRankSFN` or `maxRankSDM` when one of them applies. -/
def RankParams.firstRank (p : RankParams) : Nat :=
  match p.sfn, p.sdm with
  | some r, _ => max p.maxRank r
  | none, some r => max p.maxRank r
  | none, none => p.maxRank

theorem RankParams.maxRank_le_firstRank (p : RankParams) : p.maxRank ≤ p.firstRank := by
  unfold RankParams.firstRank
  split <;> omega

/-- The tables for one layer apply: transform precoding, or a maximum rank of 1. -/
def oneLayer (tp : Bool) (rank : Nat) : Bool := tp || rank == 1

/-! ## Columns by codebook subset -/

/-- Three columns: fully, partial and non coherent. -/
def col3 : Subset → Nat
  | .fully => 0
  | .partialNon => 1
  | .nonCoherent => 2

/-- Two columns: partial and non coherent. -/
def colPN : Subset → Option Nat
  | .fully => none
  | .partialNon => some 0
  | .nonCoherent => some 1

/-- Two columns: fully and non coherent. -/
def colFN : Subset → Option Nat
  | .fully => some 0
  | .partialNon => none
  | .nonCoherent => some 1

/-- One column: non coherent. -/
def colN : Subset → Option Nat
  | .nonCoherent => some 0
  | _ => none

/-! ## The first field -/

/-- 4 antenna ports. -/
def choose4 (fp1 one : Bool) (rank : Nat) (s : Subset) : Option (PmiTable × Nat) :=
  if fp1 then
    if one then (colPN s).map (pmi3A, ·)
    else if rank == 2 then (colPN s).map (pmi2A, ·)
    else if rank == 3 || rank == 4 then (colPN s).map (pmi2B, ·)
    else none
  else if one then some (pmi3, col3 s)
  else if 2 ≤ rank && rank ≤ 4 then some (pmi2, col3 s)
  else none

/-- 2 antenna ports. -/
def choose2 (fp1 one : Bool) (rank : Nat) (s : Subset) : Option (PmiTable × Nat) :=
  if fp1 then
    if one then (colN s).map (pmi5A, ·)
    else if rank == 2 then (colN s).map (pmi4A, ·)
    else none
  else if one then (colFN s).map (pmi5, ·)
  else if rank == 2 then (colFN s).map (pmi4, ·)
  else none

/-- 3 antenna ports. -/
def choose3 (fp : FullPower) (one : Bool) (rank : Nat) : Option (PmiTable × Nat) :=
  if fp == .absent || fp == .fullpower then
    if one then some (pmi5U, 0)
    else if rank == 2 || rank == 3 then some (pmi5T, 0)
    else none
  else none

/-- 8 antenna ports. -/
def choose8 (c : Config) (rank : Nat) : Option (PmiTable × Nat) :=
  let fp1 := c.fp == .mode1
  let high := !c.tp && (5 ≤ rank && rank ≤ 8)
  let lowColumn := if c.tp then 0 else rank - 1
  let low := c.tp || (1 ≤ rank && rank ≤ 4)
  let ng := if c.ng1n4n1 then 0 else 1
  match c.codebook with
  | .codebook1 =>
    if !c.tp && rank == 8 then some (pmi5B, ng)
    else if !c.tp && rank == 7 then some (pmi5C, ng)
    else if !c.tp && (4 ≤ rank && rank ≤ 6) then some (pmi5D, rank - 4)
    else if c.tp || (1 ≤ rank && rank ≤ 3) then some (pmi5E, lowColumn)
    else none
  | .codebook2 =>
    if high then some (if fp1 then pmi5R else pmi5I, rank - 5)
    else if low then some (if fp1 then pmi5O else pmi5J, lowColumn)
    else none
  | .codebook3 =>
    if high then some (if fp1 then pmi5S else pmi5K, rank - 5)
    else if low then some (if fp1 then pmi5P else pmi5L, lowColumn)
    else none
  | .codebook4 =>
    if high then some (if fp1 then pmi5Q else pmi5F, rank - 5)
    else if !c.tp && (2 ≤ rank && rank ≤ 4) then some (if fp1 then pmi5M else pmi5G, rank - 2)
    else if oneLayer c.tp rank then some (if fp1 then pmi5N else pmi5H, 0)
    else none

/-- The table and column of the first field. -/
def firstTable (c : Config) (f : Bool) (ports : Nat) : Option (PmiTable × Nat) :=
  let p := c.params f
  match ports with
  | 2 => choose2 (c.fp == .mode1) (oneLayer c.tp p.firstRank) p.firstRank p.subset
  | 3 => choose3 c.fp (oneLayer c.tp p.maxRank) p.maxRank
  | 4 => choose4 (c.fp == .mode1) (oneLayer c.tp p.firstRank) p.firstRank p.subset
  | 8 => choose8 c p.maxRank
  | _ => none

/-- The bits that a column needs. -/
def width (x : PmiTable × Nat) : Nat := clog (columnSize x.1 x.2)

/-- Number of bits of "Precoding information and number of layers". -/
@[req "REQ-38212-7.3.1.1.2-124" "REQ-38212-7.3.1.1.3-101"]
def firstBits (c : Config) (f : Bool) (ports : Nat) : Option Nat :=
  if c.nonCodebook || ports == 1 then some 0 else (firstTable c f ports).map width

@[req "REQ-38212-7.3.1.1.2-125" "REQ-38212-7.3.1.1.3-102"]
theorem firstBits_nonCodebook (c : Config) (f : Bool) (ports : Nat)
    (h : c.nonCodebook = true) : firstBits c f ports = some 0 := by
  simp [firstBits, h]

@[req "REQ-38212-7.3.1.1.2-126" "REQ-38212-7.3.1.1.3-103"]
theorem firstBits_one_port (c : Config) (f : Bool) : firstBits c f 1 = some 0 := by
  simp [firstBits]

theorem firstBits_of {c : Config} {f : Bool} {ports : Nat} {x : PmiTable × Nat}
    (h : firstTable c f ports = some x) (hc : c.nonCodebook = false) (hp : ports ≠ 1) :
    firstBits c f ports = some (width x) := by
  simp [firstBits, hc, hp, h]

/-! ## The second field -/

/-- `maxRankSFN` when `multipanelSchemeSFN` is configured, otherwise `maxRank`. -/
def RankParams.secondRank (p : RankParams) : Nat := p.sfn.getD p.maxRank

/-- The table and column of the second field. -/
def secondTable (c : Config) (f : Bool) (ports : Nat) : Option (PmiTable × Nat) :=
  let p := c.params f
  let fp1 := c.fp == .mode1
  match p.sdm with
  | some r =>
    -- with `multipanelSchemeSDM` the tables of the first field apply, at rank `maxRankSDM`
    if !f && (r == 1 || r == 2) then
      match ports with
      | 2 => choose2 fp1 (oneLayer c.tp r) r p.subset
      | 4 => choose4 fp1 (oneLayer c.tp r) r p.subset
      | _ => none
    else none
  | none =>
    let r := p.secondRank
    let one := oneLayer c.tp r
    match ports with
    | 2 =>
      if fp1 then
        if one then (colN p.subset).map (pmi5A, ·)
        else if r == 2 then (colN p.subset).map (pmi4C, ·)
        else none
      else if one then (colFN p.subset).map (pmi5, ·)
      else if r == 2 then (colFN p.subset).map (pmi4B, ·)
      else none
    | 3 =>
      if c.fp == .absent || c.fp == .fullpower then
        if oneLayer c.tp p.maxRank then some (pmi5U, 0)
        else if p.maxRank == 2 || p.maxRank == 3 then some (pmi5V, 0)
        else none
      else none
    | 4 =>
      if fp1 then
        if one then (colPN p.subset).map (pmi3A, ·)
        else if r == 2 then (colPN p.subset).map (pmi2D, ·)
        else if r == 3 || r == 4 then (colPN p.subset).map (pmi2E, ·)
        else none
      else if one then some (pmi3, col3 p.subset)
      else if 2 ≤ r && r ≤ 4 then some (pmi2C, col3 p.subset)
      else none
    | _ => none

/-- Number of bits of "Second Precoding information"; `present` tells whether the SRS resource
set indicator field is present. -/
@[req "REQ-38212-7.3.1.1.2-162" "REQ-38212-7.3.1.1.3-130"]
def secondBits (c : Config) (f present : Bool) (ports : Nat) : Option Nat :=
  if !present || c.nonCodebook || ports == 1 then some 0
  else (secondTable c f ports).map width

@[req "REQ-38212-7.3.1.1.2-163" "REQ-38212-7.3.1.1.3-131"]
theorem secondBits_absent (c : Config) (f : Bool) (ports : Nat) :
    secondBits c f false ports = some 0 := by simp [secondBits]

@[req "REQ-38212-7.3.1.1.2-164" "REQ-38212-7.3.1.1.3-132"]
theorem secondBits_nonCodebook (c : Config) (f present : Bool) (ports : Nat)
    (h : c.nonCodebook = true) : secondBits c f present ports = some 0 := by
  simp [secondBits, h]

@[req "REQ-38212-7.3.1.1.2-165" "REQ-38212-7.3.1.1.3-133"]
theorem secondBits_one_port (c : Config) (f present : Bool) :
    secondBits c f present 1 = some 0 := by simp [secondBits]

theorem secondBits_of {c : Config} {f : Bool} {ports : Nat} {x : PmiTable × Nat}
    (h : secondTable c f ports = some x) (hc : c.nonCodebook = false) (hp : ports ≠ 1) :
    secondBits c f true ports = some (width x) := by
  simp [secondBits, hc, hp, h]

/-! ## Reading a value -/

/-- `(layers, tpmi)` of value `v` of the first field. -/
def firstPrecoder (x : PmiTable × Nat) (v : Nat) : Option (Nat × Nat) :=
  ((x.1.blocks x.2).bind List.head?).bind (·.lookup v)

/-- `(layers, tpmi)` of value `v` of the second field, read with the number of layers that the
first field indicates. -/
def secondPrecoder (x : PmiTable × Nat) (first : Nat × Nat) (v : Nat) : Option (Nat × Nat) :=
  ((x.1.blocks x.2).bind (List.find? fun b => b.runs.any (·.layers == first.1))).bind
    fun b => { b with runs := b.runs.filter (·.layers == first.1) }.lookup v

/-- The second field never changes the number of layers. -/
def SameLayers (x : PmiTable × Nat) : Prop :=
  ∀ first v y, secondPrecoder x first v = some y → y.1 = first.1

theorem sameLayers (x : PmiTable × Nat) : SameLayers x := by
  intro first v y h
  simp only [secondPrecoder, Option.bind_eq_some_iff, PmiBlock.lookup,
    Option.map_eq_some_iff] at h
  obtain ⟨_, _, r, hr, rfl⟩ := h
  have := (List.mem_filter.mp (List.mem_of_find?_eq_some hr)).2
  simpa using this

/-- Value 0 of the second field is readable for every number of layers that a column of a
second precoding table serves. -/
theorem second_value_zero :
    ([pmi2C, pmi2D, pmi2E, pmi3, pmi3A, pmi4B, pmi4C, pmi5, pmi5A, pmi5U, pmi5V].all fun t =>
      (List.range t.columns).all fun k => ((t.blocks k).getD []).all fun b =>
        b.runs.all fun r => (secondPrecoder (t, k) (r.layers, 0) 0).isSome) = true := by
  decide +kernel

/-! ## Padding -/

/-- Most significant zeros up to `n` bits. -/
def padMsb (n : Nat) (bits : List Bool) : List Bool :=
  List.replicate (n - bits.length) false ++ bits

theorem padMsb_length (n : Nat) (bits : List Bool) (h : bits.length ≤ n) :
    (padMsb n bits).length = n := by
  simp [padMsb]
  omega

/-- The largest number of ports of the configured SRS resources. -/
def maxPorts (configured : List Nat) : Nat := configured.foldl max 0

/-- With SRS resources of different numbers of ports, the width follows the largest one. -/
@[req "REQ-38212-7.3.1.1.2-158" "REQ-38212-7.3.1.1.3-126"]
def portsBits (c : Config) (f : Bool) (configured : List Nat) : Option Nat :=
  firstBits c f (maxPorts configured)

/-- A value for a resource with fewer ports is padded with most significant zeros. -/
@[req "REQ-38212-7.3.1.1.2-159" "REQ-38212-7.3.1.1.3-127"]
def portsField (c : Config) (f : Bool) (configured : List Nat) (value : List Bool) :
    Option (List Bool) :=
  (portsBits c f configured).map (padMsb · value)

/-- The same width for the second field, from the second SRS resource set. -/
@[req "REQ-38212-7.3.1.1.2-186" "REQ-38212-7.3.1.1.3-146"]
def secondPortsBits (c : Config) (f : Bool) (secondSet : List Nat) : Option Nat :=
  secondBits c f true (maxPorts secondSet)

@[req "REQ-38212-7.3.1.1.2-187" "REQ-38212-7.3.1.1.3-147"]
def secondPortsField (c : Config) (f : Bool) (secondSet : List Nat) (value : List Bool) :
    Option (List Bool) :=
  (secondPortsBits c f secondSet).map (padMsb · value)

/-- With the transform precoder indicator field, the width is the larger one of the two
transform precoder cases; otherwise it is the width of the configured case. -/
def tpWidth (bits : Config → Option Nat) (c : Config) (indicator : Bool) : Option Nat :=
  if indicator then
    (bits { c with tp := true }).bind fun a =>
      (bits { c with tp := false }).map fun b => max a b
  else bits c

/-- A value in the common width: the case with the smaller width gets most significant
zeros. -/
def tpField (bits : Config → Option Nat) (c : Config) (value : List Bool) :
    Option (List Bool) :=
  (tpWidth bits c true).map (padMsb · value)

/-- The field of either transform precoder case then has the common width. -/
theorem tpField_length (bits : Config → Option Nat) (c : Config) (t : Bool)
    (value : List Bool) (w : Nat) (hw : bits { c with tp := t } = some w)
    (hv : value.length = w) (field : List Bool) (h : tpField bits c value = some field) :
    tpWidth bits c true = some field.length := by
  simp only [tpField, tpWidth, ite_true, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at h ⊢
  obtain ⟨m, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := h
  have hle : value.length ≤ max a b := by
    cases t
    · rw [hw] at hb
      injection hb
      omega
    · rw [hw] at ha
      injection ha
      omega
  exact ⟨a, ha, b, hb, (padMsb_length _ _ hle).symm⟩

@[req "REQ-38212-7.3.1.1.2-161" "REQ-38212-7.3.1.1.3-128"]
def firstTpField (c : Config) (f : Bool) (ports : Nat) (value : List Bool) :
    Option (List Bool) :=
  tpField (firstBits · f ports) c value

@[req "REQ-38212-7.3.1.1.2-188" "REQ-38212-7.3.1.1.3-148"]
def secondTpField (c : Config) (f : Bool) (ports : Nat) (value : List Bool) :
    Option (List Bool) :=
  tpField (secondBits · f true ports) c value

/-! ## `fullpowerMode2` with fewer indicated ports -/

/-- The table that reads the first field when the SRS resource indicator selects a resource
with `indicated` ports out of the `configured` ones. -/
def valueTable (c : Config) (f : Bool) (configured : List Nat) (indicated : Nat) :
    Option (PmiTable × Nat) :=
  let p := c.params f
  if c.fp == .mode2 && !f && 4 < p.maxRank && configured.contains 8 && indicated == 4 then
    some (pmi2, col3 p.subset)
  else if c.fp == .mode2 && 2 < p.maxRank &&
      (configured.contains 4 || !f && configured.contains 8) && indicated == 2 then
    (colFN p.subset).map (pmi4, ·)
  else firstTable c f indicated

/-- The same for the second field. -/
def secondValueTable (c : Config) (f : Bool) (configured : List Nat) (indicated : Nat) :
    Option (PmiTable × Nat) :=
  let p := c.params f
  if c.fp == .mode2 && 2 < p.maxRank && configured.contains 4 && indicated == 2 then
    (colFN p.subset).map (pmi4B, ·)
  else secondTable c f indicated

@[req "REQ-38212-7.3.1.1.2-156" "REQ-38212-7.3.1.1.3-125"]
theorem valueTable_two_ports (c : Config) (f : Bool) (configured : List Nat)
    (h : c.fp = .mode2) (hr : 2 < (c.params f).maxRank)
    (hc : 4 ∈ configured ∨ (f = false ∧ 8 ∈ configured)) :
    valueTable c f configured 2 = (colFN (c.params f).subset).map (pmi4, ·) := by
  have : (configured.contains 4 || !f && configured.contains 8) = true := by
    rcases hc with h4 | ⟨rfl, h8⟩ <;> simp [*]
  simp only [valueTable]
  rw [ite_eq_right (by simp), ite_eq_left (by rw [this]; simp [h, hr])]

@[req "REQ-38212-7.3.1.1.2-157"]
theorem valueTable_four_ports (c : Config) (configured : List Nat)
    (h : c.fp = .mode2) (hr : 4 < c.dci01.maxRank) (hc : 8 ∈ configured) :
    valueTable c false configured 4 = some (pmi2, col3 c.dci01.subset) := by
  simp [valueTable, Config.params, h, hr, hc]

@[req "REQ-38212-7.3.1.1.2-185" "REQ-38212-7.3.1.1.3-145"]
theorem secondValueTable_two_ports (c : Config) (f : Bool) (configured : List Nat)
    (h : c.fp = .mode2) (hr : 2 < (c.params f).maxRank) (hc : 4 ∈ configured) :
    secondValueTable c f configured 2 = (colFN (c.params f).subset).map (pmi4B, ·) := by
  simp [secondValueTable, h, hr, hc]

end FiveGLean.TS38212.PmiChoice
