/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Ofdm

/-!
# TS 36.211: CSI reference signals (clauses 6.10.5.2 and 6.10.5.3)

Configuration tables 6.10.5.2-1 and 6.10.5.2-2, resource elements with CDM2, CDM4 and CDM8, the
port sets whose elements the PDSCH leaves free, and the subframe configuration. The sequence
initialisation is in `TS36211.Scrambling`. Formulas of clause 6.10.5.2 are read from the equation
objects of the document, which the plain conversion does not render.
-/

namespace FiveGLean.TS36211.CsiRs

open FiveGLean.Spec

/-! ## Configurations -/

/-- A configuration: `k'`, `l'` and the slot parity `n_s' = n_s mod 2`. -/
structure Config where
  k : Nat
  l : Nat
  slot : Nat
  deriving DecidableEq, Repr

/-- Table 6.10.5.2-1, normal subframes, normal cyclic prefix: configurations 0 to 31. -/
def normalTable : List Config :=
  [⟨9,5,0⟩, ⟨11,2,1⟩, ⟨9,2,1⟩, ⟨7,2,1⟩, ⟨9,5,1⟩, ⟨8,5,0⟩, ⟨10,2,1⟩, ⟨8,2,1⟩, ⟨6,2,1⟩,
   ⟨8,5,1⟩, ⟨3,5,0⟩, ⟨2,5,0⟩, ⟨5,2,1⟩, ⟨4,2,1⟩, ⟨3,2,1⟩, ⟨2,2,1⟩, ⟨1,2,1⟩, ⟨0,2,1⟩,
   ⟨3,5,1⟩, ⟨2,5,1⟩, ⟨11,1,1⟩, ⟨9,1,1⟩, ⟨7,1,1⟩, ⟨10,1,1⟩, ⟨8,1,1⟩, ⟨6,1,1⟩, ⟨5,1,1⟩,
   ⟨4,1,1⟩, ⟨3,1,1⟩, ⟨2,1,1⟩, ⟨1,1,1⟩, ⟨0,1,1⟩]

/-- Table 6.10.5.2-2, normal subframes, extended cyclic prefix: configurations 0 to 27. -/
def extendedTable : List Config :=
  [⟨11,4,0⟩, ⟨9,4,0⟩, ⟨10,4,1⟩, ⟨9,4,1⟩, ⟨5,4,0⟩, ⟨3,4,0⟩, ⟨4,4,1⟩, ⟨3,4,1⟩, ⟨8,4,0⟩,
   ⟨6,4,0⟩, ⟨2,4,0⟩, ⟨0,4,0⟩, ⟨7,4,1⟩, ⟨6,4,1⟩, ⟨1,4,1⟩, ⟨0,4,1⟩, ⟨11,1,1⟩, ⟨10,1,1⟩,
   ⟨9,1,1⟩, ⟨5,1,1⟩, ⟨4,1,1⟩, ⟨3,1,1⟩, ⟨8,1,1⟩, ⟨7,1,1⟩, ⟨6,1,1⟩, ⟨2,1,1⟩, ⟨1,1,1⟩,
   ⟨0,1,1⟩]

/-- Table 6.10.5.2-1, special subframes, normal cyclic prefix. -/
def specialNormalTable : List (Nat × Config) :=
  [(0, ⟨9,5,0⟩), (1, ⟨11,5,0⟩), (2, ⟨9,2,1⟩), (3, ⟨7,5,0⟩), (5, ⟨8,5,0⟩), (6, ⟨10,5,0⟩),
   (7, ⟨8,2,1⟩), (8, ⟨6,5,0⟩), (10, ⟨3,5,0⟩), (11, ⟨2,5,0⟩), (12, ⟨5,5,0⟩), (13, ⟨4,5,0⟩),
   (14, ⟨3,2,1⟩), (15, ⟨2,2,1⟩), (16, ⟨1,5,0⟩), (17, ⟨0,5,0⟩)]

/-- Configurations of Table 6.10.5.2-2 available in special subframes (same elements as in normal
subframes). -/
def specialExtended : List Nat :=
  [0, 1, 4, 5, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Configurations available in normal subframes for 1 or 2, 4 and 8 ports. -/
def available : Ofdm.Cp → Nat → List Nat
  | .normal, 4 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 25]
  | .normal, 8 => [0, 1, 2, 3, 4, 20, 21, 22]
  | .normal, _ => List.range 32
  | .extended, 4 => [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21]
  | .extended, 8 => [0, 1, 2, 3, 16, 17, 18]
  | .extended, _ => List.range 28

/-! ## Resource elements with CDM2 -/

/-- Frequency offset subtracted for port `15 + q`, `q < 8`, with CDM2. -/
def cdm2Offset (cp : Ofdm.Cp) (q : Nat) : Nat :=
  match cp with
  | .normal => [0, 0, 6, 6, 1, 1, 7, 7].getD q 0
  | .extended => [0, 0, 3, 3, 6, 6, 9, 9].getD q 0

/-- Configurations 20 to 31 with the normal cyclic prefix take every other symbol. -/
def symbolStep (cp : Ofdm.Cp) (c : Nat) : Nat := if cp = .normal ∧ 20 ≤ c then 2 else 1

/-- The elements `(k mod 12, l)` of a resource block used by port `15 + q` in configuration `c`
of slot parity of the configuration: `k = k' - offset + 12 m`, `l = l' + l''` (or `l' + 2 l''`),
`l'' = 0, 1`. -/
@[req "REQ-36211-6.10.5.2-001"]
def cdm2Elements (cp : Ofdm.Cp) (table : List Config) (c q : Nat) : List (Nat × Nat) :=
  match table[c]? with
  | none => []
  | some cfg =>
    [0, 1].map fun l'' => ((cfg.k + 12 - cdm2Offset cp q) % 12, cfg.l + symbolStep cp c * l'')

/-- The weight `w_{l''}`: 1 for ports 15, 17, 19, 21 and `(-1)^{l''}` for 16, 18, 20, 22. -/
def cdm2Weight (q l'' : Nat) : Int := if q % 2 = 1 ∧ l'' = 1 then -1 else 1

/-- The two ports that share elements have orthogonal weights. -/
theorem cdm2_orthogonal (j : Nat) :
    cdm2Weight (2 * j) 0 * cdm2Weight (2 * j + 1) 0 +
      cdm2Weight (2 * j) 1 * cdm2Weight (2 * j + 1) 1 = 0 := by
  have h0 : (2 * j) % 2 = 0 := by omega
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  simp [cdm2Weight, h0, h1]

private def tableOf (cp : Ofdm.Cp) : List Config :=
  match cp with
  | .normal => normalTable
  | .extended => extendedTable

private def all (cp : Ofdm.Cp) (ports c : Nat) : List (Nat × Nat) :=
  (List.range ports).flatMap fun q => cdm2Elements cp (tableOf cp) c q

private def disjointConfigs (cp : Ofdm.Cp) (ports : Nat) (cs : List Nat) : Bool :=
  cs.all fun a => cs.all fun b =>
    a == b || ((tableOf cp)[a]?.map (·.slot)) != ((tableOf cp)[b]?.map (·.slot)) ||
      (all cp ports a).all fun e => !(all cp ports b).contains e

/-- Two different configurations of the same family never share a resource element: the families
are configurations 0 to 19 and 20 to 31 with the normal cyclic prefix, 0 to 15 and 16 to 27 with
the extended one, for each number of ports. -/
theorem configs_disjoint :
    (∀ ports ∈ [2, 4, 8], disjointConfigs .normal ports
        ((available .normal ports).filter (· < 20)) = true) ∧
      (∀ ports ∈ [2, 4, 8], disjointConfigs .normal ports
        ((available .normal ports).filter (20 ≤ ·)) = true) ∧
      (∀ ports ∈ [2, 4, 8], disjointConfigs .extended ports
        ((available .extended ports).filter (· < 16)) = true) ∧
      (∀ ports ∈ [2, 4, 8], disjointConfigs .extended ports
        ((available .extended ports).filter (16 ≤ ·)) = true) := by
  decide +kernel

/-- Configurations 0 to 19 of the normal cyclic prefix avoid the symbols of the cell-specific
reference signals, and the elements of the UE-specific reference signals of ports 7 to 14 of
normal subframes (symbols 5 and 6, subcarriers 0, 1, 5, 6, 10, 11). -/
theorem no_crs_no_dmrs :
    ∀ ports ∈ [2, 4, 8], ∀ c ∈ (available .normal ports).filter (· < 20),
      ∀ e ∈ all .normal ports c,
        e.2 ∉ [0, 1, 4] ∧ ¬(e.2 ∈ [5, 6] ∧ e.1 ∈ [0, 1, 5, 6, 10, 11]) := by
  decide +kernel

/-! ## CDM4 and CDM8 -/

/-- Table 6.10.5.2-0: the CDM4 weights of the four code groups. -/
def cdm4Weights : List (List Int) := [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]

/-- Tables 6.10.5.2-0A and 6.10.5.2-0B: the CDM8 weights of the eight code groups. -/
def cdm8Weights : List (List Int) :=
  [[1, 1, 1, 1, 1, 1, 1, 1], [1, -1, 1, -1, 1, -1, 1, -1], [1, 1, -1, -1, 1, 1, -1, -1],
   [1, -1, -1, 1, 1, -1, -1, 1], [1, 1, 1, 1, -1, -1, -1, -1], [1, -1, 1, -1, -1, 1, -1, 1],
   [1, 1, -1, -1, -1, -1, 1, 1], [1, -1, -1, 1, -1, 1, 1, -1]]

private def dot (a b : List Int) : Int := (List.zipWith (· * ·) a b).sum

/-- The CDM4 and CDM8 weights are orthogonal. -/
theorem weights_orthogonal :
    (∀ i < 4, ∀ j < 4, dot (cdm4Weights.getD i []) (cdm4Weights.getD j []) =
      if i = j then 4 else 0) ∧
      (∀ i < 8, ∀ j < 8, dot (cdm8Weights.getD i []) (cdm8Weights.getD j []) =
        if i = j then 8 else 0) := by
  decide +kernel

/-- CDM4 offset of port `15 + q` of a configuration with `n` ports (4 or 8) and `k'' = 0, 1`:
`k''` for ports 15, 16, 19, 20 and `k'' + 6` for 17, 18, 21, 22 with 8 ports, `6 k''` with 4. -/
def cdm4Offset (n q k'' : Nat) : Nat :=
  if n = 8 then (if q % 4 < 2 then k'' else k'' + 6) else 6 * k''

/-- The elements of port `15 + q` with CDM4, indexed by `i = 2 k'' + l''`. -/
def cdm4Elements (cfg : Config) (step n q : Nat) : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)].map fun (k'', l'') =>
    ((cfg.k + 12 - cdm4Offset n q k'') % 12, cfg.l + step * l'')

/-- Each port uses four different elements per resource block with CDM4, on every
configuration. -/
theorem cdm4_elements_distinct :
    ∀ n ∈ [4, 8], ∀ c ∈ available .normal n, ∀ q < n,
      ∀ cfg, normalTable[c]? = some cfg → (cdm4Elements cfg (symbolStep .normal c) n q).Nodup := by
  decide +kernel

/-! ## Port sets whose elements the PDSCH leaves free -/

/-- With CDM2: the pairs of ports. -/
def cdm2Sets (ports : Nat) : List (List Nat) :=
  if ports = 1 then [[15]] else (List.range (ports / 2)).map fun i => [15 + 2 * i, 16 + 2 * i]

/-- With CDM4, for 12 to 32 ports. -/
def cdm4Sets : Nat → List (List Nat)
  | 12 => [[15,16,17,18], [19,20,21,22], [23,24,25,26]]
  | 16 => [[15,16,19,20], [17,18,21,22], [23,24,27,28], [25,26,29,30]]
  | 20 => [[15,16,17,18], [19,20,21,22], [23,24,25,26], [27,28,29,30], [31,32,33,34]]
  | 24 => [[15,16,19,20], [17,18,21,22], [23,24,27,28], [25,26,29,30], [31,32,35,36],
      [33,34,37,38]]
  | 28 => [[15,16,17,18], [19,20,21,22], [23,24,25,26], [27,28,29,30], [31,32,33,34],
      [35,36,37,38], [39,40,41,42]]
  | 32 => [[15,16,19,20], [17,18,21,22], [23,24,27,28], [25,26,29,30], [31,32,35,36],
      [33,34,37,38], [39,40,43,44], [41,42,45,46]]
  | _ => []

/-- With CDM8, for 24 and 32 ports. -/
def cdm8Sets : Nat → List (List Nat)
  | 24 => [[15,16,19,20,23,24,27,28], [17,18,21,22,31,32,35,36], [25,26,29,30,33,34,37,38]]
  | 32 => [[15,16,23,24,31,32,39,40], [17,18,25,26,33,34,41,42], [19,20,27,28,35,36,43,44],
      [21,22,29,30,37,38,45,46]]
  | _ => []

/-- Each family of port sets contains every CSI port of its size exactly once. -/
theorem port_sets_partition :
    (∀ n ∈ [2, 4, 8, 12, 16, 20, 24, 28, 32], (cdm2Sets n).flatten.Perm (List.range' 15 n)) ∧
      (∀ n ∈ [12, 16, 20, 24, 28, 32], (cdm4Sets n).flatten.Perm (List.range' 15 n)) ∧
      (∀ n ∈ [24, 32], (cdm8Sets n).flatten.Perm (List.range' 15 n)) := by
  decide +kernel

/-- Whether the PDSCH must leave the elements of port set `s` free in the slot. -/
@[req "REQ-36211-6.10.5.2-010" "REQ-36211-6.10.5.2-011" "REQ-36211-6.10.5.2-012"]
def pdschLeaves (cdm ports : Nat) (s : List Nat) : Bool :=
  (match cdm with | 2 => cdm2Sets ports | 4 => cdm4Sets ports | _ => cdm8Sets ports).contains s

/-! ## Assumptions of the UE -/

/-- The kinds of CSI-RS configuration a UE can have. -/
inductive Kind
  /-- For CSI reporting, with non-zero power. -/
  | nzpReporting
  /-- With zero power. -/
  | zeroPower
  /-- Part of the discovery signals, with non-zero power. -/
  | discovery
  deriving DecidableEq, Repr

/-- Whether the UE assumes power on a configuration; the non-zero-power ones are given by higher
layers. -/
@[req "REQ-36211-6.10.5.2-002" "REQ-36211-6.10.5.2-003" "REQ-36211-6.10.5.2-004"
  "REQ-36211-6.10.5.2-005"]
def assumedPower : Kind → Bool
  | .zeroPower => false
  | _ => true

/-- The configurations of a 16-bit zero-power bitmap: the most significant bit is the lowest
configuration index of the four-port column. -/
@[req "REQ-36211-6.10.5.2-006"]
def bitmapConfigs (cp : Ofdm.Cp) (bitmap : Nat) : List Nat :=
  ((available cp 4).zipIdx.filter fun p => bitmap.testBit (15 - p.2)).map (·.1)

/-- The four-port column has 16 configurations with the normal cyclic prefix, one per bit, and 14
with the extended one. -/
theorem bitmap_width : (available .normal 4).length = 16 ∧ (available .extended 4).length = 14 := by
  decide

/-- Elements assumed with zero power: those of the configurations of the bitmap, except the
elements of non-zero-power CSI reference signals. -/
@[req "REQ-36211-6.10.5.2-007"]
def zeroPowerElements (cp : Ofdm.Cp) (bitmap : Nat) (nzp : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) :=
  ((bitmapConfigs cp bitmap).flatMap fun c =>
    match (tableOf cp)[c]? with
    | none => []
    | some cfg => (all cp 4 c).map fun e => (cfg.slot, e.1, e.2)).filter fun e => !nzp.contains e

theorem zeroPower_not_nzp (cp : Ofdm.Cp) (bitmap : Nat) (nzp : List (Nat × Nat × Nat)) :
    ∀ e ∈ zeroPowerElements cp bitmap nzp, e ∉ nzp := by
  intro e he
  have := (List.mem_filter.mp he).2
  simpa using this

/-- The subframes where the UE assumes no CSI reference signals. -/
structure SubframeInfo where
  /-- A DwPTS of a special subframe configuration without CSI-RS. -/
  dwPtsWithout : Bool := false
  /-- PDSCH starts in the second slot or ends before the end of the subframe (type 3), or the
  subframe is empty. -/
  partialOrEmpty : Bool := false
  /-- Collides with SystemInformationBlockType1. -/
  sib1 : Bool := false
  /-- Configured for paging in the primary cell. -/
  paging : Bool := false
  deriving Repr, Inhabited

@[req "REQ-36211-6.10.5.2-008"]
def transmitted (s : SubframeInfo) : Bool :=
  !(s.dwPtsWithout || s.partialOrEmpty || s.sib1 || s.paging)

/-- If any element of a configuration collides with synchronization signals or the core PBCH, the
whole configuration is absent in the subframe. -/
@[req "REQ-36211-6.10.5.2-009"]
def configTransmitted {α : Type} (elements : List α) (syncOrPbch : α → Bool) : Bool :=
  !elements.any syncOrPbch

theorem configTransmitted_none {α : Type} (elements : List α) (syncOrPbch : α → Bool)
    (h : configTransmitted elements syncOrPbch = true) : ∀ e ∈ elements, syncOrPbch e = false := by
  intro e he
  simp only [configTransmitted, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at h
  exact h e he

/-! ## Subframe configuration -/

/-- The subframe configuration indices of the non-zero-power and zero-power CSI reference signals
are configured separately. -/
@[req "REQ-36211-6.10.5.3-001"]
structure SubframeConfig where
  nzpIndex : Nat
  zpIndex : Nat
  deriving Repr, Inhabited

/-- Table 6.10.5.3-1: period and offset of `I_CSI-RS`; indices above 154 are not in the table. -/
def period (i : Nat) : Option (Nat × Nat) :=
  if i < 5 then some (5, i)
  else if i < 15 then some (10, i - 5)
  else if i < 35 then some (20, i - 15)
  else if i < 75 then some (40, i - 35)
  else if i < 155 then some (80, i - 75)
  else none

theorem period_offset_lt (i t d : Nat) (h : period i = some (t, d)) : d < t := by
  unfold period at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals omega

/-- `(10 n_f + floor(n_s / 2) - Delta) mod T = 0`, for configurations that are not aperiodic. -/
@[req "REQ-36211-6.10.5.3-002"]
def inSubframe (t d nf ns : Nat) : Bool := (10 * nf + ns / 2 + t - d) % t == 0

end FiveGLean.TS36211.CsiRs
