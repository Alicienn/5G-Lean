/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.McsTables

/-!
# TS 38.214 clauses 5.1.3 and 6.1.4: MCS and transport block size

* Clauses 5.1.3.1 and 6.1.4.1: modulation order `Q_m` and target code rate `R`
  from the MCS index.
* Clauses 5.1.3.2 and 6.1.4.2: transport block size (TBS) determination,
  steps 1 to 4, including the `N_info` scaling for P-RNTI, RA-RNTI and
  MsgB-RNTI.

The spec states `N_info = N_RE · R · Q_m · v` with a real `R`. The model keeps
everything in natural numbers: `R = r2048 / 2048` and the scaling factor
`S = sNum / sDen`, so that `N_info = X / D` with `X = N_RE · r2048 · Q_m · v · sNum`
and `D = 2048 · sDen`. Floors and the `round` of step 4 are then exact integer
divisions. For `y ≥ 1`, `⌊log₂ y⌋ = log₂ ⌊y⌋`, which justifies taking
`Nat.log2` of the integer part.
-/

namespace FiveGLean.TS38214

/-- Result of an MCS table lookup. -/
inductive McsEntry where
  /-- Modulation order and target code rate times 2048. -/
  | rate (qm r2048 : Nat)
  /-- Reserved index: only the modulation order is defined (retransmission). -/
  | reserved (qm : Nat)
  deriving DecidableEq, Repr

/-- Looks an MCS index up in one of the tables of `McsTables`. `Q_m = 0`
(the symbol `q` of the transform precoding tables) is resolved by `q`. -/
def mcsLookup (tbl : List (Nat × Nat)) (q i : Nat) : Option McsEntry :=
  (tbl[i]?).map fun (qm, r) =>
    let qm' := if qm = 0 then q else qm
    if r = 0 then .reserved qm' else .rate qm' (if qm = 0 then r / q else r)

/-- The PDSCH MCS index tables of clause 5.1.3.1. -/
inductive PdschMcsTable where
  /-- Table 5.1.3.1-1 (64QAM). -/
  | qam64
  /-- Table 5.1.3.1-2 (256QAM). -/
  | qam256
  /-- Table 5.1.3.1-3 (64QAM low spectral efficiency). -/
  | qam64LowSE
  /-- Table 5.1.3.1-4 (1024QAM). -/
  | qam1024
  deriving DecidableEq, Repr

/-- Rows of a PDSCH MCS table. -/
def PdschMcsTable.rows : PdschMcsTable → List (Nat × Nat)
  | .qam64 => pdschMcs1
  | .qam256 => pdschMcs2
  | .qam64LowSE => pdschMcs3
  | .qam1024 => pdschMcs4

/-- Clause 5.1.3.1: `Q_m` and `R` for `I_MCS`. -/
@[req "REQ-38214-5.1.3.1-003" "REQ-38214-5.1.3.1-011" "REQ-38214-5.1.3.1-025"]
def pdschMcs (t : PdschMcsTable) (imcs : Nat) : Option McsEntry :=
  mcsLookup t.rows 2 imcs

/-- Clause 6.1.4.1, transform precoding enabled: table 6.1.4.1-1 (`tab2 = false`)
or 6.1.4.1-2 (`tab2 = true`); `q = 1` if `π/2-BPSK` is used, else `q = 2`. -/
def puschTpMcs (tab2 : Bool) (q imcs : Nat) : Option McsEntry :=
  mcsLookup (if tab2 then puschTpMcs2 else puschTpMcs1) q imcs

/-! ### Step 1: number of resource elements -/

/-- Subcarriers per resource block. -/
def nscRB : Nat := 12

/-- `N'_RE = N_sc^RB · N_symb^sh − N_DMRS^PRB − N_oh^PRB`: REs for data within one
PRB (natural subtraction: a negative count is not a valid allocation). -/
@[req "REQ-38214-5.1.3.2-008"]
def rePerPrb (nSymb nDmrs nOh : Nat) : Nat := nscRB * nSymb - nDmrs - nOh

/-- The overhead of a unicast PDSCH: `xOverhead` of `PDSCH-ServingCellConfig`, 0 when it is not
configured, and 0 for SI-RNTI, RA-RNTI, MSGB-RNTI and P-RNTI. -/
@[req "REQ-38214-5.1.3.2-009" "REQ-38214-5.1.3.2-010" "REQ-38214-5.1.3.2-011"]
def unicastOverhead (siRaMsgBOrPagingRnti : Bool) (xOverhead : Option Nat) : Nat :=
  if siRaMsgBOrPagingRnti then 0 else xOverhead.getD 0

example : unicastOverhead true (some 18) = 0 := by decide
example : unicastOverhead false (some 18) = 18 := by decide

/-- `N_RE = min(156, N'_RE) · n_PRB`; `nPrbOutside` is the number of allocated PRBs
outside the DL (UL) subbands in the SBFD cases, `0` otherwise. -/
@[req "REQ-38214-5.1.3.2-007" "REQ-38214-5.1.3.2-020" "REQ-38214-5.1.3.2-021"]
def nRe (nSymb nDmrs nOh nPrb nPrbOutside : Nat) : Nat :=
  min 156 (rePerPrb nSymb nDmrs nOh) * (nPrb - nPrbOutside)

/-- The overhead `N_oh^PRB` from `xOverhead` (`0` if not configured, values
6, 12 or 18); it is `0` for SI-RNTI, RA-RNTI, MsgB-RNTI and P-RNTI. -/
def overheadOf (xOverhead : Option Nat) (noOverheadRnti : Bool) : Nat :=
  if noOverheadRnti then 0 else xOverhead.getD 0

/-! ### Steps 2 to 4 -/

/-- Table 5.1.3.2-2: scaling factor `S = (num, den)` for the TB scaling field
(`P-RNTI`, `RA-RNTI`, `MsgB-RNTI`); codepoint `11` is reserved. -/
@[req "REQ-38214-5.1.3.2-090" "REQ-38214-5.1.3.2-091"]
def tbScaling : Nat → Option (Nat × Nat)
  | 0 => some (1, 1)
  | 1 => some (1, 2)
  | 2 => some (1, 4)
  | _ => none

/-- Ceiling division. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Table 5.1.3.2-1: the smallest entry not less than `n` (the largest entry,
3824, if there is none; this cannot happen for `n ≤ 3824`). -/
@[req "REQ-38214-5.1.3.2-030"]
def tbsLookup (n : Nat) : Nat := (tbsTable.find? (· ≥ n)).getD 3824

/-- Step 3 (`N_info ≤ 3824`): `n = max(3, ⌊log₂ N_info⌋ − 6)`,
`N_info' = max(24, 2ⁿ ⌊N_info / 2ⁿ⌋)`, then the table lookup. `ni = ⌊N_info⌋`. -/
@[req "REQ-38214-5.1.3.2-028" "REQ-38214-5.1.3.2-029"]
def tbsSmall (ni : Nat) : Nat :=
  let n := max 3 (Nat.log2 ni - 6)
  tbsLookup (max 24 (2 ^ n * (ni / 2 ^ n)))

/-- Step 4 quantised `N_info'` for `N_info > 3824`, with `N_info = x / d`:
`n = ⌊log₂(N_info − 24)⌋ − 5`, `N_info' = max(3840, 2ⁿ · round((N_info − 24)/2ⁿ))`
and ties round towards the next largest integer. -/
@[req "REQ-38214-5.1.3.2-064"]
def ninfoQuant (x d : Nat) : Nat :=
  let n := Nat.log2 (x / d - 24) - 5
  max 3840 (2 ^ n * ((2 * (x - 24 * d) + d * 2 ^ n) / (2 * d * 2 ^ n)))

/-- Number of code blocks `C` used in step 4: `⌈(N' + 24)/3816⌉` if `R ≤ 1/4`,
`⌈(N' + 24)/8424⌉` if `R > 1/4` and `N' > 8424`, and `1` otherwise. -/
def tbsBlocks (r2048 np : Nat) : Nat :=
  if r2048 ≤ 512 then cdiv (np + 24) 3816
  else if np > 8424 then cdiv (np + 24) 8424
  else 1

theorem tbsBlocks_pos (r np : Nat) : 0 < tbsBlocks r np := by
  unfold tbsBlocks cdiv
  split
  · apply Nat.div_pos <;> omega
  · split
    · apply Nat.div_pos <;> omega
    · omega

/-- Step 4 result: `TBS = 8·C·⌈(N' + 24)/(8·C)⌉ − 24`. -/
@[req "REQ-38214-5.1.3.2-063" "REQ-38214-5.1.3.2-065" "REQ-38214-5.1.3.2-066" "REQ-38214-5.1.3.2-068"]
def tbsLarge (r2048 np : Nat) : Nat :=
  let c := tbsBlocks r2048 np
  8 * c * cdiv (np + 24) (8 * c) - 24

/-- With `R > 1/4` and `N' > 8424`: `TBS = 8 C ⌈(N' + 24)/(8 C)⌉ − 24` with
`C = ⌈(N' + 24)/8424⌉`. -/
@[req "REQ-38214-5.1.3.2-069"]
theorem tbsLarge_8424 {r2048 np : Nat} (hr : 512 < r2048) (hn : 8424 < np) :
    tbsLarge r2048 np =
      8 * cdiv (np + 24) 8424 * cdiv (np + 24) (8 * cdiv (np + 24) 8424) - 24 := by
  have h : tbsBlocks r2048 np = cdiv (np + 24) 8424 := by
    unfold tbsBlocks
    rw [ite_eq_right (Nat.not_le.2 hr), ite_eq_left hn]
  simp only [tbsLarge, h]

/-- Parameters of the TBS determination of clauses 5.1.3.2 and 6.1.4.2. -/
structure TbsParams where
  /-- `N_RE`, see `nRe`. -/
  nre : Nat
  /-- Target code rate `R` times 2048. -/
  r2048 : Nat
  /-- Modulation order `Q_m`. -/
  qm : Nat
  /-- Number of layers `v`. -/
  layers : Nat
  /-- Scaling factor `S = sNum / sDen` of `N_info` (`1/1` unless P-RNTI,
  RA-RNTI or MsgB-RNTI). -/
  sNum : Nat := 1
  sDen : Nat := 1
  deriving Repr

/-- Numerator and denominator of `N_info = N_RE · R · Q_m · v · S`. -/
def ninfoFrac (p : TbsParams) : Nat × Nat :=
  (p.nre * p.r2048 * p.qm * p.layers * p.sNum, 2048 * p.sDen)

/-- Steps 2 to 4 of the TBS determination (clauses 5.1.3.2 and 6.1.4.2). -/
@[req "REQ-38214-5.1.3.2-022" "REQ-38214-5.1.3.2-023" "REQ-38214-5.1.3.2-024"
  "REQ-38214-5.1.3.2-026"]
def tbs (p : TbsParams) : Nat :=
  let (x, d) := ninfoFrac p
  if x ≤ 3824 * d then tbsSmall (x / d)
  else tbsLarge p.r2048 (ninfoQuant x d)

/-- Full downlink chain for a scheduled PDSCH: steps 1 to 4. -/
def tbsFromAllocation (nSymb nDmrs nOh nPrb nPrbOutside r2048 qm layers : Nat)
    (scale : Nat × Nat := (1, 1)) : Nat :=
  tbs { nre := nRe nSymb nDmrs nOh nPrb nPrbOutside, r2048, qm, layers,
        sNum := scale.1, sDen := scale.2 }

/-! ### Properties -/

theorem le_mul_cdiv (a b : Nat) (hb : 0 < b) : a ≤ b * cdiv a b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  generalize b * ((a + b - 1) / b) = m at h1 ⊢
  omega

/-- A small TBS is an entry of Table 5.1.3.2-1. -/
theorem tbsLookup_mem (n : Nat) : tbsLookup n ∈ tbsTable := by
  unfold tbsLookup
  cases h : tbsTable.find? (· ≥ n) with
  | some v => exact List.mem_of_find?_eq_some h
  | none => decide

/-- For `N_info ≤ 3824` the TBS is one of the 93 table entries. -/
theorem tbsSmall_mem (ni : Nat) : tbsSmall ni ∈ tbsTable := tbsLookup_mem _

/-- For `N_info > 3824` the TBS plus the 24 CRC bits is a multiple of 8, hence
a whole number of bytes. -/
theorem tbsLarge_add24_mod8 (r np : Nat) (_h : 0 < np) :
    (tbsLarge r np + 24) % 8 = 0 := by
  unfold tbsLarge
  simp only []
  have hc := tbsBlocks_pos r np
  have hle := le_mul_cdiv (np + 24) (8 * tbsBlocks r np) (by omega)
  rw [Nat.mul_assoc] at hle ⊢
  generalize tbsBlocks r np * cdiv (np + 24) (8 * tbsBlocks r np) = k at hle ⊢
  omega

/-- For `N_info > 3824` the TBS is at least the quantised `N_info'`. -/
theorem le_tbsLarge (r np : Nat) (h : 0 < np) : np ≤ tbsLarge r np := by
  unfold tbsLarge
  simp only []
  have hc := tbsBlocks_pos r np
  have hle := le_mul_cdiv (np + 24) (8 * tbsBlocks r np) (by omega)
  omega

/-- `N_RE` never exceeds `156 · n_PRB`. -/
theorem nRe_le (nSymb nDmrs nOh nPrb nOut : Nat) :
    nRe nSymb nDmrs nOh nPrb nOut ≤ 156 * nPrb := by
  unfold nRe
  exact Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.sub_le _ _)

end FiveGLean.TS38214
