/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiCommon
import FiveGLean.TS38214.CsiTypeI

/-!
# TS 38.214 clauses 5.2.2.2.3 and 5.2.2.2.5: Type II and enhanced Type II codebooks

Computable index structure of the Type II and the Release 16 enhanced Type II
codebooks (not the complex precoding matrices):

* the combinatorial coefficients `C(x, y)` (Tables 5.2.2.2.3-1 and 5.2.2.2.5-4)
  and the bijection between the beam selection index (`i₁,₂`, `i₁,₆,l`) and
  the increasing list of selected indices (the "largest `x*`" algorithm),
* parameters (`L`, `N_PSK`, `K⁽²⁾`, `paramCombination-r16`, `p_υ`, `β`, `R`,
  `N₃`, `M_υ`, `K₀`) and their constraints,
* the amplitude mapping tables, and the size in bits of the PMI fields.

As for the Type I codebooks the converted text of TS 38.214 lacks the
equations (AMB-3801); ranges come from the published specification.
-/

namespace FiveGLean.TS38214.Csi

/-! ### Combinatorial coefficients -/

/-- A row of Pascal's triangle. -/
def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => let r := pascalRow n; List.zipWith (· + ·) (0 :: r) (r ++ [0])

/-- `C(x, y) = x! / (y! (x-y)!)` for `x ≥ y`, else `0`. -/
def comb (x y : Nat) : Nat := (pascalRow x).getD y 0

/-- Table 5.2.2.2.3-1: rows `x = 0..15`, columns `y = 1..4`. -/
@[req "REQ-38214-5.2.2.2.3-016"]
def combTable1 : List (List Nat) :=
  [[0, 0, 0, 0],
   [1, 0, 0, 0],
   [2, 1, 0, 0],
   [3, 3, 1, 0],
   [4, 6, 4, 1],
   [5, 10, 10, 5],
   [6, 15, 20, 15],
   [7, 21, 35, 35],
   [8, 28, 56, 70],
   [9, 36, 84, 126],
   [10, 45, 120, 210],
   [11, 55, 165, 330],
   [12, 66, 220, 495],
   [13, 78, 286, 715],
   [14, 91, 364, 1001],
   [15, 105, 455, 1365]]

/-- Table 5.2.2.2.5-4: rows `x = 0..17`, columns `y = 1..9`. -/
@[req "REQ-38214-5.2.2.2.5-224" "REQ-38214-5.2.2.2.5-238"]
def combTable4 : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 1, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 1, 0, 0, 0, 0, 0, 0],
   [4, 6, 4, 1, 0, 0, 0, 0, 0],
   [5, 10, 10, 5, 1, 0, 0, 0, 0],
   [6, 15, 20, 15, 6, 1, 0, 0, 0],
   [7, 21, 35, 35, 21, 7, 1, 0, 0],
   [8, 28, 56, 70, 56, 28, 8, 1, 0],
   [9, 36, 84, 126, 126, 84, 36, 9, 1],
   [10, 45, 120, 210, 252, 210, 120, 45, 10],
   [11, 55, 165, 330, 462, 462, 330, 165, 55],
   [12, 66, 220, 495, 792, 924, 792, 495, 220],
   [13, 78, 286, 715, 1287, 1716, 1716, 1287, 715],
   [14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002],
   [15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005],
   [16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440],
   [17, 136, 680, 2380, 6188, 12376, 19448, 24310, 24310]]

/-- A table lookup `C(x, y)` (columns start at `y = 1`). -/
def tableC (t : List (List Nat)) (x y : Nat) : Nat := (t.getD x []).getD (y - 1) 0

/-- Table 5.2.2.2.3-1 is `C(x, y)`. -/
theorem combTable1_eq : (List.range 16).all (fun x => (List.range 4).all fun j =>
    tableC combTable1 x (j + 1) == comb x (j + 1)) = true := by decide

/-- Table 5.2.2.2.5-4 is `C(x, y)`. -/
theorem combTable4_eq : (List.range 18).all (fun x => (List.range 9).all fun j =>
    tableC combTable4 x (j + 1) == comb x (j + 1)) = true := by decide

/-! ### Beam selection index -/

/-- Largest `x ∈ {lo,…,hi}` with `C(x, y) ≤ r` (`lo` if none). -/
def largestX (lo hi y r : Nat) : Nat :=
  ((List.range' lo (hi + 1 - lo)).filter fun x => comb x y ≤ r).getLast?.getD lo

/-- The algorithm of clause 5.2.2.2.3: the `L` increasing indices
`n⁽ⁱ⁾ ∈ {0,…,N-1}` selected by the index `idx ∈ {0,…,C(N,L)-1}`. -/
@[req "REQ-38214-5.2.2.2.3-019" "REQ-38214-5.2.2.2.3-020" "REQ-38214-5.2.2.2.3-073" "REQ-38214-5.2.2.2.3-074"]
def combDecode (N L idx : Nat) : List Nat :=
  ((List.range L).foldl (fun (acc : List Nat × Nat) i =>
      let x := largestX (L - 1 - i) (N - 1 - i) (L - i) (idx - acc.2)
      (acc.1 ++ [N - 1 - x], acc.2 + comb x (L - i))) ([], 0)).1

/-- `i₁,₂ = Σᵢ C(N-1-n⁽ⁱ⁾, L-i)` for increasing `n⁽⁰⁾ < … < n⁽ᴸ⁻¹⁾`. -/
@[req "REQ-38214-5.2.2.2.3-023"]
def combEncode (N L : Nat) (ns : List Nat) : Nat :=
  (((List.range L).zip ns).map fun (i, n) => comb (N - 1 - n) (L - i)).sum

/-- Strictly increasing list of elements below `N`. -/
def incrBelow (N : Nat) : List Nat → Bool
  | [] => true
  | [a] => decide (a < N)
  | a :: b :: rest => decide (a < b) && incrBelow N (b :: rest)

/-- Check: decoding gives `L` increasing indices below `N`, and encoding inverts
decoding, for every index. -/
def roundtripOk (N L : Nat) : Bool :=
  (List.range (comb N L)).all fun idx =>
    let ns := combDecode N L idx
    ns.length == L && incrBelow N ns && combEncode N L ns == idx

/-- The beam selection index algorithm is a bijection between `{0,…,C(N,L)-1}`
and increasing `L`-subsets of `{0,…,N-1}`, for every `N = N₁N₂` of Table
5.2.2.2.1-2 and `L ∈ {2,3,4}` (all Type II and eType II configurations). -/
theorem combDecode_encode_typeII :
    [2, 4, 6, 8, 12, 16].all (fun N => [2, 3, 4].all fun L => L ≤ N → roundtripOk N L) = true := by
  decide +kernel

-- the same for the selection of `n₃` (N₃ - 1 ≤ 18, M - 1 ≤ 8, clause 5.2.2.2.5)
#guard (List.range 19).all fun N => (List.range 9).all fun L => L ≤ N → roundtripOk N L

/-- Number of values of `i₁,₂` and whether it is reported (clause 5.2.2.2.3):
not reported for `(N₁,N₂) = (2,1)`, and for `(4,1)` or `(2,2)` with `L = 4`,
where `C(N₁N₂, L) = 1`. -/
def i12Count (p : Panel) (L : Nat) : Nat := comb (p.n1 * p.n2) L

theorem i12_not_reported : i12Count ⟨2, 1, 4, 1⟩ 2 = 1 ∧ i12Count ⟨4, 1, 4, 1⟩ 4 = 1 ∧
    i12Count ⟨2, 2, 4, 4⟩ 4 = 1 := by decide

/-! ### Type II -/

/-- Higher layer parameters of `codebookType = 'typeII'`. -/
@[req "REQ-38214-5.2.2.2.3-007"]
structure TypeIIParams where
  panel : Panel
  /-- `numberOfBeams`. -/
  L : Nat
  /-- `phaseAlphabetSize`. -/
  nPsk : Nat
  /-- `subbandAmplitude`. -/
  subbandAmp : Bool
  deriving DecidableEq, Repr

/-- `(N₁, N₂)` configured by `n1-n2-codebookSubsetRestriction` is one of the
supported configurations of Table 5.2.2.2.1-2. -/
@[req "REQ-38214-5.2.2.2.3-002" "REQ-38214-5.2.2.2.3-003"]
def TypeIIParams.panelValid (t : TypeIIParams) : Bool := typeIConfigs.contains t.panel

/-- `numberOfBeams`: `L = 2` for 4 ports, `L ∈ {2,3,4}` otherwise, and
`L ≤ N₁N₂`. -/
@[req "REQ-38214-5.2.2.2.3-005"]
def TypeIIParams.beamsValid (t : TypeIIParams) : Bool :=
  (if t.panel.ports = 4 then t.L = 2 else 2 ≤ t.L && t.L ≤ 4) &&
  t.L ≤ t.panel.n1 * t.panel.n2

/-- `phaseAlphabetSize`: `N_PSK ∈ {4,8}`. -/
@[req "REQ-38214-5.2.2.2.3-006"]
def TypeIIParams.pskValid (t : TypeIIParams) : Bool := t.nPsk = 4 || t.nPsk = 8

/-- Validity of the Type II parameters. -/
def TypeIIParams.valid (t : TypeIIParams) : Bool :=
  t.panelValid && t.beamsValid && t.pskValid

/-- Type II reports at most 2 layers. -/
def typeIIMaxRank : Nat := 2

/-- Length of `typeII-RI-Restriction`. -/
@[req "REQ-38214-5.2.2.2.3-061"]
def typeIIRiRestrictionBits : Nat := 2

/-- Table 5.2.2.2.3-4: `K⁽²⁾` for `subbandAmplitude = true`. -/
@[req "REQ-38214-5.2.2.2.3-049"]
def typeIIK2 (L : Nat) : Option Nat :=
  if L = 2 || L = 3 then some 4 else if L = 4 then some 6 else none

/-- Table 5.2.2.2.3-2, rows `k⁽¹⁾ ∈ {0,…,3}`. -/
def typeIIAmp1SqLow (k : Nat) : Option (Nat × Nat) :=
  if k = 0 then some (0, 1) else if k ≤ 3 then some (1, 2 ^ (7 - k)) else none

/-- Table 5.2.2.2.3-2, rows `k⁽¹⁾ ∈ {4,…,7}`. -/
def typeIIAmp1SqHigh (k : Nat) : Option (Nat × Nat) :=
  if 4 ≤ k && k ≤ 7 then some (1, 2 ^ (7 - k)) else none

/-- Table 5.2.2.2.3-2: squared amplitude `(p⁽¹⁾)²` as `(numerator, denominator)`
for the wideband amplitude indicator `k⁽¹⁾ ∈ {0,…,7}`: `0`, then `2^(k-7)`. -/
def typeIIAmp1Sq (k : Nat) : Option (Nat × Nat) :=
  (typeIIAmp1SqLow k).or (typeIIAmp1SqHigh k)

/-- Table 5.2.2.2.3-3: squared amplitude `(p⁽²⁾)²` for `k⁽²⁾ ∈ {0,1}`. -/
def typeIIAmp2Sq (k : Nat) : Option (Nat × Nat) :=
  if k = 0 then some (1, 2) else if k = 1 then some (1, 1) else none

/-- Number of `k⁽¹⁾` that are positive (`M_l`). -/
@[req "REQ-38214-5.2.2.2.3-042"]
def numNonzero (ks : List Nat) : Nat := (ks.filter (0 < ·)).length

/-- Wideband PMI bits `i₁` of Type II for `υ` layers: `q₁`, `q₂`, `i₁,₂`, the
strongest coefficient `i₁,₃,l` (`2L` values) and the `2L-1` wideband amplitudes
`i₁,₄,l` (3 bits each; the strongest is not reported). -/
def typeIIWidebandBits (t : TypeIIParams) (v : Nat) : Nat :=
  ceilLog2 t.panel.o1 + ceilLog2 t.panel.o2 + ceilLog2 (i12Count t.panel t.L) +
  v * (ceilLog2 (2 * t.L) + (2 * t.L - 1) * 3)

/-- `subbandAmplitude = false`: one `log₂ N_PSK`-bit phase per non-zero
coefficient other than the strongest. -/
def typeIILayerSubbandBitsNoAmp (t : TypeIIParams) (M : Nat) : Nat :=
  (M - 1) * ceilLog2 t.nPsk

/-- `subbandAmplitude = true`: the `min(M, K⁽²⁾) - 1` strongest coefficients
(excluding the strongest one) carry a 1-bit amplitude and an `N_PSK` phase. -/
def typeIIStrongBits (t : TypeIIParams) (M : Nat) : Nat :=
  (min M ((typeIIK2 t.L).getD 0) - 1) * (1 + ceilLog2 t.nPsk)

/-- `subbandAmplitude = true`: the remaining `M - min(M, K⁽²⁾)` non-zero
coefficients (the weakest ones) carry a QPSK phase (2 bits). -/
def typeIIWeakBits (t : TypeIIParams) (M : Nat) : Nat :=
  (M - min M ((typeIIK2 t.L).getD 0)) * 2

/-- `subbandAmplitude = true` case of the subband bits. -/
def typeIILayerSubbandBitsAmp (t : TypeIIParams) (M : Nat) : Nat :=
  typeIIStrongBits t M + typeIIWeakBits t M

/-- Subband PMI bits `i₂` of one layer, given the number `M` of non-zero wideband
amplitudes (including the strongest coefficient). With
`subbandAmplitude = false`: one `log₂ N_PSK`-bit phase per non-zero coefficient
other than the strongest. With `true`: the `min(M, K⁽²⁾) - 1` strongest
coefficients carry a 1-bit amplitude and an `N_PSK` phase, the remaining
`M - min(M, K⁽²⁾)` non-zero ones a QPSK phase (2 bits). -/
def typeIILayerSubbandBits (t : TypeIIParams) (M : Nat) : Nat :=
  if t.subbandAmp then typeIILayerSubbandBitsAmp t M else typeIILayerSubbandBitsNoAmp t M

/-- Without subband amplitude the subband bits grow with `M`; the bound
`(2L-1)·log₂ N_PSK` holds for `M ≤ 2L`. -/
theorem typeIILayerSubbandBits_le (t : TypeIIParams) (M : Nat) (hM : M ≤ 2 * t.L)
    (hs : t.subbandAmp = false) :
    typeIILayerSubbandBits t M ≤ (2 * t.L - 1) * ceilLog2 t.nPsk := by
  simp only [typeIILayerSubbandBits, typeIILayerSubbandBitsNoAmp, hs]
  simp
  exact Nat.mul_le_mul_right _ (by omega)

/-! ### Enhanced Type II (Release 16) -/

/-- `⌈a / b⌉`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

theorem ceilDiv_ge (a b : Nat) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

theorem ceilDiv_lt (a b : Nat) (hb : 0 < b) : b * ceilDiv a b < a + b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  omega

/-- A row of Table 5.2.2.2.5-1: `L`, `p_υ` for `υ ∈ {1,2}` and for `υ ∈ {3,4}`
(`none` = `-`, no rank above 2), and `β`, as fractions `(num, den)`. -/
structure EParams where
  L : Nat
  p12 : Nat × Nat
  p34 : Option (Nat × Nat)
  beta : Nat × Nat
  deriving DecidableEq, Repr

/-- Table 5.2.2.2.5-1, rows `paramCombination-r16 ∈ {1,…,4}`. -/
@[req "REQ-38214-5.2.2.2.5-005"]
def paramCombR16Low : Nat → Option EParams
  | 1 => some ⟨2, (1, 4), some (1, 8), (1, 4)⟩
  | 2 => some ⟨2, (1, 4), some (1, 8), (1, 2)⟩
  | 3 => some ⟨4, (1, 4), some (1, 8), (1, 4)⟩
  | 4 => some ⟨4, (1, 4), some (1, 8), (1, 2)⟩
  | _ => none

/-- Table 5.2.2.2.5-1, rows `paramCombination-r16 ∈ {5,…,8}`. -/
@[req "REQ-38214-5.2.2.2.5-005"]
def paramCombR16High : Nat → Option EParams
  | 5 => some ⟨4, (1, 4), some (1, 4), (3, 4)⟩
  | 6 => some ⟨4, (1, 2), some (1, 4), (1, 2)⟩
  | 7 => some ⟨6, (1, 4), none, (1, 2)⟩
  | 8 => some ⟨6, (1, 4), none, (3, 4)⟩
  | _ => none

/-- Table 5.2.2.2.5-1 (`paramCombination-r16 ∈ {1,…,8}`). -/
@[req "REQ-38214-5.2.2.2.5-005"]
def paramCombR16 (k : Nat) : Option EParams := (paramCombR16Low k).or (paramCombR16High k)

/-- Not 3 to 8 with 4 ports, and not 7 or 8 with fewer than 32 ports. -/
@[req "REQ-38214-5.2.2.2.5-007" "REQ-38214-5.2.2.2.5-008"]
def paramCombPortsOk (ports k : Nat) : Bool :=
  !(ports = 4 && 3 ≤ k) && !((k = 7 || k = 8) && ports < 32)

/-- Not 7 or 8 when a rank above 2 is allowed by `typeII-RI-Restriction-r16`, and
not 7 or 8 when `R = 2`. -/
@[req "REQ-38214-5.2.2.2.5-009" "REQ-38214-5.2.2.2.5-010"]
def paramCombRankOk (k R : Nat) (rankAbove2Allowed : Bool) : Bool :=
  !((k = 7 || k = 8) && (rankAbove2Allowed || R = 2))

/-- `paramCombination-r16` is not expected to be 3 to 8 with 4 ports, 7 or 8
with fewer than 32 ports, 7 or 8 when a rank above 2 is allowed by
`typeII-RI-Restriction-r16`, and 7 or 8 when `R = 2`. -/
@[req "REQ-38214-5.2.2.2.5-006"]
def paramCombAllowed (ports k R : Nat) (rankAbove2Allowed : Bool) : Bool :=
  (paramCombR16 k).isSome && paramCombPortsOk ports k &&
  paramCombRankOk k R rankAbove2Allowed

/-- `R ∈ {1, 2}` (`numberOfPMI-SubbandsPerCQI-Subband`). -/
@[req "REQ-38214-5.2.2.2.5-011" "REQ-38214-5.2.2.2.5-300" "REQ-38214-5.2.2.2.6-011"]
def validR (R : Nat) : Bool := R = 1 || R = 2

/-- `M_υ = ⌈p_υ N₃ / R⌉`. -/
@[req "REQ-38214-5.2.2.2.5-005" "REQ-38214-5.2.2.2.5-012" "REQ-38214-5.2.2.2.5-154"]
def eMv (p : Nat × Nat) (N3 R : Nat) : Nat := ceilDiv (p.1 * N3) (p.2 * R)

/-- `p_υ` for rank `υ` (`none` for ranks above 2 in rows 7 and 8, and above 4). -/
def EParams.pv (e : EParams) (v : Nat) : Option (Nat × Nat) :=
  if v = 1 || v = 2 then some e.p12 else if v = 3 || v = 4 then e.p34 else none

/-- `K₀ = ⌈β · 2L · M₁⌉`. -/
@[req "REQ-38214-5.2.2.2.5-005" "REQ-38214-5.2.2.2.5-206" "REQ-38214-5.2.2.2.5-207"]
def eK0 (e : EParams) (N3 R : Nat) : Nat :=
  ceilDiv (e.beta.1 * (2 * e.L * eMv e.p12 N3 R)) e.beta.2

/-- Number of values of `i₁,₆,l` (clause 5.2.2.2.5): `C(N₃-1, M-1)` for
`N₃ ≤ 19`, else `C(2M-1, M-1)`. -/
@[req "REQ-38214-5.2.2.2.5-239" "REQ-38214-5.2.2.2.5-241"
  "REQ-38214-5.2.2.2.5-242" "REQ-38214-5.2.2.2.5-254"]
def eI16Count (N3 M : Nat) : Nat := if N3 ≤ 19 then comb (N3 - 1) (M - 1) else comb (2 * M - 1) (M - 1)

/-- Number of values of `i₁,₅` (`2M` for `N₃ > 19`, else not reported). -/
def eI15Count (N3 M : Nat) : Nat := if 19 < N3 then 2 * M else 1

/-- Selection of the `M-1` non-zero DFT indices `n₃⁽ᶠ⁾` (`n₃⁽⁰⁾ = 0`) from
`i₁,₆,l` for `N₃ ≤ 19`: the algorithm of clause 5.2.2.2.3 with `N₃-1` and `M-1`,
shifted by one. -/
@[req "REQ-38214-5.2.2.2.5-220" "REQ-38214-5.2.2.2.5-221"
  "REQ-38214-5.2.2.2.5-224" "REQ-38214-5.2.2.2.5-225"]
def n3Decode (N3 M idx : Nat) : List Nat :=
  0 :: (combDecode (N3 - 1) (M - 1) idx).map (· + 1)

/-- Same for `N₃ > 19` with `M_initial ∈ {-2M+1,…,0}` (from `i₁,₅`). -/
@[req "REQ-38214-5.2.2.2.5-219" "REQ-38214-5.2.2.2.5-221"
  "REQ-38214-5.2.2.2.5-243" "REQ-38214-5.2.2.2.5-248"]
def n3DecodeLarge (N3 M idx : Nat) (minit : Int) : List Nat :=
  0 :: (combDecode (2 * M - 1) (M - 1) idx).map fun (n0 : Nat) =>
    let n : Nat := n0 + 1
    if (n : Int) ≤ minit + ((2 * M : Nat) : Int) - 1 then n else n + (N3 - 2 * M)

/-- `M_initial` from `i₁,₅` (clause 5.2.2.2.5): the report is `i₁,₅ = M_initial`
when `M_initial = 0` and `i₁,₅ = M_initial + 2M` when `M_initial < 0`, so
`M_initial = i₁,₅ - 2M` unless `i₁,₅ = 0`. -/
def minitOf (M i15 : Nat) : Int := if i15 = 0 then 0 else (i15 : Int) - 2 * M

/-- Table 5.2.2.2.5-2: `(p⁽¹⁾)⁴ = 2^(k-15)` for `k ∈ {1,…,15}`; `k = 0` is
reserved. Returned as `(1, 2^(15-k))`. -/
@[req "REQ-38214-5.2.2.2.5-155" "REQ-38214-5.2.2.2.5-176" "REQ-38214-5.2.2.2.5-179"]
def eAmp1Pow4 (k : Nat) : Option (Nat × Nat) :=
  if 1 ≤ k && k ≤ 15 then some (1, 2 ^ (15 - k)) else none

/-- Table 5.2.2.2.5-3, rows `k⁽²⁾ ∈ {0,…,3}`: `(p⁽²⁾)² = 2^(k-7)`. -/
@[req "REQ-38214-5.2.2.2.5-155" "REQ-38214-5.2.2.2.5-208" "REQ-38214-5.2.2.2.5-210"]
def eAmp2SqLow (k : Nat) : Option (Nat × Nat) :=
  if k ≤ 3 then some (1, 2 ^ (7 - k)) else none

/-- Table 5.2.2.2.5-3, rows `k⁽²⁾ ∈ {4,…,7}`: `(p⁽²⁾)² = 2^(k-7)`. -/
@[req "REQ-38214-5.2.2.2.5-155" "REQ-38214-5.2.2.2.5-208"]
def eAmp2SqHigh (k : Nat) : Option (Nat × Nat) :=
  if 4 ≤ k && k ≤ 7 then some (1, 2 ^ (7 - k)) else none

/-- Table 5.2.2.2.5-3: `(p⁽²⁾)² = 2^(k-7)` for `k ∈ {0,…,7}`. -/
def eAmp2Sq (k : Nat) : Option (Nat × Nat) := (eAmp2SqLow k).or (eAmp2SqHigh k)

/-- Number of non-zero coefficients: each layer has at least its strongest
coefficient and at most `K₀`; all layers together at most `2 K₀`. -/
@[req "REQ-38214-5.2.2.2.5-170" "REQ-38214-5.2.2.2.5-206" "REQ-38214-5.2.2.2.5-207"]
def knzValid (K0 : Nat) (perLayer : List Nat) : Bool :=
  perLayer.all (fun k => 1 ≤ k && k ≤ K0) && perLayer.sum ≤ 2 * K0

/-- The bounds `K_l^NZ ≤ K₀` and `K^NZ ≤ 2 K₀` of a valid report. -/
@[req "REQ-38214-5.2.2.2.5-153" "REQ-38214-5.2.2.2.7-150"]
theorem knzValid_bounds (K0 : Nat) (perLayer : List Nat) (h : knzValid K0 perLayer = true) :
    (∀ k ∈ perLayer, k ≤ K0) ∧ perLayer.sum ≤ 2 * K0 := by
  simp only [knzValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun k hk => (h.1 k hk).2, h.2⟩

/-- `K_l^NZ` from the bitmaps of one layer, one bitmap per `τ` or per selected resource. -/
def layerNonzero (bitmaps : List (List Bool)) : Nat := (bitmaps.map (·.count true)).sum

/-- The counts of the bitmaps `k⁽³⁾` of all layers meet `K₀` and `2 K₀`. -/
@[req "REQ-38214-5.2.2.2.8-248" "REQ-38214-5.2.2.2.9-235" "REQ-38214-5.2.2.2.10-167"]
def bitmapCountsValid (K0 : Nat) (layers : List (List (List Bool))) : Bool :=
  knzValid K0 (layers.map layerNonzero)

/-- `i₁,₇,l` is not reported when `υ ≤ 2` and all `K₁ M υ` coefficients are non-zero; `ports`
is `K₁`, summed over the selected resources for CJT. -/
@[req "REQ-38214-5.2.2.2.7-151" "REQ-38214-5.2.2.2.9-236"]
def bitmapReported (v knz m ports : Nat) : Bool := !decide (v ≤ 2 ∧ knz = ports * m * v)

/-- A bitmap can only be omitted when the full set of coefficients fits in `2 K₀`. -/
theorem full_le_of_bitmap_omitted (K0 v m ports : Nat) (perLayer : List Nat)
    (h : knzValid K0 perLayer = true) (e : bitmapReported v perLayer.sum m ports = false) :
    ports * m * v ≤ 2 * K0 := by
  simp only [bitmapReported, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at e
  exact e.2 ▸ (knzValid_bounds K0 perLayer h).2

/-- One 4-bit amplitude indicator `k⁽¹⁾` per layer. -/
@[req "REQ-38214-5.2.2.2.5-200" "REQ-38214-5.2.2.2.5-203"]
def eI2BitsK1 (v : Nat) : Nat := 4 * v

/-- For each of the `K^NZ - υ` non-zero coefficients other than the strongest of
each layer, a 3-bit amplitude `k⁽²⁾` and a 4-bit phase `c`; the indicators are
not reported for the strongest coefficient, and only for non-zero coefficients. -/
@[req "REQ-38214-5.2.2.2.5-204" "REQ-38214-5.2.2.2.5-205"
  "REQ-38214-5.2.2.2.5-206" "REQ-38214-5.2.2.2.5-207"]
def eI2BitsOthers (v Knz : Nat) : Nat := 7 * (Knz - v)

/-- Bits of the subband part `i₂`: per layer one 4-bit `k⁽¹⁾`, and for each of the
`K^NZ - υ` other non-zero coefficients a 3-bit amplitude `k⁽²⁾` and a 4-bit phase
`c`. -/
@[req "REQ-38214-5.2.2.2.5-200" "REQ-38214-5.2.2.2.5-201"]
def eI2Bits (v Knz : Nat) : Nat := eI2BitsK1 v + eI2BitsOthers v Knz

/-- Wideband and bitmap bits `i₁` of the enhanced Type II codebook for `υ`
layers: `q₁`, `q₂`, `i₁,₂`, `i₁,₅`, and per layer `i₁,₆,l`, the `2LM` bit bitmap
`i₁,₇,l` and the strongest coefficient `i₁,₈,l` (`K^NZ` values for `υ = 1`, as in
TS 38.212 Table 6.3.2.1.2-1A, and `2L` values per layer otherwise). -/
@[req "REQ-38214-5.2.2.2.5-170" "REQ-38214-5.2.2.2.5-218"
  "REQ-38214-5.2.2.2.5-219" "REQ-38214-5.2.2.2.5-240"]
def eI1Bits (p : Panel) (L N3 M v Knz : Nat) : Nat :=
  ceilLog2 p.o1 + ceilLog2 p.o2 + ceilLog2 (comb (p.n1 * p.n2) L) +
  ceilLog2 (eI15Count N3 M) +
  v * (ceilLog2 (eI16Count N3 M) + 2 * L * M + (if 1 < v then ceilLog2 (2 * L) else ceilLog2 Knz))

/-- Length of `typeII-RI-Restriction-r16`. -/
@[req "REQ-38214-5.2.2.2.5-277" "REQ-38214-5.2.2.2.5-278"]
def eRiRestrictionBits : Nat := 4

theorem eMv_ge (p : Nat × Nat) (N3 R : Nat) (hp : 0 < p.2) (hR : 0 < R) :
    p.1 * N3 ≤ p.2 * R * eMv p N3 R :=
  ceilDiv_ge _ _ (Nat.mul_pos hp hR)

/-- With `K^NZ ≤ 2 K₀` the `i₂` payload is bounded by `7 · 2K₀ - 3υ`. -/
theorem eI2Bits_le (v Knz K0 : Nat) (hv : v ≤ Knz) (hk : Knz ≤ 2 * K0) :
    eI2Bits v Knz ≤ 4 * v + 7 * (2 * K0 - v) := by
  unfold eI2Bits eI2BitsK1 eI2BitsOthers; omega

/-- Table 5.2.2.2.5-1 invariants: `L ∈ {2,4,6}`, and `p_υ` is non-increasing in
the rank. -/
theorem paramCombR16_wf : (List.range 10).all (fun k => match paramCombR16 k with
    | none => true
    | some e => (e.L == 2 || e.L == 4 || e.L == 6) && e.p12.1 * 1 ≤ e.p12.2 &&
        (match e.p34 with | none => true | some q => q.1 * e.p12.2 ≤ e.p12.1 * q.2)) = true := by
  decide

/-- A rank is allowed for Type II reporting: at most 2, and only if its bit of
`typeII-RI-Restriction` is set. -/
@[req "REQ-38214-5.2.2.2.3-008" "REQ-38214-5.2.2.2.3-062"]
def typeIIRankAllowed (bitmap : Fin 4) (v : Nat) : Bool :=
  decide (1 ≤ v ∧ v ≤ typeIIMaxRank) && bitmap.val.testBit (v - 1)

/-- For `υ ≤ 2`, the number of fields of `i₁` (`i₁,₁`, `i₁,₂` and, per layer, `i₁,₃` and `i₁,₄`)
and of `i₂` (per layer `i₂,₁` and, with subband amplitude, `i₂,₂`). -/
@[req "REQ-38214-5.2.2.2.3-009"]
def typeIIFields (v : Nat) (subbandAmp : Bool) : Option (Nat × Nat) :=
  if v = 1 ∨ v = 2 then some (2 + 2 * v, if subbandAmp then 2 * v else v) else none

/-- The numbers of values of `q₁`, `q₂` (the two parts of `i₁,₁`) and of `i₁,₂`. -/
@[req "REQ-38214-5.2.2.2.3-010"]
def typeIIi1Values (p : Panel) (L : Nat) : Nat × Nat × Nat := (p.o1, p.o2, i12Count p L)

/-- The amplitude indicators of a layer: `2 L` values `k⁽¹⁾ ∈ {0,…,7}` in `i₁,₄,l` and `2 L`
values `k⁽²⁾ ∈ {0,1}` in `i₂,₂,l`. -/
@[req "REQ-38214-5.2.2.2.3-030" "REQ-38214-5.2.2.2.4-014"]
def typeIIAmpIndicatorsValid (L : Nat) (k1 k2 : List Nat) : Bool :=
  k1.length == 2 * L && k2.length == 2 * L && k1.all (· < 8) && k2.all (· < 2)

/-! ### Tests -/

#guard comb 16 4 == 1820
#guard comb 17 8 == 24310
#guard comb 3 4 == 0
#guard combTable1.length == 16 && combTable4.length == 18
-- selection index
#guard combDecode 4 2 0 == [2, 3]
#guard combDecode 4 2 5 == [0, 1]
#guard combDecode 8 4 0 == [4, 5, 6, 7]
#guard combDecode 8 4 69 == [0, 1, 2, 3]
#guard combEncode 8 4 [0, 1, 2, 3] == 69
#guard combEncode 8 4 [4, 5, 6, 7] == 0
#guard (List.range 6).map (combDecode 4 2) ==
  [[2, 3], [1, 3], [1, 2], [0, 3], [0, 2], [0, 1]]
-- Type II parameters
#guard (TypeIIParams.valid ⟨⟨2, 1, 4, 1⟩, 2, 4, true⟩)
#guard !(TypeIIParams.valid ⟨⟨2, 1, 4, 1⟩, 3, 4, true⟩)
#guard (TypeIIParams.valid ⟨⟨4, 4, 4, 4⟩, 4, 8, false⟩)
#guard !(TypeIIParams.valid ⟨⟨4, 4, 4, 4⟩, 5, 8, false⟩)
#guard !(TypeIIParams.valid ⟨⟨4, 4, 4, 4⟩, 4, 6, false⟩)
#guard typeIIK2 2 == some 4 && typeIIK2 3 == some 4 && typeIIK2 4 == some 6 && typeIIK2 5 == none
#guard typeIIAmp1Sq 0 == some (0, 1) && typeIIAmp1Sq 1 == some (1, 64) &&
  typeIIAmp1Sq 7 == some (1, 1) && typeIIAmp1Sq 8 == none
#guard typeIIAmp2Sq 0 == some (1, 2) && typeIIAmp2Sq 1 == some (1, 1)
#guard numNonzero [7, 0, 3, 0, 1] == 3
-- 32 ports (8,2) L=4, rank 2: q1 2 bits, q2 2 bits, i12 11 bits, 2 x (3 + 7*3) bits
#guard typeIIWidebandBits ⟨⟨8, 2, 4, 4⟩, 4, 8, true⟩ 2 == 2 + 2 + 11 + 2 * (3 + 21)
-- 4 ports L = 2: i12 not reported
#guard typeIIWidebandBits ⟨⟨2, 1, 4, 1⟩, 2, 4, true⟩ 1 == 2 + 0 + 0 + (2 + 9)
#guard typeIILayerSubbandBits ⟨⟨4, 4, 4, 4⟩, 4, 8, false⟩ 5 == 4 * 3
#guard typeIILayerSubbandBits ⟨⟨4, 4, 4, 4⟩, 4, 8, true⟩ 8 == 5 * 4 + 2 * 2
#guard typeIILayerSubbandBits ⟨⟨4, 4, 4, 4⟩, 4, 8, true⟩ 3 == 2 * 4
-- eType II
#guard paramCombR16 5 == some ⟨4, (1, 4), some (1, 4), (3, 4)⟩
#guard paramCombR16 9 == none
#guard paramCombAllowed 32 7 1 false
#guard !paramCombAllowed 16 7 1 false
#guard !paramCombAllowed 32 7 2 false
#guard !paramCombAllowed 32 7 1 true
#guard !paramCombAllowed 4 3 1 false
#guard paramCombAllowed 4 2 1 false
-- N3 = 13, R = 1: M = ceil(13 / 4) = 4 for p = 1/4; K0 = ceil(1/4 * 2 * 2 * 4) = 4
#guard eMv (1, 4) 13 1 == 4
#guard ((paramCombR16 1).map fun e => eK0 e 13 1) == some 4
#guard eMv (1, 4) 19 2 == 3
#guard eI16Count 13 4 == comb 12 3
#guard eI16Count 24 4 == comb 7 3
#guard eI15Count 13 4 == 1 && eI15Count 24 4 == 8
#guard n3Decode 13 4 0 == [0, 10, 11, 12]
#guard n3Decode 13 4 (comb 12 3 - 1) == [0, 1, 2, 3]
#guard n3Decode 13 1 0 == [0]
-- N3 = 24, M = 4: window of 2M = 8 indices after M_initial
#guard (List.range 8).map (minitOf 4) == [0, -7, -6, -5, -4, -3, -2, -1]
#guard n3DecodeLarge 24 4 0 0 == [0, 5, 6, 7]
#guard n3DecodeLarge 24 4 0 (-7) == [0, 21, 22, 23]
#guard (List.range (comb 7 3)).all fun i => incrBelow 24 (n3DecodeLarge 24 4 i (-3))
#guard (List.range (comb 12 3)).all fun i => incrBelow 13 (n3Decode 13 4 i)
#guard eAmp1Pow4 0 == none && eAmp1Pow4 15 == some (1, 1) && eAmp1Pow4 1 == some (1, 16384)
#guard eAmp2Sq 7 == some (1, 1) && eAmp2Sq 0 == some (1, 128) && eAmp2Sq 8 == none
#guard knzValid 4 [4, 4] && knzValid 4 [1, 8 - 4] && !knzValid 4 [5, 1] && !knzValid 4 [0, 1]
#guard eI2Bits 1 1 == 4 && eI2Bits 2 10 == 8 + 56
-- 8 ports (2,2), L = 4, N3 = 13, M = 4, rank 1: 2 + 2 + 0 + 0 + (comb 12 3 -> 8 bits + 32 bitmap)
#guard eI1Bits ⟨2, 2, 4, 4⟩ 4 13 4 1 5 == 2 + 2 + 0 + 0 + (8 + 32 + 3)
#guard eI1Bits ⟨2, 2, 4, 4⟩ 4 13 4 2 10 == 2 + 2 + 0 + 0 + 2 * (8 + 32 + 3)

end FiveGLean.TS38214.Csi
