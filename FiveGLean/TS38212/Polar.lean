/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Segmentation
import FiveGLean.TS38212.Tables

/-!
# TS 38.212 clauses 5.3.1 and 5.4.1: polar coding and rate matching

* 5.3.1: choice of `N = 2^n`, input bit interleaving (5.3.1.1) and polar
  encoding (5.3.1.2) with the sets `Q_I`, `Q_F`, `Q_PC`.
* 5.4.1: sub-block interleaving, bit selection and bit interleaving of the coded
  bits. The sets of frozen and information bit indices depend on the rate
  matching output length `E` (clause 5.4.1.1).

Everything is computable. The polar transform `d = u G_N` is the in-place
butterfly of the Kronecker power of `G₂ = [[1,0],[1,1]]`.
-/

namespace FiveGLean.TS38212

open Tables

/-- Parameters of one polar code block (they come from clauses 6 and 7). -/
structure PolarParams where
  /-- Number of bits `K` to encode (after any CRC attachment). -/
  K : Nat
  /-- Rate matching output length `E`. -/
  E : Nat
  /-- Maximum `n`: `N_max = 2^nmax`. -/
  nmax : Nat
  /-- `I_IL`: apply the input bit interleaver. -/
  IIL : Bool
  /-- Number of parity check bits `n_PC`. -/
  nPC : Nat
  /-- Number of parity check bits placed by minimum row weight, `n_PC^wm`. -/
  nPCwm : Nat
  deriving Repr

/-- `⌈log₂ x⌉`: the smallest `c` with `x ≤ 2^c`. -/
def ceilLog2 (x : Nat) : Nat :=
  (List.range (x + 1)).find? (fun c => x ≤ 2 ^ c) |>.getD 0

/-- The value of `n` of clause 5.3.1, `N = 2^n`. -/
def polarN (p : PolarParams) : Nat :=
  let c := ceilLog2 p.E
  let n1 := if 8 * p.E ≤ 9 * 2 ^ (c - 1) ∧ 16 * p.K < 9 * p.E then c - 1 else c
  let n2 := ceilLog2 (8 * p.K)
  max (min (min n1 n2) p.nmax) 5

/-- Clause 5.3.1.1: `c'_k = c_{Π(k)}`. -/
def polarInterleave (IIL : Bool) (c : Bits) : Bits :=
  if IIL then
    let K := c.length
    let pi := (List.range 164).filter (fun m => polarIntlMax.getD m 0 ≥ 164 - K)
      |>.map fun m => polarIntlMax.getD m 0 - (164 - K)
    pi.map fun k => c.getD k false
  else c

/-- `Q_0^{N-1}`: the polar sequence restricted to indices below `N`. -/
def polarSeqN (N : Nat) : List Nat :=
  polarSeq1024.toList.filter (· < N)

/-- The sub-block interleaver index `J(n)` of clause 5.4.1.1. -/
def subBlockJ (N n : Nat) : Nat :=
  let i := 32 * n / N
  subBlockPattern.getD i 0 * (N / 32) + n % (N / 32)

/-- The set `Q̄_I^N` of information bit indices (clause 5.4.1.1), as a list in
ascending order of reliability. -/
def polarQI (K E nPC N : Nat) : List Nat :=
  let Q := polarSeqN N
  let Ftmp : List Nat :=
    if E < N then
      if 16 * K ≤ 7 * E then
        let punct := (List.range (N - E)).map (subBlockJ N)
        let extra :=
          if 4 * E ≥ 3 * N then
            -- E >= 3N/4: {0, …, ⌈3N/4 - E/2⌉ - 1}
            List.range ((3 * N - 2 * E + 3) / 4)
          else
            List.range ((9 * N - 4 * E + 15) / 16)
        punct ++ extra
      else
        (List.range (N - E)).map fun t => subBlockJ N (E + t)
    else []
  let Itmp := Q.filter fun q => !(Ftmp.contains q)
  Itmp.drop (Itmp.length - (K + nPC))

/-- Number of ones in the binary representation. -/
def popcount (j : Nat) : Nat :=
  if h : j = 0 then 0 else (j % 2) + popcount (j / 2)
termination_by j
decreasing_by omega

/-- The parity check bit positions `Q_PC^N` (clause 5.3.1.2). -/
def polarQPC (QI : List Nat) (nPC nPCwm : Nat) : List Nat :=
  if nPC = 0 then [] else
  let low := QI.take (nPC - nPCwm)
  -- the (|QI| - nPC) most reliable indices
  let tilde := QI.drop nPC
  let w := fun j => popcount j
  let minw := (tilde.map w).foldl min 1000
  let cands := tilde.filter fun j => w j == minw
  -- highest reliability first among minimum-weight indices
  let wm := cands.reverse.take nPCwm
  low ++ wm

/-- The in-place transform `d = u G_N` over GF(2), `G_N = G₂^{⊗n}`. -/
def polarTransform (n : Nat) (u : Array Bool) : Array Bool := Id.run do
  let mut x := u
  for s in List.range n do
    let len := 2 ^ s
    for i in List.range u.size do
      if (i / len) % 2 == 0 then
        x := x.set! i (xor (x.getD i false) (x.getD (i + len) false))
  return x

/-- Clause 5.3.1.2: encode `c` (already interleaved, `K` bits) into `d` of
`N = 2^n` bits. -/
def polarEncodeCore (p : PolarParams) (N : Nat) (cp : Bits) : Bits :=
  let QI := polarQI p.K p.E p.nPC N
  let QPC := polarQPC QI p.nPC p.nPCwm
  let n := Nat.log2 N
  let rec go (i : Nat) (k : Nat) (y : Array Bool) (u : Array Bool) (fuel : Nat) : Array Bool :=
    match fuel with
    | 0 => u
    | fuel + 1 =>
      if i ≥ N then u else
      if p.nPC > 0 then
        -- y is the 5-bit cyclic shift register (y0 … y4)
        let y' := #[y.getD 1 false, y.getD 2 false, y.getD 3 false, y.getD 4 false, y.getD 0 false]
        if QI.contains i then
          if QPC.contains i then
            go (i + 1) k y' (u.push (y'.getD 0 false)) fuel
          else
            let b := cp.getD k false
            let y'' := y'.set! 0 (xor (y'.getD 0 false) b)
            go (i + 1) (k + 1) y'' (u.push b) fuel
        else go (i + 1) k y' (u.push false) fuel
      else
        if QI.contains i then go (i + 1) (k + 1) y (u.push (cp.getD k false)) fuel
        else go (i + 1) k y (u.push false) fuel
  let u := go 0 0 (Array.replicate 5 false) #[] (N + 1)
  (polarTransform n u).toList

/-- Clause 5.3.1: interleaving followed by polar encoding. -/
def polarEncode (p : PolarParams) (c : Bits) : Bits :=
  polarEncodeCore p (2 ^ polarN p) (polarInterleave p.IIL c)

/-! ## Rate matching (clause 5.4.1) -/

/-- Clause 5.4.1.1: sub-block interleaving `y_n = d_{J(n)}`. -/
def subBlockInterleave (d : Bits) : Bits :=
  let N := d.length
  (List.range N).map fun n => d.getD (subBlockJ N n) false

/-- Clause 5.4.1.2: bit selection (repetition, puncturing or shortening). -/
def polarBitSelect (K E : Nat) (y : Bits) : Bits :=
  let N := y.length
  if E ≥ N then (List.range E).map fun k => y.getD (k % N) false
  else if 16 * K ≤ 7 * E then (List.range E).map fun k => y.getD (k + N - E) false
  else y.take E

/-- Clause 5.4.1.3: triangular interleaver with `I_BIL = 1`. -/
def polarBitInterleave (IBIL : Bool) (e : Bits) : Bits :=
  if IBIL then
    let E := e.length
    -- T = smallest integer with T(T+1)/2 ≥ E
    let T := (List.range (E + 2)).find? (fun t => t * (t + 1) / 2 ≥ E) |>.getD 0
    -- row `i` of `v` holds `T - i` entries; `v_{i,j} = e_k` with `k` the row-wise index
    let rowStart := fun i => (List.range i).foldl (fun acc i' => acc + (T - i')) 0
    let starts := (List.range (T + 1)).map rowStart
    (List.range T).flatMap fun j =>
      (List.range (T - j)).filterMap fun i =>
        let k := starts.getD i 0 + j
        if k < E then some (e.getD k false) else none
  else e

/-- Clause 5.4.1: rate matching of polar coded bits `d`. -/
def polarRateMatch (K E : Nat) (IBIL : Bool) (d : Bits) : Bits :=
  polarBitInterleave IBIL (polarBitSelect K E (subBlockInterleave d))

end FiveGLean.TS38212
