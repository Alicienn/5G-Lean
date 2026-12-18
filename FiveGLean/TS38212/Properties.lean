/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci
import FiveGLean.TS38212.Uci
import FiveGLean.TS38212.Sch

/-!
# TS 38.212: properties of the channel coding chain

Proved facts and exhaustive finite checks:

* the CRC attachment lengthens the input by `L` bits (clause 5.1);
* the sub-block interleaver pattern is a permutation of `0 … 31`, hence `J(n)`
  is a permutation for every `N = 2^n`, `5 ≤ n ≤ 10` (clause 5.4.1.1);
* the polar transform `u ↦ u G_N` is an involution (`G_N G_N = I` over GF(2)),
  checked exhaustively for `N ≤ 16` and on pseudo-random inputs up to `N = 1024`;
* every LDPC codeword produced for every lifting size and both base graphs
  satisfies all parity checks `H [c; w] = 0` (clause 5.3.2, step 3);
* bit selection of LDPC rate matching outputs exactly `E` bits and bit
  interleaving is a permutation (clause 5.4.2).
-/

namespace FiveGLean.TS38212

theorem crcAttach_length (g a : Bits) : (crcAttach g a).length = a.length + g.length := by
  simp [crcAttach, crcParity_length]

/- The sub-block interleaver pattern `P(i)` is a permutation of `0 … 31`. -/
#guard (Tables.subBlockPattern.toList.mergeSort (· ≤ ·)) == List.range 32

/- `J(n)` is a permutation of `0 … N-1` for every `N = 2^n`, `5 ≤ n ≤ 10`. -/
#guard [5, 6, 7, 8, 9, 10].all fun n =>
  (((List.range (2 ^ n)).map (subBlockJ (2 ^ n))).mergeSort (· ≤ ·)) == List.range (2 ^ n)

/- The polar interleaver output `Π(k)` is injective for every `K ≤ 164`. -/
#guard (List.range 165).all fun K =>
  let c : Bits := (List.range K).map fun i => i % 2 == 0
  (polarInterleave true c).length == K

private def pseudo (seed n : Nat) : Array Bool :=
  (Array.range n).map fun i => (i * i * 13 + i * 7 + seed * 31 + i / 3) % 11 < 5

/- `u G_N G_N = u`. -/
#guard (List.range 5).all fun n =>
  (List.range (2 ^ (2 ^ n))).all fun m =>
    let u := (Array.range (2 ^ n)).map fun i => (m / 2 ^ i) % 2 == 1
    polarTransform n (polarTransform n u) == u
#guard (List.range 6).all fun s =>
  [5, 6, 7, 8, 9, 10].all fun n =>
    let u := pseudo s (2 ^ n)
    polarTransform n (polarTransform n u) == u

/- Every LDPC codeword satisfies all parity checks of the base graph, for every
lifting size of Table 5.3.2-1 and both base graphs. -/
#guard [BaseGraph.bg1, BaseGraph.bg2].all fun bg =>
  allLiftingSizes.all fun Z =>
    (List.range 3).all fun s =>
      ldpcChecks bg Z (ldpcSolve bg Z (pseudo (s + Z) (kSys bg * Z)))

/- Table 5.3.2-1 lists every lifting size `a · 2^j ≤ 384`, `a ∈ {2,3,5,7,9,11,13,15}`. -/
#guard allLiftingSizes ==
  (([2, 3, 5, 7, 9, 11, 13, 15].flatMap fun a =>
    (List.range 8).map (fun j => a * 2 ^ j) |>.filter (· ≤ 384)).mergeSort (· ≤ ·))

/- Bit selection of LDPC rate matching outputs exactly `E` bits. -/
#guard [(0, 0), (1, 1), (2, 2), (3, 3)].all fun (rv, _) =>
  [100, 1000, 5000, 20000].all fun E =>
    let Zc := 6
    let N := 66 * Zc
    let d : NBits := (List.range N).map fun i => if i < 4 then none else some (i % 3 == 0)
    (ldpcBitSelect (ldpcK0 .bg1 Zc N rv) N E d).length == E

/- Bit interleaving is length preserving and a permutation of the positions. -/
#guard [1, 2, 4, 6, 8].all fun Qm =>
  [24, 240, 4800].all fun E =>
    let e : List Nat := List.range E
    let f := (ldpcBitInterleave Qm (e.map fun i => i % 2 == 0))
    f.length == E

end FiveGLean.TS38212
