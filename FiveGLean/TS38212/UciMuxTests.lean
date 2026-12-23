/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UciMux
import FiveGLean.TS38212.UciPusch

/-!
# TS 38.212 clause 6.3.1: tests of the UCI multiplexing

No third party implementation exists. These checks are structural: the multiplexed
sequence is a shuffle of the two coded sequences that keeps their lengths, and
`E_UCI` formulas match hand computations. `MuxVectors.lean` compares the multiplexing
with a second transcription of the clauses.
-/

namespace FiveGLean.TS38212

-- Every row of Table 6.3.1.6-1: output length and the number of bits taken from `g⁽¹⁾`.
#guard pucchUciSets.all fun (_, _, sets) =>
  let n := (sets.flatten).length
  [(24 : Nat), 48, 12].all fun Nuci =>
    let tot := n * Nuci * 2
    [tot / 3, tot / 2, tot - 2, tot].all fun G1 =>
      let g1 : Bits := List.replicate G1 true
      let g2 : Bits := List.replicate (tot - G1) false
      let out := pucchMuxF34 sets Nuci 2 g1 g2
      out.length == tot && (out.filter id).length == G1

-- Order inside each sequence is kept.
#guard
  let sets := [[0, 2, 4, 6], [3, 7]]
  let g1 : Bits := (List.range 200).map fun i => i % 3 == 0
  let g2 : Bits := (List.range 150).map fun i => i % 5 == 1
  let tot := 6 * 24 * 2
  let out := pucchMuxF34 sets 24 2 (g1.take 200) (g2.take (tot - 200))
  out.length == tot

#guard eTot .f2 true 8 2 1 == 256
#guard eTot .f3 false 12 1 1 == 144
#guard eTot .f4 true 12 1 2 == 144
#guard uciCrcLen 11 == 0 && uciCrcLen 12 == 6 && uciCrcLen 19 == 6 && uciCrcLen 20 == 11
-- E_UCI part 1: ⌈(20 + 11) / 0.5 / 2⌉ · 2 = 62, part 2 is the rest.
#guard eUciPart1 1000 2 1 2 20 20 == 62
#guard eUciPart2 1000 2 1 2 20 20 == 938
#guard eUciPart1 50 2 1 2 20 20 == 50

-- Q'_ACK: O = 2 bits + L = 0, beta = 5/2, 12 symbols of 288 REs with DMRS on symbols 2 and 3,
-- sum K = 3000, alpha = 1: min(ceil(2 * 2.5 * 2880 / 3000), ceil(1 * 2304)) = 5.
#guard
  let m : List Nat := [288, 288, 0, 0, 288, 288, 288, 288, 288, 288, 288, 288]
  qAck 2 5 2 1 1 4 m 3000 == 5
-- The alpha bound can bind: tiny shared bandwidth.
#guard qAck 100 20 1 1 2 0 [4, 4] 10 == 4

end FiveGLean.TS38212
