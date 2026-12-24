import FiveGLean.E2E.PbchVectors

/-!
Writes 60 SS/PBCH blocks built by the model to `build/pbch_blocks.txt`, for the independent
receiver of `tools/interop/pbch_srsran_rx.c`. Run with `lake env lean` on this file.
-/

open FiveGLean FiveGLean.E2E.Pbch FiveGLean.E2E.Pbch.Vectors

/-- Pseudo random cases: cell, block index, SFN, half frame, MIB bits, for each L_max. -/
def cases : List (Nat × Nat × Nat × Nat × Bool × Nat) :=
  (List.range 60).map fun i =>
    let lMax := [4, 8, 64][i % 3]!
    (lMax, (i * 37 + i / 3) % lMax, (i * 397 + 11) % 1008, (i * 613 + 5) % 1024,
      (i / 2) % 2 == 1, i + 100)

def line (c : Nat × Nat × Nat × Nat × Bool × Nat) : Option String :=
  let (lMax, iSsb, nCell, sfn, hrf, seed) := c
  let extra : List Bool :=
    if lMax = 64 then [(iSsb / 32) % 2 == 1, (iSsb / 16) % 2 == 1, (iSsb / 8) % 2 == 1]
    else [seed % 2 == 1, false, false]
  let p : TS38212.BchParams :=
    { Lmax := lMax, sfn := sfn, hrf := hrf, extra := extra, nid := nCell }
  (transmit p iSsb (genBits seed 24) {}).map fun g =>
    let bits := String.join ((genBits seed 24).map fun b => if b then "1" else "0")
    let pts := String.intercalate " " (g.flatten.map fun q => s!"{q.re} {q.im}")
    s!"{lMax} {iSsb} {nCell} {sfn} {if hrf then 1 else 0} {if seed % 2 == 1 then 1 else 0} {bits} {pts}"

#eval IO.FS.writeFile "build/pbch_blocks.txt" (String.intercalate "\n" (cases.filterMap line) ++ "\n")
