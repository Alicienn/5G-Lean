/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Segmentation
import FiveGLean.TS38212.Tables

/-!
# TS 38.212 clauses 5.3.3 and 5.4.3: small block lengths

Encoding of 1-bit, 2-bit and `3 ≤ K ≤ 11` information blocks and the (trivial)
rate matching of clause 5.4.3. The placeholders `x` and `y` of Tables 5.3.3.1-1
and 5.3.3.2-1 are scrambled according to TS 38.211, so they are kept symbolic.
-/

namespace FiveGLean.TS38212

open Tables

/-- A coded bit of a small block: a value or one of the placeholders `x`, `y`. -/
inductive SBit where
  | val : Bool → SBit
  | x : SBit
  | y : SBit
  deriving DecidableEq, Repr, Inhabited

/-- Tables 5.3.3.1-1 and 5.3.3.2-1 and the basis-sequence code of 5.3.3.3
(`d` has length `N = Q_m` for `K = 1`, `3 Q_m` for `K = 2`, `32` otherwise). -/
def smallEncode (Qm : Nat) (c : Bits) : List SBit :=
  match c with
  | [c0] =>
    if Qm = 1 then [.val c0] else .val c0 :: .y :: List.replicate (Qm - 2) .x
  | [c0, c1] =>
    let c2 := xor c0 c1
    if Qm = 1 then [.val c0, .val c1, .val c2]
    else if Qm = 2 then [.val c0, .val c1, .val c2, .val c0, .val c1, .val c2]
    else
      let xs := List.replicate (Qm - 2) SBit.x
      [.val c0, .val c1] ++ xs ++ [.val c2, .val c0] ++ xs ++ [.val c1, .val c2] ++ xs
  | _ =>
    (List.range 32).map fun i =>
      .val ((List.range c.length).foldl
        (fun acc k => xor acc (c.getD k false && (basisSeq.getD i #[]).getD k 0 == 1)) false)

/-- Clause 5.4.3: `f_k = d_{k mod N}`. -/
def smallRateMatch {α : Type} [Inhabited α] (E : Nat) (d : List α) : List α :=
  (List.range E).map fun k => d.getD (k % d.length) default

end FiveGLean.TS38212
