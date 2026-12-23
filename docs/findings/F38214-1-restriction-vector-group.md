# F38214-1: the vector groups of the Release 19 codebook subset restriction overlap

* **Spec:** TS 38.214 V19.5.0 (Rel-19), clause 5.2.2.2.1a.
* **Kind:** spec error (inconsistent definition).
* **Severity:** low.

## What the clause says

* `typeI-CodebookSubsetRestriction-r19` has `A_c = N1 O1 N2 O2 / (X1 X2)` bits, one per
  vector group `G_a(x1, x2)` with `x1 = 0, ..., N1 O1 / X1 - 1` and
  `x2 = 0, ..., N2 O2 / X2 - 1`.
* The group is defined as `{ v_(X1 O1 x1 + l, X2 O2 x2 + m) : l < X1 O1, m < X2 O2 }`.
* The soft scaling group of the same clause is
  `{ v_(X1 x1 + l, X2 x2 + m) : l < X1, m < X2 }`, over the same ranges of `x1` and `x2`.

## Consequence

The first index `X1 O1 x1 + l` of `G_a` runs up to `N1 O1 * O1 - 1`, beyond the `N1 O1`
distinct vectors of that dimension, which repeat with that period. Each vector then lies
in `O1 O2` groups, so a vector can be allowed by one bit and forbidden by another. With
the groups of size `X1 x X2` used for soft scaling, the `A_c` groups partition the vectors.

## Modelling error ruled out

The formulas were read on the rendered page, not on the converted text. The Lean model
(`FiveGLean/TS38214/CodebookReportDetails.lean`) formalizes the bit count, the bit
position and the soft scaling group (`mem_scalingGroup`); it does not link the sentences
defining `G_a`.

## Suggested resolution

Define `G_a(x1, x2)` as `{ v_(X1 x1 + l, X2 x2 + m) : l < X1, m < X2 }`, or restrict `x1`
and `x2` to `N1 / X1` and `N2 / X2` values and set `A_c = N1 N2 / (X1 X2)`.
