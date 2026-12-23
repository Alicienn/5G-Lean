# F38214-4: the condition on the reported enhanced Type II coefficients excludes too much

* **Spec:** TS 38.214 V19.5.0 (Rel-19), clause 5.2.2.2.5.
* **Kind:** spec error (wrong condition).
* **Severity:** low.

## What the clause says

* "The K^NZ - υ indicators k^(2)_{l,i,f} for which k^(3)_{l,i,f} = 1, i ≠ i_l*, f ≠ 0 are
  reported", and the same for `c_{l,i,f}`.

## Consequence

Read literally, `i ≠ i_l*` and `f ≠ 0` exclude every element of beam `i_l*` and every
element of `f = 0`, so fewer than `K^NZ - υ` indicators could be reported. Only the
strongest element `(i_l*, 0)` of each layer is not reported.

## Modelling

`eReportedElements` (`FiveGLean/TS38214/EnhancedTypeII.lean`) excludes only `(i_l*, 0)`.

## Suggested resolution

Write `(i, f) ≠ (i_l*, 0)`.
