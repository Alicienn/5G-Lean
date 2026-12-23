# F38214-4: the condition on the reported enhanced Type II coefficients excludes too much

* **Spec:** TS 38.214 V19.5.0 (Rel-19), clauses 5.2.2.2.5, 5.2.2.2.7 to 5.2.2.2.10.
* **Kind:** spec error (wrong condition).
* **Severity:** low.

## What the clause says

* "The K^NZ - υ indicators k^(2)_{l,i,f} for which k^(3)_{l,i,f} = 1, i ≠ i_l*, f ≠ 0 are
  reported", and the same for `c_{l,i,f}`.
* Clause 5.2.2.2.7 has the same wording with `i ≠ i_l*, f ≠ f_l*`.
* The coherent joint transmission clauses 5.2.2.2.8 and 5.2.2.2.9 add `j ≠ j_l*`, with `f ≠ 0`
  and `f ≠ f_l*` respectively.
* The predicted PMI clause 5.2.2.2.10 adds `τ ≠ τ_l*` with `f ≠ 0`.

## Consequence

Read literally, `i ≠ i_l*` and `f ≠ 0` exclude every element of beam `i_l*` and every
element of `f = 0` (or `f_l*`), so fewer than `K^NZ - υ` indicators could be reported. Only the
strongest element `(i_l*, 0)`, respectively `(i_l*, f_l*)`, of each layer is not reported. With
coherent joint transmission only the strongest triple of beam, frequency index and resource is not
reported.

## Modelling

`eReportedElements` (`FiveGLean/TS38214/EnhancedTypeII.lean`) excludes only `(i_l*, 0)` and
`r17ReportedElements` (`FiveGLean/TS38214/FurtherTypeII.lean`) only `(i_l*, f_l*)`.
`cjtReported` (`FiveGLean/TS38214/CjtTypeII.lean`) removes only the strongest position.

## Suggested resolution

Write `(i, f) ≠ (i_l*, 0)` in clause 5.2.2.2.5 and `(i, f) ≠ (i_l*, f_l*)` in clause 5.2.2.2.7, and
the corresponding condition on the triple `(i, f, j)` in clauses 5.2.2.2.8 and 5.2.2.2.9.
