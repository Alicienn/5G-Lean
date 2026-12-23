# Theorems that say nothing

Lean checks that a proof is correct, not that the theorem is worth something. A theorem is empty
when its hypotheses cannot hold together, or when its conclusion is true whatever the model does.
Both have happened here:

* TS 33.220: `no_session_without_aka` assumed that the digest never maps two inputs to the same
  value. No fixed-length digest does this, so the theorem said nothing about MD5.
* TS 33.401: `offload_restart_keeps_counter` was `s.next = s.next`, linked to a requirement.

## The gate (CI)

`lake env lean tools/vacuity/Check.lean` runs after the build and fails on:

| Tag | Meaning |
|---|---|
| `trivial-conclusion` | the conclusion, or one of its conjuncts, is `True` or `x = x` |
| `conclusion-assumed` | the conclusion is one of the hypotheses |
| `collision-freedom` | a hypothesis says that a function never maps two inputs to one value |
| `missing-witness` | a theorem of `tools/vacuity/required.txt` has no witness |

An accepted finding goes in `tools/vacuity/allow.txt` with its reason.

The gate is narrow on purpose: it catches these shapes, not every empty theorem.

## Witnesses

`witness thm := proof` (`FiveGLean/Core/Witness.lean`) proves that some arguments satisfy every
hypothesis of `thm`. The statement is computed from the theorem, so a new or stronger hypothesis
breaks the witness. Witnesses live in `FiveGLean/Witnesses/`.

When a theorem is presented as a guarantee, in the docs or in a review, add its witness and list
it in `required.txt`. A good witness is a run where something happens: a delivered message, a
completed procedure.

## The search (manual)

`tools/vacuity/search.sh` goes through every theorem, tries to derive `False` from the hypotheses
and looks for values that satisfy them. It takes hours, so it is not part of CI. Read
`tools/vacuity/Search.lean` for the variables that restrict a run.

Its verdicts `nowitness`, `undecidable` and `error` mean that the search failed, not that the
theorem is empty.

### Run of 2026-12-23

34,027 theorems, 16,204 of them with hypotheses, on the library of commit `3d10144`.

| Result on theorems with hypotheses | All | With `@[req]` |
|---|---|---|
| Satisfying values found | 11,428 | 3,727 |
| None found | 2,217 | 870 |
| Hypotheses the search cannot evaluate | 2,272 | 256 |
| Tool failure or timeout | 287 | 92 (timeouts not classified) |
| Contradiction derived from the hypotheses | 0 | 0 |

Over all theorems, 144 only restate a definition (84 with `@[req]`) and 155 have a hypothesis
that the proof does not use (122 with `@[req]`). Neither makes a theorem false or vacuous; a
reviewer of the links should look at whether the sentence is really about that definition.

## What none of this checks

* A hypothesis that is satisfiable but stronger than reality. Example:
  `smc_agreement` assumes a codec that decodes every message it encodes, including messages of
  any size; the witness uses such a codec, but a fixed-size wire format is not one.
* A model that is too weak or wrong. Only reading the specification finds that.
* A theorem whose hypotheses hold only in a degenerate case (an empty list, a zero counter).
