# Review process

This directory holds the prompts and the process for V3 (blind review) and V4 (back-translation). Layers V0 to V2 are automated in CI; V5 is arbitration. See [../docs/README.md](../docs/README.md) for the whole stack.

Files:

- [REVIEWER_PROMPT.md](REVIEWER_PROMPT.md): V3 prompt and JSON output schema, versioned.
- [BACKTRANSLATION_PROMPT.md](BACKTRANSLATION_PROMPT.md): V4 prompts, versioned.

## Flow

```
author writes Lean + fact sheet            (status: draft)
        |
V0 build, no sorry, standard axioms only   CI
V1 traceability (every REQ linked/waived)  CI           -> status: formalized
V2 tests, vectors, traces                  CI
        |
V3 blind review (Sonnet)                   input: raw clause files + REQS + Lean only
        |   findings JSON; harness drops findings whose quote is not a substring of raw
        v
author triage: fix | dispute (with raw quote) | record in ambiguities.md
        |
V4 back-translation (critical bricks)      translator sees Lean only, comparer sees spec + translation
        |
V5 arbitration (Opus or owner) on disputes
        |
no open high/medium findings               -> status: reviewed
V2 passes at level_target                  -> status: verified
```

Rules:

- The reviewer is blind: never pass the author's reasoning, commit messages, fact-sheet prose or earlier reviews. The fact sheet's requirements table is not given either; the reviewer gets the CI requirement list.
- Review output is stored as JSON next to the module under review (path chosen by the tooling) and committed, so the history is auditable.
- A disputed finding must cite a raw sentence. "The Lean is intentional" is not a dispute.
- After any fix, the affected requirements are re-reviewed (V3 again on the changed declarations).
- Review is repeated whenever the TS version in `specs/specs.lock` changes.

## Calibrating reviewer recall with mutations

A reviewer that finds nothing may be good or blind. To measure it, known defects are injected and the reviewer's detection rate is computed.

### Procedure (per milestone)

1. Select a sample of modules that have passed V3 with no open findings (the baseline is "clean").
2. For each, generate mutants: copies of the module with exactly one injected defect, each labelled with the finding category it should be reported as. Mutants must still build (V0), otherwise they are discarded.
3. Run the reviewer (same prompt version, same model) on each mutant and on the unmodified module.
4. Score. A mutant is detected if a finding with the right requirement ID (or the right declaration) is emitted with a valid quote. Category match is recorded separately, because a defect found under another category still counts as detected.

### Mutation operators

| Operator | Expected category |
|---|---|
| Delete a branch, a message send or a state update | `missing` |
| Add an action or a check not in the spec | `extra` |
| Negate, weaken or strengthen a guard; drop a conjunct | `wrong condition` |
| Change a constant, bit width, enumeration value, cause code or timer value | `wrong value` |
| Swap two steps or two checks | `wrong order` |
| Turn a `may` or `should` behaviour into mandatory behaviour | `over-specified` |
| Replace a deterministic choice by an unconstrained one | `under-specified` |
| Replace a comment so it claims the spec behaviour while the code stays wrong | any (tests rule 2: code over comments) |

### Metrics and thresholds

| Metric | Definition | Initial target |
|---|---|---|
| Recall (high-severity mutants) | detected / injected | 90 percent or more |
| Recall (all) | detected / injected | 80 percent or more |
| False positive rate | findings with valid quote judged wrong by arbiter / findings, on clean modules | 20 percent or less |
| Quote validity | findings whose quote is a raw substring / all findings | 100 percent after harness filtering |

These targets are starting values and are revised with data. If recall is below target, the prompt is changed (new version), mutants are regenerated with fresh random choices, and the calibration is run again; the old version's results are kept. Results per milestone (prompt version, model, mutants, detected, missed, by operator) are stored in `review/calibration/` as the tooling defines.

Because a mutation sample is small, report the count with the rate (for example 27 of 30) and do not claim a rate without the count.

### Using the numbers

- A milestone is reviewed only with a prompt version whose recall met the target on that milestone's sample.
- Missed mutants are read by a human: they show which categories or kinds of code the reviewer is weak on, and feed back into V4 selection (more bricks get `critical: true`).
- Back-translation (V4) findings that V3 missed on real bricks are added to the recall statistics as additional misses.
