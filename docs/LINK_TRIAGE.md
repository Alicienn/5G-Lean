# Ranking the links by suspicion

`tools/triage_links.py` scores every `@[req]` link without a language model, so that the links most
likely to be defective can be read first. It does not give a verdict and it validates nothing:
[VALIDATION.md](VALIDATION.md) still says what a validated link is.

## What it looks at

For each link: the sentence, the lines of the clause that govern it, the source of the declaration and
of the library declarations it uses (two levels). The signals include: words, numbers, message names,
causes, timers and field names of the sentence that the code does not have; a condition in the
sentence and none in the code; a `Bool` parameter that stands for a condition; a declaration that
nothing uses; a type, a constant or a function that returns its argument; a theorem proved by
computation; a sentence with two actors and code with one; another declaration of the same file that
matches the sentence better. The weights are a logistic regression fitted on past verdicts and stored
in `tools/triage_weights.json`.

## Measure (2026-12-24)

Past verdicts are replayed on the code as it was before the pull request that recorded them. The
weights are fitted on 15 specifications; TS 23.502, 24.229, 29.244, 29.571 and 38.331 were set aside
before any signal was measured (12,460 links, 7,117 rejected: 5,429 hollow, 1,500 wrong, 188 noreq).

| Links read, worst first | hollow found | wrong found | all defects found | defects left unread |
|---|---|---|---|---|
| 10 % | 16.0 % | 12.2 % | 15.2 % | 84.8 % |
| 20 % | 29.3 % | 25.3 % | 28.4 % | 71.6 % |
| 30 % | 41.2 % | 38.3 % | 40.5 % | 59.5 % |
| 50 % | 61.5 % | 60.0 % | 61.1 % | 38.9 % |

Reading at random would find 10, 20, 30 and 50 %. The chance that a rejected link scores above an
accepted one of the same specification is 0.72 (0.5 is chance, 1 is perfect; the word overlap of
`align_links.py` alone gives 0.67).

**The ranking does not separate the defects well enough to leave the other links unread.** It is only
a better order of reading: about 1.4 to 1.5 times more defects per link read than at random. Signals
were tuned on the other specifications only; more signals of the same kind did not help.

Limits: the accepted verdicts contain defects that nobody found yet; the refused share of this data
(57 %) is that of first readings and is not the share of the repository today, so only the columns
above carry over, not the number of defects left in a given list.

A few signals are far more precise than the score. On the held-out specifications, 94 % of the links
on a type (`structure`, `class`, `inductive`; 286 links) and 99 % of the links on a definition that
returns its argument (143 links) were rejected. On 2026-12-24, 2,752 links on a type and 828 on such a
definition had no accepted verdict, mostly in specifications that were never reviewed (TS 23.501,
23.273, 23.503, 23.228, 23.401, 29.518). Sample them before acting on them: the measure comes from
other specifications.

## Result on the repository (2026-12-24)

A link is suspect when it scores like the worst 30 % of the fitted verdicts.

| | links | suspect | share |
|---|---|---|---|
| Core (24.501, 23.502, 33.501, 38.413, 29.244, 38.331) | 20,302 | 3,324 | 16.4 % |
| All | 152,957 | 50,162 | 32.8 % |

The core has been read and repaired, which is why it has fewer suspects. 1,023 of its suspects have no
accepted verdict under their current name; over the repository the figure is 40,389.

## Use

    python3 -I tools/validation.py fetch          # requirement list of CI
    # convert the specifications as CI does, into raw/ (see tools/README.md)
    python3 -I tools/triage_links.py rank         # build/triage/suspects.tsv and by_ts.txt

`rank --force FILE` also marks as suspect the links listed in FILE (tab separated, requirement then
declaration), whatever their score. To measure again: `history` (needs the full git history), `fit`,
`measure`. `packet --out DIR` writes 100 held-out links of known verdict, half accepted and half
rejected, to test another reader; the files contain specification text and must not be committed.
