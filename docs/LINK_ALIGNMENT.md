# Are the requirement links right?

Coverage counts `@[req]` links. It never reads the sentence behind an identifier.
This note records the first audit of the links themselves (2026-12-23): what a
linked requirement is worth, how to look for wrong links, and what is left.

## Summary

A random sample of 166 links was read sentence by sentence against the linked
declaration. Weighted back to the whole library:

| Verdict | Meaning | Share of links | 95 % margin |
|---|---|---:|---:|
| Encodes | the declaration states the content of the sentence, possibly simplified | 69 % | 7 |
| Table cell | right, but the "sentence" is one cell or caption of a table (`F`, `UU`) | 4 % | 3 |
| Weak | right subject, but only a name, constant, type, tautology or part of the sentence | 21 % | 7 |
| Wrong | the declaration is about something else | 5 % | 4 |
| Not a requirement | the sentence is a table header, `else`, `end if` or a bare reference | 1 % | 2 |

So **a linked requirement is not a formalized requirement**. About three links in
four are right (69 % + 4 %), and about one in four is weak or wrong. With the
dashboard at 34.4 % linked (133,538 of 388,227, commit `6e2c539`), a fair reading
is that about 25 % of the requirements are rightly linked (24 % without the table
cells), with a margin of about 3 points.

Limits of this estimate:

* One reader (the model that wrote the tool). The tool's grade was hidden while
  judging, the code was not. It is not a blind review.
* The sample is over links. The dashboard counts distinct identifiers. An
  identifier with several links is covered well if any one of them is right, so
  the share per requirement is probably slightly better than the share per link.
* 3,694 links whose identifier could not be matched to local text (equation-heavy
  physical layer clauses) were not sampled.
* The sample was drawn before the fixes listed below.

Sample by tool grade (C encodes, c table cell, P weak, W wrong, N not a
requirement):

| Grade | Links in the library | Sampled | C | c | P | W | N |
|---|---:|---:|---:|---:|---:|---:|---:|
| plausible | 75,409 | 62 | 51 | 2 | 8 | 1 | 0 |
| doubtful | 30,029 | 40 | 23 | 0 | 13 | 4 | 0 |
| suspect | 11,414 | 48 | 17 | 0 | 22 | 6 | 3 |
| fragment | 3,629 | 16 | 1 | 11 | 1 | 0 | 3 |

## The tool

`tools/align_links.py` scores each link by the share of the sentence's
informative words that the declaration also uses. See its docstring for usage. It
needs the converted specifications; pass `--requirements` with the
`requirements.json` artifact of a CI run so that identifiers of equation-heavy
clauses match.

It is a way to choose what to read, **not a measure of correctness**, and it is
not a CI gate:

* about a third of the links it flags as suspect are correct;
* it flags only about a quarter of the wrong links;
* a constant that repeats the words of a sentence scores high.

Its ranking of specifications by suspect share is therefore only a hint. On
`6e2c539` the highest shares among large specifications are 29.274 (33 %), 24.229
(20 %), 29.549 (19 %), 24.554 (19 %), 29.522 (14 %), 29.510 (14 %), 29.503 (13 %)
and 33.501 (13 %). Specifications with fewer than 30 links can rank higher.

## What this audit fixed

* Four modules (`FiveGLean/TS29244/Ie/Part3`, `4`, `5`, `7`) were not imported
  from the library root: they were never compiled and their 514 links were not
  counted. They build without a warning.
* 97 links in 23.x, 26.114, 29.122, 29.212, 29.272, 29.5xx and 33.501 that sat
  on an unrelated or much weaker declaration: 45 moved to the right one, 52 removed
  (wrong, with no right place under the limit of four identifiers, or a duplicate
  on unrelated declarations).

## Second pass: TS 29.272, 29.273 and 29.549

Aim: see how far reading the tool's low-scoring links lowers the share of wrong
links. A random sample of 80 links of these three specifications was judged
before the fixes and a new one after them, by the same reader, not blind.

| Sample | Encodes or table cell | Weak | Wrong | Not a requirement |
|---|---:|---:|---:|---:|
| before | 49 (61 %) | 26 (33 %) | 4 (5 %) | 1 (1 %) |
| after | 51 (64 %) | 26 (33 %) | 3 (4 %) | 0 |

**The difference is within the sampling noise** (about 5 points): this pass did
not measurably improve these specifications. It removed 33 wrong links and moved
5 (two of them found in the second sample), out of about 5,600.

What was read: the suspect, doubtful and fragment links of TS 29.272; the suspect
and fragment links of TS 29.273; the four suspect links of TS 29.549 whose
declaration is not named after the clause of the sentence. Many of the wrong
links left score too well for the tool to show them. In TS 29.549 the
declarations are generated, so a wrong link there (for example the presence rule
of a query parameter attached to the whole operation) has to be fixed in
`tools/gen_ts29549_api.py` or `tools/gen_ts29549_proc.py`.

## What is left

* **Weak by construction.** Generated tables link a sentence to a row that only
  records a presence class, for example the `Condition` rows of TS 29.274: the
  condition text itself is not encoded. These are honest about it in their module
  docstring, but coverage counts them in full. The same holds for constants of
  redirect headers, `method = "get"` theorems and lists of parameter names.
* **More than four identifiers on a declaration** (the project rule): 735
  declarations carry 8,118 links, up to 106 on one. 5,793 of those links are in
  TS 24.501 and 1,066 in TS 38.413. `tools/check_req_links.py` checks only some
  directories, and does not see the form `@[req "A", req "B"]`.
* **Wrong links found in the sample and not edited**, because another thread was
  working on the specification: `REQ-24229-K.5.2.2-007`,
  `REQ-24229-R.2.2.1-027`, `REQ-24554-8.2.1.3.2.2-017`,
  `REQ-36423-8.3.3.2-023`. The threads owning these specifications were told;
  some may have fixed them since.
* **Sentences that are not requirements**, extracted from descriptive
  specifications: `REQ-38212-7.3.1.2.2-457`, `REQ-38212-6.3.2.4.1.2-042`,
  `REQ-38213-13-068`, `REQ-38213-9.1.2.1-268`. They are in both the numerator and
  the denominator of the coverage.
* About 5 % of the links, several thousand, are still expected to be wrong. They
  are not concentrated in one place, so finding them means reading.

## Rule when linking

Read the sentence of every identifier before linking it. Never hand out blocks of
consecutive identifiers to declarations.
