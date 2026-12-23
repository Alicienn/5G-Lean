# TS 38.331 link review outside clause 5

Review of 2026-12-23 of the `@[req]` links of clauses 4, 6 to 12 and annex D.

## What was done

Each of the 855 links was read with the whole sentence of the specification
against the whole declaration. A link was judged:

| Verdict | Meaning | Links |
|---|---|---|
| right | the declaration states the sentence, with its conditions and values | 489 |
| partial | part of the sentence or of a condition was missing | 135 |
| wrong | the declaration did not state the sentence, or stated it wrongly | 114 |
| hollow | constant list, alias, identity or pass-through | 117 |

Every link that was not right was fixed: the model was rewritten, the link was
moved to a declaration that states the sentence, or it was removed (56 links,
listed in UNLINKED.md). One link was added.

## What was not checked

- The new and rewritten declarations have one reader, their author. They need an
  independent second reading.
- The links judged right were read once.
- No test vectors or traces exercise these models.
- Conditions that a sentence leaves to another specification are inputs of the
  models. Two were taken from their source and read there: the pairing of the
  LTE CRS pattern lists per CORESET pool (TS 38.214 clause 5.1.4.2) and the
  SS/PBCH block index of a candidate with shared spectrum (TS 38.213
  clause 4.1).
- Clause 5 is reviewed separately (REVIEW.md).
