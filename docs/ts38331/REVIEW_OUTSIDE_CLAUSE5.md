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

## Second review

On 2026-12-23 a reader who had not written these models read the 824 links that
were then linked outside clause 5, each full sentence against the whole
declaration, and recorded the verdicts with `tools/validation.py`
(`validation/38331.tsv`).

| Verdict | Links |
|---|---|
| right | 721 |
| hollow (a part or a condition of the sentence missing) | 84 |
| wrong | 17 |
| no requirement of its own (lead-in) | 2 |

So about one link in eight that had passed the first review was still not right.
The main errors found: a CSI logging period counted in slots instead of resource
occasions, the PUCCH mapping pattern used for PUSCH repetitions, a
`keySetChangeIndicator` set to false taken as no new `KgNB`, pairs and resource
set limits too strict or too loose, a whole list entry kept when an optional
part of it missed a mandatory field, and absence markers of intermediate
releases not comprehended.

Three of the rejections (6.3.2-440, 444, 446, LTE CRS patterns) were errors of
the review itself: the model takes the upper bound as excluded and is right.
The links now point to a theorem that states it.

The declarations rewritten after this second review have again one reader, their
author. `tools/validation.py status --ts 38.331 --list` shows them as `stale` or
`coded`.

## Third review

On 2026-12-23 a third reader first drew a counter-check of the second review.
One of the first 15 links was hollow (6.3.2-313), so that batch is void, and the
reader read all the links outside clause 5 again.

| | Links |
|---|---|
| linked at the start | 804 |
| right | 750 |
| hollow | 49 |
| wrong | 2 |
| not judged, because the declaration was changed (8.4-001 to 003) | 3 |

So about one link in sixteen that had passed two reviews was still not right.
The main errors found:

- One sentence split over two declarations, each with half of it: the type 1
  configured grant lists, `bfd-and-RLM`, the capability indications for NE-DC
  and NR-DC.
- "Listed in the same order" checked as equal lengths only.
- A condition of the sentence missing: the expiry of T348, `subsequentCondReconfig`,
  the RRC state of an (e)RedCap UE, the support of PUCCH cell switching.
- A permission modelled as an obligation (7.1.1-002).
- Paging occasions only for adaptation counted for UEs that support it, against
  6.5-002.

Outside the links, `Framework.Compliant` required zero spare bits from later
versions too (8.4).

Two links were removed (UNLINKED.md) and several sentences now share one
declaration, so 796 links remain outside clause 5.

The validation tool then turned out to have shown the wrong context for sentences
that occur several times in a clause. The 69 links concerned were read again with
the right context: 68 right, 1 hollow (6.3.2-428, a rule for intra-slot PDCCH
repetition applied to every pair of linked search spaces), fixed. After
it, 748 of the 796 links are right in the third review, still to be
counter-checked, and 48 new or rewritten ones have to be read by another reader.

