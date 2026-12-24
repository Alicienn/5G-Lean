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


## Fourth review

On 2026-12-23 a fourth reader read the 48 links rewritten by the third review
(45 right, 3 hollow), then drew a counter-check of each of the two batches of
the third review. Each sample of 25 links held one defect (6.3.3-016 hollow,
6.6.2-008 wrong), so both batches are void and the reader read all the links
outside clause 5 again.

| | Links |
|---|---|
| linked at the start | 796 |
| right | 776 |
| hollow | 15 |
| wrong | 2 |
| no requirement | 3 |

One link in forty was not right. Six audited links of clause 4 had also been
judged without one of the lines that govern them; they were read again with all
of them and are right.

The errors and what was done:

- A condition or a case of the sentence missing: the synchronisation reference
  lists could be left out (6.2.2-064, 066, 067), the CLI measurement resources
  overrode one field where seven are listed (6.3.2-090), the extended cyclic
  prefix at 60 kHz (6.3.2-416).
- One split delay budget for all flows where each entry has its own
  (6.6.2-008).
- Theorems about `List.drop` that did not check the number of entries
  (6.3.3-014 to 019).
- The mapping of a PDU to an SDU modelled as the identity (8.2-002 to 005): the
  SDU is now octets, most significant bit first.
- Common parameters compared so that `controlResourceSetZero` and
  `searchSpaceZero` never had to agree with the MIB (6.3.2-475).
- Three lead-ins removed (UNLINKED.md).

The 17 links on the new or rewritten declarations have to be read by another
reader, and the batch of this review is still to be counter-checked. Clause 5 is
not covered here.

## Fifth review

On 2026-12-23 a fifth reader read the 17 links rewritten by the fourth review
(11 right, 6 hollow: 6.3.3-014 to 019) and counter-checked the two batches of
that review. The batch of clause 4 passed. In the batch of 776 links the 17th
link drawn was wrong (6.3.2-112), so the batch is void and all its links were
read again.

| The 776 links of the void batch | Links |
|---|---|
| right | 766 |
| wrong | 5 |
| hollow | 5 |

About one link in 80 that had passed the fourth review was still not right. All
sixteen rejected links are fixed; none was removed.

- 6.3.3-014 to 019: the SRS switching times counted every entry of `bandList`,
  where the sentences count the NR bands or the E-UTRA bands.
- 6.3.3-020: the order was an input of the model instead of the order of the NR
  band entries of `bandList`.
- 6.3.3-033: `sl-ParametersEUTRA1` to `3` were merged into one list.
- 6.2.2-053: one priority per preamble partition, where priorities are given per
  feature.
- 6.3.2-140, 320, 327: group B preambles chosen at the threshold itself, against
  TS 38.321 clause 5.1.2.
- 6.3.2-112: a permission modelled as an obligation.
- 11.2.3-004: a changed field was dropped from an inter-node message when
  something else was stated for it.
- 6.3.2-486, 487: a theorem that only restated a definition.

For theorems, this review applied one rule: a theorem that states the sentence
for the case the sentence names is right; a theorem whose statement is the whole
body of a definition is hollow.

## What is still missing outside clause 5

- 793 links, 776 audited. The other 17 are on declarations written or changed by
  the fifth reader and need another reader
  (`tools/validation.py status --ts 38.331 --list`).
- The batch of the fifth review still needs its counter-check, so these links
  are audited and not yet validated.
- The behaviour review of docs/VALIDATION.md is not recorded: it covers all links
  of the specification and lapses when one of them changes, while clause 5 is
  still being reviewed.
