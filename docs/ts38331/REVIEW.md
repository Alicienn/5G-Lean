# TS 38.331 link review

State of the review of the `@[req]` links of NR RRC, 2026-12-23.

## What was re-read

Every declaration carrying TS 38.331 links, from clause 4 to annex D, was read
next to the sentences it claims, in sentence order, so that blocks of
consecutive ids spread over neighbouring declarations show up together. Clause 5
was read first, then the other clauses. The unlinked sentences appear in the
same listing.

The faults found were links shifted by one declaration, links on a declaration
that does not state the sentence, and links on descriptions or permissions with
no behaviour. They were moved, the missing behaviour was added, or the link was
removed (see `UNLINKED.md`).

## What was not checked

- The listing showed only the first 95 characters of a sentence and the first
  170 characters of a declaration. About half of the linked sentences are
  longer. The pass is good at finding a link on the wrong declaration, but not
  at finding a condition at the end of a sentence that the declaration leaves
  out.
- The review is not independent: it was not done by a second reader.
- It did not check the models against test vectors or traces.

## Measurement

A random sample of 120 links (`tools/align_links.py --sample 120 --seed 23`),
judged one by one after the first round of corrections:

| Verdict | Links | Share |
|---|---|---|
| the declaration states the sentence | 83 | 69 % |
| shallow: constant list, alias, identity, lead-in, permission | 33 | 28 % |
| wrong: the declaration does not state the sentence | 4 | 3 % |

The four wrong links were corrected afterwards. One of them belonged to a block
of ten shifted ids that the re-reading had missed, so more such blocks may
remain.

The sample before this review gave 75 % right, 18 % shallow and 7.5 % wrong. The
two samples are different and judged by the same reader; with 120 links, a
difference of a few points is noise. The drop in wrong links is the expected
effect of the review; the review did not set out to reduce shallow links.
