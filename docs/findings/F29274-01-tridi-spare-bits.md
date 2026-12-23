# F29274-01: bit 3 of MM Context octet 'a' is both spare and TRIDI

TS 29.274 (Release 19), clause 8.38, EPS Security Context and Quadruplets (IE type 107).
Kind: contradiction between two paragraphs. Severity: low.

## Text

* One paragraph says that bits 3 to 8 of octet 'a' are spare, that the sender sets them to 0
  and that the receiver ignores them.
* The paragraph that follows says that the TRIDI flag is encoded in bit 3 of octet 'a' and is
  set to 1 when the UE is subscribed to receive time reference information.
* The figure of the clause shows TRIDI in that position.

## Why it matters

A receiver that follows the first paragraph drops the TRIDI subscription that the sender
signals with the second.

## Model

`FiveGLean.TS29274.Ie.triDistribution` reads bit 3, as the figure and the second paragraph do.

## Suggested change

Say that bits 4 to 8 of octet 'a' are spare.
