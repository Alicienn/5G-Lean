# F38214-2: the limit of 8 activated TCI states contradicts 8 codepoints with two states

* **Spec:** TS 38.214 V19.5.0 (Rel-19), clause 5.1.5.
* **Kind:** inconsistency (wording).
* **Severity:** low.

## What the clause says

* For a UE supporting two TCI states in a codepoint, the activation command maps
  "up to 8 combinations of one or two TCI states" to the codepoints of the DCI field
  'Transmission Configuration Indication'.
* The next sentence says "The UE is not expected to receive more than 8 TCI states in
  the activation command."

## Consequence

Eight codepoints with two states each carry up to 16 TCI states, which the second
sentence excludes if it counts states. It is consistent only if it counts codepoints
(combinations), which the first sentence already bounds.

## Modelling

`activationOk` (`FiveGLean/TS38214/Tci.lean`) bounds the codepoints to 8. The second
sentence is not linked, since the Lean declaration does not bound the number of states.

## Suggested resolution

Replace "more than 8 TCI states" with "more than 8 combinations of TCI states", or delete
the sentence.
