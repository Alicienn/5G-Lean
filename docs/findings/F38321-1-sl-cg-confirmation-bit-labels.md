# F38321-1: the Sidelink Configured Grant Confirmation figure has no bit for grant index 0

* Clause: TS 38.321 V19.5.0, 6.1.3.34, figure 6.1.3.34-1.
* Kind: editorial contradiction. Severity: low.

The text of 6.1.3.34 says that field `C_i` confirms the configured grant whose
`sl-ConfigIndexCG` (or `sl-PRS-ConfigIndexCG`) is `i`. In TS 38.331 both
parameters have the type `SL-ConfigIndexCG-r16 ::= INTEGER
(0..maxNrofCG-SL-1-r16)` with `maxNrofCG-SL-1-r16 = 7`, so the indices are 0 to
7. Figure 6.1.3.34-1 labels the eight bits `C8` to `C1`: a grant with index 0
has no field, and field `C8` refers to an index that cannot be configured.

The Lean model follows the text and the value range: bit `i` of the octet (the
rightmost bit is bit 0) is the confirmation of grant index `i`. The labels of the
figure should read `C7` to `C0`.

Found while comparing the control element layouts with the figures.
