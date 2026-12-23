# F38212-8: a codebook index row of Table 6.3.1.1.2-10C names the wrong CRI

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 6.3.1.1.2.
- **Kind**: copy and paste slip in a table. **Severity**: low.

## The text, read on the rendered page

Table 6.3.1.1.2-10C, the block of the M-th reported CRI: "PMI wideband information fields X2
for the M-th reported CRI, from left to right as in Tables 6.3.1.1.2-1, or codebook index for 2
antenna ports for the first reported CRI according to Clause 5.2.2.2.1".

The corresponding rows of Table 6.3.2.1.2-4C name the same CRI in both alternatives, and so does
the row of the first reported CRI in Table -10C.

Conclusion: the codebook index of this row is the one of the M-th reported CRI. A report with 2
antenna ports built from the printed words would send the index of the first CRI twice.

- **Witness**: the generator `tools/gen_ts38212_two_part.py` accepts two different CRIs in one
  sentence for this row only, and `FiveGLean.TS38212.Csi.TwoPart.widebandMulti` uses the M-th.
