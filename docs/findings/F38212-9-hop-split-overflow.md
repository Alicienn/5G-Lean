# F38212-9: without UL-SCH, the split between frequency hops can overfill hop 2

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 6.2.7, PUSCH with frequency hopping and
  without UL-SCH.
- **Kind**: specification error (corner case). **Severity**: low: it needs a PUSCH that the UCI
  overloads.

The clause sizes hop 1 and gives hop 2 the remainder of each kind of UCI. Nothing bounds that
remainder by the number of resource elements of hop 2. Numbers below are resource elements;
`M1`, `M2` are the elements of the hops and `M3` those of hop 1 from the first HARQ-ACK symbol.

1. **Two odd halves.** With `M1 = M2 = M3 = 72`, 25 elements of HARQ-ACK (more than 2 bits) and
   CSI part 1 taking the 119 others, hop 1 gets 12 + 59 and hop 2 gets 13 + 60 = 73.
2. **HARQ-ACK cut at `M3`.** With `M1 = M2 = 72`, `M3 = 48`, 120 elements of HARQ-ACK and 12 of
   CSI part 1, hop 1 gets 48 HARQ-ACK elements, so hop 2 gets the other 72 and also 6 of
   CSI part 1: 78 elements. CSI part 2 has 12 elements in all, but its hop 1 share
   `M1 - G^ACK(1) - G^CSI-part1(1)` is 18.
3. **Reserved elements.** With at most 2 HARQ-ACK bits, 5 reserved elements and CSI part 1
   taking the 139 others, CSI part 1 of hop 2 is 70, which with the 3 reserved elements of hop 2
   is 73.

The procedure of the clause stops at the last symbol of the PUSCH, so the coded bits that do
not fit are not mapped.

- **Witnesses**: `hop2_overflow_odd`, `hop2_overflow_cap` and `hop2_overflow_reserved` in
  `FiveGLean/TS38212/UlschHops.lean`. `ackCsi_fits` and `ackCsi_small_fits` show that hop 2 is
  large enough while CSI part 2 gets an element and the cap `M3` is not reached.
- **Source**: the formulas with `M1`, `M2`, `M3` are images in the official `.docx`; they were
  read on the rendered pages.
