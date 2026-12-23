# F38212-6: TS 38.212 and TS 38.213 order the two fields of a DCI format 2_2 block differently

- **Specifications**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.3.3; TS 38.213 (Rel-19), clause 11.3.
- **Kind**: inconsistency between two specifications. **Severity**: high if read literally.

A block of DCI format 2_2 has a 2-bit TPC command and, with two power control adjustment
states, a 1-bit closed loop indicator.

- TS 38.212 lists "Closed loop indicator" first and "TPC command" second, and clause 7.3.1 maps
  fields to bits in the order in which they appear in the description.
- TS 38.213 says the closed loop index field "is appended to the TPC command field", for PUCCH
  and for PUSCH, so it comes second.

With three bits `100`, the first reading gives closed loop 1 and command 0, the second gives
command 2 and closed loop 0. Blocks without the indicator are read the same way.

- **Witness**: `FiveGLean.TS38212.GroupDci.dci22_layout_conflict`; agreement with one adjustment
  state: `dci22_layout_agrees_one_loop` (`FiveGLean/TS38212/GroupDci.lean`).
- **Likely intent**: the order of TS 38.212, which defines the bit mapping; "appended" in
  TS 38.213 would then only mean that the block carries both fields. This is a judgement, not
  something either text states.
