# F38212-6: TS 38.212 and TS 38.213 order the two fields of a DCI format 2_2 block differently

- **Specifications**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.3.3; TS 38.213 (Rel-19), clause 11.3.
- **Kind**: inconsistency between two specifications. **Severity**: medium.

A block of DCI format 2_2 has a 2-bit TPC command and, with two power control adjustment
states, a 1-bit closed loop indicator.

## The two sentences, read in the Word files (38212-j40, 38213-j50)

- TS 38.212, clause 7.3.1: "Each field is mapped in the order in which it appears in the
  description, [...] with the first field mapped to the lowest order information bit".
  Clause 7.3.1.3.3 then gives "the following fields defined for each block": first "Closed loop
  indicator - 0 or 1 bit", then "TPC command - 2 bits". So the list is not a free enumeration:
  its order is the bit order, and the indicator comes first. (Clause 7.3.1.3.4, format 2_3,
  lists the TPC command before the closed loop indicator.)
- TS 38.213, clause 11.3, for PUCCH and again for PUSCH: "a closed loop index field that is
  appended to the TPC command field in DCI format 2_2". The index comes after the command. The
  same clause configures the position in the DCI as that of "a first bit for a TPC command
  field", which fits a block that starts with the command.

Conclusion: the texts disagree as written. With the three bits `100`, TS 38.212 gives closed
loop 1 and command 0, TS 38.213 gives command 2 and closed loop 0. Blocks without the indicator
are read the same way. What deployed products do was not checked.

- **Witness**: `FiveGLean.TS38212.GroupDci.dci22_layout_conflict`; agreement with one adjustment
  state: `dci22_layout_agrees_one_loop` (`FiveGLean/TS38212/GroupDci.lean`).
- **Likely intent**: the order of TS 38.212, which defines the bit mapping, with a loose use of
  "appended" in TS 38.213. This is a judgement, not something either text states.
