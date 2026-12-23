# F38212-10: two different widths for the downlink assignment index of DCI format 0_2

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.1.3.
- **Kind**: contradiction (editorial). **Severity**: low: the sub-fields settle the width.

The field is introduced as "Downlink assignment index - 0, 1, 2 or 4 bits". Its first two cases
then read "0 bit if the higher layer parameter `downlinkAssignmentIndexDCI-0-2` is not
configured; 1, 2, 3, 4, 5 or 6 bits otherwise". The sum of the first (1 or 2 bits), second (0 or
2) and third (0, 1 or 2) indices can be 3, 5 or 6, which the first statement excludes.

- **Witness**: `FiveGLean.TS38212.WidthRules.dai02_present` (`DciWidthRules.lean`) and
  `daiWidths` (`Dci02.lean`).
