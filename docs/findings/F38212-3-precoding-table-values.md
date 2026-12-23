# F38212-3: values of four precoding information tables

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.1.2.
- **Kind**: specification errors (editorial). **Severity**: low, but a decoder written from
  the printed ranges would treat some values as both valid and reserved.

| Table | Column | Printed text | Likely intent |
|---|---|---|---|
| 7.3.1.1.2-5I | `maxRank = 5` | last value 667, then reserved "698-1023" (668 to 697 undefined) | reserved "668-1023" |
| 7.3.1.1.2-5J | `maxRank = 2` | value 303 defined, reserved "303-511" | reserved "304-511" |
| 7.3.1.1.2-5L | `maxRank = 2` | value 119 defined, reserved "119-127" | reserved "120-127" |
| 7.3.1.1.2-5L | `maxRank = 4` | reserved "704-1024" in a 10 bit field | reserved "704-1023" |
| 7.3.1.1.2-5S | `maxRank = 6` | values 944 to 946 defined, reserved "944-1023" | reserved "947-1023" |

- **Witness**: `FiveGLean.TS38212.pmi_defects`, `pmi_filled` and `pmi5I_defect`
  (`FiveGLean/TS38212/PrecodingChecks.lean`). Checked against the official `.docx`.
