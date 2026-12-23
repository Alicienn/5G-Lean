# F38212-2: values missing from the antenna port table 7.3.1.1.2-23A

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.1.2, Table 7.3.1.1.2-23A
  (`dmrs-Type` 2, `maxLength` 2, rank 5).
- **Kind**: specification error (editorial). **Severity**: low.
- **Text**: the table defines the values 0 and 1 and then reserves "12-31". The values 2 to
  11 of the 5-bit field are neither defined nor reserved.
- **Reading**: the reserved range is meant to be "2-31", as in the neighbouring rank 6 table
  7.3.1.1.2-23B.
- **Witness**: `FiveGLean.TS38212.ul_23A_defect` (`FiveGLean/TS38212/AntennaPortChecks.lean`).
  Checked against the official `.docx`, so it is not a conversion artifact.
