# F38212-1: reserved range of the antenna port table 7.3.1.1.2-18A overlaps its rows

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.1.2, Table 7.3.1.1.2-18A
  (`multipanelSchemeSDM` configured, `dmrs-Type` 2, `maxLength` 1, rank 3).
- **Kind**: specification error (editorial). **Severity**: low.
- **Text**: the table defines the values 0, 1, 2, 3 and 4 of the field and then reserves
  "3-15". The values 3 and 4 are both defined and reserved.
- **Reading**: the reserved range is meant to be "5-15", as in the other tables, where the
  reserved range starts right after the last defined value.
- **Witness**: `FiveGLean.TS38212.ul_18A_defect` (`FiveGLean/TS38212/AntennaPortChecks.lean`).
  Checked against the official `.docx`, so it is not a conversion artifact.
