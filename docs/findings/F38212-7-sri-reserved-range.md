# F38212-7: a reserved range of Table 7.3.1.1.2-30B ends beyond the width of the SRI field

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.1.2.
- **Kind**: error in a table. **Severity**: low.

## The text, read on the rendered page

Table 7.3.1.1.2-30B (non-codebook PUSCH, `N_SRS > 4`, `Lmax = 3`), column `N_SRS = 7`: index 62
is the last set of SRS resources, and the next row reads "63-127, reserved".

The field description gives the SRI indication `ceil(log2(sum over k = 1..min(Lmax, N_SRS) of
C(N_SRS, k)))` bits. For `N_SRS = 7` that is `ceil(log2(7 + 21 + 35)) = ceil(log2 63) = 6` bits, so
the largest index is 63.

Conclusion: the entry should read "63". An implementation that follows the field width is not
affected: the indices 64 to 127 cannot be transmitted.

- **Witness**: `FiveGLean.TS38212.Sri.table30B_reserved_exceeds_field`
  (`FiveGLean/TS38212/SriIndication.lean`). The other SRI indication cells of Tables
  7.3.1.1.2-28 to -31F that the generator reads agree with the field width and with the order of
  the sets (`FiveGLean/TS38212/SriTableRows.lean`).
