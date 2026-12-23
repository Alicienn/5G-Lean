# F38212-4: step 2A of the PUSCH multiplexing tests the first hop's count in every hop

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 6.2.7, step 2A.
- **Kind**: specification error (editorial). **Severity**: medium with frequency hopping.

Step 2A (CG-UCI without HARQ-ACK) loops over the hops `i`, but both tests of the loop body
compare `G^CG-UCI(i) - m_count^CG-UCI(1)` with the free elements of the symbol, while the
formulas for `d` and for the element count use `m_count^CG-UCI(i)`. Steps 2, 3 and 5 use
`(i)` everywhere.

In the second hop `m_count^CG-UCI(1)` already equals about half of the CG-UCI, so the clause
takes the sparse branch even when more elements are needed than the symbol has. The distance
`d` is then 0 and every modulation symbol is written on the first element.

- **Witness**: `FiveGLean.TS38212.UlschMux.cgUciLiteral_collides`
  (`FiveGLean/TS38212/UlschMux.lean`): 12 free subcarriers and 24 elements per hop give 24
  writes to subcarrier 0. Checked against the official `.docx`.
- **Likely intent**: `m_count^CG-UCI(i)` in both tests, as modelled by `pick`.
