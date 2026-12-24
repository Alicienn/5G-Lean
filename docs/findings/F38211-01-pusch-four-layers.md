# F38211-01: PUSCH layer mapping still says "up to four layers"

TS 38.211 (Release 19), clauses 6.3.1.1, 6.3.1.3 and 6.3.1.5.
Kind: paragraph not updated with the rest of the clause. Severity: low.

## Text

* Clause 6.3.1.1 allows up to two codewords.
* Clause 6.3.1.3 says that the modulation symbols of each codeword are mapped onto up to four
  layers according to Table 7.3.1.3-1.
* Clause 6.3.1.5 gives precoding matrices for eight antenna ports with up to eight layers.
* Table 7.3.1.3-1 has rows up to eight layers, with two codewords above four layers.

## Why it matters

A reader of clause 6.3.1.3 alone would reject a PUSCH transmission of five to eight layers, which
the other clauses define.

## Model

`FiveGLean.TS38211.LayerMap` follows the table and covers one to eight layers.

## Suggested change

Say "up to eight layers" in clause 6.3.1.3.
