# F36211-1: the 1.25 kHz MBSFN reference signal is not anchored to the carrier centre

* Clause: TS 36.211 V19.3.0, 6.10.2.2.2, compared with 6.10.2.2.1 and 6.10.2.2.3.
* Kind: suspected wrong constant. Severity: low.

For every other numerology of clause 6.10.2.2, the sequence element is chosen as
`m' = m + c (N_RB^max,DL - N_RB^DL)` where `c` is the number of reference symbols per
resource block divided by two. A given frequency around the carrier centre therefore carries
the same sequence element whatever the bandwidth:

| Subcarrier spacing | Reference symbols per resource block and symbol | `c` in the specification | `c` that anchors |
|---|---|---|---|
| 15 kHz and 7.5 kHz | 6 | 3 | 3 |
| 2.5 kHz | 18 | 9 | 9 |
| 1.25 kHz | 24 | 3 | 12 |

With 1.25 kHz the specification has `m = 0, ..., 24 N_RB^DL - 1` and
`m' = m + 3 (N_RB^max,DL - N_RB^DL)`. A receiver that knows a smaller bandwidth than the
transmitter then expects other sequence elements than those sent on the same subcarriers.

This is a finding only about consistency between the three clauses: the text is clear, and
an implementation that follows it interoperates when both sides use the same
`N_RB^DL`. `FiveGLean.TS36211.Crs.index_anchored_15`, `index_anchored_2p5` and
`index_not_anchored_1p25` are the machine-checked statements.
