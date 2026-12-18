# TS 38.425 frames: V3 resolution

1 high, 3 medium, 3 low; layouts, flag positions, field order, lengths and ranges had no divergence.

- F1 (high, 5.5.1-002 size limit): fixed, `Frame.sizeOk` and `Frame.sendable` state the 1018 octet rule.
- F4 (value ranges and `rqaiLenOk` are hypotheses of `wf`, not enforced by the codec): by design, the codec proves the round trip for well-formed values.
- F5 (computing total UL/DL delay, 5.5.3.48/49): behaviour of the node hosting PDCP, left to the procedure machines (clause 5.4).
- F2/F3 (New IE Flags extension bit, empty flags octet): the decoder ignores the extension bit and later flag octets as Future Extension (Annex A.1); the encoder never sends them.
- F6/F7: Future Extension is not modelled as data; reserved PDU types are rejected (the specification only reserves them).
