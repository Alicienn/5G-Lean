# Triage of the blind reviews of TS 37.324, TS 38.340 and TS 38.314

## TS 37.324 (ts37324-sdap.json)

- F1 (medium): fixed. The entity takes a `Mode` (Uu, sidelink unicast, groupcast, broadcast); `State.mapRuleM` constructs end-marker control PDUs only on Uu and sidelink unicast (`Mode.endMarker`), proved by `mapRuleM_no_endMarker`, `#guard` tests for groupcast and broadcast.
- F2 (low): unlinked, not fixed. Header presence of an SL-DRB is an RRC configuration (`sdap-HeaderUL`) and RRC does not configure it for groupcast or broadcast; the entity models the configuration as given.
- F3 (low): disputed. 5.3.1 makes only the first end-marker bullet depend on "already established"; the model keeps configuration requests before establishment ignored (the entity does not exist yet, clause 5.1.1), which RAW does not contradict.
- F4 (low): kept. RAW is silent on PDUs for an unknown DRB or too short to parse; dropping them is the documented modelling choice.
- F5 (low): kept. Clearing the default DRB on release of that DRB follows from "remove all mappings"; no wire effect.
- F6 (low): kept. Re-establishment of an existing entity is not specified (RRC does not do it).

## TS 38.340 (ts38340-bap.json)

- F1 (high): fixed. Figure 6.2.3.x-1 (read with `tools/emf_text.py`): octet 1 = D/C, PDU type (4 bits), R R R. The type is now `code * 8` (bits 7..4); encoder, decoder, proofs (`field_octet1`, `decode_reserved`) and tests updated (polling `0x10`, BH RLF indication `0x18`, detection `0x20`, recovery `0x28`).
- F2 (medium): fixed. Clause 5.5 discards only a PDU whose BAP address is in no applied entry. `route` no longer implies discard; `unrouted` discards only when `addrKnown` is false (`unrouted_discard`), else the new output `noEgressLink` reports the case the TS leaves unspecified. Rerouting rules of 5.2.1.3 are unchanged. `#guard` tests added.
- F3 (medium): fixed. `DlMatch.pfxLen` holds an IPv6 address prefix length; `DlMatch.dstMatches` compares the leftmost bits for IPv6 packets (exact for IPv4). AMB-9415 resolved. `#guard` tests added.
- F4 (low): kept, ambiguous (AMB-9413): the default-UL bullets are conditional on non-F1-U in the text but the condition bullet does not distinguish traffic kinds.
- F5 (medium): fixed. The BH RLF indication and detection indication are "may": `Config.sendRlfIndication` and `Config.sendRlfDetection` choose whether the IAB-DU sends them; the recovery indication ("shall") still follows only on links where a detection was sent. `#guard` tests added.
- F6 (low): kept (AMB-9414), optional path, the clearing of the congested mark is a modelling choice.
- F7 (low): kept (AMB-9412), malformed-PDU strictness is a modelling choice.

## TS 38.314 (ts38314-l2meas.json)

- F1 (low): fixed. `meanActiveUesOver`, `maxActiveUesOver`, `meanInactiveContextsOver` and `maxInactiveContextsOver` tie the means and maxima to `sampleInstants T p` for a `Period` (at most 0.1 s); `#guard` tests added.
- F2 (low): kept. "should not be larger than 100" is a recommendation; it is encoded as the theorem `usagePct_le_100` giving the condition under which it holds.
