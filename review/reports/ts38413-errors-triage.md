# Triage of the V3 review of NGAP error handling (TS 38.413 clause 10)

- F1 (REQ-38413-10.2-001, should): fixed. `Policy.initiateEIOnTransferSyntax` models a receiver that does not initiate the Error Indication.
- F2 (REQ-38413-10.5-005): fixed. `Receiver.receiveUe` applies the AP ID check of clause 10.6 before any other handling.
- F3 (REQ-38413-10.6-001, 10.6-003): fixed. `apReceive` takes the cause value and returns it with the received AP IDs.
- F4 (first returned message with a known local AP ID): kept. The text only covers an unknown local AP ID; a repeated or inconsistent first returned message is treated like any other message (recorded in AMB-6002).
- F5, F6 (unsupported IEs and the order/presence checks): kept. Clause 10.3.2 says an IE that is not supported is not comprehended, so a missing or misplaced unsupported IE cannot be an error of the receiver.
- F7 (IE groups): accepted. Comprehension is per IE identifier; typed per-message views (next PRs) refine it for groups.
