# Triage of the V3 review of TS 38.415

No high finding. One medium finding:

- F1 (REQ-38415-6.5.3.11-001): FIXED. `SetSender` / `setSender` (`FiveGLean/TS38415/Set.lean`) is a sender state machine that assigns the PSN: `sender_first_psn0` (first PDU of a set has PSN 0), `sender_after_epdu` (the next set restarts at 0), `sender_increment` (+1 within a set), `sender_psn_lt` (fits the field), `sender_set_numbering` (a set of n PDUs is numbered `psnSequence n`).

Low findings:

- F2 (PSI ordering): kept as a predicate; the text defines a value semantics ("Lower values shall indicate a higher importance with the exception that value 0 means that the sender cannot define the importance."), with no receiver behaviour to model.
- F3 (congestion `should`): kept; the text says "should include", so the sender may omit it and `ulSender` does not force it.
- F4: DISPUTED. The optional fields are defined as sent only on request: "the UL PDU SESSION INFORMATION frame may include an UL Available Bitrate field and/or a DL Available Bitrate field" under "If the Monitoring Request on Available Bitrate is requested"; the sender restricts them to the requested case.
- F5: kept; `DlPath.allowed` is a descriptive predicate not used by the machines.

Follow-up (configuration parameter): F4 is now the parameter `UlRequest.bitrateOnlyWhenRequested` (AMB-6504); the default keeps the reading argued above and the other reading is implemented and tested.
