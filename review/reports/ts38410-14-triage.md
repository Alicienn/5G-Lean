# Triage of the V3 review of TS 38.410, 38.411, 38.412 and 38.414

No high finding. Medium findings, each fixed in the Lean or disputed with a verbatim quote:

- F1 (REQ-38410-4.1-002): FIXED. `AccessPoint.conforms` is now the conjunction of the TS 38.411 layer 1 check (`l1Ok`), the TS 38.412 checker of every NG-C interface, the TS 38.414 checker of every NG-U interface and the TS 38.413 AP ID table consistency of every NG-C interface instance (`apTableOk`, `apTableOk_consistent`); `AccessPoint.conforms_iff` states the conjunction. NG-U packet-level checks and the NGAP message-level receivers stay separate models (they need traces, not a static configuration).
- F4 (REQ-38412-7-010): DISPUTED. The pair is a pair of stream identifiers that may be reserved on more than one association. Quote (raw/38/38412/7.md): "A single pair of stream identifiers shall be reserved over at least one SCTP association for the sole use of NGAP elementary procedures that utilize non UE-associated signalling." The same stream number on several associations is the same pair reserved over several associations ("at least one"); association ids are already checked where they matter (`streamSharedByKinds`, `reservationUnknownAssoc`, `reservationRestricted`). No change.
- F5 (REQ-38412-7-009): FIXED in `FiveGLean/TS38412/Machine.lean`. Every non UE-associated or UE-associated message on a pending TNLA is reported (`pendingCheck`, `DViol.msgBeforeRanConfigUpdate`, `pending_msg_reported`). A TNLA is additional only when multiple endpoints are supported (`cfg.caps.multiEndpoints`, `no_multi_no_pending`) and it is not established at the AMF's request (`Assoc.dynamic`, `amf_requested_not_pending`). Basis: "When the configuration with multiple SCTP endpoints per NG-RAN node is supported and the NG-RAN node wants to add additional SCTP endpoints, the RAN configuration update procedure shall be the first NGAP procedure triggered on an additional TNLA".
- REQ-38412-7-016: FIXED (modelled, no longer waived). `Ev.congestion`, `St.congested`; `congestion_optional` proves the indication is informative: it reports no violation on an established association and changes no message check.

Low findings:

- F2: DISPUTED, both sentences are `may` (quote: "this may trigger the NG-RAN node to request the UE Radio Capability from the UE"); the class theorems are the formalization, nothing to force.
- F3: kept. The values are the IANA assignments the text points to ("is assigned by IANA"), documented as parameters of `TransportParams` in the TS 38.412 waivers.
- F6: DISPUTED. The reported violation is the `shall` part: "the NG-RAN node shall use one SCTP association and one SCTP stream"; `ueEnd` is the end of "the communication of the UE-associated signalling" in the same sentence.
- F7: DISPUTED. Quote: "the AMF may request the NG-RAN node to restrict the usage of SCTP association for certain types of NG-C signalling." A reservation for a kind on an association that excludes the kind contradicts the restriction when it is requested.
- F8, F9: kept as documented abstractions (port 2152 of TS 29.281 which the text refers to, DSCP and address well-formedness as wire-level sanity checks); see the Waivers files.

Follow-up (configuration parameters): the readings disputed above (F2, F4, F6, F7) are now selectable parameters with both readings implemented, tested and proved: `TransportParams.pairScope` (AMB-6501), `restrictionBinds` (AMB-6502), `ueRebindIsShall` (AMB-6503) and `RadioCapReading` (AMB-6505). The defaults keep the readings argued above.
