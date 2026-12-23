# TS 38.331 sentences of clause 5.3 left unlinked

These sentences were linked to the UE state machine before the audit of
2026-12-23, but no declaration states them: the action belongs to another layer
or protocol, or the model has no field for it. A link would overstate what is
formalized, so it was removed.

| Sentences | Action not modelled |
|---|---|
| 5.3.3.2-001, 5.3.13.2-001, 5.3.13.2-002 | validity of the essential system information before the procedure, and the lead-in of the initiation |
| 5.3.3.7-002, 5.3.3.8-003, 5.3.7.2-008, 5.3.11-002, 5.3.15.2-006 | MAC reset, release of the MAC configuration, RLC re-establishment |
| 5.3.3.4-033, 5.3.7.5-003 | the current cell becomes the PCell (cell identities are not modelled) |
| 5.3.3.4-054 | NAS message carried by `RRCSetupComplete` |
| 5.3.3.4-018 | cell group configuration of `masterCellGroup` at `RRCSetup` (the model's message has no `masterCellGroup`; the link pointed at a timer step) |
| 5.3.4.3-002, 5.3.4.3-003, 5.3.4.3-005, 5.3.4.3-006, 5.3.4.3-008 | derivation of the AS keys and ciphering configuration of lower layers |
| 5.3.7.5-004, 5.3.7.5-006, 5.3.7.5-007, 5.3.13.4-024 | AS key update and derivation |
