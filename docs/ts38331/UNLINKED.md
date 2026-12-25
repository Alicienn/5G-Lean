# TS 38.331 sentences left unlinked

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

## Removed with the hollow links

These were linked to identity functions, constant names or permissions, which
formalized nothing.

| Sentences | Why |
|---|---|
| 5.5.3.3-001, 5.5.3.3-002, 5.10.3.1-002, 11.1-001, 11.2.2-007, 5.2.2.4.10-001, 5.3.5.18.1-003, 6.3.2-267, 6.3.2-495, 6.5-001 | permissions, for the network or the UE |
| 6.3.2-009, 6.3.2-403, 6.3.2-515, 6.3.2-259, 6.3.2-410, 6.3.2-034 | flags whose action is in PDCP, RLC or MAC |
| 5.3.5.13.8-073, 5.3.5.18.6-001, 5.8.9.3-001, 5.8.9.3-002, 5.8.9.4.1-002, C-001 | lead-ins of a list |
| 5.7.3.5-026, 5.7.4.3-158, 5.7.4.3-164 | a name or a submission, with no condition or content modelled |
| 6.3.2-201, 6.3.2-268, 8.1-001, 9.2-001, 5.3.10.5-002, 5.7.10.3-050, 5.7.10.5-020, 5.7.10.5-023 | the declaration did not state the sentence |

## Removed by the re-read of 5.2.2.4

| Sentences | Why |
|---|---|
| 5.2.2.4.1-001, 5.2.2.4.2-001, 5.2.2.4.3-001, 5.2.2.4.5-001, 5.2.2.4.7-001, 5.2.2.4.8-001, 5.2.2.4.9-001, 5.2.2.4.11-001, 5.2.2.4.12-001, 5.2.2.4.13-001, 5.2.2.4.17-001, 5.2.2.4.19-001, 5.2.2.4.19-007, 5.2.2.4.20-001, 5.2.2.4.21-001, 5.2.2.4.25-001, 5.2.2.4.28-001 | lead-ins of a list |
| 5.2.2.4.9-003, 5.2.2.4.9-010, 5.2.2.4.9-015 | "continue reception of SIB8": no state of its own is modelled |
| 5.2.2.4.14-001, 5.2.2.4.15-001, 5.2.2.4.18-001 | delegations to TS 36.331 SIB21 and SIB26 and to TS 38.304, which are not modelled |
| 5.2.2.2.1-006, 5.2.2.2.2-011, 5.2.2.3.1-001, 5.2.2.3.2-001, 5.2.2.5-001, 5.2.2.6-001 | lead-ins of a list |
| 5.2.2.3.3-043, 5.2.2.3.4-001, 5.2.2.3.5-001, 5.2.2.3.6-001 | lead-ins of a list |
| 5.3.3.4-071 | a permission: the UE may include `ul-RRC-Segmentation` |
| 5.2.1-001, 5.2.2.2.2-006 | a permission for the network and a statement of what the UE might not receive |
| 5.2.2.3.2-014 | a delegation to clause 5.2.2.4, whose actions are linked there |

## Removed by the sentence-by-sentence re-read

The declaration carrying each of these did not state it.

| Sentences | Why |
|---|---|
| 5.2.1-002, 5.3.5.13.1-001, 5.8.10.1-001, 5.10.3.1-001 | permissions, for the network or the UE |
| 5.3.5.18.1-001, 5.3.5.18.1-002, 5.8.10.1-002, 6.2.2-060, 6.3.2-230, 6.3.2-240, 6.3.2-244, 6.3.2-274, 6.3.2-292, 6.3.2-431, 11.2.2-005 | descriptions of an IE or a field, with no behaviour |
| 5.8.9.4.1-001, 5.10.1.1-001, 6.3.2-235, 6.3.2-271, 6.3.2-289, 6.3.2-316, 6.3.2-508, 6.3.2-509 | statements about the network or about contents that are not modelled |
| 5.3.5.18.1-004 | lead-in of a list |
| 6.3.2-092 | the reference signal of event evaluation is not modelled |
| 5.8.9.8.2-019 | a submission, with no content modelled |
| 6.3.2-046, 6.3.2-047, 6.3.2-049 | the use of the indicated beam and timing advance is not modelled |

## Removed by the review outside clause 5

Every link outside clause 5 was compared, full sentence against full
declaration, on 2026-12-23 (REVIEW_OUTSIDE_CLAUSE5.md). These sentences lost
their link; the other links that did not state their sentence were rewritten or
moved.

| Sentences | Why |
|---|---|
| 6.1.2-001, 6.1.2-004, 6.1.2-007, 6.1.2-012, 6.2.2-001, 6.2.2-002, 6.2.2-019, 6.2.2-021, 6.2.2-073, 6.3.1-010, 6.3.1-011, 6.3.2-010, 6.3.2-014, 6.3.2-015, 6.3.2-025, 6.3.2-026, 6.3.2-059, 6.3.2-060, 6.3.2-065, 6.3.2-096, 6.3.2-114, 6.3.2-138, 6.3.2-199, 6.3.2-200, 6.3.2-241, 6.3.2-243, 6.3.2-247, 6.3.2-424, 6.3.2-510, 6.3.4-008, 6.3.4-009, 6.3.6-001, 6.3.6-003 | the declaration was a list, a name or a pass-through, and no behaviour can be stated |
| 6.1.2-006, 6.3.2-017, 6.3.2-197, 6.3.2-317, 6.3.2-326, 6.3.3-041, D-008 | the behaviour is not modelled |
| 6.2.2-069, 6.3.1-017, 6.3.2-208, 6.3.2-209, 6.6.2-007 | permissions, with no condition that the model could state |
| 6.3.1-015, 6.3.2-312, 6.3.2-436, 6.3.5-017, 6.6.2-005, 6.6.2-006 | dummy fields and constants |
| 6.3.2-123, 6.3.2-124, 11.2.2-001, 11.2.2-002, 11.2.2-008 | descriptions of a field and cross references, with no behaviour |

## Removed after the random sample of 120 links

- Bare lead-in sentences of clause 5 ("The UE shall:", "Upon initiating the
  procedure, the UE shall:", "The UE shall set the contents of ... as
  follows:") carry no rule: their links were removed (about 200 ids). The
  lead-ins of 5.5.2.9 and 5.5.3.2 stay linked, because the formula that follows
  them has no requirement id of its own.
- 5.9.3.2-001 and 5.9.3.2-002 give examples of when the procedure may start
  (permission).
- 5.8.9.1.10-060 configures the MAC logical channel of 9.1.1.4, which is not
  modelled. 5.8.9.1.10-063 is the lead-in of the modification steps.


## Removed by the second review outside clause 5

| Sentences | Why |
|---|---|
| 10.2-001, 10.4-001 | lead-ins of a list |
| 6.3.5-006 | the unit of the sidelink DRX timers is not modelled: the declaration was an addition |

## Removed by the re-read of clauses 5.7 and 5.8

Each declaration was compared with the whole sentence and the conditions above
it. Many were rewritten; these sentences were left without a link.

| Sentences | Why |
|---|---|
| 5.7.1.3-001 and -018, 5.7.3.5-078 and -084, 5.7.4.3-032 and -044, 5.7.6.3-001, 5.7.8.1-001 and -014, 5.7.9.2-001, 5.7.10.4-001, 5.7.10.5-001, 5.7.10.6-001, 5.7.10.7-001, 5.7.17-001, 5.7.20-001 | lead-ins and trigger headers; 5.7.9.2-001 also carries the UE capability to store mobility history, which the model does not hold |
| 5.8.3.3-001, 5.8.5.3-001, 5.8.6.2-001, 5.8.6.3-001, 5.8.7-001, 5.8.8-001, 5.8.9.1.10-053, 5.8.9.2.3-001, 5.8.9.2.4-001, 5.8.9.3-019 and -027, 5.8.9.4.2-001, 5.8.9.5-016, 5.8.9.7.2-001 and -004, 5.8.9.8.2-001, -010, -015, -020 and -023, 5.8.9.8.3-001 and -016, 5.8.9.9.2-001, 5.8.9.9.3-001, 5.8.9.9.4-001, 5.8.9.10.3-001, 5.8.9.10.4-001, 5.8.9.11.2-001, 5.8.10.5.1-001, 5.8.13.2-001, 5.8.13.3-001, 5.8.14.2-001, 5.8.15.2-001, 5.8.16.2-001, 5.8.16.3-001, 5.8.17.2-001, 5.8.17.4-001, 5.8.18.3-001, 5.8.19.2-001, -004 and -007 | lead-ins and trigger headers |
| 5.7.2.3-004, 5.7.2.4-006 and -009, 5.7.3.5-032 and -093, 5.7.14.3-007, 5.8.9.2.3-004, 5.8.9.2.4-006, 5.8.9.4.3-019, 5.8.9.8.2-009, -014, -022, -025 and -028, 5.8.9.9.2-005, 5.8.9.10.3-006, -014 and -017, 5.8.9.11.2-005, 5.8.9.11.3-004, 5.8.10.5.1-010 | "submit to lower layers" with nothing modelled for it |
| 5.8.9.1.1-002 to -019 | list of what `RRCReconfigurationSidelink` may be used for; the behaviour is in the clauses it points to |
| 5.7.3.5-027, 5.7.8.1-013, 5.7.8.2-001, 5.8.10.3.1-005, 5.8.10.3.2-003 | references to another clause or specification |
| 5.7.10.2-001, 5.7.14.3-003 and -006, 5.8.9.6.1-001, 5.8.10.3.2-001, 5.8.10.3.1-001 | requirements on the network, permissions and descriptions |
| 5.7.1.3-003 and -004 | the reference time formula is not given by the clause |
| 5.8.10.2.5-004, 5.8.10.2.7-002, 5.8.3.3-010 | the models keep identities only: the configured values and the Tx profile are not held |
| 5.8.6.2-002, 5.8.8-002, 5.8.9.7.2-008, 5.8.18.3-008 | header, resource pool list, or condition of a period that no declaration states |

Sentences 5.7.10.7-022 to -027 were linked one declaration off (the
`choCandidate` flag, the fulfilment order and the candidate identities pointed at
each other's declarations). They are now on the right ones.

## Removed by the re-read of clauses 5.9 and 5.10

| Sentences | Why |
|-----------|-----|
| 5.9.1.1-002 and -003 | describe what the network may put in the MCCH message and system information; no UE rule |
| 5.9.3.3-001, 5.9.3.4-001, 5.10.3.2-001, 5.10.3.3-001 | lead-ins |

## Removed by the re-read of clauses 5.1, 5.4 and 5.6

| Sentences | Why |
|-----------|-----|
| 5.1.2-004 | terminology ("radio bearer" covers SRB, DRB and MRB), encoded as a constant list only |
| 5.3.5.1-001, 5.3.5.2-001 | what the network may do; no UE rule |
| 5.4.3.4-001 | lead-in |
| 5.6.1.2-001 | requirement on the network, encoded as the identity function |

## Removed by the re-read of clause 5.3 (LTM and subsequent CPAC)

| Sentences | Why |
|-----------|-----|
| 5.3.5.13.8-001, -028 and -031 | lead-ins |

## Removed by the second batch of clause 5.3

| Sentences | Why |
|-----------|-----|
| 5.3.5.18.7-001 | lead-in |

## Removed by the third batch

| Sentences | Why |
|-----------|-----|
| 5.2.2.2.2-001 | says when repetitions may occur; no UE rule |
| 5.3.5.5.4-001, 5.3.5.5.11-001, 5.3.5.5.12-001, 5.3.5.5.13-001, 5.3.5.13.3-001 | lead-ins |
| 5.3.5.13.1-002, 5.5.1-031, 5.5.1-032 | what a configuration may contain; no UE rule |

## Removed by the fourth batch

| Sentences | Why |
|-----------|-----|
| 5.5.2.9-001, 5.5.3.2-001, 5.5.5.1-002, 5.5.5.2-001, 5.5.5.3-001, 5.5.7.1-002, 5.5.7.1-009, 5.5.7.1-024, 5.5.7.1-042, 5.5.7.1-045 | lead-ins |
| 5.5.1-033, 5.5.3.1-002, 5.5.3.4-001 | what the network may configure; no UE rule |

## Removed by the third review outside clause 5

| Sentences | Why |
|---|---|
| 6.3.2-299, 6.3.2-313 | the sentences bound the pathloss reference signals by `maxNrofPUCCH-PathlossReference-RSs` and `maxNrofPUSCH-PathlossReferenceRSs` (4), while the list extensions of later releases hold up to 64: the text and the ASN.1 do not agree, and the declaration compared two free numbers |

## Removed by the fourth review outside clause 5

| Sentences | Why |
|---|---|
| 10.3-001, 10.4-006, 10.5-001 | lead-ins |

## Removed by the first review of clause 5.3

| Sentences | Why |
|---|---|
| 5.3.2.3-001, 5.3.3.8-001, 5.3.6.3-001, 5.3.7.3-008, 5.3.7.6-001, 5.3.8.5-001, 5.3.10.2-001 | lead-ins |
| 5.3.1.1-005 | the network may refuse a resume or suspend again at once; the gNB model has no answer to a resume |
| 5.3.1.2-001 | lists ways the network may avoid reusing a key stream; no behaviour is modelled |
| 5.3.6.3-006 | the counter check model builds the content of the response and does not submit a message |
| 5.3.7.5-033 | "the procedure ends"; nothing to model |
| 5.3.9.2-001 | forbids a release for power saving; power saving is not modelled |
| 5.3.4.3-004 | asks the lower layers to verify the command with a given algorithm and key; the UE machine only takes the result of the check |

## Removed by the first review of clauses 5.3.13 to 5.3.15

| Sentences | Why |
|---|---|
| 5.3.13.8-001, 5.3.13.8-004, 5.3.13.12-001 | lead-ins |
| 5.3.13.3-017 | tells the UE to perform cell reselection; the model takes the reselection as an input |

## Removed by a counter-check of clause 6.6.1

| Sentences | Why |
|---|---|
| 6.6.1-002 | the `SCCH-Message` class goes from a UE to a UE, for unicast; a `Route` holds the sender and the logical channel only, so neither the receiving UE nor the restriction to unicast is stated |

## Removed by the full re-read of a failed counter-check batch

| Sentences | Why |
|---|---|
| 4.2.1-002 | the sentence places the DRX for PTM broadcast at lower layers; `drxInState` gives the kinds of DRX per state, not the layer that configures them |
| 4.2.2-002 | the sentence permits SRB2 after AS security activation; `srb2ConfigurationValid` turns the permission into a prohibition |
| 6.1.3-002 | the sentence recommends that `Need M` is not used in entries of these lists; only the fallback to `Need R` is stated |
| 6.3.2-465, 6.3.2-466 | the number of entries in a row is a recommendation; `rateMatchIndication` and `srsRequestIndication` ignore a row of another length |
| 6.3.2-467, 6.3.2-470 | the number of entries in a row is a recommendation; `JointTable.Valid` is part of `ServingCellDedicated.Valid`, which turns it into a rejection |
| 12-002 | the sentence is about a message included in `DLInformationTransferMRDC`; no message type appears in the model of the processing delay |
| 11.2.3-006 | the candidate cell lists of `CG-Config` and `CG-ConfigInfo` are not modelled; a negated flag does not state the sentence |

## Removed by the review of clauses 5.8 to 5.10

| Sentences | Why |
|---|---|
| 5.8.5.2-001 | The condition that the UE is transmitting sidelink communication, discovery or positioning is not tested |
| 5.8.5.2-002 | The synchronisation frequency list conditions are folded into one free Boolean and the content of the transmission is not stated |
| 5.8.5.2-003 | The preconfiguration conditions are folded into free Booleans and the content of the transmission is not stated |
| 5.8.5.3-002, 5.8.5.3-003, 5.8.5.3-004, 5.8.5.3-005, 5.8.5.3-006, 5.8.5.3-007, 5.8.5.3-008, 5.8.5.3-009 | The condition of a covered or listed frequency is not tested: only select distinguishes the cases |
| 5.8.5.3-010 | No SyncRef UE is selected: the reference is an input although the library models the selection of 5.8.6 |
| 5.8.5.3-012, 5.8.5.3-016 | The theorem states only that the timing differs, not that the slot is of allocation 1 or 2 |
| 5.8.5.3-017 | The theorem states only the range: neither the uniform draw nor the condition of no identity drawn before |
| 5.8.5.3-018 | The condition that no identity has been randomly selected before is not tested |
| 5.8.6.2-003, 5.8.6.2-004, 5.8.6.2-005 | The condition that no sl-SyncFreqList is configured, or that none of the selected frequencies is in it, is not tested |
| 5.8.6.2-013 | The reliability of GNSS is not tested |
| 5.8.6.2-017, 5.8.6.2-024 | The theorem leaves out other UEs of this group, such as SLSSID 337 with inCoverage true |
| 5.8.8-003, 5.8.8-004, 5.8.13.3-002, 5.8.13.3-003 | The timer and pool conditions are folded into one Boolean and the parent conditions are tested only by the caller |
| 5.8.8-005, 5.8.8-006, 5.8.8-007, 5.8.8-008, 5.8.8-009, 5.8.13.3-004 | The parent conditions (frequency, state or resource configuration) are tested only by the caller |
| 5.8.8-010 | The condition that the operation conditions of 5.8.2 are met is not tested |
| 5.8.9.1.2-004, 5.8.9.1.2-008 | The entry carries only an index and a channel identity: nothing of the received bearer or RLC configuration |
| 5.8.9.1.2-005 | The entry carries only an index: nothing of the received radio bearer configuration |
| 5.8.9.1.2-015 | No timer is started: send only records the configuration as pending |
| 5.8.9.1.2-018 | The field is included only under a free Boolean that the sentence does not state |
| 5.8.9.1.2-019 | No message is submitted: send only records the configuration as pending |
| 5.8.9.1.2-020 | The frequency condition is not tested and the connected and scheduled conditions are one Boolean |
| 5.8.9.1.2-024 | The relay role and the case of no transmission since the request are not tested |
| 5.8.9.1.2-025, 5.8.9.1.2-026 | The relay role and the condition that both per-hop connections are established are not tested |
| 5.8.9.1.2-027, 5.8.9.1.2-028, 5.8.9.1.2-029, 5.8.9.1.2-030, 5.8.9.1.2-031 | The role, RRC state and initiation conditions of the parent bullets are not tested |
| 5.8.9.1.3-002 | Only a tag for the reset, although the library models the sidelink reset procedure |
| 5.8.9.1.3-003 | Only a tag for the DRB release, although the library models that procedure |
| 5.8.9.1.3-005 | Only a tag for the DRB addition, although the library models that procedure |
| 5.8.9.1.3-008 | The release conditions are one free Boolean and the release is only a tag |
| 5.8.9.1.3-009 | The modification conditions are one free Boolean and the procedure is only a tag |
| 5.8.9.1.3-010 | Only a tag, although the library models the release of the additional RLC bearer |
| 5.8.9.1.3-011 | Only a tag, although the library models the addition of the additional RLC bearer |
| 5.8.9.1.3-012 | Only a tag, although the library models the modification of the additional RLC bearer |
| 5.8.9.1.3-013 | Only a tag, although the library models the sidelink carrier release |
| 5.8.9.1.3-014 | Only a tag, although the library models the sidelink carrier addition |
| 5.8.9.1.3-015 | The received value is only stored: the sidelink measurement configuration procedure the library models is not performed |
| 5.8.9.1.3-018, 5.8.9.1.3-019, 5.8.9.1.3-020 | Only a tag, although the library models the PC5 Relay RLC channel procedures |
| 5.8.9.1.3-029, 5.8.9.1.3-030, 5.8.9.1.3-032 | The else branch of the failure case, that the UE can comply, is not tested |
| 5.8.9.1.3-031 | Only a Boolean: the sidelink DRX state the library models is not set to none |
| 5.8.9.1.8-002, 5.8.9.1.9-002 | No timer is stopped: the declaration only clears the pending configuration |
| 5.8.9.1.8-004 | Only a Boolean: the sidelink UE information procedure the library models is not performed |
| 5.8.9.1.10-003 | The list of identifiers is emptied: the sidelink DRB release procedure of 5.8.9.1a.1 that the library models is not performed |
| 5.8.9.1.10-006 | The declaration only gives a timing Boolean: nothing about release conditions or the DRB |
| 5.8.9.1.10-007, 5.8.9.1.10-009 | The timing condition of the unicast case (after RRCReconfigurationCompleteSidelink) is not tested |
| 5.8.9.1.10-008, 5.8.9.1.10-010, 5.8.9.1.10-017, 5.8.9.1.10-018, 5.8.9.1.10-019, 5.8.9.1.10-026, 5.8.9.1.10-027, 5.8.9.1.10-028, 5.8.9.1.10-029 | The timing condition of the unicast case is not tested |
| 5.8.9.1.10-011 | The reception of RRCReconfigurationSidelink or RRCReconfigurationCompleteSidelink that times the release is not tested |
| 5.8.9.1.10-012 | The sidelink UE information procedure of 5.8.3 is only a tag although the library models it |
| 5.8.9.1.10-014 | Neither the L2 U2U Remote UE condition nor the restriction to end-to-end DRBs is tested |
| 5.8.9.1.10-015, 5.8.9.1.10-024, 5.8.9.1.10-030 | The procedure of 5.8.9.11.2 is only a tag although the library models its message |
| 5.8.9.1.10-016 | The declaration only gives a timing Boolean: nothing about addition conditions or the DRB |
| 5.8.9.1.10-020 | The per-hop DRB condition and the timing condition of the unicast case are not tested |
| 5.8.9.1.10-021 | No logical channel is configured (only the source is named) and no sidelink UE information |
| 5.8.9.1.10-022, 5.8.9.1.10-055, 5.8.9.1.10-056 | No logical channel is configured: only the source of its configuration is named |
| 5.8.9.1.10-023, 5.8.9.1.10-057 | No logical channel is configured and no new LCID is assigned |
| 5.8.9.1.10-025 | The declaration only gives a timing Boolean: nothing about modification conditions or the DRB |
| 5.8.9.1.10-037 | Only the dissociation from the RLC channel is named: the SRAP reconfiguration is missing |
| 5.8.9.1.10-040, 5.8.9.1.10-041, 5.8.9.1.10-045, 5.8.9.1.10-046 | Picks one of two numbers: the restriction to the time before the initial RRCReconfigurationCompleteSidelink is not tested |
| 5.8.9.1.10-048 | Only the association with the RLC channel is named: the configuration of the mapping to SRAP is missing |
| 5.8.9.1.10-050 | The cast type and the timing condition of the unicast case are not tested |
| 5.8.9.1.10-051, 5.8.9.1.10-052 | Only chooses which list names the bearers: nothing is released |
| 5.8.9.1.10-054 | Only adds an index: the RLC configuration and the conditions of the addition are missing |
| 5.8.9.1.10-064, 5.8.9.1.10-065, 5.8.9.1.10-067, 5.8.9.1.10-068, 5.8.9.1.10-069, 5.8.9.1.10-070, 5.8.9.1.10-075 | The cast type and origin condition (unicast, peer message or after RRCReconfigurationCompleteSidelink) is not tested |
| 5.8.9.1.10-072 | Only adds an identifier: the carrier configuration and the peer message condition are missing |
| 5.8.9.1.10-073 | Only adds an identifier: the point A configuration and the timing condition are missing |
| 5.8.9.1.10-074 | The mapping of the carrier to the QoS flows and the timing condition are not tested |
| 5.8.9.2.4-003 | The candidates are filtered but not prioritised in the order of frequencyBandListFilterSidelink |
| 5.8.9.3-011, 5.8.9.5-010 | The re-establishment of 5.3.7 is only a tag although the library models it |
| 5.8.9.3-012 | The sidelink UE information of 5.8.3.3 is only a tag although the library models the message |
| 5.8.9.3-013 | The Remote UE information procedure of 5.8.9.8 is only a tag although the library models its message |
| 5.8.9.3-015, 5.8.9.5-014 | The notification of 5.8.9.10 is only a tag although the library models it |
| 5.8.9.3-016, 5.8.9.5-015 | The actions of 5.8.9.3b are only a tag although relayUeE2eFailure models them |
| 5.8.9.3-018, 5.8.9.5-012 | The actions of 5.8.9.3a are only a tag although remoteUeE2eFailure models them |
| 5.8.9.3-025, 5.8.9.5-021 | The message of 5.8.9.8.2 is only a tag although the library models it |
| 5.8.9.3-026 | The condition that the PC5 link is not needed for U2U relay operation but not released is not tested |
| 5.8.9.3-029 | The channel derivation of 5.8.9.7.0 is only a tag and is not performed |
| 5.8.9.3-030 | The sidelink UE information procedure of 5.8.3.2 is only a tag although the library models it |
| 5.8.9.4.1-003 | Returns the received block: no selected SyncRef UE condition and no validity of a stored version |
| 5.8.9.4.2-002 | Identity function: none of the values of the received block is applied to anything |
| 5.8.9.6.3-001 | Neither the unicast scope nor that assistance information was received from the peer is tested |
| 5.8.9.6.3-002 | The sidelink unicast scope of the sentence is not tested |
| 5.8.9.7.0-002 | Only lists which channel procedure to run: the modelled procedures are not performed |
| 5.8.9.10.4-009, 5.8.9.10.4-010 | The role condition, acting as L2 U2U Remote UE, is not tested |
| 5.8.9.10.4-011 | Only returns the failed connections: the actions of 5.8.9.3a are not performed |
| 5.8.10.2.3-002 | The entry is replaced only if its object and report configuration are stored, a condition the sentence does not state |
| 5.8.10.2.3-003 | The new entry is added only if its object and report configuration are stored, a condition the sentence does not state |
| 5.8.10.2.3-005 | The theorem is about dropIds in general and does not state that the identity addition performs it |
| 5.8.10.2.4-005 | The theorem is about dropIds in general and does not state that the object removal performs it |
| 5.8.10.2.6-005 | The theorem is about dropIds in general and does not state that the configuration removal performs it |
| 5.8.10.3.1-003, 5.8.10.3.1-004 | Only lists which quantities to derive on which reference signal: no filtered result is derived |
| 5.8.10.3.2-004 | The filtering is a free function passed in: nothing of 5.5.3.2 is stated |
| 5.8.10.4.1-002, 5.8.10.4.1-003, 5.8.10.4.1-004 | Neither the event type nor the entry condition over sl-TimeToTrigger is tested |
| 5.8.10.4.1-005 | Neither the event type nor the entry condition is tested and the reporting procedure is only a Boolean |
| 5.8.10.4.1-006, 5.8.10.4.1-007 | The condition of a subsequent frequency not in sl-FrequencyTriggeredList is not stated |
| 5.8.10.4.1-008 | The condition of a subsequent frequency is not stated and the reporting procedure is only a Boolean |
| 5.8.10.4.1-009, 5.8.10.4.1-011, 5.8.10.4.1-012 | The leaving condition for a listed frequency over sl-TimeToTrigger is not tested |
| 5.8.10.4.1-010 | The leaving condition is not tested and the reporting procedure is only a Boolean |
| 5.8.10.4.1-013, 5.8.10.4.1-014 | Neither the periodical report type nor the availability of a first result is tested |
| 5.8.10.5.1-007 | The timer is only marked running: the value sl-ReportInterval is not represented |
| 5.8.10.5.1-009 | The identity list is not touched: only a Boolean says whether the identity is kept |
| 5.8.11-001 | The condition that sl-ZoneConfig is configured is not tested |
| 5.8.13.2-002, 5.8.13.2-003, 5.8.13.2-004 | The parent condition, a frequency configured for discovery, is tested only by the caller |
| 5.8.13.3-005, 5.8.13.3-006 | The frequency, connected state and discovery kind conditions are not tested |
| 5.8.13.3-007, 5.8.13.3-008, 5.8.13.3-009, 5.8.13.3-010 | The parent conditions (serving SIB12, discovery kind) are tested only by the caller |
| 5.8.13.3-011 | The relay discovery cases with their threshold conditions are not tested |
| 5.8.14.2-002, 5.8.14.2-003, 5.8.15.2-002, 5.8.15.2-003, 5.8.17.2-002, 5.8.17.2-003, 5.8.19.2-002, 5.8.19.2-003, 5.8.19.2-005, 5.8.19.2-006, 5.8.19.2-008, 5.8.19.2-009 | The restriction to conditions previously not met (entry) or previously met (leaving) is not stated: only the step function that calls this one tests it |
| 5.8.15.3-001 | A lead-in linked to the trigger test: capability and configuration by upper layers are not tested |
| 5.8.15.3-002, 5.8.16.2-006, 5.8.16.3-003, 5.8.17.2-006, 5.8.17.3-001 | Only selects a coefficient: the layer 3 filtering the library models is not applied |
| 5.8.15.3-004, 5.8.15.3-005 | The parent conditions that start the reselection are not tested |
| 5.8.18.3-002, 5.8.18.3-003 | The connected state and frequency conditions are not tested and the timer conditions are folded into one Boolean |
| 5.8.18.3-004 | The connected state and frequency conditions are not tested |
| 5.8.18.3-005 | Neither the connected state nor the pool received in RRCReconfiguration is tested |
| 5.8.18.3-006 | The pool provided by SIB23 and the case of a selected random selection are missing |
| 5.8.18.3-007 | The pool provided by SIB12 and the case of a selected random selection are missing |
| 5.8.18.3-009 | The period from connection establishment or resume until the dedicated configuration is missing |
| 5.8.18.3-010 | The condition that the frequency is not in the cell configuration is not tested |
| 5.9.4.5-004 | The services are a free input: the determination of 5.9.4.4 that the library models is not used |

## Removed by the full re-read of a second failed counter-check batch

| Sentences | Why |
|---|---|
| 6.3.1-003, 6.3.1-013 | the sentences let the UE use location information in `refLocMapList` to select the SMTCs or cells; `SmtcChoice` only bounds the number chosen and keeps them in the listed ones |
| 6.3.2-045 | the sentence applies when the SCG is deactivated; `deactivatedScgMonitoring` takes no SCG state |
| 6.3.2-517 | the components used for the centre are those indicated by `FrequencyComponent` in the `CC-Group`; `centre` takes two carriers as given |
| 6.5-002 | the sentence requires monitoring at least once per modification period; `adaptiveRaMonitoringValid` takes a list of occasions with no period |
| 11.2.2-004, 11.2.2-009 | the sentences tell the other node whether the PHR of the SCG or of the MCG is reported as two PHRs; `twoPHRModeSCG` and `twoPHRModeMCG` of the inter-node messages are not modelled |

## Removed by the third reading

| Sentences | Why |
|---|---|
| 12-001 | the performance requirement is the time from the end of reception until the UE is ready for the uplink grant, with no access delay other than TTI alignment; `readyBy` only added two numbers and no timing model states it |
