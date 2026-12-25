# Waivers and abstractions: TS 38.413 clauses 8.5 to 8.8 (group `Iface`)

Every normative sentence of clauses 8.5 to 8.8 is linked with `@[req]`; nothing is waived.
The two sentences that were waived in the first version (REQ-38413-8.6.2.2-009 and
REQ-38413-8.8.1.2-002) are now formalized (see "Review triage").

## Linked but abstracted (what the model does and does not capture)

* "Use IE X according to another specification" (paging schemes, DRX, eDRX, WUS, NSSAI use,
  SRVCC, slice and CE-mode handling, ...): the model decides *whether* the node uses the IE
  (always, or only if `cfg.supports id`, or under the stated condition such as the
  CE-mode-B Restricted IE and Enhanced Coverage Restriction) and hands the IE to the
  environment (`GnbOut.useIe`, `AmfOut.useIe`, or the `used` list of `GnbOut.page`). What the
  other specification does with it is outside this specification.
* "May" requirements are implementation choices: they are tied to the same `supports` predicate.
* AIOTF variants: a node-level flag (`aiotf`) selects the A-IoT behaviour; the IEs that are
  not applicable (clause 9.2.6) are dropped in `Gnb.onSetupResponse`.
* TNL endpoints are an IP address (bit string) with an optional port number (`Endpoint`, read from
  `CPTransportLayerInformation` including the `EndpointIPAddressAndPort` alternative); an add item
  without port gets 38412 (`defaultNgcPort`, REQ-38413-8.7.3.2-004). The result of establishing an
  association (`GnbCfg.tnlEstablish`) and the NG-RAN node endpoint used toward an AMF endpoint
  (`GnbCfg.ranEndpointFor`) are parameters.
* Content of open types (extension IEs) is read with `OpenDec` (`GnbCfg.decodeOpen`,
  `AmfCfg.decodeOpen`), the same pattern as `Cfg.decodeOpen` in `FiveGLean/TS38413/Misc`; the
  default leaves structured values unchanged.
* Overload actions are stored (`GnbState.overloads`) and reported (`GnbOut.overloadStarted`); the
  decision on a request is `Gnb.admission` (see "Review triage"). Which requests fall in a
  percentage reduction is the parameter `GnbCfg.shed`.
* Mobility restrictions: stored and overwritten (`UeCtx.mrl`); the use for mobility, SCG and RNA
  selection is a `useIe` effect (REQ-38413-8.6.2.2-004 to -007).
* SON information (clause 8.8.2): the IEs are handed over (`GnbOut.sonTransfer`); the
  reply to a request is an environment trigger (`GnbEnv.uplinkSon`). The "No Reporting"
  Reporting System sits in an extension and is searched as a whole value (`Gnb.hasNoReporting`).
* The Error Indication received is reported with the UE reference (by 5G-S-TMSI when present).
  The decisions of clause 10 that trigger an Error Indication are in `FiveGLean/TS38413/Criticality.lean`;
  here the environment trigger `reportError` builds the message and the identifier checks of
  clause 10.6 (`apReceive`) trigger it for UE-associated messages.
* Unspecified situations are reported as logical errors (clause 10.4): an AMF-initiated
  procedure before NG Setup gets an ERROR INDICATION with the cause "message not compatible
  with receiver state" (a failure message for AMF Configuration Update); a response without
  request is a `localError` effect.
* The NG Setup response/failure causes for "no PLMN identified" and "no RAT supported" use
  `unknown-PLMN-or-SNPN` and `unspecified` (the specification says "appropriate cause").

## Review triage

Blind review of this group (findings F1 to F14, `review/reports/ts38413-iface.json`; one line per
finding in `review/reports/ts38413-iface-triage.md`). Every finding that was first accepted as a
modelling choice is now fixed in the Lean; none is disputed.

* F4, F6 (fixed earlier): `Gnb.hasNoReporting` matches the Reporting System ("No Reporting") only
  as the first component of the Inter-system SON Information Request; the LP-WUS Disable
  Indication of a PAGING message is stored when supported (`GnbState.lpwusDisable`).
* F1, F2 (REQ-38413-8.7.1.2-005, -007): `AmfCfg.backupNames` / `extBackupNames` give the Backup AMF
  Name and the Extended Backup AMF Name (extension `id-ExtendedBackupAMFName`) of a served GUAMI;
  `Amf.onSetupRequest` and `Amf.amfCfgUpdateMsg` emit `ServedGuami` items
  (`servedGuamiVal`, round trip `servedGuamiOf_val`). The NG-RAN node stores them
  (`GnbState.backupAmfs`, `extBackupAmfs`, the latter only if supported), at NG Setup and at AMF
  Configuration Update.
* F3 (REQ-38413-8.7.3.2-008): associations are `TnlAssoc` (AMF endpoint, NG-RAN node endpoint);
  removal items carry the AMF endpoint and the optional NG-RAN node endpoint
  (`id-TNLAssociationTransportLayerAddressNGRAN`), and a pattern without port number matches any
  port (`Endpoint.matches`, `TnlAssoc.removedBy`). The same rule applies to the RAN Configuration
  Update at the AMF.
* F5 (REQ-38413-8.7.7.2-002 to -004): `Gnb.verdict` / `Gnb.admission` decide, for an RRC
  establishment cause, the GUAMI and the requested NSSAI of a request, whether it is admitted,
  subject to a load reduction by a percentage or rejected (Overload Action traffic classes
  `actionAffects`, AMF and Slice Traffic Load Reduction Indications, Overload Start NSSAI List,
  GUAMI List if supported); `Gnb.onInitialUe` applies it and reports `GnbOut.rrcRejected`.
  Interpretation: the slice Overload Action, when present, restricts the slice reduction or
  rejection to its traffic class. Whether a request is in the reduced fraction is
  `GnbCfg.shed`.
* F7 (REQ-38413-8.7.1.2-014 to -016, 8.7.2.2-010, 8.7.3.2-016, -017): `PlmnItem` (PLMN, optional
  NID of the NPN Support extension, Onboarding Support extension) in the PLMN Support List of the
  NG SETUP RESPONSE and AMF CONFIGURATION UPDATE (`AmfCfg.snpnSupport`, stored in
  `GnbState.snpnSupport`, Onboarding Support only if supported); `SnpnTaSupport` (TAC, SNPN,
  S-NSSAIs) in the Supported TA List of the NG SETUP REQUEST and RAN CONFIGURATION UPDATE
  (`SetupReq.snpn`, `RanCfgUpdate.snpn`, stored in `RanInfo.snpnTa`).
* F13 (REQ-38413-8.6.2.2-009): `Gnb.applyDl` stores the Allowed PNI-NPN List of the
  `NPN-MobilityInformation` extension of the Mobility Restriction List (`UeCtx.allowedPniNpn`);
  `Gnb.cagAccessAllowed` is true only if it was contained in the message.
* F14 (REQ-38413-8.8.1.2-002): the NR CGI is an extension of the `TargetRANNodeID-SON`
  (`id-NR-CGI`); `Amf.sonTarget` forwards toward the gNB identified by it (`SonTarget.nrCgi`) when
  supported, ignoring the Global RAN Node ID, otherwise toward the Global RAN Node ID.
* Not part of the triage file and unchanged: low-severity findings F8 to F12.

## Contested readings of clauses 10.3 to 10.6 as configuration parameters

Implemented in `FiveGLean/TS38413/ApId.lean`, `FiveGLean/TS38413/Criticality.lean` and the
generic `FiveGLean/RanAp/Crit.lean`; the NG-RAN node and AMF machines of this directory use the
default values. Details in `ambiguities.md`.

| Parameter | Default | Other value | ID |
|---|---|---|---|
| `apReceiveWith (bothErroneous)` (clause 10.6, erroneous AP ID to release) | `false` (`apReceive`): the unknown local AP ID, or the received remote AP ID when the local AP ID is known | `true` (`apReceiveBoth`): both received AP IDs; the Error Indication is the same (`apReceiveWith_errorIndication_irrel`), only more connections are released (`apReceive_both_sublist`) | AMB-6506 (AMB-6002) |
| `Policy.falselyConstructedFirst` (clauses 10.3.4.2 and 10.3.6) | `true`: "Falsely Constructed Message" | `false`: "Reject" (`iesVerdict_both_falsely`, `iesVerdict_both_reject`; `construction_error_not_executed` holds for both) | AMB-6507 (AMB-6001) |
| `Policy.undecodableCause` (clauses 10.2 and 10.3.4.1A) | "Transfer Syntax Error" | any cause (`undecodable_error_indication` holds for every value) | AMB-6508 (AMB-6003) |

## Sentences not covered (not linked)

* 8.5.1.2-020 (NPN Paging Assistance Information): the paged cells are fixed by the TAI List for
  Paging alone. The IE is handed on with each page, but it cannot change which cells are paged.
* 8.7.1.1-001 (NG Setup is the first NGAP procedure after the TNL association is operational):
  only the triggers of the NG-RAN node are constrained; nothing is stated about the AMF.
* 8.7.9.2-002 (removal of the TNL association at the NG-RAN node): only the associations added by
  AMF CONFIGURATION UPDATE are tracked, so the initial association is never removed.
