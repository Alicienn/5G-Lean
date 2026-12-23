# TS 38.331 link review

State of the review of the `@[req]` links of NR RRC, 2026-12-23.

## What was re-read

Every declaration carrying TS 38.331 links, from clause 4 to annex D, was read
next to the sentences it claims, in sentence order, so that blocks of
consecutive ids spread over neighbouring declarations show up together. Clause 5
was read first, then the other clauses. The unlinked sentences appear in the
same listing.

The faults found were links shifted by one declaration, links on a declaration
that does not state the sentence, and links on descriptions or permissions with
no behaviour. They were moved, the missing behaviour was added, or the link was
removed (see `UNLINKED.md`).

## What was not checked

- The listing showed only the first 95 characters of a sentence and the first
  170 characters of a declaration. About half of the linked sentences are
  longer. The pass is good at finding a link on the wrong declaration, but not
  at finding a condition at the end of a sentence that the declaration leaves
  out.
- The review is not independent: it was not done by a second reader.
- It did not check the models against test vectors or traces.

## Measurement

A random sample of 120 links (`tools/align_links.py --sample 120 --seed 23`),
judged one by one after the first round of corrections:

| Verdict | Links | Share |
|---|---|---|
| the declaration states the sentence | 83 | 69 % |
| shallow: constant list, alias, identity, lead-in, permission | 33 | 28 % |
| wrong: the declaration does not state the sentence | 4 | 3 % |

The four wrong links were corrected afterwards. One of them belonged to a block
of ten shifted ids that the re-reading had missed, so more such blocks may
remain.

The sample before this review gave 75 % right, 18 % shallow and 7.5 % wrong. The
two samples are different and judged by the same reader; with 120 links, a
difference of a few points is noise. The drop in wrong links is the expected
effect of the review; the review did not set out to reduce shallow links.

## Sub-clauses re-read in full

These sub-clauses were read a second time on 2026-12-23 in the converted text,
with their conditions and not only the sentences that carry an identifier, and
the declarations were compared with them.

| Sub-clause | Result |
|---|---|
| 5.3.5.3 | the reception procedure returned clause names; it is now executed on the dedicated configuration (`Reception.lean`), followed by the completion (`Completion.lean`), whose conditions were compared with the text and several of them were missing |
| 5.3.5.5.1 | executed by `Reception.cellGroup` |
| 5.5.2.1 | executed by `Reception.measLists` and `Reception.measSettings` |
| 5.3.7 | the three modules of constant lists and strings are replaced by `Reestablishment.lean`, which acts on the dedicated configuration |
| 5.3.10 | lists of strings are replaced by typed decisions and report fields; some report conditions that were missing were added; the failure cause is stored by `Dedicated` |
| 5.5.1 | the clause describes what the network may configure; the links on constant lists of measurement types are removed |
| 5.5.5.1 | lists of field names and constant records are replaced by typed report entries under the conditions of the text; the bookkeeping after sending acts on `VarMeasReportList` (`MeasReport.lean`, `MeasReportContent.lean`); these functions are not run by `Dedicated` |
| 5.2.2.4.2 | SIB1 use is one procedure with a barred or used outcome: conditions on bands, bandwidths, duplex, tracking area and node role, aerial band selection, inactive actions nested as in the text, SI and posSI requests, uplink power and supplementary uplink (`Sib1Use.lean`); barring fields stay in `SibReception.lean`, where "evaluate the cell barring criteria in accordance with TS 38.304" is taken as barring. Where several bandwidths fit, the model takes the widest; an absent emission list counts as supported |
| 5.2.2.4 (other than .2) | re-read with the conditions of the text: supplementary uplink values only under a supported normal uplink value, L2 U2N Remote UE timers (the previous model applied SIB1 timers to other UEs and none to a Remote UE without SIB12 timers), per-SIB segment stores with assembly, assembled warning message content, SIB8 expiry after three hours, SIB19 only in an NTN cell, SIB9 only when upper layers requested it (`SibReception.lean`) |
| 5.2.1, 5.2.2.1 to 5.2.2.3, 5.2.2.5, 5.2.2.6 | re-read against the conditions of the text: SI change sentences moved to the declaration that states them, connected-mode triggers of the SIB1 step, PSCell and SCell blocks, 80 ms messages counted for offset windows, submission of the SI requests (`SystemInfo.lean`, `SiRequest.lean`) |
| 5.3.3.4 | string field names are replaced by a typed `RRCSetupComplete` built under the conditions of the text; the reconnection time of `VarRLF-Report`, the relay reselection stop (its link sat on the T331 function), the application layer releases and `mobilityState` follow their conditions (`ConnectionDetail.lean`) |
| 5.3.11 | the releases are stated on the dedicated configuration (`IdleCleanup.lean`) and run by `Dedicated` |
| 5.3.13.1, 5.3.13.2, 5.3.13.3, 5.3.13.4 up to the message content, 5.3.13.5, 5.3.13.6 | the lists of strings are replaced by `Resume.lean`, which releases, restores and configures the dedicated configuration and is run by `Dedicated`; links on lead-in sentences and duplicated records were removed |

### Simplifications that remain in these sub-clauses

- The completion (`Completion.lean`) takes the variables of other
  specifications and of measurements as inputs (`Completion.Ctx`), for example
  the networks of the stored reports, the flight path changes and the CSI
  applicability status.
- The actions on successful random access (5.3.5.3-159 to 177) are a separate
  function that the combined machine does not run.
- Dedicated paging, E-UTRA sidelink configuration, FR2 UL gap, MUSIM gaps and
  positioning assistance are handed over as instructions; their procedures are
  not run on this state.
- The link between `Reception` and the UE machine reads SRB2 and the DRB lists
  of `radioBearerConfig` only (`Dedicated.bearerView`).
- The UE machine sends `RRCReestablishmentRequest` on every suitable cell, so
  `Dedicated` connects only the request recovery; the conditional and LTM
  recoveries of `Reest.onSelectedCell` are not reached from it.
- The UE machine suspends SRB2 and the DRBs at initiation even when a
  conditional or LTM recovery is configured; the suspensions of the
  configuration (`Config.suspended`) follow the text.
- The conditions of clause 5.3.7.3 on the selected cell (candidate of a stored
  reconfiguration, T1 leaving condition) are one input, `CellCtx.condCandidate`.
- Lower-layer instructions (MAC, PDCP, RLC defaults, key derivations) are
  outputs; their effect is not modelled here.
- The UE machine has no LBT failure or BH RLF indication, so `Dedicated` stores
  only the causes of T310 and T312 expiry, random access problems and RLC
  retransmissions; it does not build the other fields of `VarRLF-Report`, which
  `RlfReport.lean` computes from explicit inputs.
- Going to `RRC_IDLE` keeps the measurement identities that are not
  conditional: clause 5.3.11 only asks to remove the conditional ones. This is a
  literal reading.
- The completion content of `RRCResumeComplete` (from 5.3.13.4-059) is still in
  `ResumeContent.lean` with string field names; it was not re-read in this pass.
- The bearers restored for small data transmission (5.3.13.3) are indications to
  lower layers from a list of bearers given as input; the RLC and PDCP
  configurations themselves are not modelled.
- `Dedicated` suspends SRB2 and the DRBs when the connection is suspended and
  resumes all of them on `RRCResume`.
- A random sample of 120 links found 8 wrong ones, all in 5.7, 5.8 and 5.9,
  clauses not yet re-read sentence by sentence. The models written to fix them
  (`SlSync.selectFromUe`, `alone_identity_range`, `SidelinkRrc.assignIdentities`,
  `splitCarriers`, `propagationDelayDue`, the submission path theorems) were
  read by their author only and need a second reader.

## Re-read of clauses 5.7 and 5.8 with conditions

Clauses 5.7 and 5.8 were then re-read sentence by sentence, in full, with the
condition lines above each sentence. String and constant lists, aliases,
identity functions and theorems restating a definition were replaced by typed
records and functions that carry the conditions, or their links were removed.
Errors found on the way include the shifted block 5.7.10.7-022 to -027,
conditions left out (contention based or contention free resources, 2-step
procedures, UE capabilities, "else if" order between NR and E-UTRA containers),
and neighbour lists that did not order by the available quantity.

Two checks of removals, 60 sentences drawn at random and read in full each
time, found no removal of a rule that a declaration states: one borderline case
in the first (5.8.9.1.10-063, a conditional lead-in) and two in the second
(5.8.3.3-010, the Tx profile is not modelled; 5.7.9.2-001, the capability
condition is not modelled).

A random sample of 120 links taken between the two passes, judged on full
sentences, found 89 right (74 %), 23 weak (19 %) and 8 wrong (7 %). The wrong
ones were corrected. This pass was done by one reader: the rewritten models
need a second one.

## Re-read of clauses 5.9 and 5.10

Every link of `Mbs.lean` was read against the whole sentence and the condition
lines of its clause. Defects found and rewritten:

* aliases for the multicast MRB and multicast acquisition procedures (they are
  different: other default configuration, other triggers);
* string lists for the lower layer configuration and the message contents;
* an SDAP entity per MRB, released even with another MRB of the session;
* broadcast reception that could be stopped like multicast reception;
* missing conditions: paging, release and new-cell triggers of the multicast
  acquisition, the `SIB21` mapping of a frequency of interest, the second case
  of a service of interest, the non-serving cell fields of the indication and
  the `SIB20` cases that send it again.

The rewritten model has one reader, its author.

## Re-read of clauses 5.1, 5.4 and 5.6

Defects found and rewritten:

* `stopT316` cleared the RLF report when T316 was not running and kept it when
  the UE had no fast MCG recovery report, the opposite of 5.4.3.3;
* two modules each for the releases of 5.4.3.4 and for the failure of 5.4.3.5,
  with string lists for the releases;
* the default configurations of 5.4.2.3 were strings and the reconfiguration was
  not run;
* a too large capability message without segmentation was "not possible",
  whereas 5.6.1.3 submits it;
* band combination filtering ignored the per-band maxima, the `eutra` RAT type
  and uplink releases as fallbacks; several fields were identity functions or
  theorems restating a definition.

The rewritten models have one reader, their author.

## Re-read of the oldest modules of clause 5.3

Modules not re-read since they were written. Defects found and rewritten:

* subsequent CPAC applied the bearer actions of an SCG entry to an MCG entry and
  the reverse (5.3.5.13.8), and the SRB3/SRB5 actions to both;
* an LTM switch on the MCG left the bearers of the secondary key without new
  keys (5.3.5.18.6-036 to -043);
* RLC was reset when the candidate had no `ltm-NoResetID` although one was
  stored, and `ltm-UE-MeasuredTA-ID` was never stored;
* constant lists and strings stood for the release exceptions and default
  configurations; they now filter configuration items and give values;
* RRC setup applied the direct defaults to a remote UE and the relay ones to
  others (5.3.3.2);
* SpCell activation made a deactivated SCG's first bandwidth part active and
  restarted link monitoring even when no monitored signal changed (5.3.5.5.7).

The rewritten models have one reader, their author.

## Second batch of the oldest modules of clause 5.3

Modules not re-read since they were written. Defects found and rewritten:

* links of setup parameters sat on the BAP release function (5.3.5.12-005 and
  -006), and an idle measurement sentence sat on a PLMN list function
  (5.3.5.13.8-092);
* the context stored after a release did not end up with the chaining count of
  the current `KgNB` (5.3.8.3-065);
* LTM events were evaluated for any event type, and a candidate without
  measurement identity was switched to at once (5.3.5.18.8);
* the SRB defaults of a full configuration applied to a remote UE too
  (5.3.5.11);
* a resume after a redirection with priority indication lost the priority
  access cause when it asked for positioning signals (5.3.13.2);
* conditions were missing on indications of radio link failure (5.3.10.3),
  timers stopped on release, relay channel releases, SCG activation,
  measurement gap stop, fallback to default configurations and resume content;
* the per PLMN barring entry was not selected by identity index (5.3.14.2).

The rewritten models have one reader, their author.

## Third batch: end of clause 5.3 and first pass on clauses 5.2 and 5.5

Modules read again against the whole sentence and the conditions around it.
Defects found and rewritten:

* the MAC reset, the SCell deactivation and the release of the source PC5 link
  also ran on a path switch, and relay actions were aliases of each other
  (5.3.5);
* E-UTRA bearers were ignored in the DRB release and addition conditions, the
  SCG release stopped timers that were not running, and sidelink bearers used
  one of the two list kinds only;
* one subsequent PSCell applicability case was missing, the NES event pair was
  ignored in the evaluation, and conditional reconfiguration had two models of
  one procedure (5.3.5.13);
* PWS monitoring ignored the UE capability, SI requests ignored the carrier
  criteria, permissions were modelled as obligations (5.2.2);
* the SIB4 power rules were aliases of the SIB2 ones, the SIB26 store returned
  its argument, and unsupported features were dropped outside `RRC_INACTIVE`;
* A3 and A5 did not take Mp from the SpCell, and SFTD was reported more than
  once (5.5.4, 5.5.5);
* the report listed D1, D2, H1 and H2 cells as triggered cells, gave the
  frequency bands of a CGI cell without its identity list, and set `entering`
  for cells that are not NR (5.5.5.1);
* a cell, relay UE or resource pool already listed counted again as a new one,
  and a leaving item that was not listed triggered a report (5.5.4.1).

The rewritten models have one reader, their author.

## Fourth batch: rest of clause 5.5

Modules read again against the whole sentence and the conditions around it.
Defects found and rewritten:

* RSSI and channel occupancy were subject to `s-MeasureConfig`, and serving cell
  derivations did not say which measurement object they use (5.5.3);
* the gap sharing configurations of FR1, FR2 and per UE were one value, the
  quantity configuration was a flag, the SMTC parameters taken from `smtc1`
  were dropped, and the RMTC occasion was cut at the first subframe (5.5.2);
* the reported best neighbour was an input instead of the RSRP, RSRQ then SINR
  choice, and the location indication did not require AS security (5.5.5,
  5.5.6);
* logged measurements did not store the received fields, ignored T330 and SDT,
  did not reset the event progress of a modified CSI configuration, and logged
  the last suitable cell outside the allowed network and area (5.5a, 5.5c);
* the aerial events ignored the neighbour offsets, D2 was D1, and the SpCell was
  not selected for Mp (5.5.4);
* periodical entries appeared before any result, and periodical and T321 rules
  were constants (5.5.4.1).

The rewritten models have one reader, their author.
