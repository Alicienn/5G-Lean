# TS 38.413: review of the models against the specification

This is the behaviour review asked by `docs/VALIDATION.md` for the NGAP models in
`FiveGLean/TS38413/`. It is separate from the link validation registry, which judges `@[req]` links
one by one.

## Scope (2026-12-24)

* The links of the specification were read against their declarations one by one (registry
  `validation/38413.tsv`, fourth reading). Links on declarations rewritten during the readings
  still need another auditor: `validation.py status` gives the current numbers.
* The requirement sentences of clause 8 that have no link were read and grouped below.
* The sentences of clause 8 that carry no requirement identifier were read; only the ones behind
  an entry below were compared with the code.
* The rows of `FROM_MEMORY.md` for TS 38.413 were checked again: the capacity formulas for
  9.3.1.198 and 9.3.1.199, the PrintableString alphabet, the protocol IE identifiers of the
  interoperability checks and the choice for messages received before NG Setup. No difference was
  found.

This is not the whole review of `docs/VALIDATION.md` and no `behaviour` row is recorded for it: the
procedures with linked sentences were not reread as whole texts against the state machines, the
theorems were not reviewed apart from those that carry links, and clauses 9 and 10 were not reread
against the codecs.

## How batch 38413-8f890115-ae2efe.f.c was read

The verdicts of this batch (fourth reading) were given before the tool asked for a check code of
the full display. The output of `validation.py next` went through a local filter that hid two
things:

* the docstrings, that is comment blocks opened with `/--` at the start of a line;
* the proofs of theorems, that is what follows the first line of a theorem ending in `:=` or
  `:= by`.

The filter did not remove or cut any line of the specification, any theorem statement, definition
body or attribute. A check run afterwards over the 321 declarations of the batch with an `ok`
verdict found nothing hidden other than comments and proof text. The counter-check of this batch
has to use the full display of the tool; one defect voids the batch.

The batches 38413-8168ec5a-cabfe3.f.c, 38413-8168ec5a-72d368.c and 38413-ceec2fbe-527d52.c still
need their counter-check.

## How complete is the specification

Validated links say that what is linked is right, not that everything is linked or modelled. At the
time of this review 1073 of the 1273 requirements of TS 38.413 are linked. 178 of the 200 unlinked
ones are in clause 8:

| Clause 8 | 8.2 | 8.3 | 8.4 | 8.6 | 8.7 | 8.8 | 8.11 | 8.12 | 8.14 |
|---|---|---|---|---|---|---|---|---|---|
| Unlinked sentences | 95 | 19 | 37 | 6 | 9 | 3 | 5 | 3 | 1 |

31 of them hand the behaviour to another specification ("as specified in TS ...").

## Modelled but not wired into a machine

These functions state their sentences, but no node machine calls them, so no scenario or
composition exercises the behaviour.

| Function | Sentences |
|---|---|
| `Mobility.ackForwardingDirs` | 8.4.2.2, forwarding in intra-system handover: `aAck` emits the forwarding directives for any handover type, because the AMF state does not keep the type |
| `Iface.Amf.ratsAfterUpdate` | 8.7.2.2, A-IoT Support in RAN CONFIGURATION UPDATE |
| `Iface.Amf.npnAssocOf` | 8.6.1.2, association of the PNI-NPN information to the cell and PLMN |
| `General.requestAllowsCag` | 8.3.1.2 and 8.4.2.2, CAG access only with an Allowed PNI-NPN List |

## Simplifications to keep in mind

* A directive carries, with each IE value, the identities of the list items that contain it
  (PDU session, DRB, QoS flow). The other outputs to the environment do not all say which item
  they concern.
* `transferToSmf` carries session identifiers; the transfer octets are only in the message output.
* Per QoS flow information is flattened in places: the response IEs of a PDU session
  modification are one list per transfer (8.2.3.2), and the Downlink TL Container of a release is
  one flag per PDU session (8.2.2.2).
* Some values come from the lower layers as optional inputs and are not checked: the paging
  capability of `ueRadioCapStep`, the user location of `modResultStep`.
* No link on: the choice of a backup AMF at reselection (8.7.1.2-006, -007), the *RAT
  Information* IE when the AMF checks the supported RATs (8.7.1.4-002), and the *Security
  Indication* IE that the SMF may send back at path switch (8.4.4.2-014).
* The PSCell argument of `Misc.reportsOn` has no effect: every new location triggers a report for a
  change-of-serving-cell request.
* No AMF reselection is modelled.
* Allocation of a unique AP ID is a counter; uniqueness is assumed by the theorems that use it,
  not proved from an invariant of the AMF state.

## Behaviour described by the text and not modelled

| Clause | Behaviour |
|---|---|
| 8.2 | Network Instance and Common Network Instance, TSC feedback, QoS monitoring, ECN marking, alternative QoS parameter sets, pre-emption rules, several transport tunnels per session, MBS support indicator |
| 8.3.1.2 | Initial value of the Next Hop Chaining Count at Initial Context Setup; the setup behaviour of the PDU Session Resource Setup procedure is not run on the context setup |
| 8.3.1.2, 8.11.1.2 | The area scope of MDT defined only by the Network Slice Area Scope and the Area Scope IEs |
| 8.12.1.2 | The immediate LOCATION REPORT of a request to report upon change of serving cell (only a directive is emitted), the PSCell in a report under dual connectivity |
| 8.4.1.2 | Encoding of the transparent containers for handover to and from LTE, continuation of AMF initiated PDU session management after a cancellation |
| 8.4.2.2, 8.4.4.2 | Several data forwarding options, "not authorized" revocations and sidelink bit rates of HANDOVER REQUEST and PATH SWITCH ACKNOWLEDGE, CE-mode-B restriction stored at path switch |
| 8.6.2.2 | Use of the Mobility Restriction List for the next mobility action, SCG and RNA selection |
| 8.7.2.2 | Association of the TNL association to the interface instance by Global RAN Node ID |
| 8.11.1.2 | MDT location, Bluetooth, WLAN and sensor measurement configurations |
| 8.8.2.2 | Routing through one IPsec tunnel (IPsec star topology) |
| 8.18.3 | The success path of MULTICAST SESSION ACTIVATION is not compared with the text in this review |

## End to end

The replay of real captures (`INTEROP.md`) decodes and encodes back every NGAP message, checks the
message object sets, compares the UE context and PDU session machines of the NG-RAN node with
UERANSIM, and follows the N2 handovers.
Several realized scenarios of `E2E_PLAN.md` name TS 38.413 (PDU session, service request, Xn and N2
handover among them); none is recorded in the registry for this TS yet. Not exercised by these
scenarios, as far as their descriptions go: RRC inactive transition reports, suspend and resume,
warning messages, MBS, location reporting, trace and MDT, A-IoT, and the configuration transfer
procedures.
