# Waivers and abstractions: TS 38.413 clauses 8.5 to 8.8 (group `Iface`)

Every normative sentence of clauses 8.5 to 8.8 is linked with `@[req]` except the two below,
which cannot be formalized with the abstractions of the model.

## Not formalized

| Requirement | Reason |
|---|---|
| REQ-38413-8.6.2.2-009 | Roaming and CAG-cell access allowed only if the Allowed PNI-NPN List IE is in the message. That IE is an extension of the Mobility Restriction List whose value is an open type; the model stores the Mobility Restriction List as a whole (`UeCtx.mrl`) and does not interpret its extensions. |
| REQ-38413-8.8.1.2-002 | The AMF ignores the Global RAN Node ID when an NR CGI is present in the Target RAN Node ID and uses the NR CGI to identify the target. The NR CGI is in an extension (open type); the model forwards toward the whole Target RAN Node ID value (`Amf.sonTarget`). |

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
* TNL associations are abstract bit strings; the port number cannot be carried by the
  `CPTransportLayerInformation` of this ASN.1 version, so the default port 38412 is always
  assumed (`defaultNgcPort`, REQ-38413-8.7.3.2-004). The result of establishing an association
  is a parameter (`GnbCfg.tnlEstablish`).
* Overload actions are stored (`GnbState.overloads`, with their GUAMI scope, action,
  reduction percentage and NSSAI list) and reported (`GnbOut.overloadStarted`); the actual
  rejection of RRC establishments is outside the model.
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
