# Waivers and abstractions: TS 29.571 clauses 5.4.4.43–5.4.4.98 and 5.4.5

Of the 165 requirements in `.cache/REQS.txt`, 162 are linked with `@[req]` in
`FiveGLean/TS29571/Subscription2.lean` and 3 are waived below because they
specify binary/header wire formats defined in external documents outside
TS 29.571.

## Waived requirements

- `REQ-29571-5.4.4.62-007`: Internal civic address payload structure (`Location-Information` and/or `Location-Data` RADIUS attributes) is defined in IETF RFC 5580; `TnapId.civicAddress` validates base64 `Bytes` encoding only.
- `REQ-29571-5.4.4.64-006`: Internal civic address payload structure (`Location-Information` and/or `Location-Data` RADIUS attributes) is defined in IETF RFC 5580; `TwapId.civicAddress` validates base64 `Bytes` encoding only.
- `REQ-29571-5.4.4.77-003`: The syntax of the `3gpp-Sbi-Binding` header value is defined in TS 29.500 clause 5.2.3.2.6 rather than TS 29.571; `PcfUeCallbackInfo.bindingInfo` checks non-empty presence only.

## Abstractions and design notes

* **Isolated dependency mirror (`Sub2Deps`).** Types belonging to earlier
  TS 29.571 clauses (`Mcc`, `Mnc`, `Tac`, `Nid`, `Dnn`, `CagId`, `FiveQi`,
  `BitRate`, `OffloadIdentifier`, `PlmnId`, `PlmnIdNid`, `Tai`, `Snssai`,
  `GeoServiceArea`, and enumerations `UeAuth`, `AuthStatus`,
  `BufferedNotificationsAction`, `SubscriptionAction`, `SnssaiStatus`,
  `TerminationIndication`, `CagProvisionOperation`) plus external placeholders
  (`GeographicArea`, `CivicAddress` from TS 29.572; `ValidTimePeriod` from
  TS 29.503) live inside `FiveGLean.TS29571.Sub2Deps` (and `Sub2EasServerAddress`
  for clause 5.4.4.80) so that this packet builds independently without name
  clashes against sibling TS 29.571 packets.
* **IEEE 802.11 SSID/BSSID format.** `TnapId.ssId`, `TnapId.bssId`,
  `TwapId.ssId`, and `TwapId.bssId` are modelled as non-empty strings; full
  IEEE Std 802.11-2012 octet-level constraints are not duplicated here.
* **Lean keyword avoidance.** The `end` attribute of `SdRange` (clause 5.4.4.67)
  is named `endSd` because `end` is a Lean 4 keyword.
* **Clause 5.4.4.99 (`PlmnLocation`).** Appears at the bottom of the converted
  `5.4.4.98.md` file but is outside this packet's scope and has no requirement
  IDs in `.cache/REQS.txt`; no declaration is emitted for it.
* **Clause 5.4.5.1 (`ExtSnssai`).** Has no requirement IDs in `.cache/REQS.txt`
  but is formalized (`ExtSnssai` and `ExtSnssai.valid`) to capture the
  combination of `Snssai` and `SnssaiExtension` including the exclusivity and
  range-membership note.
