# Waivers and abstractions: TS 23.502 clause 4.2.2.2.2 (general registration)

Of the 163 normative requirements in clause 4.2.2.2.2, 154 are linked with
`@[req]` in `FiveGLean/TS23502/Registration.lean` and 9 are waived below with
specific reasons.

* `REQ-23502-4.2.2.2.2-036`: Optional cross-reference to the PEI retrieval procedure specified in clause 4.2.2.2.1; step 11 handling itself is formalized by `amfPeiTransferEncrypted` and `amfExtractImeiTacForRacs`.
* `REQ-23502-4.2.2.2.2-043`: Post-rejection PLMN selection rules belong to TS 23.122 outside TS 23.502; `ueApplyRegReject` records the trigger via `needsPlmnReselection`.
* `REQ-23502-4.2.2.2.2-064`: UDM and UDR instance selection relies on NF discovery procedures in TS 23.501 clauses 6.3.8 and 6.3.9 rather than the registration transition logic of this clause.
* `REQ-23502-4.2.2.2.2-066`: The internal `Nudr_DM_Query` lookup between UDM and UDR is abstracted as the `RegSubscriptionData` input passed into `amfStep`.
* `REQ-23502-4.2.2.2.2-114`: The format and evaluation rules for operator-defined access category definitions belong to TS 24.501; `RegAccept.operatorAccessCategories` holds the optional placeholder field.
* `REQ-23502-4.2.2.2.2-117`: The UE Capability Match Request sub-procedure is defined in clause 4.2.8a; its result is supplied as `RegAmfConfig.imsVoiceOverPsValue`.
* `REQ-23502-4.2.2.2.2-118`: Timing-dependent implementation choice for tentatively populating the IMS Voice over PS indicator when the match indicator has not yet arrived.
* `REQ-23502-4.2.2.2.2-126`: Enforcing the minimum `RRC_CONNECTED` duration for Extended Connected Time is an NG-RAN responsibility (TS 38.331 / TS 38.413); the AMF model emits `extendedConnectedTime` in `RegAccept`.
* `REQ-23502-4.2.2.2.2-161`: The Network Slice-Specific Authentication and Authorization protocol exchange itself is defined in clause 4.2.9.1; triggering and post-NSSAA outcomes are formalized by `amfNssaaTriggers` and `amfPostNssaaAction`.

## Modelling abstractions

* All per-NF steps are total, computable, and deterministic functions over explicit input/policy records.
* Cryptographic NAS integrity/ciphering, AUSF vector calculation, and message byte encodings are abstracted to boolean outcomes and typed records (those belong to TS 33.501 and TS 24.501).
* Optional parameters and "may" choices are represented as explicit `Option` / `Bool` fields so every allowed protocol outcome is reachable in the model.
