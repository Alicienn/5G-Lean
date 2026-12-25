# Sentences of clause 8.2 that the model abstracts

The normative sentences of clauses 8.2.1 to 8.2.5 (211 requirement IDs) are
linked with `@[req]` to a declaration, except 8.2.1.2-065, -071 and 8.2.3.2-060, which the review
found only partly formalized (the Downlink TL Container of -071 is not handled: TS 29.585 is not
modelled). For the sentences below, the declaration
carries only the *interface* of the sentence (a flag, an IE, an output event) and
not the effect, because the effect is outside the NGAP procedure. Nothing here
is a refusal to model the NGAP-visible part.

## Effects in the SMF, the UE or the user plane (not NGAP behaviour)

The AMF forwards the transfer IE unchanged to the SMF (`fwd`, theorem
`fwd_transparent`); what the SMF does with its content is not modelled:
8.2.1.2-010, -015, -039, -066, -073, -078; 8.2.3.2-020, -031, -035, -050, -052,
-054, -056, -063, -068; 8.2.4.2-010; 8.2.5.2-002, -003, -005, -006, -007, -008,
-009, -022 (the SMF answer of 8.2.5.2 is the input `AmfEnv.smfResult`).

## "Use it as specified in TS 23.501 / TS 38.300 / TS 29.585 / TS 33.501"

The NG-RAN node stores the information (`FlowCtx.stored`, `Sess.stored`, for the
IEs it supports, `GnbCfg.supports`) and reports what the procedure text asks
(`setupRespIes`, `modRespIes`); how it uses the information (traffic policing,
header compression, redundant transmission, QoS monitoring, rate control,
DRB allocation, user plane security enforcement, multi-modal service,
expected UE activity, TSC handling, MBS) is internal to the NG-RAN node and
outside this model: 8.2.1.2-009 (resource part), -011, -012, -016, -017, -019,
-020, -023, -025, -028, -029, -033 to -038, -054, -055, -057, -068 to -071,
-074, -075; 8.2.3.2-004 to -011, -018, -019, -021, -028, -029, -033, -037, -042
to -044, -061, -064, -065.

## Resource decisions (implementation dependent, inputs of the machines)

Whether resources are available, which DRB carries a flow, which transport layer
information is allocated, whether to accept a flow with one of the alternative
QoS parameter sets, whether and whom to pre-empt: `SetupAns`, `ModAns`. The
specification's constraints on these answers are enforced by `settleSetup`,
`settleModify` and `preemptionOk` (8.2.1.2-002, -004, -029 to -031, -040 to
-053; 8.2.3.2-002, -012 to -017, -027).

8.2.1.2-003, 8.2.2.2-005, 8.2.3.2-003 (RAN Paging Priority): the node "may use"
it; the model reports it to the environment as `GnbOut.pagingPriority`.

## Choices left by the specification

8.2.5.2-016 to -019 ("either de-associate the DRB / release the PDU session, or
keep the previous transport layer information"): `GnbCfg.onFlowFail` and
`GnbCfg.onSessFail`.

## Not formalized beyond the abnormal-condition checks

* The values of the cause IEs are the closest radio network causes (`Causes`);
  the specification only asks for "an appropriate cause value".

## Review triage

Outcome of the blind V3 review of this module (see
`review/reports/ts38413-pdusession-triage.md`). Each medium finding was checked
against the raw text of clause 8.2: ten are fixed in the model and one is
disputed with a quote. Nothing is waived on the strength of "modelling choice".

* F1, F2 (8.2.3.2-038 to -041): `ModTransfer.upFail` carries the content of the
  *User Plane Failure Indication* IE (failure type, UL and DL NG-U UP TNL
  information). The failed tunnel is the bearer whose DL TNL it names; `newTunnel`
  replaces it (the new tunnel takes over its flows and uses the UL TNL of the
  indication). For `release` and `move` the Modify Response is followed by the
  procedure itself (`startUpFailureProcs`): Notify releases that bearer and its
  QoS flows only, with the cause "transport resource unavailable"; Modify
  Indication proposes them on the first other tunnel. A supporting node always performs one of the
  three (`upActOf`, theorem `upActOf_isSome`); `ModOk.upAct` is no longer
  optional and an impossible alternative (a new tunnel without DL TNL, moving
  without another tunnel) becomes `release`.
* F3 (8.2.3.2-024): a flow of the Modify Request with a UL NG-U UP TNL
  Information (`QosFlow.ulTnl`) is failed unless it is in a bearer of the
  response, i.e. its DL NG-U UP TNL Information is included.
* F4 (8.2.3.2-029, -033): `Sess.ulOf` and `Sess.redUlOf` keep the UL TNL of each
  transport bearer; the UL NG-U UP TNL Modify List (`ulTnlMod`, `redUlTnlMod`,
  pairs UL, DL) updates the bearer identified by the DL TNL.
* F5 (8.2.1.2-013, -014; 8.2.3.2-034, -036): `addUl`, `redUl`, `addRedUl` carry the
  UL TNL lists of the requests and `redBearers` the redundant DL TNL with the
  associated flows of the responses (kept only for the flows of the request, at
  most one bearer per UL TNL offered). In a Setup the *Redundant QoS Flow per
  TNL Information* is mandatory when the node supports redundant transmission:
  an answer without redundant bearer fails the session.
* F6 (8.2.3.2-004): the S-NSSAI of a Modify Request item is the extension IE
  `id-S-NSSAI` (148) of the item (`Views.snssaiOfExt`); other extensions are
  ignored.
* F7 (8.2.3.2-037): `SecInd.maxIntDl` and `maxIntUl` are the IE values; the
  Modify Request updates only the rates it carries (`Sess.maxIntDl/Ul`).
* F8 (8.2.1.2-024): `RespIe.integrityProtectionResult` and
  `confidentialityProtectionResult` carry the value, equal to `Sess.integrityOn`
  and `Sess.cipherOn` (`integrityPerformed`, `cipherPerformed`).
* F9 (8.2.1.2-067): "should": the AMF sends the UE AMBR if it has not sent it, and
  again on request (`AmfEnv.startSetup ... resendAmbr`); the UE Slice Maximum Bit
  Rate List no longer depends on `ambrSent`.
* F10 (8.2.1.4-004): disputed. `PDU Session Resource Setup Response Transfer`
  has the mandatory *QoS Flow per TNL Information* IE whose
  `associatedQosFlowList` has `SIZE(1..maxnoofQosFlows)`; with no established flow
  the Response Transfer cannot be built, and 8.2.1.2 says "For each PDU session
  resource which failed to be setup, the *PDU Session Resource Setup Unsuccessful
  Transfer* IE shall be included". The flows keep their causes in the
  Unsuccessful Transfer cause of the first failed flow.
* F13 (8.2.5.2-016): `Sess.deassociateDrb` removes only the DRB of the flow
  (the flow stays in the UE context without DRB and without NG-U transport bearer).

## Both readings (AMB-6301, AMB-6302, AMB-6303)

F10 is no longer decided by the model: the text allows two readings, both are implemented, and the
choice is a configuration parameter. All theorems of `Theorems.lean` and of
`Composition/PduSession*.lean` hold for every value of the parameters.

* F10 (8.2.1.4-004), AMB-6301: `GnbCfg.noFlowSetup`. `.sessionFailure` (default): a session without
  established QoS flow is reported failed with the Unsuccessful Transfer IE (cause of the first failed
  flow; before this change the generic "resources not available" cause was used when the flow
  faults were found on arrival). `.responseTransfer`: the session is reported with a Response
  Transfer whose failed list names every requested flow (no bearer; the encoding is the `Codec`'s
  business, the ASN.1 module asks for at least one flow in *QoS Flow per TNL Information*); the
  session is established without flow. Linked: `settleSetup`, `precheckSetup`, `NoFlowReport`.
  Theorem `settleSetup_noFlow` (an established session without flow exists only under
  `.responseTransfer` and has no bearer); tests `q1` to `q5` in `Tests.lean`; `setupFold_sessions_ok`
  (the sessions added to the UE context are exactly the ones reported successful, both readings).
* Same question for the Modify Request (8.2.3.4-003, -004, 8.2.3.2-049), AMB-6302:
  `GnbCfg.noFlowModify`. `.sessionFailure` (default): when no flow could be added or modified and the
  request asks for nothing else, the session fails (Unsuccessful Transfer); `.responseTransfer`:
  Modify Response Transfer with the failed list, configuration unchanged. Theorem
  `settleModify_noFlow` (a node failure of an accepted answer occurs only under `.sessionFailure`);
  test `q6`.
* 8.2.1.2-065 / 8.2.3.2-060 ("in the Response Transfer IE or in the Unsuccessful Transfer IE"): the
  same two parameters decide the IMS voice case when the IMS flow is the only flow. The two
  sentences are not linked: no single declaration both starts the fallback and reports the flow with
  the fallback cause.
* AMB-6303: the interface precondition is the wrapper `gate` of
  `Composition/PduSessionGate.lean`, not a parameter of the machines.
