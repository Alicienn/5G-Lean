# Sentences of clause 8.2 that the model abstracts

Every normative sentence of clauses 8.2.1 to 8.2.5 (211 requirement IDs) is
linked with `@[req]` to a declaration. For the sentences below, the declaration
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

* The user plane failure actions of 8.2.3.2-038 to -041, -072, -073 are modelled
  as the environment's choice `ModOk.upAct`; the model sets the
  `User Plane Failure Indication Report` IE and signals `triggerNotify` or
  `triggerModInd`, but the triggered Notify or Modify Indication procedure is a
  separate input of the environment.
* The `S-NSSAI` of a Modify Request item is read as the presence of the item's
  extension container (see `Views.lean`).
* The values of the cause IEs are the closest radio network causes (`Causes`);
  the specification only asks for "an appropriate cause value".

## Review triage

Outcome of the blind V3 review of this module (see
`review/reports/ts38413-pdusession-triage.md`). The findings below are justified
modelling choices, not divergences of the NGAP-visible behaviour.

* The transfer IEs are modelled by presence flags and per-flow data, not by the
  full ASN.1 content. This covers the redundant-path IEs (8.2.1.2-013, -014;
  8.2.3.2-033, -034, -036: no redundant bearer or TNL lists), the integrity and
  confidentiality protection results (8.2.1.2-024: the IE is reported, its value
  is not tied to `Sess.integrityOn`), the maximum integrity protected data rate
  update (8.2.3.2-037: flags stand for the IE values) and the S-NSSAI of a Modify
  item (8.2.3.2-004: presence of the extension container, see `Views.lean`).
* The NG-U tunnel is a single session-level object (`Sess.ulTnl`, one tunnel per
  session). The model has no notion of which tunnel failed, so the user plane
  failure action `release` (8.2.3.2-039) releases all bearers and flows of the
  session, and the UL TNL update of 8.2.3.2-029 and -033 replaces the session
  value. The three alternatives of 8.2.3.2-038, -040 and -041 are the environment's
  choice `ModOk.upAct`; `none` stands for a node that does not act on the
  indication.
* 8.2.3.2-024: a flow with a UL NG-U UP TNL Information may be given a bearer; the
  DL TNL information is part of the resource decision `ModAns` (the node includes
  it "if supported").
* 8.2.1.4-004: when all flows of a Setup fail, the session is reported as failed
  (Unsuccessful Transfer) with the cause of the first failed flow; this is the
  specification's own outcome when no resource is established, and the failed
  flows keep their causes.
* 8.2.1.2-067: "should" is modelled as the AMF policy that sends the UE AMBR (and
  the slice AMBR list) once per session (`ambrSent`).
* 8.2.5.2-016: removing the QoS flow context models the de-association of its DRB
  at the NGAP level, where a flow without DRB has no observable state.
