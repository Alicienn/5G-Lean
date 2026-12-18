# Composition of the PDU session machines (clause 8.2): what is proved

Scope: `plink kind cg ca ig ia = Machine.connect kind (gnb cg ig) (amf ca ia)` (`PduSession.lean`)
for every link kind (`.reliable`, `.lossy`), every NG-RAN node configuration `cg` (including both
values of `noFlowSetup` and `noFlowModify`, AMB-6301/AMB-6302), every AMF configuration `ca`, every
pair of UE NGAP IDs `ig` (NG-RAN node machine) and `ia` (AMF machine), and every input sequence
(environment inputs of both nodes, deliveries, losses).

## Everything is proved on the real machines

There is no abstraction and no refinement step. The real `gnbStep` and `amfStep` are analysed
input by input (`PduSessionLedger.lean`: `gnb_delta`, one lemma per handler), the connected machine
through `StepRel` (`Net.lean`), and the single inductive invariant is `PInv`
(`pInv_stable`, `pInv_inductive`, `pInv_run`, `pInv_reachable`). The only helper outside the group is
that the derived `BEq` of `EP` and `MsgKind` is shown lawful (instances in `PduSessionLedger.lean`).
`PduSession.lean` is the main file; helper files `PduSessionLedger.lean`, `PduSessionGate.lean`,
`PduSessionJoint.lean`. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`.

## (1) UE NGAP IDs (`PduSession.lean`)

* `pdu_ids_stable`: the pair of each end never changes (`n.a.ids = ig`, `n.b.ids = ia`).
* `pdu_msgs_carry`: **the true form.** Every message sent by the NG-RAN node machine, in flight to
  the AMF or delivered to it, carries `ig`; every message of the AMF machine carries `ia`.
* `pdu_ids_agree`: when both machines are created for the same connection (`ig = ia`) the pair is
  agreed at both ends and every message in flight or delivered, in both directions, carries it.
* The **naive form is false**: "every message in flight carries the pair of its receiver" fails for
  `ig ≠ ia`. Counterexample as `#guard` in `Witness.mismatch`: AMF pair `(6, 9)`, NG-RAN pair `(5, 9)`; the
  AMF's request carries `(6, 9)`, the NG-RAN node machine does not process it (state unchanged, no
  response, `gnb_wrong_ids`).
* `pdu_mismatch_no_response`: for `ig ≠ ia` no request is ever accepted: no response is ever sent
  and no request is in progress, for every schedule.

## (2) Responses (`PduSession.lean`, ledger in `PduSessionLedger.lean`)

For each procedure `p` (Setup, Modify, Release) a request is *accepted* when the NG-RAN node
receives a well-formed request of `p` with its pair; its key is the set of its PDU session IDs. A
response has the set of the PDU session IDs of both its lists as key.

* `pdu_responses`: `sentAB.filter (isResp p) = rs.map p.respMsg` and
  `rs.map respKey ++ pending` is a **permutation** of the keys of the accepted requests (`pending`:
  keys of the Setup / Modify requests in progress, none for Release, which is answered at once).
  This is a bijection between the responses sent and a subset of the requests received, the rest
  being in progress: no response without request, no request answered twice, for every schedule,
  loss pattern and environment input (including the answers of the environment in any order and the
  handover, which answers every request in progress).
* `pdu_response_has_request`: a response in the log of the messages sent is the message of a
  response view `r`, and some request that the AMF sent and the NG-RAN node received and accepted
  has exactly the set of PDU session IDs of `r`: no session appears in a response that was not in
  its request, and every session of the request appears (this is also the content of
  `setupFold_report`).
* `pdu_response_count`: for every set `k`, `#responses(k) + #in progress(k) = #accepted requests(k)`,
  and the same for the totals.
* "Preceded": every reachable state satisfies the permutation, so at the step that sent a response
  the matching request was already in the log of the received messages.

The permutation compares sets of identifiers (not multisets) so that Release, which ignores duplicate
identifiers (8.2.2.4-001), is covered by the same statement; the multiset form for Setup and Modify
follows from `setupFold_ids`/`modifyFold_report` (each entry of the request is reported once).
Not covered: the AMF side bookkeeping (the AMF consumes the oldest pending request for any response it
receives, as before, `amf_setup_response`; the AMF does not check the PDU session IDs of a response).

## (3) The interface precondition (`PduSessionGate.lean`, `PduSessionJoint.lean`)

`gate m` wraps a PDU session machine `m`: state = interface phase (`Iface.NgPhase`, the type of the
NG interface machines), the inner state and a log of the messages handed to `m` with the phase at the
time. A group message is handed to `m` only when the phase is `.up`; otherwise it is refused
(`gate_refuses`: nothing changes, only a `GateOut.refused` report; AMB-6303). The phase is set by an
input `GateIn.phase`, so a theorem for all input sequences covers every phase behaviour.

* `gate_log_up`: for every sequence of inputs every message processed (in particular every request)
  was received with phase `.up`; `gated_net_log_up`: same for the two gated machines connected by
  `Machine.connect` (every link kind and schedule).
* `gate_transparent`, `gate_inner_reachable`: while `.up` the gate is transparent; the inner state is
  always a reachable state of the ungated machine, so all invariants of the group hold for it.
* Refinement with the NG interface (`PduSessionJoint.lean`): `joint` runs `Iface.link` and the gated
  PDU session machines, the phase of each gate being the phase of its interface node (resynchronised
  after every interface step; the PDU part receives no phase input). `joint_gated_needs_setup`: for
  every interleaving, if the gated NG-RAN node machine processed a message an NG SETUP RESPONSE was
  delivered to the NG-RAN node; if the gated AMF machine processed one, the AMF received an NG SETUP
  REQUEST and sent an NG SETUP RESPONSE (`gnb_up_needs_setup`, `amf_up_needs_setup` through the gate).
  Executable witness: `JointWitness` (refused before the setup, processed after).

Not covered: the ledger of (2) for the gated machines (a refused message is in the receive log but not
accepted, so the ledger would be stated on the log of processed messages); the end-to-end statements are
proved for the ungated machines, which the gated ones refine (`gate_inner_reachable`).

## Both readings (task B)

`GnbCfg.noFlowSetup` and `GnbCfg.noFlowModify` (AMB-6301, AMB-6302; `PduSession/Waivers.md`). The
composition theorems above quantify over `cg`, so they hold for both values. `settleSetup_noFlow`,
`settleModify_noFlow` and `setupFold_sessions_ok` (in `PduSession/Theorems.lean`) say what each value does.
