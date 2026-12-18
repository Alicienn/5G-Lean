# Composition of the NG-RAN node and the AMF (Iface group): what is proved

Scope: `Iface.link kind cg ca = Machine.connect kind (gnb cg) (amf ca)`, for every link kind
(`.reliable`, `.lossy`), every configuration `cg`, `ca`, and every input sequence (environment
inputs and ticks of both nodes, deliveries, losses).

## Everything is proved on the real machines

There is no abstraction and no refinement step. The real handlers of `Iface/Gnb.lean` and
`Iface/Amf.lean` are analysed one by one (`Node.lean`: `g_step`, `a_step`), then the connected
machine is handled through `StepRel` (`Net.lean`, one constructor per kind of scheduling input).
The single inductive invariant is `NetInv` (`Invariant.lean`); `netInv_stable`,
`netInv_inductive` (`LTS.Inductive` on `toLTS`), `netInv_run` and `netInv_reachable` state it.
`#print axioms` of every theorem: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`.

## (1) NG Setup precedes UE-associated procedures (`Setup.lean`)

`UeAssoc m`: INITIAL UE MESSAGE, UPLINK/DOWNLINK NAS TRANSPORT, NAS NON DELIVERY INDICATION,
REROUTE NAS REQUEST.

* `gnb_up_needs_setup`, `amf_up_needs_setup`: a node is `up` only after the setup exchange.
* `gnb_ue_msgs_need_setup` (and `_inflight_`, `_delivered_` variants), `amf_ue_msgs_need_setup`
  (and variants): a UE-associated message in flight, delivered or sent implies the AMF received
  and accepted an NG SETUP REQUEST (an NG SETUP RESPONSE is in the AMF's sent log, a request in its
  received log) and, for the NG-RAN node as sender, the response was delivered to it.
* `ue_msg_sent_only_when_up`: for every reachable state and every input, a UE-associated message
  added to a channel by that step was sent by a node whose phase was `up` before the step. This is
  the exact reading of "the sender's phase was `up`". It is stated on the step because a later
  `tnlUp` input sets the phase back to `down` while the message is still in flight, so "phase is
  `up` in the state where the message is in flight" is false.
* `delivery_before_setup_is_noop`: delivering a UE-associated message to a node that is not `up`
  leaves its state unchanged (it sends at most an ERROR INDICATION).

## (2) UE NGAP ID consistency (`Ids.lean`)

* `ids_consistent`: on both sides a local ID identifies at most one connection (`Consistent`), and
  the IDs in the tables are below the allocation counters (`Fresh`).
* `ids_pair_provenance`: every complete connection `(r, a)` of the NG-RAN node comes from a
  DOWNLINK NAS TRANSPORT of the AMF carrying exactly `(a, r)`.
* `ids_pair_agreement`: for every complete connection `(r, a)` of the NG-RAN node, the AMF has
  `(a, r)`, or it announced `(a, r)` in a DOWNLINK NAS TRANSPORT and later sent a message that
  releases connections (`RelAfter (DlIds a r) RelMsg sentBA`). `RelMsg` is an NG SETUP RESPONSE
  without UE retention, an NG RESET (or acknowledgement), an ERROR INDICATION or an NG REMOVAL
  RESPONSE; every AMF handler that drops a connection sends one in the same step (proved in `a_step`).
* `ids_pair_agreement_no_release`: if the AMF never sent such a message, the AMF has every complete
  connection of the NG-RAN node.
* `ids_pair_agreement_reliable`: on a reliable link, if the AMF does not have `(a, r)`, a releasing
  message is in flight to the NG-RAN node or was delivered to it.

Limits, stated honestly. The AMF has the pair or "released" is the strongest statement that is true.
A reachable counterexample to the stronger "pair at the NG-RAN node implies pair at the AMF unless a
release is in flight" is checked by a `#guard` in `Ids.lean` (namespace `Witness`, reliable link): the
AMF releases at a non-retaining NG Setup, the NG-RAN node (down after a `tnlUp`) ignores the response,
and a later retaining NG Setup is accepted by both, so the NG-RAN node keeps a connection the AMF
does not have, with nothing in flight. The connection is cleaned up by the AP ID error rules
(clause 10.6) at its next use. This is a property of the model of the retention agreement; the proof
therefore records the release as history. Not covered: half-established connections (RAN UE NGAP ID
only) and the converse direction (AMF connection implies NG-RAN connection or message in flight).

## (3) Criticality handling totality (`Reaction.lean`)

* Dispatch: `gnb_onMsg_eq`, `amf_onMsg_eq`: the reception handler of each node is, for every state
  and message, the handler of the reaction `gnbRx` / `amfRx` names for its (procedure, kind), with an
  explicit `unsupported` reaction (local error). `deliverAB_reaction`, `deliverBA_reaction`: a
  delivery consumes the oldest message and runs exactly that one reaction; `loseAB_no_reaction`,
  `loseBA_no_reaction`: a loss runs none.
* Criticality rules of clause 10.3: the Iface machines work on decoded messages and do not call
  `Receiver.receive` themselves, so this part is a lift, not a property of the machines' behaviour.
  `ie_reaction_total` (from `reaction_total`, `reaction_accepted_iff`), `delivered_verdict_cases`
  (the verdict of any `Receiver` and `Policy` on any message is either the procedure-code rule or
  the `iesVerdict` rule, after `applyPrecedence`), `delivered_reject_not_executed` (from
  `iesVerdict_reject_not_executed`), and `net_delivered_verdicts` (these facts for every message in
  the delivered logs of every reachable state).

## Adaptation to the extended Iface group

The proofs were repaired for the current `Iface` group (endpoint-based TNL associations, backup
names, SNPN support, `decodeOpen`, `Gnb.onInitialUe` and `Amf.onUplinkSon` taking the configuration,
the overload admission decision with the `rrcRejected` output, `SonTarget` in `forwardSon`). No
theorem statement changed. The only changes are in the proofs:

* `g_initialUe` takes the configuration and also covers the new branch in which the request is
  rejected by the admission decision (the node only emits a local `rrcRejected` output and its
  state is unchanged, so the step is "boring").
* `ab_upson` and the `uplinkSon` reaction of `Reaction.lean` take the AMF configuration.
* `b_amfcfg` (the AMF CONFIGURATION UPDATE handler grew considerably) needs a larger heartbeat
  budget (`set_option maxHeartbeats 4000000`); the proof itself is unchanged.
* `Reaction.lean`: `Receiver.receive` and `applyPrecedence` of `TS38413/Criticality.lean` are now
  wrappers of `RanAp.Crit`, so the proofs unfold the underlying definitions.

No theorem became false. `#print axioms` of the main theorems: `propext`, `Classical.choice`,
`Quot.sound` at most; no `sorry`.
