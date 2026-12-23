# End-to-end scenarios

`FiveGLean/E2E/` connects one UE, a source and a target NG-RAN node, an AMF, an SMF and a UPF, and
proves properties of four chained scenarios over every schedule.

| Scenario | Start | Theorems |
|---|---|---|
| Initial registration (TS 23.502, 4.2.2.2.2) | `registrationStart` | `registration_*` |
| PDU session establishment (4.3.2.2.1) | `sessionStart` | `session_*` |
| Xn handover (4.9.1.2.2) | `xnHandoverStart` | `xnHandover_*` |
| N2 handover (4.9.1.3) | `n2HandoverStart` | `n2Handover_*` |

## What is proved

Every ordered pair of nodes has a FIFO link. All interleavings between links are explored by a
checker whose soundness is a theorem (`Choreo.check_sound`); the four instances are evaluated by
`decide`, in the kernel.

* **Invariant** (every reachable state): the UPF sends downlink data only to a node that holds the
  UE context and expects that tunnel; an active PDU session of the UE is known to the SMF and the
  UPF and has resources at the serving node; a registered UE is registered in the AMF (or the AMF
  waits for REGISTRATION COMPLETE); the AMF is CM-CONNECTED only if the UE is.
* **No unexpected message**: every deliverable message is accepted by its receiver.
* **No deadlock**: a state without a message in flight satisfies the goal of the scenario, which
  includes that no node waits for anything and no supervision timer runs.
* **Termination**: schedules are bounded.
* **Chaining**: registration and session establishment end in one state whatever the schedule,
  and the next scenario starts from it.

## The release of the source and the end marker

Without time, in both handovers there is a schedule in which the source NG-RAN node releases the UE
context before the end marker reaches it (`xnHandover_endMarker_may_be_late`,
`n2Handover_endMarker_needs_timer`). The source can then no longer forward it, although TS 23.502
4.9.1.3.3 requires forwarding.

`FiveGLean/E2E/Timed.lean` adds bounded delays and a timer that holds the release. For every
message delay `D`:

| Handover | Guard | Timer that is enough | Timer that is too short |
|---|---|---|---|
| N2 | the source AMF timer of clause 4.9.1.3.3, started on Handover Notify | at least `3 * D + 1` ticks (`n2Handover_timed`) | `3 * D` for `D = 1` (`n2Handover_timer_too_short`) |
| Xn | a delay in the target before the context release, an implementation choice | at least `4 * D + 1` ticks (`xnHandover_timed`) | `4 * D` for `D = 1` (`xnHandover_timer_too_short`) |

With a sufficient timer no end marker reaches a released source, the invariant holds, no message is
unexpected and there is no deadlock. These theorems do not state termination for the timed system.
The bounds hold in this model, where nodes take no processing time and a delay is bounded per
message: they are not values for a real network.

The proof is for all `D`: only the untimed relaxation is explored (the held message may be sent at
any time once the timer started), and an invariant on the ticks left does the rest.

## Lost messages

`E2E/Loss.lean` lets the radio link lose the REGISTRATION ACCEPT and REGISTRATION COMPLETE. When the
links are quiet, the AMF's T3550 expires and its TS 24.501 handler retransmits the ACCEPT, at most
four times. With up to four losses every run ends with both ends registered
(`registration_loss_sound`); with five the UE can stay unregistered (`registration_loss_five`);
without the timer one loss stops the procedure (`registration_loss_needs_timer`). After a lost
COMPLETE the registered UE answers the retransmitted ACCEPT with a new COMPLETE
(`retransmitted_accept_acknowledged`). The specification can be read two ways here: TS 24.501 clause
5.5.1.2.4 has the UE return a COMPLETE on an ACCEPT that carries a 5G-GUTI, while the general rule of
clause 7.4 asks for a 5GMM STATUS with cause #98 for a message not compatible with the protocol
state. The model follows the clause of the procedure.

The radio link may also lose the PDU SESSION ESTABLISHMENT REQUEST. The T3580 handling of the
TS 24.501 abnormal cases (`Est.Abn`) then retransmits it: up to four losses the session is
established (`session_loss_sound`), with five the UE gives up (`session_loss_five`).

A lost REGISTRATION REQUEST is repaired by the UE's TS 24.501 handler: T3510 expires, T3511 restarts
the registration, and after the fifth failure T3502 does (`request_loss_sound`, seven losses). The
UE timers expire only when the links are quiet.

The radio link may also lose the RRC reconfiguration that carries the ESTABLISHMENT ACCEPT. The
NG-RAN node then reports the setup as failed, the SMF applies the abnormal case of clause 6.4.1.7
(accept not forwarded) and rejects the request with cause #26: every run ends with the session either
on every node or on none (`accept_loss_sound`). The node's supervision is an assumption of this model,
taken to be shorter than T3580. No other message is lost in this model and no other retransmission
timer is run.

### Lost handover messages

`FiveGLean/E2E/HandoverLoss.lean` runs both handovers with one message lost. The source NG-RAN node's
supervision timers expire only once the links are quiet, so they are taken to be longer than any
delivery.

- Xn: a lost HANDOVER REQUEST or REQUEST ACKNOWLEDGE is repaired by `TXnRELOCprep` and HANDOVER
  CANCEL; a lost UE CONTEXT RELEASE by `TXnRELOCoverall` and a release request to the AMF
  (`xn_loss_sound`).
- N2: a lost message of the preparation (REQUIRED, REQUEST, REQUEST ACKNOWLEDGE, COMMAND) is
  repaired by `TNGRELOCprep` and HANDOVER CANCEL; the AMF releases the target and the SMF drops the
  prepared path (`n2_loss_sound`).

Every run ends with the handover completed, or abandoned with the source still serving the UE and
nothing left at the target. What the AMF does toward the target and the SMF after a cancellation is
modelled as a release and an SM context update; the AMF machine of TS 38.413 runs only the
connection with the source there. The model sends the cancel acknowledge to the source without
waiting for those releases, whereas TS 23.502 clause 4.11.1.2.3 draws it after them. Losses of the RRC messages, the status transfers, the path switch
and the N2 release are not covered.

### A lossy N4

PFCP runs over UDP, so N4 is the core interface that really loses messages. `FiveGLean/E2E/PfcpLoss.lean`
gives the SMF the reliable delivery of TS 29.244 clause 6.4: the request is kept until its response
arrives and is retransmitted on `T1`, up to `N1` = 3 times. With up to three lost N4 messages, the
session setup and both handovers complete on every run (`n4_session_sound`, `n4_xn_sound`,
`n4_n2_sound`); with four the SMF gives up and notifies its application layer
(`n4_session_gives_up`). The model assumes that the UPF answers a retransmitted request like the
first one.

NGAP and XnAP run over SCTP and the service based interfaces over TCP, which repeat lost packets
themselves. The losses of NGAP and XnAP messages in the handover scenarios therefore stand for a peer
that does not answer, which is what the supervision timers of the source node guard against. Losses on
the service based interfaces are not modelled.

## Release of a PDU session

`FiveGLean/E2E/Release.lean` releases the established session, on a request of the UE or on a decision
of the SMF, with the 5GSM release machines of TS 24.501 (T3582, T3592) and the NGAP resource release
of TS 38.413.

- With up to two lost radio messages every run ends with the session, the tunnels and the SM context
  gone from every node (`ue_release_sound`, `network_release_sound`).
- With a UE that never answers, the SMF gives up after the fifth expiry of T3592 and the network
  holds nothing of the session (`mute_ue_sound`). The UE still believes the session active until it
  is reachable again.

The order matters: if the radio resources are released before the N4 session, the UPF still sends
downlink packets to a node without a tunnel. The model therefore releases N4 first and sends the
command once the UPF has answered, as TS 23.502 clause 4.3.4 orders it. The RRC messages of the
reconfiguration and the registration that follows an abandoned release are not modelled; the PCF
association is added in `E2E/Policy.lean` (below).

## Deregistration

`FiveGLean/E2E/Dereg.lean` runs the UE-initiated deregistration of a UE with a PDU session, with the
TS 24.501 handlers of clause 5.5.2.2. The AMF has the SMF release the session (N4 first) before it
answers and releases the UE context. With up to two lost radio messages (`dereg_sound`), and with
"switch off" (`switch_off_sound`), nothing of the UE is left on any node. The network-initiated
deregistration is in `FiveGLean/E2E/DeregNetwork.lean`; a release crossed with an N2 handover is in
`FiveGLeanHeavy/Crossing.lean` (below). Policy associations are added in `E2E/Policy.lean` (below).

In the network-initiated deregistration (T3522) every run with up to two lost radio messages releases
everything of the UE (`DeregNetwork.dereg_sound`), and with a UE that never answers the network holds
nothing of it after the fifth expiry (`DeregNetwork.mute_sound`).

## Policy associations

`E2E/Policy.lean` puts a PCF next to the scenarios. The SMF creates the SM policy association
(TS 29.512, `pcfCreate`, `pcfDelete`) when its session context appears and deletes it when the
context goes; the AMF does the same with the AM policy association (TS 29.507, `Lifecycle.step`)
for the registration. The exchanges with the PCF have their own ordered links and interleave with
the network, so a release can overtake a creation in flight, and the consumer then deletes the
association when the answer arrives. For the session establishment, both releases (two lost radio
messages) and both deregistrations (one lost radio message, a smaller bound because of the size of
the state space), every run ends with one association for each thing that still exists and none
otherwise.

Abstractions: procedures do not wait for the PCF, so the policy decision has no effect on the
network; the SBI links lose nothing; PCF-initiated updates and terminations are not composed; the
switch off deregistration and the silent UE are not composed with the PCF.

## A release crossed with a handover

`FiveGLeanHeavy/Crossing.lean` starts an N2 handover and lets the SMF decide on a release at any
later moment. The collision rules are:

* The source NG-RAN node that receives the release command while its preparation is running cancels
  the handover and then releases (TS 38.413 clause 8.4.1.2; the clause also allows it to reject the
  command and go on with the handover, which is not modelled).
* The SMF holds a release decided during a handover it accepted until the UE has arrived (TS 23.502
  clause 4.9.1.3.1).
* The AMF rejects a release command during the preparation and the SMF sends it again (TS 23.502
  clause 4.9.1.3.1, `TEMPORARY_REJECT_HANDOVER_ONGOING` of TS 29.518).
* The SMF does not accept the preparation of the handover of a session it is releasing. TS 29.502
  clause 5.2.2.3.4.2 allows an SMF that "cannot proceed" to return an error; it does not name this
  case, so it is a choice of the model.
* A UPF that has removed the N4 session answers a late modification (TS 29.244: cause 65, "Session
  context not found").

`crossing_sound` covers every interleaving, and `crossing_outcomes` shows that a handover that
completes, one that fails and one that the source cancels are all reachable. No message is lost, and
an Xn handover, a cancellation for a radio reason and a UE-requested release are not composed.

The state space is explored by `Memo.check` (`E2E/Memo.lean`), which visits each state once; the
tree walked by `Explore.check` is several orders of magnitude larger here. Measured on this
proof: 2430 states and 8724 transitions; about a third of the memory goes to comparing states and
the rest to evaluating successors in the kernel, so a cheaper comparison alone cannot bring it into
the default build. The kernel needs about
13 GB of memory for this proof, so it is **not part of the default build**: it lives in the separate
library `FiveGLeanHeavy`, built by the `Heavy proofs` workflow (with swap) on changes to it or to
the files it builds on. That job is not part of the main CI: a change can be merged while it still
runs, The job applies the same checks as the main CI to this library: no warning, at most four
requirement ids per link and `lake exe audit` (no `sorry`, standard axioms only). Its `@[req]` links
are not counted by the coverage dashboard.

## LTE handover and EN-DC with lost messages

`E2E/LteCommon.lean` gives an LTE UE (the RRC machine of TS 36.331 with its timers) and a core with
the EPS bearers of TS 29.274 at the MME and the S-GW, whose path switch is a Modify Bearer exchange
over GTPv2-C with the reliable delivery of clause 7.6. The radio nodes are the X2AP, S1AP and EN-DC
machines of the repository, composed as they are. The UE has three E-RABs and the target has no
radio resources for one of them.

| Scenario | File | Losses | Every run ends with |
|---|---|---|---|
| X2 handover | `E2E/LteX2Handover.lean` | up to 3 | the handover completed on the admitted bearers, the UE back at the source with its three bearers and nothing left at the target, or everything released at the eNodeBs (`x2_loss_sound`) |
| S1 handover | `E2E/LteS1Handover.lean` | up to 2 | the same three outcomes, with nothing left at the MME either (`s1_loss_sound`) |
| EN-DC SgNB addition, then possibly its release by either node | `E2E/LteEnDc.lean` | up to 2 | the SgNB added on the UE, the MeNB and the en-gNB, or nothing of it left on any of them (`endc_loss_sound`) |

The theorems also say that no message is unexpected, that runs are bounded, and that a safety
condition holds at every state: at most one eNodeB serves the UE, the UE keeps the source
configuration aside only while T304 runs, and a downlink path switched to the target finds the
target serving the UE or the UE gone; for EN-DC, no second bearer appears and a UE with the NR
secondary cell group has its NR bearer. Each outcome is reachable (`x2_completes`, `x2_returns`,
`x2_releases`, `s1_*`, `endc_adds`, `endc_ends_without_sgnb`). The instances are evaluated by
`decide +kernel`.

`E2E/LteForwarding.lean` treats the data: the UE gets the forwarded SDUs, then those of the new
path, in increasing order, without duplicate and without losing an unacknowledged one
(`forwarded_delivery_in_order`), if the forwarded packets and the end marker arrive. A lost end
marker holds the new path (`lost_end_marker_holds_new_path`).

### What the scenarios found

* The X2AP source asked the MME to release the UE context after `TX2RELOCoverall` but could not
  take the answer, and could not cancel an already prepared handover (TS 36.423 clause 8.2.4.1).
  Both events are added (`SourceEvent.cancel`, `SourceEvent.mmeRelease`).
* The EN-DC MeNB released the SgNB without reconfiguring the UE, which therefore kept the
  secondary cell group. `MnUe` now reconfigures the UE on a release of an added SgNB
  (TS 37.340 clause 10.4.1).
* A source that does not cancel when the UE returns to it leaves the handover prepared at the
  target (`x2_without_cancel_keeps_preparation`, `s1_without_cancel_keeps_preparation`,
  AMB-36423209).
* After a re-establishment the UE has released the secondary cell group: a MeNB that does nothing
  keeps an SgNB that the UE no longer uses (`endc_without_release_keeps_sgnb`).

### Assumptions and limits

* When no message is in flight, the UE does its recovery (T304, cell selection, re-establishment,
  radio link failure) before any network timer expires. The network timers are therefore taken to
  be longer than the UE's recovery.
* A lost radio message of the EN-DC scenario stands for a failure of the radio link.
* Only the messages listed in `droppable` of each scenario may be lost. The releases between nodes,
  the radio messages of a re-establishment and the status transfers are not.
* With the loss budgets above the MME never gives up the path switch, which takes four losses.
* "Released" looks at the radio nodes and the MME preparation: the release of the bearers in the
  core after a lost connection is not modelled.
* One UE, no MME or S-GW relocation, no conditional or DAPS handover, no handover during an EN-DC
  configuration.

## Paging and service request

`E2E/Paging.lean` starts from a registered UE with a PDU session in 5GMM-IDLE mode, to which
downlink data arrives. It runs the paging machines of TS 24.501 (`Notif.amfHandle`, T3513, and
`Notif.ueHandle`), the SERVICE REQUEST of clause 5.6.1.2.1 and its reception by the AMF
(`Svc.Amf.onRequest`), up to the new downlink tunnel. The paging and the service request may be
lost.

* With up to two losses and timers that expire in any order, a run ends with the user plane
  activated or with the UE idle and nothing pending (`paging_sound`).
* If T3517 expires before T3513, every such run ends served (`short_t3517_sound`).
* Otherwise one lost SERVICE REQUEST can make the network give up (`lost_request_can_fail`): the UE
  does not answer pagings while its own request is in progress. With the values of the model this is
  a statement about timer ordering, not about a real network.
* A UE that never receives the paging ends with nothing pending (`mute_sound`).

The AMF pages at most three times, the context setup and the core network exchanges are not lost,
and security, the NGAP messages, paging restrictions and service reject are not composed.

## What is reused and what is abstracted

Reused: the 5GMM registration handlers of TS 24.501 (`Reg.ueHandle`, `Reg.Amf.handle`), the 5GSM
establishment handlers (`Est.handleEvent`, `Est.smfAccept`), the RM and CM machines of TS 23.501
and, for the PDU session resource setup, the NG-RAN node and AMF machines of TS 38.413
(`PduSession.gnbStep`, `PduSession.amfStep`, wired in `E2E/Ngap.lean`). `session_ngap` states that
both machines end with no setup pending and that the node's session uses the UPF's uplink tunnel.

The N2 handover and the path switch run the mobility machines of clause 8.4
(`E2E/NgapMobility.lean`): HANDOVER REQUIRED, REQUEST, REQUEST ACKNOWLEDGE, COMMAND, the status
transfers, NOTIFY and PATH SWITCH REQUEST with its acknowledge. A step is refused if the machine
ignores its input or reports an error, so the theorems also say every such message is accepted.
`xnHandover_ngap` and `n2Handover_ngap` state what both sides' machines record at the end. The
encodings are toys for one session, one QoS flow and one DRB, no optional feature is supported, and
`TNGRELOCprep` and `TNGRELOCoverall` are not run. The UE context release of the source, XnAP and
HANDOVER SUCCESS are not run by an NGAP machine.

The Xn handover also runs the XnAP machines of TS 38.423 (`E2E/Xnap.lean`, `Ho.sourceStep`,
`Ho.targetRequest`, `Ho.acceptsSnStatus`): an immediate handover of one session in one slice, where
a step is refused if the machine ignores it or does not admit the session (`xnHandover_xnap`). Their
timers `TXnRELOCprep` and `TXnRELOCoverall` are not expired, and the UE CONTEXT RELEASE of XnAP is
the only release run by a machine.

In the session setup exchange, the transfer IEs are toy one-octet encodings, the NAS PDU is a placeholder whose
content travels beside the NGAP message, the node allocates its resources at once, and its response
is sent after the UE has reconfigured. The NGAP PDU session identifier is the constant 1: the AMF
model does not receive the identifier chosen by the UE.

Abstracted, so the theorems say nothing about them:

* The other NGAP messages (initial context setup, UE context release), RRC, service-based and N4
  messages are names with tunnel identifiers. The service models of TS 29.502 and 29.518 are not
  run here.
* Authentication and security mode control are bare exchanges, without keys or cryptography.
* Apart from the losses above, only nominal behaviour: reliable links, no rejection, no failure. The
  other timer whose expiry is modelled is the one that guards the release of the source.
* One UE, one PDU session, no AMF, SMF or UPF relocation, no registration update after handover.
