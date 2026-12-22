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

## A property that does not hold

In both handovers there is a schedule in which the source NG-RAN node releases the UE context
before the end marker reaches it (`xnHandover_endMarker_may_be_late`,
`n2Handover_endMarker_needs_timer`). The source can then no longer forward it, although TS 23.502
4.9.1.3.3 requires forwarding. Message order alone does not exclude this; over N2 the
specification relies on a timer in the source AMF, which is not modelled.

## What is reused and what is abstracted

Reused: the 5GMM registration handlers of TS 24.501 (`Reg.ueHandle`, `Reg.Amf.handle`), the 5GSM
establishment handlers (`Est.handleEvent`, `Est.smfAccept`) and the RM and CM machines of TS 23.501.

Abstracted, so the theorems say nothing about them:

* NGAP, XnAP, RRC, service-based and N4 messages are names with tunnel identifiers. The NGAP
  machines of `TS38413` and the service models of TS 29.502 and 29.518 are not run here.
* Authentication and security mode control are bare exchanges, without keys or cryptography.
* Only nominal behaviour: reliable links, no timer expiry, no rejection, no failure.
* One UE, one PDU session, no AMF, SMF or UPF relocation, no registration update after handover.
