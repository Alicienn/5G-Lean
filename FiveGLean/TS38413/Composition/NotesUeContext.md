# Composition of the NG-RAN node and the AMF (UE context group, clause 8.3): what is proved

Scope: `ueLink kind cg ord ca = Machine.connect kind (gnb cg ord) (amf ca)`, for every link kind
(`.reliable`, `.lossy`), every NG-RAN node configuration `cg : GnbCfg` (including the reading parameters
`relocExpiryReading`, `qosResume`, `rangingCei`, see `UeContext/Waivers.md`), every expiry order `ord` of
the timed node (`TNGRELOCOverall`), every AMF `Params`, and every input sequence (environment inputs and
ticks of both nodes, deliveries, losses). Statements are about `Machine.run` from the initial state, so
they hold at every prefix of every schedule.

## Everything is proved on the real machines

No abstraction and no refinement step. The handlers of `UeContext/Gnb.lean` and `UeContext/Amf.lean` are
analysed one by one (`UeContextStep.lean`: `GOk`, `AOk`; `UeContextRel.lean`: `GStatOk`, `AStatOk`), the
timed node is handled through `TimedMachine.handleExpiriesAux` (`expiries_tick`), the connected machine
by case analysis on the scheduling input. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`
at most; no `sorry`.

Files: `UeContextStep` (handler facts: where identifiers come from), `UeContextAgree` (agreement under
a coherent environment), `UeContextAcc` (responses and requests), `UeContextGate` (interface phase gate),
`UeContextRel` (static shape of the messages, release accounting), `UeContext` (statements, witnesses,
release handshake). `UeContext.lean` imports the others; add `Composition/UeContext.lean` to `FiveGLean.lean`.

## (1) UE NGAP IDs

* Provenance (`gnb_ids_provenance`, `amf_ids_provenance`): after any step an identifier of a node is the
  one it held, absent, an earlier AMF UE NGAP ID (New AMF UE NGAP ID procedure) or one that arrived with
  the input. A node never invents an identifier.
* Messages (`ids_in_messages_gnb`, `ids_in_messages_amf`): every identifier in a message that a node
  sends is of that kind, plus the echo of the identifiers of the request being answered. This is the true
  form of "carried by every message": the INITIAL CONTEXT SETUP FAILURE for a request received in a busy
  state carries the identifiers of the request, not those of the node.
* Shape (`messages_carry_ids`, over every schedule, for the messages in flight, delivered and sent): all
  messages of the NG-RAN node carry both identifiers, except the RAN CP RELOCATION INDICATION (RAN UE NGAP
  ID only, by definition) and the non-UE-associated RETRIEVE UE INFORMATION; all messages of the AMF carry
  both, except the non-UE-associated UE INFORMATION TRANSFER. The AMF holds both identifiers or none
  (part of `msgs_shape_run`).
* Agreement. The naive form "the pair at the NG-RAN node equals the pair at the AMF" is false. The
  environment of each node sets the identifiers (`attach`, the `fresh` of an allocation, the RAN UE NGAP ID
  of a RAN CP relocation) independently, and an INITIAL CONTEXT SETUP REQUEST replaces the identifiers of the
  node. Witnesses (`Witness` in `UeContext.lean`, `#guard`): the environments name different pairs
  (`wrongPair`); a UE CONTEXT RELEASE COMPLETE is in flight (`inFlight`: node reset, AMF not yet); a New
  AMF UE NGAP ID procedure is under way (`newId`: the node uses the new value on reception, the AMF only when
  the response arrives). Also `icsHeals`: the identifiers of an INITIAL CONTEXT SETUP REQUEST replace those of
  the node, so a mismatch heals.
  True form (`agree_run`, `coherent_agreement`): if every environment input of the schedule is coherent
  with a pair `(A, R)` (`Coh A R`: attach, allocation and RAN CP relocation inputs name `A` and `R`, and a New
  AMF UE NGAP ID IE of a modification is `A` or unusable), then in every state of the run the only AMF UE NGAP
  ID anywhere (states, pending New AMF UE NGAP ID, earlier identifiers, both channels, all logs) is `A` and the
  only RAN UE NGAP ID is `R`: whenever both nodes hold a complete pair, it is the same pair. Not covered: a
  schedule with a genuine change of the AMF UE NGAP ID (modification with a New AMF UE NGAP ID different from
  the current one); the pair then differs between the request and the response (`newId`).
* Release (`gnb_release_complete_clean`, `release_complete_in_flight_pending`,
  `release_complete_delivered_clean`). A step of the NG-RAN node that sends a UE CONTEXT RELEASE COMPLETE
  leaves the node with the empty state (no identifiers, no context, no pending procedure) and is the
  `releaseDone` step. A UE CONTEXT RELEASE COMPLETE in flight to the AMF implies that the AMF has a release
  pending (accounting of the commands against the completes, over all schedules). In a coherent run, the
  delivery of a UE CONTEXT RELEASE COMPLETE leaves the AMF without identifiers, and, if it held an
  association, with no release, initial context setup or modification pending. "Neither side keeps the
  association" therefore holds at the send step for the node and at the delivery step for the AMF; between the
  two an environment `attach` could re-establish one at the node, which is outside the claim.

## (2) Responses are preceded by exactly one matching request (`UeContextAcc`)

`net_ics`, `net_mod`, `net_release` (NG-RAN node answering), `net_suspend`, `net_resume`, `net_mt` (AMF
answering). At every prefix of every schedule, for the procedure `ep`:
responses of `ep` sent ≤ requests of `ep` delivered ≤ requests of `ep` sent by the peer. A response
consumes one request, so it is preceded by one and no request is answered twice; "matching" is the
procedure (message class) of the response. The proof is the accounting of the handlers
(`Theorems.lean`: pending-procedure counter + responses ≤ pending + requests, for each step including
the ticks) lifted to the connected machine by `connect_acc_A` / `connect_acc_B`. Not covered: the identifiers
of the response equal those of the request (they are covered by the identifier statements, not as a
request/response pairing), and the procedures with no response (class 2).

## (3) Interface precondition (`UeContextGate`)

`Gated m free` wraps a machine of the group with the interface phase (`Iface.NgPhase`): the phase is an
input (`GEnv.phase`, driven by the node that runs the NG Setup procedure); a message, or an environment input
that is not free (only the clock tick is free), reaches the machine only when the phase is `.up`, otherwise it
is dropped (`gated_msg_dropped`, `gated_env_dropped`). The ghost field `processed` records the phase seen by
each processed input. Theorems: `gated_processed_up` (every processed input saw `.up`),
`gated_never_before_setup` (while the interface was never `.up`, nothing was processed),
`gated_gnb_processed_up`, `gated_amf_processed_up` (the instances), `gated_link_processed_up` (the connected
gated machines, every schedule, phase changes included). `gate_up_needs_ng_setup` ties the phase to the Iface
composition: a gate whose phase equals that of the NG-RAN node of `Iface.link` and is `.up` is only possible
after an NG SETUP RESPONSE was delivered (`Composition.gnb_up_needs_setup`). The gate is a wrapper, not part
of `gnb`/`amf`: the proofs of (1) and (2) are for the ungated machines, and the gated machines are the
ungated ones restricted by the gate (`Gated` only drops inputs). The gate does not model a later fall back of
the phase (a `tnlUp` in the Iface group); a phase input `.down` stops the processing of new inputs, the state
of the group machine is kept.

## Finding while composing

`recvRetrieve` (AMF receiving RETRIEVE UE INFORMATION) returned the empty state and dropped the connection of
the AMF. Fixed (`recvRetrieve s m` keeps the state); see `UeContext/Waivers.md`.
