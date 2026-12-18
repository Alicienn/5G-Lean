# Composition of the mobility group (TS 38.413 clause 8.4)

Machines: `Machine.connect kind (gPeer cg A R ord) (amf ca A R P)` (`mobLink`), where `gPeer` is the
timed NG-RAN node `Mobility.gnb` routed by `gnbInput`, for the source connection `(A, R)`. All
statements hold for both link kinds, every pair of configurations (so every value of the
`Readings` parameters), every order of simultaneous expiries and every schedule of `NetInput`
(environment inputs and ticks of the node, environment inputs of the AMF, deliveries, losses).
Everything is proved on the real machines; there is no abstraction.

## Files

| File | Content |
|---|---|
| `MobilityStep.lean` | Per-handler facts (`AFacts`, `GFacts`, `GAcc`) proved on every handler of the real machines, tick handling (`TickRes`, `TickAcc`) |
| `MobilityPeers.lean` | `gPeer`, `mobLink`, step facts of the two peers |
| `Mobility.lean` | The inductive invariant `Inv` / `MobInv` (`mobInv_run`, `mobInv_reachable`) |
| `MobilityProps.lean` | `pair_consistency`, `responses_le_requests`, `response_has_request`, `accepted_le_required` |
| `MobilityGate.lean` | The interface gate (`gate`, `gatePeer`, `gated_mobility_idle`) |
| `MobilityTests.lean` | `#guard` counterexamples to the naive agreement |

These modules are not imported from `FiveGLean.lean` (it is not edited here); the owner imports them.

## 1. UE NGAP ID pair consistency (`pair_consistency`, `Inv`)

* Every source-role message (HANDOVER REQUIRED, CANCEL, status transfers, SUCCESS in one direction;
  COMMAND, PREPARATION FAILURE, CANCEL ACKNOWLEDGE, DOWNLINK status transfers in the other) in
  flight or delivered carries the pair `(A, R)`. Target acknowledge and notify carry the pair of the
  prepared target handover, downlink status transfers the pair the AMF holds for the target, the
  path switch acknowledge the pair of the AMF.
* True agreement form: AMF has the target pair `(x, r)` (acked or notified) => the NG-RAN node has a
  prepared target handover `(x, r)` (`agreeT`); AMF path switch `done` is implied by the NG-RAN node
  `done` (`agreeP`, the answer is sent by the AMF before the node learns it).
* The naive form (equivalence, or NG-RAN node => AMF) is false: the node holds the pair from the
  allocation on, the AMF from the acknowledge on. `MobilityTests.lean` gives the reliable
  counterexample (acknowledge in flight) and the lossy one (acknowledge lost: never agreed).
* HANDOVER REQUEST and HANDOVER FAILURE carry only the AMF UE NGAP ID (no RAN id) and the PATH
  SWITCH REQUEST only the RAN id; for those the provenance invariants `tgtProv` and `failProv`
  state that the AMF id comes from a delivered HANDOVER REQUEST.

## 2. Request before response, exactly once (`responses_le_requests`, `accepted_le_required`)

* Counts: commands plus failures sent by the AMF are at most the HANDOVER REQUIREDs of the
  connection delivered (`c2`); cancel acknowledges at most the cancels (`c3`); path switch answers
  at most the requests (`c4`); target acknowledge/failure at most the HANDOVER REQUESTs (`c1`).
  `response_has_request` gives the existence form.
* Acceptance at the source node (`accepted_le_required`): the answers the source node accepts
  (outputs `handoverCommand` / `preparationFailed`) number at most the HANDOVER REQUIREDs it sent.
  Mechanism (`GAcc`): an answer is accepted only in state `preparing`, which it leaves, and
  `preparing` is entered only by sending a HANDOVER REQUIRED.
* Timers: the expiry of `TNGRELOCprep` in `preparing` leaves `cancelling`
  (`prepExpiry_cancelling`); in `cancelling` a late COMMAND or PREPARATION FAILURE is ignored, no
  state change, no acceptance (`srcCommand_cancelling`, `srcPrepFailure_cancelling`); the expiry of
  `TNGRELOCoverall` moves `prepared` to `idle`; a tick never accepts an answer and never enters
  `preparing` (`expiries_acc`, all expiry orders).

## 3. Interface precondition (`MobilityGate.lean`)

`gate M` keeps an `Iface.NgPhase` (reported by the node of the interface group; `GInv.s1`,
`AInv.s2` say that `up` is reached only after an NG SETUP RESPONSE was received/sent) and forwards
an input to `M` only in phase `up` (`gate_drops`, `gate_processed`). `gated_mobility_idle`: for every
schedule that never reports `up`, the gated NG-RAN node and AMF stay in their initial states, no
message is sent or delivered, nothing is output (`gated_mobility_roles_idle`: all three roles idle).
The gate is a wrapper: the invariants of 1 and 2 are stated for the ungated machines, and gated
behaviour is a sub-behaviour (every gated step is the ungated step or a no-op).

## Limits (not proved)

* The converse agreement "NG-RAN node prepared `(x, r)` => AMF requested/acked `(x, r)`" needs a
  single-outstanding-request token invariant including identifier matching; only the provenance and
  count forms are proved (the converse of the naive form is false in general anyway).
* No timer-coherence invariant ("`TNGRELOCprep` running iff `src = preparing`"); acceptance is
  argued from the state and a potential, which does not need it.
* The RAN UE NGAP ID of PATH SWITCH REQUEST FAILURE is not matched to the request in the composition.
* Gated machines are not given their own copy of `MobInv`; the gate is shown to drop inputs and so
  to refine the ungated machines.
