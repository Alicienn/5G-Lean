# Behavioural framework: machines, timers, composition, refinement

Status: formalized (V3 design review done, see `review/reports/lts.json` and `review/reports/lts-triage.md`).
Modules: `FiveGLean/Core/LTS.lean`, `FiveGLean/Core/Timer.lean`, `FiveGLean/Core/Compose.lean`,
`FiveGLean/Core/Channel.lean`.
Examples: `FiveGLean/Core/Examples/ReqResp.lean`, `FiveGLean/Core/Examples/TwoTimers.lean`.

Every protocol procedure of the project (5GMM, 5GSM, RRC, NGAP, PDCP, ...) is written with this framework. This page explains the design and how to use it.

## In plain words

A protocol entity is a box with a state. Something arrives (a message, a user action, a timer that runs out); the box updates its state and emits messages. In Lean this box is a function `step : State → Input → State × List Output`. Because it is an ordinary function, Lean can run it (to replay a real capture or a test vector) and reason about it (to prove that something bad never happens). Timers count abstract ticks; when one runs out, the box receives an "expiry" event. Two boxes can be connected by message queues that may lose messages, and a simple abstract description of a procedure can be shown to be respected by the detailed one ("refinement").

## Two levels: relations for proofs, functions for execution

| Level | Lean | Used for |
|---|---|---|
| Relational | `LTS σ α` with `Init : σ → Prop` and `Step : σ → α → σ → Prop` | specifications, abstract models, nondeterminism, proofs |
| Executable | `Machine σ ι ο` with `init : σ` and `step : σ → ι → σ × List ο` | N4: simulation, trace replay, test vectors |

`Machine.toLTS` gives the relational view of a machine. Its labels are pairs `(input, outputs)`. The bridge theorems are:

- `Machine.exec_iff_trace`: a relational execution is exactly a computed trace (`Machine.trace`).
- `Machine.replay_iff`: `replay` accepts an observed trace exactly when it is an execution.
- `Machine.toLTS_deterministic`: the relational view of a machine is deterministic.

So a theorem proved on `m.toLTS` speaks about the very function that is executed against captures.

## Implementation-dependent behaviour

The specifications often leave a choice to the implementation ("may", unspecified orderings, configurable values). The rule is: never fix such a choice arbitrarily. Two mechanisms:

1. **Static parameters.** The function that builds the machine takes the choice as an argument: a configuration structure, a timer value, a policy function, an `ExpiryOrder`. Theorems are stated for all values of the argument. Example: `client_refines_spec (cfg) (ord)` in `ReqResp.lean`.
2. **Dynamic choices (oracles).** A choice made at run time is carried by the input: `Machine.ofOracle` builds a machine whose input is `(ι × χ)`. A theorem for every input sequence is a theorem for every sequence of choices. `LTS.relabel` hides the choice part of a label when needed.

Totality: `step` is total, so a model must say what happens on every input in every state. When the specification says nothing, the model should either follow an explicit rule of the specification (for example a "message not compatible with the protocol state" clause) or expose the choice as a parameter. A catch-all "ignore" branch is acceptable only when that is what the specification prescribes, and it must then carry the matching `@[req]`.

## Timers

- `Timers τ`: remaining ticks for each running timer, indexed by a finite type `τ` of timer names (`Enum τ`). For timers that exist per instance (one timer per PDU session, for example), use an index type such as `T × Fin 16`, or a product type with an `Enum` instance.
- Commands from the specifications: `TimerCmd.start t v` (start or restart with `v` ticks) and `TimerCmd.stop t`.
- Values: never hard-coded in the framework. A `TimerConfig τ` holds default values as a model parameter; a network-provided value is stored in the protocol state and passed to `start`.
- `TimedMachine`: a handler `TCtx τ → σ → TEvent ι τ → σ × List (TimerCmd τ) × List ο`. The context gives the timers (for "if timer T is running") and the current time. Events are inputs or expiries. `initCmds` starts timers in the initial state.
- `TimedMachine.toMachine ord`: the executable `Machine` with inputs `TInput ι` (an input or a `tick`). On a tick, the clock advances by one, timers count down, and timers that reach zero expire; their expiries are handled one after the other in the order `ord` picks for this tick.

Semantics, all proved or checked:

- A timer started with `v ≥ 1` ticks expires on exactly the `v`-th tick (`Timers.expires_exactly`). A value of `0` expires at the next tick; when a specification gives a zero value a special meaning (such as "deactivated"), the model handles it before issuing `start`.
- Each expired timer is reported once (`tick_fired_nodup`) and is stopped (`tick_fired_stopped`).
- Reasoning about a tick from single events: `handleExpiries_preserve` (a predicate preserved by every expiry is preserved by a tick) and `handleExpiries_outputs` (if every output of an expiry handled in such a state satisfies `Q`, so does every output of the tick).
- Simultaneous expiries: the order is a parameter (`ExpiryOrder`, which may differ from tick to tick). If the handler of one expiry starts or stops a timer whose expiry is pending on the same tick, that pending expiry is cancelled (it would be stale). See `TwoTimers.lean`.
- Time: `toMachine_now_tick` (a tick advances the clock by one) and `toMachine_now_input` (an input does not).
- How long a tick lasts is chosen by each model (one second for NAS timers, one millisecond for RRC, ...).

## Composition

- `Machine.par`: asynchronous product (each input goes to one machine). `par_stable` combines invariants.
- `Machine.sync`: synchronous product (both machines consume each input). `sync_stable` combines invariants.
- `Machine.cascade`: serial composition (the outputs of the first machine are the inputs of the second), with `cascade_run`.
- `Machine.connect kind A B`: two peers linked by two FIFO channels. Peer inputs are `peerMsg ⊕ envInput`, peer outputs are `peerMsg ⊕ envOutput`. The schedule is the input sequence (`NetInput`: environment input to either peer, deliver the oldest message in either direction, lose it on a lossy link), so a theorem for all input sequences covers all schedules and all loss patterns. Proved channel properties: `reliable_recv_prefix` (what is received is a prefix of what was sent) and `lossy_recv_sublist` (a subsequence). The `sent`/`recv` logs in `Net` are observation variables for such statements.

Not modelled by `connect` (by design, to be built on top when a protocol needs it): reordering, duplication, bounded capacity, a shared clock between peers (each peer gets its own ticks, so all relative timings are covered).

- `Machine.connectBag A B` (`Channel.lean`): the same peer interface over the weakest channel. The state `BagNet` keeps the log of every message ever sent in each direction, and that log *is* the channel: a message is never removed from it. The schedule (`BagInput`) is an environment input to either peer or `deliverAB k` / `deliverBA k`, which delivers a copy of the `k`-th message ever sent. Loss (never delivered), duplication (delivered twice), reordering and unbounded delay are therefore all choices of the input sequence. Proved: `bag_recv_sent` (every delivered message was sent) and `connectBag_sent_prefix` (the logs only grow). The FIFO lossy link of `connect` is the special case that delivers in order and at most once. Used by the RLC AM end-to-end proofs (`FiveGLean/TS38322/AmLink.lean`, `AmLive.lean`).

## Proof tools

- Executions and reachability: `LTS.Exec`, `LTS.Reachable`, `LTS.Traces`, with `Exec.append`, `Exec.split`.
- Invariants: `LTS.Inductive` and `Inductive.reachable` (the inductive invariant principle), `invariant_of_inductive` (strengthening), `Inductive.conj` (prove a new invariant using one already established). For machines, `Machine.Stable` and `Machine.invariant`.
- Refinement: `LTS.Simulation C A f` is a forward simulation where a concrete label `a` is matched by an abstract label when `f a = some b` and by stuttering when `f a = none`. `Simulation.refines` proves trace inclusion `LTS.Refines` (every concrete trace, mapped by `f`, is an abstract trace). `Refines.trans` composes refinements. `Machine.simulationOfAbs` builds a simulation from an abstraction function and an invariant, which is the usual case for deterministic machines.

Refinement here is a safety notion (nothing bad happens). Liveness (something good eventually happens, under fairness assumptions on the schedule) has no generic support yet: executions are finite input sequences. Liveness is stated in bounded form instead: for every finite schedule that satisfies an explicit fairness condition (for example "every byte of the SDU is carried by some PDU that the schedule delivers after it was sent"), the good event happens within that schedule. See `am_link_live` in `FiveGLean/TS38322/AmLive.lean`.

## Worked example (`ReqResp.lean`)

A client sends a request, starts a retransmission timer, retransmits on expiry up to `maxRetries` times, then reports failure; a response stops the timer and reports success. A server answers each request. Proved for every timer value, retry bound and expiry order:

- `inv_reachable`: the timer runs exactly while a request is outstanding, and the retry count is at most `maxRetries`.
- `client_refines_spec`: the timed client refines a three-state abstract specification (start once, then succeed or fail once).
- `requests_bounded`: over a lossy link, for every schedule and loss pattern, at most `maxRetries + 1` requests are sent.

`#guard` runs cover the nominal case, loss and retransmission, failure after the last attempt, a late response, replay of an observed trace and localisation of a divergent step (`Machine.firstDivergence`).

## How to write a protocol model

1. Define the state, inputs (messages and primitives from upper layers), outputs and timer names of the entity.
2. Write the handler of a `TimedMachine` (or a plain `Machine` if no timer is involved), one branch per specification rule, each tagged with the `@[req]` IDs it formalizes. Put implementation choices in a configuration structure or in the input.
3. Add `#guard` runs from examples of the specification and test vectors.
4. State invariants with `Machine.Stable` and prove them case by case; state the abstract procedure as an `LTS` and prove `Refines` with `Machine.simulationOfAbs`.
5. Compose with peers with `Machine.connect` and prove end-to-end properties for all schedules.

## Open points

- Compositionality theorems for refinement (refinement of components implies refinement of `par`, `sync`, `connect`).
- Liveness over infinite executions and generic fairness notions (weak and strong fairness); only bounded liveness with explicit fairness conditions is used so far.
- Bounded-capacity and bounded-delay channels (`connectBag` has unbounded delay; properties that need a bound, such as the absence of SN wrap-around with stale PDUs, are stated as hypotheses).
- Replay of partial observations (traces with timestamps but without explicit ticks, or with missing messages).
