# Triage of the V3 design review of the behavioural framework

Report: [lts.json](lts.json) (blind reviewer, Sonnet, design-review variant: the framework is generic and has no requirement IDs, so the reviewer checked the code against the framework goals and back-translated every declaration).

| ID | Sev. | Resolution |
|---|---|---|
| F1 | high | Fixed. Pending expiries of timers started or stopped by an earlier expiry handler on the same tick are cancelled (`TimedMachine.handleExpiriesAux`); checked in `Examples/TwoTimers.lean`. |
| F2 | medium | Fixed. `ExpiryOrder.reorder` takes the current time, so the order may change from tick to tick. |
| F3 | medium | Accepted with guidance: dynamic choices go in the input type `ι` of the timed machine; choices on expiry are covered by `ExpiryOrder` and by model parameters. Documented in `docs/LTS.md`. |
| F4 | medium | Fixed for the growth issue: `Timers.tick` tabulates the remaining values eagerly, so lookups do not grow with run length. |
| F5 | medium | Documented: per-instance timers use an index type such as `T × Fin n` with an `Enum` instance. |
| F6 | medium | Fixed. Handlers receive a `TCtx` with the timers and the current time. |
| F7 | low | Documented in `expires_exactly` and `docs/LTS.md`. |
| F8 | low | Partly: `toMachine_now_tick` and the `#guard` checks cover the executable machine; a full theorem is an open point. |
| F9 | medium | Documented: independent clocks per peer cover all relative timings. |
| F10 | medium | Documented as out of scope of `connect`; richer channels are an open point. |
| F11 | low | Fixed docstrings (no liveness claim). |
| F12 | medium | Open point: compositionality theorems for refinement. |
| F13 | low | Accepted: logs are needed for channel properties; a log-free variant can be added for model checking. |
| F14 | medium | Open point: replay of partial observations. |
| F15 | medium | Fixed docstring of `LTS.relabel`. |
| F16 | medium | Documented: refinement is a safety notion; liveness is an open point. |
| F17 | medium | Documented rule on catch-all branches in `docs/LTS.md` (only when prescribed by the specification, with its `@[req]`). The toy example has no specification. |
| F18 | low | Accepted: sound for the example as proved by `step_ok`. |
| F19 | low | Accepted: the docstring states what `Inv` says. |
| F20 | low | Fixed: `Examples/TwoTimers.lean` exercises simultaneous expiry, both orders, `isRunning` guards, provided values and `initCmds`. |
| F21 | low | Fixed: `TimedMachine.initCmds`. |
