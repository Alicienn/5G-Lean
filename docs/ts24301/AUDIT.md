# TS 24.301: independent quality audit

The older parts of the TS 24.301 model had never been reviewed. This audit measured how right
their `@[req]` links were, removed or corrected the bad ones, and added what was missing to check
the procedures together: state machines for the UE and the MME.

## Sample of 120 links

Drawn with `tools/align_links.py --ts 24.301 --sample 120 --seed 24301` before any fix, and read
sentence against declaration.

| Verdict | Links | Share |
| --- | ---: | ---: |
| Right | 96 | 80 % |
| Weak or hollow | 19 | 16 % |
| Wrong | 5 | 4 % |

The share applies to the links as they were before this audit. The declarations removed below
are not a random draw, so the sample is not a measure of what remains.

### Wrong links (all fixed)

| Requirement | Defect | Fix |
| --- | --- | --- |
| 5.5.3.2.5-091 | cause #14 during periodic updating did not set update status U2 | `RejectEffect.csPsUpdateU2` |
| 5.5.1.2.4A-006 | "may notify the user" linked to a retry condition | link removed |
| 5.5.1.2.6-040 | "abort the attach" linked to an unrelated flag | link removed |
| 5.5.1.3.5-086 | the sentence is about the Operator CSG list, the model changed the Allowed CSG list | link removed |
| 5.5.3.3.5-032 | a CS fallback paging without fallback also aborted the procedure to MM | `FallbackCtx.pagingOnly` |

### Weak links in the sample

6.4.4.3-008, 6.5.1.4.3-017, 6.5.1.4.3-019, 6.5.1.4.3-027, 9.9.4.3-010 (a theorem that was true
for any mapping), 5.5.1.3.5-104, 6.6.1.2.4-001, 5.5.3.2.3-007, 5.6.1.4.2-014, 5.3.1.1-015,
6.5.4.4.1-024, 6.5.4.4.1-025, 6.5.4.4.2-002, 5.3.7-023, 5.4.3.2-026, 5.5.3.2.7-003 and
5.5.2.3.2-008 were unlinked, together with the siblings that had the same defect. 5.4.2.7-001 is
now linked to the MME machine, and 5.6.1.4.1-016 to a result type that tells the three events
apart.

## Hollow declarations

Beyond the sample, the older files were searched for identity functions, values passed through
unchanged and constants that ignore the condition of the sentence: 91 declarations (39 identity
functions, 36 pass-throughs, 16 constants) lost 195 link annotations; 79 were deleted and 12 kept
without link. The requirements that are now linked nowhere are listed in
[UNLINKED.md](UNLINKED.md): linked requirements went from 5281 to 5069 out of 5560.

## What the full reading of the procedures showed

The model was a collection of one decision function per sentence. Nothing tied them together, so
no run of a procedure could be executed, no attempt counter or timer could be followed across
procedures, and no collision or message loss could be checked. `FiveGLean/TS24301/Machine/` adds
this:

| Module | Content |
| --- | --- |
| `Common` | messages, cause classes, bearer contexts and their well-formedness |
| `Ue` | attach, tracking area updating, service request, detach, authentication, security mode control and bearer handling of the UE, with T3410, T3411, T3402, T3417, T3418, T3420, T3421 and T3430 |
| `Mme` | the network side for one UE, with T3422, T3450, T3460, T3485 and T3495 |
| `System` | both connected by a channel that loses, duplicates, reorders and delays messages |
| `Tests` | executable runs |

Proved for every timer configuration and every input sequence:

* `ue_timers_exact`, `mme_timers_exact`: exactly the timers the state calls for are running;
  `ue_procedure_guarded`: no procedure of the UE is left without a timer.
* `ue_inv`, `mme_inv`: no dedicated bearer without its default bearer, no bearer context outside
  a registration, attempt and retransmission counters within their bounds.
* `system_invariant`, `ue_bearer_from_network`: over the lossy channel, every bearer of the UE was
  activated by a message the MME sent.
* `ue_registered_after_security`: the UE is only registered if the MME received an AUTHENTICATION
  RESPONSE and a SECURITY MODE COMPLETE.

The UE and the MME can disagree after losses, as in the real system: if ATTACH COMPLETE is lost
five times the MME deregisters the UE, which still believes it is registered. `Tests` shows the
run and the recovery at the next tracking area update (cause #10, new attach).

## Limits of the machines

* One UE. The MME runs one ESM procedure at a time, and the model never deactivates the only
  remaining PDN connection.
* Not in the machines: UE requested ESM procedures (T3480 to T3482, T3492), identification, GUTI
  reallocation, periodic updating (T3412), T3416, T3440, T3442, congestion back-off (T3346), CSG,
  PLMN selection and forbidden lists, substates of the EMM states, combined attach and update.
* Information elements are reduced to a tag. The UE always sends the same one, so the branches of
  the MME for a repeated request with different content are only reachable by injecting messages.
* NAS integrity and replay protection are not part of the machines: a replayed message is
  accepted.
* Timer values are the defaults of tables 10.2.1, 10.2.2 and 10.3.1; the longer values of
  WB-S1/CE mode are not used.
* The links of the sample were judged by one reader.
