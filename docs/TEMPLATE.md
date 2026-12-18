# Fact-sheet template

A fact sheet is the human-readable record of one procedure, message family or data structure: what the spec says, which requirements it contains, and which Lean declarations formalize them. It is a bridge between `raw/` and the Lean code, not a replacement for either. Facts always come from `raw/`; wording here is the author's own.

## Format

A YAML front matter, then five sections in this order.

### Front matter fields

| Field | Meaning |
|---|---|
| `id` | Unique fact-sheet ID, e.g. `FS-24501-5.5.1.2`: `FS-{tsnodot}-{clause}`. |
| `ts` | TS number with dot, e.g. `24.501`. |
| `clauses` | List of clauses covered. Requirement IDs of all these clauses belong to this sheet. |
| `version` | Exact TS version from `specs/specs.lock`, e.g. `19.x.y`. The sheet is stale if the lock changes. |
| `raw` | Path pattern of the source clause files under `raw/`. |
| `depends_on` | Other fact-sheet IDs or Lean modules needed first (types, identities, codecs). |
| `lean` | Path of the Lean module that formalizes the sheet. |
| `level_target` | Fidelity target: N0 to N4 (default N3+N4). |
| `status` | `draft`, `formalized`, `reviewed`, `verified` (see README). |
| `critical` | `true` if the brick is security or interop critical and needs V4 back-translation. |

### Sections

1. **Plain English**: 3 to 5 sentences. What it is, why it exists, how it relates to 4G.
2. **Requirements**: table with columns ID, strength (shall, shall not, should, should not, may), one-line summary in the author's own words, Lean declaration (or `waived: reason`). Every normative sentence of the listed clauses appears. The table is checked against the CI requirement list.
3. **States and transitions**: states, events, guards, actions, timers. Use a table or a mermaid diagram. Omit with "n/a" for pure data structures.
4. **Messages and IEs**: messages involved, direction, and the information elements with presence (M, O, C) and format.
5. **Open points**: ambiguities (with `ambiguities.md` IDs), spec errors, design choices, things deferred to other sheets.

## Example (illustrative)

The requirement IDs and summaries below are placeholders for demonstration. Real rows are generated from `raw/` and the CI requirement list; never copy example IDs into Lean.

````markdown
---
id: FS-24501-5.5.1.2
ts: "24.501"
clauses: ["5.5.1.2"]
version: "19.x.y (EXAMPLE, take from specs.lock)"
raw: raw/24/24501/5.5.1.2*.md
depends_on: [FS-23003-identities, FS-24501-5.1, FS-24501-9.11.3]
lean: FiveGLean/NAS/Mm/InitialRegistration.lean
level_target: N4
status: draft
critical: true
---

## Plain English

Initial registration is how a UE that is not yet known to the 5G core becomes registered
and gets a temporary identity (5G-GUTI). It plays the role of the 4G attach, but the
UE-AMF exchange (N1) only covers mobility and identity: PDU sessions are separate and
handled by 5GSM. The UE sends a REGISTRATION REQUEST (with a SUCI, or a 5G-GUTI if it has
one), the AMF may run authentication and security mode control, and then accepts or
rejects. On accept the AMF usually assigns a new 5G-GUTI and the UE confirms with
REGISTRATION COMPLETE.

## Requirements

All IDs and summaries are EXAMPLES, not real requirement IDs.

| ID | Strength | Summary | Lean |
|---|---|---|---|
| REQ-24501-5.5.1.2.2-EX1 (example) | shall | UE in 5GMM-DEREGISTERED starts the procedure by sending REGISTRATION REQUEST with registration type "initial registration". | `Mm.ue_initiate_initial_reg` |
| REQ-24501-5.5.1.2.2-EX2 (example) | shall | On sending the request the UE starts timer T3510 and enters 5GMM-REGISTERED-INITIATED. | `Mm.ue_step` (case send_reg_req) |
| REQ-24501-5.5.1.2.4-EX3 (example) | shall | When accepting, the AMF sends REGISTRATION ACCEPT and starts timer T3550 if a new 5G-GUTI is included. | `Mm.amf_accept` |
| REQ-24501-5.5.1.2.4-EX4 (example) | shall | On REGISTRATION ACCEPT the UE stops T3510 and enters 5GMM-REGISTERED. | `Mm.ue_step` (case recv_reg_accept) |
| REQ-24501-5.5.1.2.4-EX5 (example) | shall | If a 5G-GUTI was assigned, the UE returns REGISTRATION COMPLETE. | `Mm.ue_complete` |
| REQ-24501-5.5.1.2.5-EX6 (example) | shall | On REGISTRATION REJECT the UE acts according to the 5GMM cause value. | `Mm.ue_reject_handling` |
| REQ-24501-5.5.1.2.8-EX7 (example) | may | Abnormal case handling on T3510 expiry (retransmission limits). | waived: covered by timer model, see Open points |

## States and transitions

UE side (5GMM main states and timers).

| From | Event | Guard | Action | To |
|---|---|---|---|---|
| 5GMM-DEREGISTERED | start initial registration | USIM valid, PLMN selected | send REGISTRATION REQUEST, start T3510 | 5GMM-REGISTERED-INITIATED |
| 5GMM-REGISTERED-INITIATED | REGISTRATION ACCEPT | integrity check ok | stop T3510, store 5G-GUTI, send REGISTRATION COMPLETE if required | 5GMM-REGISTERED |
| 5GMM-REGISTERED-INITIATED | REGISTRATION REJECT | | stop T3510, act per cause | 5GMM-DEREGISTERED |
| 5GMM-REGISTERED-INITIATED | T3510 expiry | | abnormal-case handling | depends (see spec) |

```mermaid
stateDiagram-v2
  [*] --> DEREGISTERED
  DEREGISTERED --> REGISTERED_INITIATED: send REGISTRATION REQUEST / start T3510
  REGISTERED_INITIATED --> REGISTERED: REGISTRATION ACCEPT
  REGISTERED_INITIATED --> DEREGISTERED: REGISTRATION REJECT
```

## Messages and IEs

| Message | Direction | Notes |
|---|---|---|
| REGISTRATION REQUEST | UE to AMF | 5GS registration type, 5GS mobile identity (SUCI or 5G-GUTI), ngKSI, UE security capability, requested NSSAI, and others. Presence and format from the message table in the spec. |
| REGISTRATION ACCEPT | AMF to UE | 5G-GUTI (optional), TAI list, allowed NSSAI, timers, and others. |
| REGISTRATION COMPLETE | UE to AMF | Sent when a new 5G-GUTI was assigned. |
| REGISTRATION REJECT | AMF to UE | 5GMM cause. |

Common procedures that may be interleaved: identification, authentication, security mode control (see their own sheets, `depends_on`).

## Open points

- Retransmission limits on timer expiry belong to the timer framework (J1); link when available.
- Interaction with emergency registration (separate clause) is out of this sheet.
- Add `ambiguities.md` IDs here when a choice is made, e.g. `AMB-0001`.
````
