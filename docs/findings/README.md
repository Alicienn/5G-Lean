# Findings: inconsistencies in the specifications

This folder records candidate defects in the 3GPP specifications that were found
by stating properties of the Lean models and checking them. A finding is listed
only after the clause text was read and a modelling error was ruled out.

Severity scale: **high** (two normative statements demand incompatible behaviour
in a reachable situation), **medium** (a normative statement is missing, so a
reachable situation has no specified behaviour), **low** (wording tension that
a reader can resolve with a reasonable but unwritten rule).

Method: `FiveGLean/TS24501/MM/BehaviourConsistency.lean` states the properties;
the theorems there are the machine-checked witnesses. Spec version used:
TS 24.501 V19.8.0 (Rel-19); only clause 5.2.2.3.3 was also read in V20.1.0
(same text); the other clauses were not compared with Rel-20.

Items written from memory are logged in `docs/FROM_MEMORY.md` (when present).
None of the findings below depends on such an item: the 5GMM behaviour tables
were derived from clause text, not from equations.

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F1](F1-t3346-retry-expiry.md) | 5.2.2.3.3 a), 5.2.3.2.1 e), 5.2.3.2.3 b) vs 5.5.1.3.7 a) | contradiction | medium |
| [F2](F2-non3gpp-deregistration.md) | 5.2.3.2.3 (non-3GPP g) vs 5.1.3.2.1.4.4 and 5.5.2.2.1 | contradiction | low to medium |
| [F3](F3-registered-limited-service-exit.md) | 5.2.3.2.4 and 5.1.3.2.1.4.5 | missing transition | medium |
| [F4](F4-forged-reject-counter-saturation.md) | 4.4.4.2, 5.3.20.2, 5.4.1.3.5 | weak safeguard | low to medium |
| [F5](F5-unprotected-auth-reject-without-timers.md) | 5.4.1.3.5, 4.4.4.2 d) | wording ambiguity | low |
| [F33501-N1-01](F33501-N1-01-kamf-change-order.md) | TS 33.501 6.7.2 step 2a vs 6.9.3 | wording tension | low |
| [F33501-N1-02](F33501-N1-02-registration-reject-parameters.md) | TS 33.501 6.8.1.1.1 items 1 and 3 | contradiction | low to medium |
| [F38213-01](F38213-01-wording-defects.md) | TS 38.213 16.3.0, 16.5.1.2, 8.1, 7.2.1 | drafting errors | low |
| [F6](F6-reject-keeps-registration.md) | TS 23.501 5.3.2.2.3 vs TS 24.501 5.5.1.3.5 (#22) | contradiction | low |
| [F7](F7-existing-smf-reuse.md) | TS 23.501 6.3.2 (existing SMF reuse) | wording ambiguity | low |
| [F33501-K1](F33501-K1-ksci-and-nh-sync-after-new-kamf.md) | TS 33.501 6.9.2.3.2, 6.9.2.3.4, 6.9.4.4, A.10 | missing rule | low to medium |
| [F33220-1](F33220-1-oscore-response-payload.md) | TS 33.220 P.3.2 vs P.3.5 | contradiction | medium |

### TS 24.554 and TS 36.133

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F24554-1](F24554-1-ncgi-mnc-filler-octet.md) | TS 24.554 11.2.12 | editorial contradiction | low |
| [F36133-1](F36133-1-rlm-10mhz-overlap.md) | TS 36.133 7.6.1 | overlapping conditions | low |
| [F36211-1](F36211-1-mbsfn-1p25khz-sequence-index.md) | TS 36.211 6.10.2.2.2 vs 6.10.2.2.1 and 6.10.2.2.3 | suspected wrong constant | low |

### TS 33.501 (prefix F33501-A1)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F33501-A1-01](F33501-A1-01-emergency-pei-only-ues.md) | 10.2.2.1 a) vs 10.2.2.2 b) | contradiction | low to medium |
| [F33501-A1-02](F33501-A1-02-emergency-wording.md) | 10.2.1.3, 10.2.2.2 | editorial | low |

### TS 33.401 (prefix F33401-X1)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F33401-X1](F33401-X1-nas-smc-cross-reference.md) | 7.2.9.4 vs 7.2.4.4, 7.2.4.5 and 9.2.2.1 | editorial | low |
### TS 23.122 (prefix F23122)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F23122-01](F23122-01-sense-bullet-iv.md) | 4.4.3.1.1 v) vs 1.2 and 3.11 | omission | medium |
| [F23122-02](F23122-02-rplmn-forbidden.md) | 4.4.3.1.0 a), b) | missing condition | low |
| [F23122-03](F23122-03-satellite-timer-t-default.md) | 4.4.3.3.1.1 | default value | low |
| [F23122-04](F23122-04-manual-list-unsupported-services.md) | 4.4.3.1.2 vs 4.4.3.1.1 j), k), l) | contradiction | low |
| [F23122-05](F23122-05-v2x-a2x-rat-qualifier.md) | 3.1C iii), 3.1D iii) | missing condition | medium |
| [F23122-06](F23122-06-snpn-no-service-plmn-subscription.md) | 4.9.3.1.1 | incomplete condition | medium |
| [F23122-07](F23122-07-snpn-missing-sor-says-vplmn.md) | C.5 step 8 | wrong network type in a condition | medium |
| [F23122-08](F23122-08-plmn-selection-refers-to-snpn-clause.md) | C.7 step 4 b) | wrong reference | low |

### TS 29.505 (prefix F29505)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F29505-01](F29505-01-ue-subscribed-dataset-names.md) | 5.2.47.3.1 vs the OpenAPI file | inconsistency | low |

Audits of the models, which report no defect of a specification:
[optional parameters of the service APIs](optional-parameters-audit.md).

### TS 29.573 (prefix F29573)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F29573-01](F29573-01-handshake-id-correlation.md) | 5.3.3.2.1 vs 5.2.2 and 6.1.5.2.3 | contradiction | low to medium |
| [F29573-02](F29573-02-indirect-network-sharing-purpose.md) | 6.1.5.3.9 vs TS 29.500 5.2.3.3.11 | inconsistency | low to medium |

### TS 24.301 (prefix F24301)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F24301-01](F24301-01-wus-erase-vs-store.md) | TS 24.301 5.5.3.2.4 (WUS assistance) | contradiction | low |
| [F24301-02](F24301-02-unprotected-78-t3410.md) | TS 24.301 5.5.1.2.5 and 5.5.1.3.5 (T3410 on an unprotected #78) | contradiction | low |

### TS 29.274 (prefix F29274)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F29274-01](F29274-01-tridi-spare-bits.md) | 8.38, octet 'a' of the EPS security context | contradiction | low |

## Ruled out

* **Contradictory obligations inside one state.** For every substate of
  5GMM-DEREGISTERED and 5GMM-REGISTERED, both accesses, every modelled event
  and 512 environments (T3346, T3502, T3511, update status, high priority,
  forbidden lists, faster recovery), no table yields two different `shall` acts
  (`noShallClash`, checked at build time). An offline run over 32768
  environments gave the same result.
* **Periodic registration while T3346 runs.** The model starts it, but clause
  5.5.1.3.7 a) states the T3346 rule explicitly, so this is an abstraction of
  the model (conditions live in 5.5.1.3.2), not a spec defect.

## Limits of this first pass

The behaviour tables map an event to the UE's reaction but not to a target
substate, so dead-end states can only be detected where the clause itself is
silent (F3). The next step is to add target substates to the model, then prove
reachability and absence of sinks over the whole 5GMM graph, including the
network side (clause 5.1.3.2.3) and the timer interplay of clause 10.

## Security property pass (`MM/SecurityProperties.lean`)

Proved and kept: before secure exchange the UE processes an IDENTITY REQUEST only for the
SUCI and never a switch-off DEREGISTRATION ACCEPT; the UE answers an IDENTITY REQUEST with the
requested identity type or "no identity", and the identity types have no SUPI value; replay
protection (`check_replay`) and "no unprotected message after activation"
(`ueReceive_established`) were already proved in `Security/`. Findings F4 and F5 come from
the reject-message properties. GUTI: a message outside the 4.4.4.2 list (REGISTRATION ACCEPT, which assigns the 5G-GUTI)
is never processed unprotected, and the REGISTRATION ACCEPT carries a new 5G-GUTI whenever the
AMF has one (5.5.1.2.4 "shall", 5.5.1.3.4 "shall" for mobility, "should" for periodic).
Observations, not findings: the model leaves the choice of having a new 5G-GUTI to the AMF
configuration (`newGuti`), so the obligation is a precondition of the theorem; clauses 5.5.1.2.4
and 5.5.1.3.4 are the only reallocation rules read, and there is none for a service request
(privacy rules for it are in TS 33.501, outside the model). Wording note: 4.4.4.3 says the AMF
"shall process" a SERVICE REQUEST whose MAC fails, and then says it sends SERVICE REJECT #9
and keeps the context, so "process" there means "handle", not "act on". The content of SUCI
protection schemes (TS 33.501) is outside the model. The network side (AMF) has no
reject-forging counterpart to F4: the AMF has no counters of this kind.

## TS 33.501 clause 5 and 6 pass: identifiers, authentication (prefix F33501-P1)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F33501-P1-001](F33501-P1-001-null-scheme-cases.md) | 6.12.2 vs 6.12.4 | contradiction by omission | low |

Witnesses are in `FiveGLean/TS33501/SuciCompute.lean`. Spec version used: TS 33.501 V19.7.0.
| [F38212-1](F38212-1-reserved-range-table-18A.md) | TS 38.212 7.3.1.1.2, Table -18A | spec error | low |
| [F38212-2](F38212-2-reserved-range-table-23A.md) | TS 38.212 7.3.1.1.2, Table -23A | spec error | low |
| [F38212-3](F38212-3-precoding-table-values.md) | TS 38.212 7.3.1.1.2, Tables -5I, -5J, -5L, -5S | spec errors | low |
| [F38212-4](F38212-4-cg-uci-first-hop-count.md) | TS 38.212 6.2.7, step 2A | spec error | medium |
| [F38212-5](F38212-5-pdcch-order-size-fr22.md) | TS 38.212 7.3.1.2.1, PDCCH order | inconsistency | medium |
| [F38212-6](F38212-6-dci22-block-order.md) | TS 38.212 7.3.1.3.3 and TS 38.213 11.3, DCI 2_2 block | inconsistency | medium |
| [F38212-7](F38212-7-sri-reserved-range.md) | TS 38.212 Table 7.3.1.1.2-30B, reserved range | table error | low |
| [F38212-8](F38212-8-codebook-index-wrong-cri.md) | TS 38.212 Table 6.3.1.1.2-10C, codebook index row | table error | low |
| [F38212-9](F38212-9-hop-split-overflow.md) | TS 38.212 6.2.7, frequency hopping without UL-SCH | spec error | low |
| [F38212-10](F38212-10-dai-width-format-02.md) | TS 38.212 7.3.1.1.3, downlink assignment index | contradiction | low |
| [F38214-1](F38214-1-restriction-vector-group.md) | TS 38.214 5.2.2.2.1a, `G_a(x1, x2)` | spec error | low |
| [F38214-2](F38214-2-activated-tci-state-count.md) | TS 38.214 5.1.5, activation of TCI states | inconsistency | low |
| [F38214-3](F38214-3-predicted-quantity-typo.md) | TS 38.214 5.2.1.4.2, predicted report with time instances | spec error | low |
| [F38214-4](F38214-4-reported-coefficient-condition.md) | TS 38.214 5.2.2.2.5 and 5.2.2.2.7 to 5.2.2.2.10, reported `k^(2)` and `c` | spec error | low |
| [F38214-5](F38214-5-msg4-mcs-msb-scope.md) | TS 38.214 5.1.3.1, MCS of Msg4 with repetition | spec error | medium |

### TS 29.222 (prefix F29222)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F29222-01](F29222-01-open-discovery-dissemination-attribute.md) | 5.13.2.2.2 | omission | medium |
| [F29222-02](F29222-02-offboarding-aef-not-informed.md) | 5.5.2.3.2 vs TS 33.122 6.8 | missing rule | medium |
| [F29222-03](F29222-03-open-discovery-clause-reference.md) | 8.11.1A | editorial | low |
| [F29222-04](F29222-04-open-discovery-mutual-tls.md) | 10.2 vs TS 23.222 8.38 | contradiction | medium |

### TS 29.244 (prefix F29244)

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F29244-01](F29244-01-mptcp-flag-bit-number.md) | 8.2.157 | editorial | low |

### TS 38.321

| ID | Clause(s) | Kind | Severity |
|---|---|---|---|
| [F38321-1](F38321-1-sl-cg-confirmation-bit-labels.md) | TS 38.321 6.1.3.34 vs TS 38.331 `sl-ConfigIndexCG` | editorial contradiction | low |
