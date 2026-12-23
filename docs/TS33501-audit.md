# TS 33.501 audit of the modules not reviewed earlier

Audit date: 2026-12-22. Spec version: TS 33.501 V19.7.0 (`specs/specs.lock`).

## Scope

Modules read against the clause text: KeyHierarchy, Contexts, AsUpSecurity, Interworking,
Exchange, DualConnectivity, StateTransitions, Initiation, Features, HomeControl,
HomeCounters, AnnexMtoS and the consent and MBS parts of AnnexTtoZ. The eight findings in
`docs/findings/` (F33501-*) were rechecked against the V19.7.0 text: all are confirmed.

## Discrepancies corrected in the Lean code

| Module | Problem | Fix |
|---|---|---|
| Interworking | The UE used the NCC=1 NH instead of the temporary K_gNB after EPS to 5GS handover, so UE and gNB keys disagreed. | `ueKeysFromEps`, `eps_to_5gs_kgnb_agree`, `eps_to_5gs_nh_agree`. |
| Interworking | The NAS container carried NCC 0 instead of the MME pair NCC. | `NasContainer`, `target_amf_ncc`, `container_verifies`. |
| Interworking | After return to 5GS a mapped current context lingered and a native current one was dropped. | `UeContexts.backIn5gs` and its theorems. |
| Interworking | Key mapping was an abstract function; COUNT estimation from 8 LSB was not modelled. | Concrete `mapTo5gs`, `ueEstimateCount`, `estimate_correct`, `estimate_wrong_outside_window`. |
| HomeControl | A failed authentication erased the last success; timestamps in the future counted as recent (Nat subtraction). | `lastSuccess`, `isRecent`, `accepted_needs_recent_success`. |
| HomeControl | The AMF reset the re-authentication flag on a reachability change. | `amfReauthDone`, `reachable_keeps_pending`. |
| HomeCounters | Counter Check returned all bearers; UE counter accepted values above 0xFFFF. | `ueCounterCheckResponse` (differences only), bounded `accept`, `issued_*` theorems. |
| AsUpSecurity | `asSecurityActive` conflated "now active" with "acquired before AS security". | `acquiredUnderAsSecurity`, `mustRerunTransfer`. |
| Initiation | Disaster Roaming refusal was a field of the request, not an AUSF decision. | `disasterRoamingAllowed`, `ausfAdmit`, `proceed_checked`. |
| AnnexTtoZ | A later consent revocation could postpone an earlier one and make consent effective again. | `revoke_consent` keeps the earliest revocation. |

## Checklist records versus evidence

`Features.lean` holds Bool records that mirror the requirement lists of clause 5. They are
positionally aligned with the linked sentences, but a Bool field proves nothing. The
requirements that can be proved are in `FeatureEvidence.lean`: KDF output lengths, 128 bit
algorithm keys, 256 bit derived keys and algorithm identity binding. The others are
deployment requirements and stay checklists.

## Modelling readings

* Counter Check treats a bearer missing from the UE answer as different.
* A timestamp in the future is not "recent".
* The spec gives no cause value for a Disaster Roaming refusal.
* Clause 6.10.4 sentence 012 ("in all MR-DC scenarios the MN and SN shall always deactivate
  UP integrity") sits next to sentence 013, which follows the UP security policy when the UE
  supports integrity with ng-eNB. The model follows 013 and treats 012 as the NGEN-DC case.

## Second pass: remaining modules

StateTransitions, Services, Interfaces, EapAka and AnnexCtoL were read against the V19.7.0
text. Corrections:

| Module | Problem | Fix |
|---|---|---|
| StateTransitions | At RRC_INACTIVE suspension the fresh {NCC, NH} pair was not kept when K_gNB is deleted (6.8.2.1.2 sentence 007). | `AsContext.nh`, `suspendAt` takes the fresh NH, `fresh_pair_saved`, `same_ncc_keeps_all`. |
| Services | A NSSAA revocation did not clear the stored status of the S-NSSAI (16.5 sentence 002). | `revokeStatus`, `revoked_status_forgotten`. |
| AnnexCtoL | The UE side of SRVCC took the COUNT as given instead of estimating it from the 4 low bits (J.1.2). | `ueSrvccEstimate`, `ueSrvccEstimate_correct` (window 1 to 16), `srvcc_agreement`, `srvcc_wrong_outside_window`. |

EapAka and Interfaces needed no change: the step order, the constant ngKSI and ABBA, the
mechanism lists per interface and the SEG rules match the text. Annex C profiles, annex D
null algorithms and the TSC and LAN annexes match too.

Not reviewed in depth: the IAB, URLLC and MBS key records of AnnexMtoS and AnnexTtoZ,
which are small records with abstract derivations.
