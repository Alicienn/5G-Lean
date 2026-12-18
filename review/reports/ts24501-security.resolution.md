# Resolution of the reviews of the NAS security modules (`ts24501-security*.json`)

Modules `FiveGLean/TS24501/Security/{Count,Context,Protect,Accept,Smc,SmcProofs}.lean`
against TS 24.501 clauses 4.4 and 5.4.2 (version 19.8.0).

- V3 (`ts24501-security.json`): 147 requirements, 130 faithful, 17 divergent;
  0 high, 6 medium, 3 low.
- V4 translation (`ts24501-security.v4-translation.json`, 92 statements, made
  before the fixes below) and comparison (`ts24501-security.v4.json`):
  146 requirements, 0 high, 7 medium, 7 low.
- V3 re-review of the changed declarations (`ts24501-security.rereview.json`):
  17 requirements, 12 faithful; 0 high, 2 medium, 2 low.

## V3

| Finding | Severity | Resolution |
|---|---|---|
| F1 (4.4.3.5-005/006, receiver cannot wrap with 5G-IA0) | medium | Fixed: with 5G-IA0, `check` estimates overflow 0 when the overflow counter cannot be increased, and `check.verifyRx` stores the estimated value. Confirmed faithful by the re-review. |
| F2 (4.4.5-004/007, 5.4.2.3-027, 5.4.2.4-002, outbound ciphering) | medium | Fixed: `outboundSht` and `send` force "integrity protected and ciphered" once the secure exchange is established; theorem `send_established`. |
| F3 (4.4.3.5-004, 4.4.2.1.1-004, ngKSI never deleted) | medium | Fixed for the wrap-around: `send` deletes the ngKSI when the UE releases instead of wrapping (theorem `send_release_uplink`). The K_AUSF trigger belongs to the registration procedure module. |
| F4 (4.4.2.1.1-014, emergency context kept) | medium | Fixed: `Store.deregisteredFromEmergency`. |
| F5 (5.4.2.2-001, 5.4.2.3-010, new mapped context unreachable) | medium | Deferred to the registration procedure module, which derives the mapped context on an inter-system change; the two links are removed from `Smc.candidate` and the fact sheet lists them as not yet covered. |
| F6 (4.4.4.3-001, AMF before establishment) | medium | Recorded as AMB-0115. |
| F7 (4.4.4.3-009/017/018) | low | Kept: the exception list applies whether or not a current context exists, as written. |
| F8 (4.4.3.5-003) | low | Kept: the value 2^24-1 would make the next increase wrap; releasing before using it is the conservative reading. |
| F9 (4.4.3.3-005) | low | Recorded in AMB-0112. |

## V4

| Finding | Severity | Resolution |
|---|---|---|
| F1 (outbound ciphering) | medium | Same as V3 F2, fixed. |
| F2 (receive side wrap with 5G-IA0) | medium | Same as V3 F1, fixed. |
| F3 (new mapped context through SMC) | medium | Same as V3 F5, deferred. |
| F4 (emergency context on deregistration) | medium | Same as V3 F4, fixed. |
| F5 (ngKSI deletion on wrap) | medium | Same as V3 F3, fixed. |
| F6 (a single SMC per AMF machine) | medium | Kept by design: the machine models one security mode control procedure; a later procedure (for instance the one providing EPS algorithms) is a new instance started from the resulting store. No requirement ID is affected. |
| F10 (null context in S1 to N1 change) | medium | Disputed: `takeNullContextIntoUse` is rule c (initial registration for emergency services). The null context taken into use during the inter-system change ("when a new mapped 5G NAS security context or 5G NAS security context created using "null integrity protection algorithm" and "null ciphering algorithm" is taken into use during the inter-system change from S1 mode to N1 mode") is `Store.takeMappedIntoUse` with `Algs.null`, which follows rules d and e. |
| F7, F8, F9, F11 to F14 | low | Kept; F8 is AMB-0112, F11 and F14 (multi-record storage, storage triggers) come with the 5GMM procedure modules. |

V3 misses found by V4: F6 and F10 (both resolved above without a change).

## V3 re-review

| Finding | Severity | Resolution |
|---|---|---|
| F1 (4.4.4.3-001) | medium | Recorded as AMB-0115. |
| F2 (4.4.5-005/007, exceptions to ciphering) | medium | Fixed: `outboundSht` and `send` take an `exempt` flag for messages whose procedure explicitly defines their header type. |
| F3 (4.4.3.3-005) | low | AMB-0112. |
| F4 (4.4.3.5-003) | low | Same as V3 F8, kept. |
