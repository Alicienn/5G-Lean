# Resolution of the reviews of the security gaps modules

Modules `FiveGLean/TS24501/Security/Gaps.lean` (clauses 4.4 and 5.4.2) and `FiveGLean/TS24501/MM/Gaps.lean` (clauses 5.4.1, 5.5.1.1, 5.5.2, 5.5.3 and 5.5.4) against TS 24.501 (version 19.8.0). Fact sheets: `docs/ts24501/FS-24501-4.4.md` and `docs/ts24501/FS-24501-5.4.1.md`.

- V3, `Security/Gaps` and `MM/Gaps` (`ts24501-security-gaps.json`): 274 requirements, 196 faithful; 3 high, 20 medium, 18 low.
- V4 on `Security/Gaps` (`ts24501-security-gaps.v4-translation.json`, 113 statements; `ts24501-security-gaps.v4.json`): 170 requirements, 162 faithful; 0 high, 3 medium, 4 low.

Every high and medium finding of the V3 review is fixed, including the three high findings F7, F11 and F21. Low findings are fixed, or deferred with the reason below. Ambiguities: AMB-0262 to AMB-0269 (security AMB-0262 to AMB-0268, `MM/Gaps` AMB-0269).

## V3, `Security/Gaps` and `MM/Gaps`

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Records.replaceFirst` takes `samePlmnAndAccess` and `previousAssociatedWithOtherAccessGuti`: items 1 and 1a replace record 1, item 2 moves the previous context to record 2. |
| F2 | fixed | `markBothInvalid` has the new guard `deregisteredBoth`. |
| F3 | fixed | `storeBoth` has the new trigger `abortedInitial`. |
| F4 | fixed | `OtherAction.sendSmc (over : Acc) (ksi : Ksi)` replaces `sendSmcWithSameKsi`; `otherAccess (target : Acc) (c : SecCtx)`; new `Acc`. |
| F5 | deferred | `s1ToN1Failed` now deletes the mapped context (`singleReg`, `n26` guards, via `Store.deleteMapped`); `afterHandover`, `startCiphering`, `ueAnswersIdentity` stay thin links to behaviour modelled in Protect/Smc/clause 5.4.3.3 modules. |
| F6 | fixed | `ueIntraN1Checked` returns `(ctx, invalidIndication)`. |
| F7 | fixed | `amfMappedEps` returns (K'_ASME, uplink = `rx.largest.getD 0`, downlink = `tx.next`). |
| F8 | fixed | `ueMappedEps` returns (key, uplink = `tx.next`, downlink = `rx.largest.getD 0`); K'_ASME still derived with the container-estimated count. |
| F9 | deferred | 4.4.2.5-018 is a cross-reference to TS 33.501 clause 6.3.2; no behaviour exists in this specification. Link left on `amfAfterIsc`. |
| F10 | fixed | `reestablish` returns `Option Secured` (integrity, ciphering except clause 4.4.5, current/non-current context, new algorithms). |
| F11 | fixed | `containerIntegrityInput` drops 4 octets: IE octets 1-2 are IEI and length, 3-6 the MAC, octet 7 is value[4] (raw 9.11.2.6 and 9.11.2.9, codec `IntraN1ModeContainer.encode`). |
| F12 | fixed | `amfWrapAction` takes `dl` and `ul` counts, either close to wrap triggers. |
| F13 | fixed | New `ueReleaseOnWrap`; link 4.4.3.5-009 moved there (and 003). |
| F14 | fixed | `onIntegrityFailure` has `ignoreDereg`; otherwise new `Failure.proceed`. |
| F15 | fixed | `splitInitial` has `validCtx` and `InitialKind`; CPSR container holds `nonClear`. |
| F16 | fixed | `onPlmnSelection` returns `PlmnSelection` with `cleartextOnlyOverNewAccess`. |
| F17 | fixed | Deletion needs `ea0 && otherPlmn && !registeredOverOtherAccess`; the invented `connected` condition removed. |
| F18 | fixed | `adoptNewKeys` guarded by `afterAka`, `bringsPartialIntoUse`, `accepted`, returns the old keys otherwise; annex C storage not modelled (spec says "as specified in annex C"). |
| F19 | fixed | Link 5.4.2.1-001 moved to new `NetworkSmcPurpose`; the uplink-count change itself has no further behaviour in this clause. |
| F20 | fixed | `amfMappedSmc` renamed `amfInitialSmc`, resets only the downlink count; covers cases a and b (links 001, 002); links 017/018 moved to `ngksiForUnknown`. |
| F21 | fixed | `EmergencyCase.initialRegistration (emergencyServices : Bool)`; `nullAllowed` requires emergency services. |
| F22 | fixed | New `ueProcessesNull` (no valid-context condition) carries links 012-016. |
| F23 | fixed | `nullCommandEps` needs `n26`, `s1Supported` and a case other than `afterFailedAuth`. |
| F24 | fixed | New `secondSmcNeeded`; links 5.4.2.4-005/006 moved off `needEpsAlgsSmc`. |
| F25 | deferred | The "should" timing of the second procedure is not observable in the decision; link 006 sits on `secondSmcNeeded` with a docstring note. |
| F26 | fixed | New `takeIntoUseOtherAccess` carries link 5.4.2.2-024; `otherAccessContext` keeps 025, 026, 036. |
| F27 | fixed | New `rinmrForContainer (integrityFailed cannotDecipher)` carries 029/030; `rinmrSet` keeps 031-033. |
| F28 | fixed | New `smcEapMessage`; `aun3Key` is `Option Bytes`, only for a 5G-RG for AUN3 with EAP-success. |
| F29 | fixed | `peiOf` returns `Option Pei`, none unless `requested`; `rg` is now `macCase` (5G-RG without IMEISV/IMEI or for AUN3, or W-AGF). |
| F30 | fixed | `setEpsAlgs` keeps the stored algorithms when nothing is received, needs `singleReg`, and uses the source-MME value only with `afterIscConnected`. |
| F31 | fixed | `Trigger.deregistration` removed. |
| F32 | fixed | `authFallback (serviceRequest : Bool)` fixes T3517/T3510 and sets `releaseN1 := false` (own variant, `emergencyFallback` untouched). |
| F33 | fixed | `releaseNonEmergency` keeps all sessions while the release is deferred. |
| F34 | fixed | `asRegisteredForEmergency` takes `establishing`; authentication-failure circumstances are the caller's (no behaviour in this predicate). |
| F35 | fixed | `amfMayContinue emergencyRegistration allowedWithoutIdentity`. |
| F36 | fixed | `barCell` conditioned on item m (no integrity protection, T3516 and T3520 not running). |
| F37 | fixed | `mayInitiateRegistration` has `samePlmn`. |
| F38 | deferred | The actions per counter value are in clauses 5.5.1.2.7 and 5.5.1.3.7 (other modules); `bump` only increments. |
| F39 | fixed | Fifth expiry of T3527 emits `.aborted` (new `UeOut`), no PC5 procedure. |
| F40 | fixed | `onDeregCollision` returns `[.proceedDeregistration, .pc5Failure]` (new `UeOut.proceedDeregistration`). |
| F41 | fixed | `progressBoth : Progress := ⟨true, true⟩`. |

## V4, `Security/Gaps`

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | splitInitial: integrityProtected is true whenever validCtx (also without non-cleartext IEs, also CIoT); linked REQ-24501-4.4.2.5-010; theorem splitInitial_protected, #guards. |
| F2 | fixed | amfInitialSmc takes a new last parameter `replayed : Bytes` placed in Command.replayedCaps; linked REQ-24501-5.4.2.2-023 (also still on replayedContent); theorem amfInitialSmc_replayed, #guard. |
| F3 | fixed | added amfReleaseOnWrap (AMF counterpart of ueReleaseOnWrap), linked 4.4.3.5-003/-008; #guards. |
| F4 | fixed | added ueBeforeNextUplinkAfterWrap (Store.deleteKsi), linked 4.4.3.5-004; #guard. |
| F5 | rejected | 4.4.3.3 states integrity verification is not applicable when 5G-IA0 is used, so the emergency/null branch of ueMapped (REQ-24501-4.4.2.2-012, -013) legitimately skips the MAC check. |
| F6 | rejected | REQ-24501-4.4.2.1.1-024 and -025 state that after deleting the mapped context a non-current full native context becomes current; deleteMapped (Context.lean, merged) models that. |
| F7 | fixed | added amfSelectEpsAlgs (integrity and ciphering via selectAlg), linked 4.4.2.4-003; #guards. |
