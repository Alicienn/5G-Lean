# Resolution of the review of the generic UE configuration update modules

Modules `FiveGLean/TS24501/MM/{GucuNet,GucuUe}.lean` against TS 24.501 clause 5.4.4 (version 19.8.0).

- V3 (`ts24501-gucu.json`): 242 requirements, 189 faithful; 1 high, 17 medium, 7 low.

Every high and medium finding is fixed (including the high finding F23). Low findings are fixed,
or rejected or deferred with the reason below. Ambiguities: AMB-0196 to AMB-0205.

## V3

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Trigger` removed; new inputs `AmfIn.pagedAccess / smDownlinkTransported / n1ReleaseOrSuspend`, `AmfGucu.gutiDue`, functions `amfPaged`, `amfGutiDue` (links 5.4.4.1-001..006 moved there); handler wired in `amfHandle`. |
| F2 | fixed | `UeCaps.mpsUpdate/mcsUpdate`, `NetConfig.priorityByRegistration`, `priorityIe`, `priorityNeedsRegistration` (used by `regRequestedBit`): "registration requested" when the UE cannot get the Priority indicator IE. |
| F3 | fixed | `Need.maxUesReached`; `rejectedIe cfg n c` adds those S-NSSAIs with cause maxUes (+ back-off) to the Extended rejected NSSAI. |
| F4 | fixed | `rejectedIe`: for a UE without extended rejected NSSAI the S-NSSAIs are also removed from the allowed NSSAI; option `NetConfig.dropMaxUesFromAllowed` (should not). |
| F5 | fixed | `nssrgIe` (in `buildContent`) adds `Need.nssrgInfo` to a new configured NSSAI of a subscription with NSSRG (`Need.subscriptionNssrg`); `nssrgIncluded` now has the subscription condition. |
| F6 | fixed | `configuredWithoutNssrg`: for a UE without NSSRG support the configured NSSAI is filtered to `nssrgDefaultOk` or replaced by all subscribed S-NSSAIs (`udmAllSubscribed`); IE dropped if nothing qualifies. |
| F7 | fixed | `commonNssrg` over `Need.nssrgValues`; `nssrgIe` drops a new allowed NSSAI that violates `nssrgConstraint` (with `pendingNssai`). |
| F8 | fixed | `undeterminedIe`: 024 -> bare command with only "registration requested"; 034 -> allowed NSSAI removed, only when the Network slicing indication is present. |
| F9 | fixed | `Need.replacement : Option Replacement`, `replacementIe` (alternative NSSAI IE incl. zero length, alternative S-NSSAI added to allowed/partially allowed/configured NSSAI, replaced S-NSSAI outside NS-AoS removed). |
| F10 | fixed | `smfReleases` (SMF actions, never the emergency PDU session), `smfReleaseIndicated`, `emergencyIe` (replaces `emergencyBit`), option `NetConfig.cagLocalRelease`, Need fields `sessions`, `emergencyPdu`, `cagCellNoneAuthorized`, `nonCagCellOnlyViaCag`, `disasterEmergencyPdu`. |
| F11 | fixed | `UuaaContainer` (SLAR, C2AR, device ID, payload, payload type, UAS enabled) is now `Cmd.uuaa`; `uuaaContainer`, `uuaaResult`, `uuaaRevocation`, `uasEnabledIndication`; `Cmd.slarRevoked` replaces the Bool field `serviceLevelAaRevoked`. |
| F12 | fixed | `FeatureAuth` moved before `Cmd`; `Cmd.featureAuth : Option FeatureAuth`; `featureIe` wired into `buildContent`; Need fields `mbsrRevoked`, `allowedAsUe`, `mbsrGranted`, `hpaseNeeded`, caps `hpaep`. |
| F13 | fixed | `nsacBeforeInclusion` replaced by `nsacInclusion` / `nsacIe`: with EAC active an unadmitted S-NSSAI subject to NSAC is not included; EAC inactive: included (rejection via `maxUesReached`). |
| F14 | fixed | `sliceExpiryIe` places the new allowed NSSAI (`Need.expiredOnDemand`, `curAllowed`) in the command. |
| F15 | fixed | `nssaaResult` returns `NssaaOutcome` (allowed, partially allowed, optional rejected, access); success never yields a rejection; partially allowed over 3GPP access; failure removes from both NSSAIs. |
| F16 | fixed | `ladnConv` takes `single` (`Need.ladnSingleSnssai`): extended LADN converted only for a single-S-NSSAI subscription. |
| F17 | fixed | `gate` drops the UE radio capability ID IEs unless `racs && !nbN1` (new `UeCaps.nbN1`). |
| F18 | fixed | `Pending.afterFailure`, `retxLimit`: plain T3555 expiry always allows four retransmissions; `NetConfig.maxRetx` only applies after a lower layer failure (b)2)ii)); `amfLowerFailure` marks the pending command. |
| F19 | fixed | `Cmd.regGroup` counts NITZ as another parameter (5.4.4.4-009), consistent with `regDecision`. |
| F20 | fixed | `Need.releaseAfter` derives the CAG release condition (`cagRemovedAuthorized`, `cagOnlyViaSet`); `AmfGucu.retryRelease` carries `releaseAfter` through failure and re-initiation. |
| F21 | rejected | The shall of 5.4.4.6-015 is inside the paging-with-old-identity step i); a response that uses the new 5G-GUTI is the case of 5.4.4.6-018/-022 (consider new valid) and of ii); modelled as is (see Ambiguities). |
| F22 | fixed | `racsOk f` (not NB-N1 and RACS bit set) gates storage/deletion of the radio capability ID in `applyOther` and the `deleteRadioCapabilityIds` output in `otherOuts`. |
| F23 | fixed | `applyOther`: the stored disaster PLMN list is deleted only when the IE is received (and the UE supports MINT), and replaced by the new list only if `storeDisasterPlmns`; absent IE keeps the list. |
| F24 | fixed | `Cmd.onDemand`/`UeStore.onDemand` are `Option (List Bytes)`; `droppedOnDemand`; `UeOut.stopSliceDeregistrationTimer (snssai)` one per deleted S-NSSAI. |
| F25 | deferred | Needs satellite access technology and PLMN as storage keys across `UeStore`/`UeFacts`; narrow multi-PLMN case, low severity. |
