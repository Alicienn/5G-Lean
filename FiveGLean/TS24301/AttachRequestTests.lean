/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachRequest

/-! Executable checks for the content of the ATTACH REQUEST. -/
namespace FiveGLean.TS24301.Attach

#guard timersAtAttachStart ⟨true, true, false⟩ == ⟨false, false, true⟩
#guard imsiForcedForOtherPlmn false true false && imsiForcedForOtherPlmn false false true
#guard !imsiForcedForOtherPlmn true true true && !imsiForcedForOtherPlmn false false false

#guard (identityN26Supported {}).id == .imsi
#guard (identityN26Supported {validGuti := true}).ueStatusNotRegistered
#guard (identityN26NotSupported {valid5gGuti := true, validGuti := true}).id == .gutiMappedFrom5gGuti
#guard (identityN26NotSupported {validGuti := true}).id == .guti
#guard (identityNoLegacyRat {validGuti := true, lastVisitedTai := true}).lastVisitedTai
#guard (identityWithLegacyRat .ptmsi {validPtmsiRai := true, ptmsiSignature := true, validGuti := true})
  == { id := .gutiMappedFromPtmsi, oldGutiType := some .mapped, oldPtmsiSignature := true,
       additionalGuti := true }
#guard (identityWithLegacyRat .ratRelatedTmsi {validGuti := true}).oldGutiType == some .native
#guard (identityWithLegacyRat .guti {}).id == .imsi
#guard (identityWithLegacyRat .deleted {validPtmsiRai := true}).oldGutiType == some .mapped
#guard (identityForOtherCases {interSystemFromN1OrWasN1 := true, n26Supported := true} {validGuti := true}).ueStatusNotRegistered
#guard (identityForOtherCases {} {validGuti := true}).lastVisitedTai == false
#guard (applyDualRegStatus true true { id := .guti, ueStatusNotRegistered := true }).ueStatusNotRegistered == false
#guard (applyImeiEmergency .emergencyBearerServices false { id := .imsi }).id == .imei
#guard (applyImeiEmergency .normal false { id := .imsi }).id == .imsi
#guard (applyImeiRlos .rlos true false { id := .imsi }).id == .imei
#guard (applyImeiRlos .rlos false false { id := .imsi }).id == .imsi

#guard (buildRequest { srvcc := true } .normal).srvccBit
#guard (buildRequest { vsrvcc := true } .normal).h245Bit
#guard (buildRequest { wusAssistance := true, emergency := true } .normal).mayIncludeWusInfo == false
#guard (buildRequest { psm := true, requestsPsm := true, extPeriodicSupported := true } .normal).mayIncludeT3412Ext
#guard (buildRequest { dcnr := true } .normal).additionalSecurityCapability
#guard (buildRequest {} .normal).additionalSecurityCapability == false
#guard (buildRequest { musim := true, pagingRestriction := true } .normal).pagingRestrictionBit == false
#guard (buildRequest { musim := true, nasRelease := true, pagingRestriction := true } .normal).pagingRestrictionBit
#guard (buildRequest { musim := true, rejectPaging := true, pagingRestriction := true } .normal).pagingRestrictionBit
#guard (buildRequest { pduSessionIdInPco := true, n1Enabled := false } .normal).epcoBit
#guard (buildRequest { pduSessionIdInPco := true } .normal).epcoBit == false
#guard (buildRequest { nbS1 := true, nbS1Only := true, smsOnlyRequested := true } .normal).attachEpsOnly
#guard (buildRequest {} .disasterRoaming { determinedPlmnKnown := true }).disasterPlmnIe
#guard !(buildRequest {} .disasterRoaming).disasterPlmnIe
#guard mustSupportEpco { uas := true } && !mustSupportEpco {}
#guard esmContainer true true false == .esmDummyMessage
#guard esmContainer true false false == .pdnConnectivityRequest
#guard esmContainerPdn true true true && !esmContainerPdn true true false
#guard protectionContext true true true true == some .nas5g
#guard protectionContext true false true true == some .eps
#guard protectionContext true false false false == some .none
#guard protectionContext false true true true == none

end FiveGLean.TS24301.Attach
