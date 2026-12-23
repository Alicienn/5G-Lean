/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.GucuProofs

/-!
# Executable runs of the generic UE configuration update procedure

Toy values only: S-NSSAIs, 5G-GUTIs and TAIs are short byte lists.
-/

namespace FiveGLean.TS24501.MM.Gucu.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Accept (RejectedSnssai RejCause Gt)

/-! ## Network side: the content of the command -/

def need0 : Need := { content := { guti := some [1, 2], taiList := some [[7]] } }

/- Only NITZ information: no acknowledgement. -/
#guard (build {} { content := { localTimeZone := some [4] } }).map (·.ack) = some false
/- Any other parameter: acknowledgement requested. -/
#guard (build {} need0).map (·.ack) = some true
#guard (build {} { content := { localTimeZone := some [4], mico := some {} } }).map (·.ack) = some true
/- Nothing to convey. -/
#guard (build {} {}).isNone
/- "Registration requested" alone is a valid command, with acknowledgement. -/
#guard (build {} { renegotiate := true }).map (fun c => (c.regRequested, c.ack)) = some (true, true)
/- A new allowed NSSAI requiring an AMF relocation: registration requested. -/
#guard (build {} { content := { allowedNssai := some [[1]] }, allowedRelocation := true }).map (·.regRequested) = some true
#guard (build {} { content := { allowedNssai := some [[1]] } }).map (·.regRequested) = some false
/- UE radio capability ID deletion: registration requested. -/
#guard (build {} { content := { ueRadioCapIdDeletion := true }, caps := { racs := true } }).map (·.regRequested) = some true
/- Enforcement of the EC restriction: registration requested and "release not required". -/
#guard (build {} { enforceEcOrDisasterOrEpc := true }).map (fun c => (c.regRequested, c.scmr)) = some (true, some true)
/- Onboarding SNPN: no NSSAI. -/
#guard (build {} { content := { allowedNssai := some [[1]], configuredNssai := some [[1]], guti := some [3] }, onboarding := true }).map
  (fun c => (c.allowedNssai, c.configuredNssai)) = some (none, none)
/- The rejected NSSAI of a UE without extended rejected NSSAI: no "maximum number of UEs". -/
#guard (build {} { content := { rejected := [{ snssai := [1], cause := .maxUes, backoff := some (.ticks 5) }] } }).map
  (fun c => (c.rejectedExtendedIe, c.rejected.map (·.cause))) = some (false, [RejCause.currentRegistrationArea])
#guard (build {} { content := { rejected := [{ snssai := [1], cause := .maxUes, backoff := some (.ticks 5) }] }, caps := { extendedRejectedNssai := true }, mappedRequired := true }).map
  (fun c => (c.rejectedExtendedIe, c.rejectedMapped, c.rejected.map (·.cause))) = some (true, true, [RejCause.maxUes])
/- IEs the UE does not support are dropped. -/
#guard (build {} { content := { guti := some [1], nsag := some [9], peips := some [8] } }).map (fun c => (c.nsag, c.peips)) = some (none, none)
#guard (build {} { content := { guti := some [1], nsag := some [9] }, caps := { nsag := true } }).map (·.nsag) = some (some [9])
/- Extended CAG IE only for UEs that support it. -/
#guard (build {} { content := { cag := some [1] } }).map (·.cagExtendedIe) = some false
#guard (build {} { content := { cag := some [1] }, caps := { extendedCag := true } }).map (·.cagExtendedIe) = some true

/-! ## Network side: the machine -/

def cmd1 : Cmd := (build {} need0).getD {}

abbrev netM := (amf {} 3)

def runNet (is : List (TInput AmfIn)) := (netM.toMachine ExpiryOrder.canonical).run (netM.toMachine ExpiryOrder.canonical).init is

def count (p : AmfOut → Bool) (l : List AmfOut) : Nat := (l.filter p).length

def isSend : AmfOut → Bool | .sendCommand _ => true | _ => false
def isAbort : AmfOut → Bool | .aborted => true | _ => false

/- No COMPLETE: the command is sent five times (once, then four retransmissions) and
the procedure is aborted on the fifth expiry. -/
#guard count isSend (runNet (.input (.start cmd1 false) :: TimedMachine.ticks 30)).2 = 5
#guard count isAbort (runNet (.input (.start cmd1 false) :: TimedMachine.ticks 30)).2 = 1
/- Before the fifth expiry the procedure is still pending. -/
#guard (runNet (.input (.start cmd1 false) :: TimedMachine.ticks 14)).1.st.pending.isSome
#guard (runNet (.input (.start cmd1 false) :: TimedMachine.ticks 15)).1.st.pending.isNone
/- With 5G-GUTI, after the abort both 5G-GUTIs are valid (the AMF had [9] before). -/
#guard (runNet (.input (.start cmd1 false) :: TimedMachine.ticks 15)).1.st.store.gutis = [[1, 2]]
#guard ((amf {} 3 { store := { gutis := [[9]] } }).toMachine ExpiryOrder.canonical).run
    ((amf {} 3 { store := { gutis := [[9]] } }).toMachine ExpiryOrder.canonical).init
    (.input (.start cmd1 false) :: TimedMachine.ticks 15) |>.1.st.store.gutis = [[9], [1, 2]]
/- The COMPLETE stops T3555 and the new 5G-GUTI replaces the old one. -/
#guard (runNet [.input (.start cmd1 false), .input .complete, .tick, .tick, .tick]).2.contains .completed
#guard count isSend (runNet (.input (.start cmd1 false) :: .input .complete :: TimedMachine.ticks 30)).2 = 1
#guard (runNet [.input (.start cmd1 false), .input .complete]).1.st.store.gutis = [[1, 2]]
#guard (runNet [.input (.start cmd1 false), .input .complete]).1.st.store.taiLists = [[[7]]]
/- PDU sessions with S-NSSAIs outside the new allowed NSSAI are released. -/
def cmdAllowed : Cmd := { allowedNssai := some [[1]], ack := true }
#guard (amfComplete { pending := some { cmd := cmdAllowed }, pduSnssais := [[1], [2]] }).2.2.contains (.notifySmfRelease [[2]])
/- "Registration requested" with an allowed NSSAI: the N1 signalling connection is released,
not when an emergency PDU session exists. -/
def cmdReg : Cmd := { allowedNssai := some [[1]], regRequested := true, ack := true }
#guard (amfComplete { pending := some { cmd := cmdReg } }).2.2.contains .releaseN1
#guard !(amfComplete { pending := some { cmd := cmdReg }, emergencyPdu := true }).2.2.contains .releaseN1
/- Lower layer failure with a 5G-GUTI: old and new valid. -/
#guard (amfLowerFailure {} { pending := some { cmd := cmd1 }, store := { gutis := [[9]] } }).1.store.gutis = [[9], [1, 2]]
/- Without 5G-GUTI and without critical IE: abort. -/
#guard (amfLowerFailure {} { pending := some { cmd := { mico := some {}, ack := true } } }).1.pending.isNone
/- With a critical IE the AMF retransmits (its choice) or aborts. -/
#guard (amfLowerFailure {} { pending := some { cmd := cmdAllowed } }).1.pending.isSome
#guard (amfLowerFailure { retransmitAfterFailure := false } { pending := some { cmd := cmdAllowed } }).1.pending.isNone
/- Collisions. -/
#guard (amfCollision { pending := some { cmd := cmd1 } } .deregistrationRequest).2.2 = [.aborted, .progressDeregistration]
#guard (amfCollision { pending := some { cmd := cmd1 } } .registrationRequest).2.2 = [.aborted, .progressRegistration]
#guard (amfCollision { pending := some { cmd := cmd1 } } (.serviceRequest false)).2.2 = [.progressBoth]
#guard (amfCollision { pending := some { cmd := cmd1 } } (.serviceRequest true)).2.2 = [.aborted, .progressServiceRequest]
#guard (amfCollision { pending := some { cmd := cmd1 } } (.serviceRequest false)).1.pending.isSome
/- Paging during the dual validity period. -/
#guard pagingTais [[1], [2]] { taiList := some [[2], [3]] } .old = [[1], [2], [3]]
#guard pagingTais [[1], [2]] { guti := some [9], taiList := some [[2], [3]] } .new = [[2], [3]]
/- Without a new 5G-GUTI the old TAI list is not replaced. -/
#guard pagingTais [[1], [2]] { taiList := some [[2], [3]] } .new = [[1], [2], [3]]
#guard pagingTais [[1], [2]] {} .new = [[1], [2]]
/- The UE answers with the new 5G-GUTI: the new one is valid and the old invalid. -/
#guard (amfResponse {} 3 { retry := some cmd1, store := { gutis := [[9], [1, 2]] } } false true).1.store.gutis = [[1, 2]]
#guard (amfResponse {} 3 { retry := some cmd1 } true false).2.2 = [.sendCommand cmd1]
/- Dual validity of LP-WUS status. -/
#guard ((NetStore.commit {} { lpWus := some false }).lpWusDisabled, (NetStore.commit {} { lpWus := some true }).lpWusDisabled) = (true, false)


/-! ## Review fixes: network side -/

/- 5.4.4.1: a new 5G-GUTI is assigned after a paged service request, and before the release or
suspension of the N1 NAS signalling connection when 5GSM downlink signalling was pending. -/
#guard (amfPaged 3 {} [5] false).2.2 = [.sendCommand { guti := some [5], ack := true }]
#guard (amfPaged 3 {} [5] true).2.2 = [] && (amfPaged 3 {} [5] true).1.gutiDue == some [5]
#guard (amfGutiDue 3 (amfPaged 3 {} [5] true).1).2.2 = [.sendCommand { guti := some [5], ack := true }]
#guard count isSend (runNet [.input (.pagedAccess [5] true), .input .smDownlinkTransported, .input .n1ReleaseOrSuspend]).2 = 1
#guard count isSend (runNet [.input (.pagedAccess [5] true), .input .n1ReleaseOrSuspend]).2 = 1
/- Access identity 1: the Priority indicator IE for a UE that supports the update, else
"registration requested". -/
#guard (build {} { content := { mps := some true } }).map (fun c => (c.regRequested, c.mps)) = some (true, none)
#guard (build {} { content := { mps := some true }, caps := { mpsUpdate := true } }).map (fun c => (c.regRequested, c.mps)) = some (false, some true)
#guard (build { priorityByRegistration := true } { content := { mps := some true }, caps := { mpsUpdate := true } }).map (fun c => (c.regRequested, c.mps)) = some (true, none)
#guard (build {} { content := { mcs := some false }, caps := { mpsUpdate := true } }).map (fun c => (c.regRequested, c.mcs)) = some (true, none)
/- Maximum number of UEs reached for S-NSSAIs of the allowed NSSAI. -/
def maxN : Need := { content := { allowedNssai := some [[1], [2]] }, maxUesReached := [([2], some (.ticks 7))] }
#guard (build {} { maxN with caps := { extendedRejectedNssai := true } }).map (fun c => (c.rejected, c.rejectedExtendedIe, c.allowedNssai))
  = some ([{ snssai := [2], cause := RejCause.maxUes, backoff := some (Gt.ticks 7) }], true, some [[1], [2]])
#guard (build {} maxN).map (fun c => (c.rejected, c.rejectedExtendedIe, c.allowedNssai))
  = some ([{ snssai := [2], cause := RejCause.currentRegistrationArea }], false, some [[1]])
#guard (build { dropMaxUesFromAllowed := false } maxN).map (·.allowedNssai) = some (some [[1], [2]])
/- NSSRG information accompanies a new configured NSSAI towards a UE with NSSRG support. -/
def nssrgN : Need := { content := { configuredNssai := some [[1], [2]] }, caps := { nssrg := true }, subscriptionNssrg := true, nssrgInfo := some [9] }
#guard (build {} nssrgN).map (·.nssrg) = some (some [9])
#guard (build {} { nssrgN with subscriptionNssrg := false }).map (·.nssrg) = some none
/- A UE without NSSRG support: S-NSSAIs of the default S-NSSAI(s)' NSSRG values, or all subscribed. -/
#guard (build {} { nssrgN with caps := {}, nssrgDefaultOk := [[2]] }).map (·.configuredNssai) = some (some [[2]])
#guard (build {} { nssrgN with caps := {}, udmAllSubscribed := true, allSubscribed := [[1], [2], [3]] }).map (·.configuredNssai) = some (some [[1], [2], [3]])
#guard (build {} { nssrgN with caps := {}, nssrgDefaultOk := [[7]] }).isNone
/- The allowed NSSAI shares an NSSRG value (also with the pending NSSAI). -/
def vals : List (Bytes × List Nat) := [([1], [10, 11]), ([2], [11]), ([3], [12])]
#guard (build {} { content := { allowedNssai := some [[1], [2]], mico := some {} }, subscriptionNssrg := true, nssrgValues := vals }).map (·.allowedNssai) = some (some [[1], [2]])
#guard (build {} { content := { allowedNssai := some [[1], [3]], mico := some {} }, subscriptionNssrg := true, nssrgValues := vals }).map (·.allowedNssai) = some none
#guard (build {} { content := { allowedNssai := some [[1], [2]], mico := some {} }, subscriptionNssrg := true, nssrgValues := vals, pendingNssai := [[3]] }).map (·.allowedNssai) = some none
#guard (build {} { content := { allowedNssai := some [[1], [3]], mico := some {} }, nssrgValues := vals }).map (·.allowedNssai) = some (some [[1], [3]])
/- No determinable allowed NSSAI: only "registration requested" (or without the allowed NSSAI
when the Network slicing indication is present). -/
#guard build {} { content := { allowedNssai := some [[1]], mico := some {} }, allowedUndetermined := true } = some { regRequested := true, ack := true }
#guard (build {} { content := { allowedNssai := some [[1]], slicingSubscriptionChanged := true }, allowedUndetermined := true }).map (fun c => (c.allowedNssai, c.regRequested, c.slicingSubscriptionChanged)) = some (none, true, true)
/- Network slice replacement. -/
def replN : Need := { caps := { sliceReplacement := true }, curAllowed := [[1]], curConfigured := [[1]], replacement := some { pairs := [([1], [8]), ([2], [9])], available := [[2]] } }
#guard (build {} replN).map (fun c => (c.allowedNssai, c.configuredNssai, c.alternative)) = some (some [[1], [8]], some [[1], [8]], some (altEncode [([1], [8])]))
#guard (build {} { replN with replacement := some { pairs := [([2], [9])], available := [[2]] } }).map (·.alternative) = some (some [])
#guard (build {} { replN with replacement := some { pairs := [([1], [8])], outsideNsAoS := [[1]] } }).map (·.allowedNssai) = some (some [[8]])
#guard (build {} { replN with caps := {} }).isNone
/- A CAG update of a UE with an emergency PDU session: local release towards the SMF, never of
the emergency PDU session; the emergency registered bit follows. -/
def sess : List PduSession := [{ id := 1, emergency := true }, { id := 2 }, { id := 3, kind := .maBoth }, { id := 4, kind := .maNo3gppUp }, { id := 5, kind := .other }]
def cagN : Need := { content := { mico := some {} }, sessions := sess, emergencyPdu := true, cagCellNoneAuthorized := true }
#guard smfReleases { cagLocalRelease := true } cagN = [.localRelease 2, .releaseUserPlane3gpp 3, .localRelease 4]
#guard smfReleases {} cagN = []
#guard (build { cagLocalRelease := true } cagN).map (·.emergencyRegistered) = some true
#guard (build {} cagN).map (·.emergencyRegistered) = some false
#guard (build {} { content := { mico := some {} }, disasterEmergencyPdu := true }).map (·.emergencyRegistered) = some true
/- The Service-level-AA container. -/
#guard uuaaContainer true (some [1]) (some [2]) (some [3]) true true = { slar := some true, deviceId := some [1], payload := some [2], payloadType := some [3], c2ar := some true }
#guard uuaaContainer false none none (some [3]) true true = { slar := some false }
#guard (build {} { content := uuaaResult {} (uuaaContainer true none (some [2]) none false false) }).map (·.uuaa) = some (some { slar := some true, payload := some [2] })
#guard (uuaaRevocation {}).slarRevoked && !(uuaaResult {} (uuaaContainer true none none none false false)).slarRevoked
#guard (build {} { content := uuaaRevocation {} }).map (·.slarRevoked) = some true
#guard (uasEnabledIndication true true {}).uuaa = some { uasEnabled := true }
/- Feature authorization indication. -/
#guard (build {} { mbsrRevoked := true, allowedAsUe := true }).map (·.featureAuth) = some (some { mbsrai := some false })
#guard (build {} { mbsrGranted := true, hpaseNeeded := true, caps := { hpaep := true } }).map (·.featureAuth) = some (some { mbsrai := some true, hpase := true })
/- Admission control before inclusion (EAC mode activated) or after (reported as rejected). -/
#guard (build {} { content := { allowedNssai := some [[1], [2]] }, nsacSubject := [[2]], nsacEacActive := [[2]] }).map (·.allowedNssai) = some (some [[1]])
#guard (build {} { content := { allowedNssai := some [[1], [2]] }, nsacSubject := [[2]] }).map (·.allowedNssai) = some (some [[1], [2]])
#guard (build {} { content := { allowedNssai := some [[1], [2]] }, nsacSubject := [[2]], nsacEacActive := [[2]], nsacAdmitted := [[2]] }).map (·.allowedNssai) = some (some [[1], [2]])
/- Slice deregistration inactivity timer expiry. -/
#guard (build {} { expiredOnDemand := [[2]], curAllowed := [[1], [2]] }).map (·.allowedNssai) = some (some [[1]])
#guard (build {} { expiredOnDemand := [[2]], curAllowed := [[1], [2]], caps := { sliceUsageControl := true } }).isNone
/- NSSAA results. -/
#guard (nssaaResult .nonThreeGpp [[1]] [] [2] true false) = { allowed := [[1], [2]], partiallyAllowed := [], rejected := none, access := .nonThreeGpp }
#guard (nssaaResult .nonThreeGpp [[1]] [] [2] true true) = { allowed := [[1]], partiallyAllowed := [[2]], rejected := none, access := .threeGpp }
#guard (nssaaResult .threeGpp [[1], [2]] [] [2] false false) = { allowed := [[1]], partiallyAllowed := [], rejected := some { snssai := [2], cause := RejCause.nssaaFailed }, access := .threeGpp }
/- LADN: only for a UE subscribed to the LADN DNN for a single S-NSSAI. -/
#guard (ladnConv { ladnFromExtended := true } {} false { extLadn := some [3] }).ladn = none
#guard (ladnConv { ladnFromExtended := true } {} true { extLadn := some [3] }).ladn = some [3]
/- UE radio capability ID IEs only for a UE that supports RACS and is not in NB-N1 mode. -/
#guard (build {} { content := { ueRadioCapId := some [1], mico := some {} } }).map (·.ueRadioCapId) = some none
#guard (build {} { content := { ueRadioCapId := some [1], mico := some {} }, caps := { racs := true } }).map (·.ueRadioCapId) = some (some [1])
#guard (build {} { content := { ueRadioCapId := some [1], mico := some {} }, caps := { racs := true, nbN1 := true } }).map (·.ueRadioCapId) = some none
/- T3555 expiry: four retransmissions whatever the AMF's choice for the failure case. -/
#guard (amfExpiry { maxRetx := 1 } 3 { pending := some { cmd := cmd1, retx := 1 } }).2.2 = [.sendCommand cmd1]
#guard (amfExpiry { maxRetx := 1 } 3 { pending := some { cmd := cmd1, retx := 1, afterFailure := true } }).2.2 = [.aborted]
#guard (amfLowerFailure {} { pending := some { cmd := cmdAllowed } }).1.pending = some { cmd := cmdAllowed, afterFailure := true }
/- "No other parameters" includes the NITZ information. -/
#guard !Cmd.regGroup { regRequested := true, fullName := some [1] }
#guard Cmd.regGroup { regRequested := true }
#guard !(amfComplete { pending := some { cmd := { regRequested := true, ack := true, fullName := some [1] } } }).2.2.contains .releaseN1
#guard (amfComplete { pending := some { cmd := { regRequested := true, ack := true } } }).2.2.contains .releaseN1
/- Release after the CAG update survives the re-initiation. -/
#guard Need.releaseAfter { cagRemovedAuthorized := true } && Need.releaseAfter { cagOnlyViaSet := true } && !Need.releaseAfter {}
#guard (amfResponse {} 3 { retry := some cmd1, retryRelease := true } true false).1.pending.map (·.releaseAfter) = some true
#guard (amfExpiry {} 3 { pending := some { cmd := cmd1, retx := 4, releaseAfter := true } }).1.retryRelease

/-! ## UE side -/

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [7, 7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def mm0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 0, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def g0 : UeG := { mm := mm0 }

def f0 : UeFacts := {}

def cfg0 : UeConfig := {}

def outs (f : UeFacts) (c : Cmd) (g : UeG := g0) := (ueCommand cfg0 f g c).2.2
def res (f : UeFacts) (c : Cmd) (g : UeG := g0) := (ueCommand cfg0 f g c).1

/- The COMPLETE exactly when acknowledgement is requested. -/
#guard (outs f0 { ack := true, mico := some {} }).contains .sendComplete
#guard !(outs f0 { localTimeZone := some [4] }).contains .sendComplete
#guard (outs f0 { localTimeZone := some [4] }).contains .stopT3346
/- A new 5G-GUTI: valid, SUCI deleted, T3519 stopped. -/
#guard (res f0 { guti := some [8, 8], ack := true }).mm.tg.guti = some [8, 8]
#guard (res f0 { guti := some [8, 8], ack := true }).mm.suci = none
#guard (ueCommand cfg0 f0 g0 { guti := some [8, 8], ack := true }).2.1 = [.stop .t3519]
#guard (ueCommand cfg0 f0 g0 { ack := true, mico := some {} }).2.1 = []
/- Without a new 5G-GUTI the old one stays valid. -/
#guard (res f0 { ack := true, mico := some {} }).mm.tg.guti = some [7, 7]
#guard (res f0 { ack := true, mico := some {} }).mm.suci = some [5]
/- Registered over both accesses: the 5G-GUTI is valid for both; over non-3GPP it is
provided to the lower layer of 3GPP access. -/
#guard (res { registeredBoth := true, access := .nonThreeGpp } { guti := some [8], ack := true }).mm.tg.guti = some [8]
#guard (outs { registeredBoth := true, access := .nonThreeGpp } { guti := some [8], ack := true }).contains .gutiToLowerLayer3gpp
#guard !(outs f0 { guti := some [8], ack := true }).contains .gutiToLowerLayer3gpp
/- A new TAI list replaces the old. -/
#guard (res f0 { taiList := some [[5], [6]], ack := true }).mm.tg.taiList = [[5], [6]]
#guard (res f0 { ack := true, mico := some {} }).mm.tg.taiList = [[1]]
/- Allowed NSSAI is stored for the access of the command. -/
#guard (res f0 { allowedNssai := some [[1]], ack := true }).store.allowedTg = some [[1]]
#guard (res { access := .nonThreeGpp } { allowedNssai := some [[1]], ack := true }).store.allowedNtg = some [[1]]
#guard (res { access := .nonThreeGpp } { allowedNssai := some [[1]], ack := true }).store.allowedTg = none
/- A new configured NSSAI without NSSRG information deletes the stored NSSRG information. -/
def gN : UeG := { mm := mm0, store := { nssrg := some [1], onDemand := some [[2]], configured := some [[5]] } }
#guard (res f0 { configuredNssai := some [[6]], ack := true } gN).store.nssrg = none
#guard (res f0 { configuredNssai := some [[6]], ack := true } gN).store.onDemand = none
#guard (res f0 { configuredNssai := some [[6]], ack := true } gN).store.configured = some [[6]]
#guard (outs f0 { configuredNssai := some [[6]], ack := true } gN).contains (.stopSliceDeregistrationTimer [2])
#guard (res f0 { mico := some {}, ack := true } gN).store.nssrg = some [1]
/- LADN: the IE replaces the old information, an empty IE leaves none. -/
#guard (res f0 { ladn := some [1], ack := true } { mm := mm0, store := { ladn := some [2] } }).store.ladn = some [1]
#guard (res f0 { ladn := some [], ack := true } { mm := mm0, store := { ladn := some [2] } }).store.ladn = none
#guard (res f0 { mico := some {}, ack := true } { mm := mm0, store := { ladn := some [2] } }).store.ladn = some [2]
/- NITZ and service area list. -/
#guard (res f0 { fullName := some [1], serviceAreaList := some [2] }).store.fullName = some [1]
#guard (res f0 { fullName := some [1], serviceAreaList := some [2] }).store.serviceArea = some [2]
/- SMS indication. -/
#guard (res f0 { sms := some false, ack := true }).store.smsAllowed = some false
#guard !(outs f0 { sms := some true, ack := true }).any (fun o => match o with | .startRegistration _ _ => true | _ => false)
#guard (outs f0 { sms := some true, ack := true } ).contains (.startRegistration .afterCompletion false) = false
#guard ((ueCommand { requestSms := true } f0 g0 { sms := some true, ack := true }).2.2).contains (.startRegistration .afterCompletion false)
/- Operator-defined access category definitions. -/
#guard (res f0 { oacd := some [[1]], ack := true } { mm := mm0, store := { oacd := some [[2]] } }).store.oacd = some [[1]]
#guard (res f0 { oacd := some [], ack := true } { mm := mm0, store := { oacd := some [[2]] } }).store.oacd = none
#guard (res f0 { mico := some {}, ack := true } { mm := mm0, store := { oacd := some [[2]] } }).store.oacd = some [[2]]
/- T3447 only with service gap control. -/
#guard (res { serviceGapControl := true } { t3447 := some (.ticks 9), ack := true }).store.t3447 = some (.ticks 9)
#guard (res f0 { t3447 := some (.ticks 9), ack := true }).store.t3447 = none
#guard (outs { serviceGapControl := true } { t3447 := some (.ticks 0), ack := true }).contains .stopT3447
/- Rejected NSSAI by cause. -/
def rej : Cmd :=
  { ack := true, rejected := [{ snssai := [1], cause := .currentPlmn }, { snssai := [2], cause := .currentRegistrationArea },
    { snssai := [3], cause := .nssaaFailed }, { snssai := [4], cause := .maxUes, backoff := some (.ticks 30) },
    { snssai := [5], cause := .maxUes, backoff := some (.ticks 0) }, { snssai := [6], cause := .maxUes }] }
#guard (res f0 rej).store.rejectedPlmn = [[1]]
#guard (res f0 rej).store.rejectedRa = [[2]]
#guard (res f0 rej).store.rejectedNssaa = [[3]]
#guard (res f0 rej).store.rejectedMaxUes = [[4], [6]]
#guard (ueCommand { t3526Default := 77 } f0 g0 rej).2.2.contains (.startT3526 [4] 30)
#guard (ueCommand { t3526Default := 77 } f0 g0 rej).2.2.contains (.startT3526 [6] 77)
#guard !(outs f0 rej).any (fun o => match o with | .startT3526 [5] _ => true | _ => false)
#guard (onT3526Expiry (res f0 rej).store [4]).rejectedMaxUes = [[6]]
/- Network slicing subscription change. -/
#guard (outs f0 { slicingSubscriptionChanged := true, ack := true }).contains .deleteSlicingInformation
/- Emergency registration. -/
#guard (outs f0 { emergencyRegistered := true, ack := true }).contains .localReleaseNonEmergencyPdus
#guard !(outs f0 { emergencyRegistered := true, ack := true } { mm := mm0, store := { emergencyRegistered := true } }).contains .localReleaseNonEmergencyPdus
/- Access identity 1. -/
#guard (res f0 { mps := some true, ack := true }).store.mpsNgRan = true
#guard (res f0 { mps := some true, ack := true }).store.mpsNon3gpp = false
#guard (res { registeredBoth := true } { mps := some true, ack := true }).store.mpsNon3gpp = true
#guard (res { access := .nonThreeGpp } { mcs := some true, ack := true }).store.mcsNon3gpp = true
#guard (res { access := .nonThreeGpp } { mcs := some true, ack := true }).store.mcsNgRan = false
/- LP-WUS status: "enabled" is indicated when the IE is absent. -/
#guard (res { supportsLpWusDisabling := true } { lpWus := some false, ack := true }).store.lpWusEnabled = false
#guard (res { supportsLpWusDisabling := true } { mico := some {}, ack := true } { mm := mm0, store := { lpWusEnabled := false } }).store.lpWusEnabled = true
/- Access technology utilization control: length zero removes the information. -/
#guard (res { supportsAtuc := true } { atuc := some none, ack := true } { mm := mm0, store := { atuc := some [1] } }).store.atuc = none
#guard (res { supportsAtuc := true } { atuc := some (some [2]), ack := true }).store.atuc = some [2]
#guard (res { supportsAtuc := true } { mico := some {}, ack := true } { mm := mm0, store := { atuc := some [1] } }).store.atuc = some [1]


/-! ## Review fixes: UE side -/

/- UE radio capability ID: only with RACS support and outside NB-N1 mode. -/
#guard (res { racsSupported := true } { ueRadioCapId := some [4], ack := true }).store.ueRadioCapId = some [4]
#guard (res f0 { ueRadioCapId := some [4], ack := true }).store.ueRadioCapId = none
#guard (res { racsSupported := true, nbN1 := true } { ueRadioCapId := some [4], ack := true }).store.ueRadioCapId = none
def gRc : UeG := { mm := mm0, store := { ueRadioCapId := some [4] } }
#guard (res f0 { ueRadioCapIdDeletion := true, ack := true } gRc).store.ueRadioCapId = some [4]
#guard !(outs f0 { ueRadioCapIdDeletion := true, ack := true } gRc).contains .deleteRadioCapabilityIds
#guard (res { racsSupported := true } { ueRadioCapIdDeletion := true, ack := true } gRc).store.ueRadioCapId = none
/- The list of PLMNs to be used in disaster condition: replaced upon the IE, kept otherwise. -/
def gDis : UeG := { mm := mm0, store := { disasterPlmns := some [1] } }
#guard (res { supportsMint := true } { mico := some {}, ack := true } gDis).store.disasterPlmns = some [1]
#guard (res { supportsMint := true } { disasterPlmns := some [2], ack := true } gDis).store.disasterPlmns = some [2]
#guard (ueCommand { storeDisasterPlmns := false } { supportsMint := true } gDis { disasterPlmns := some [2], ack := true }).1.store.disasterPlmns = none
#guard (res f0 { disasterPlmns := some [2], ack := true } gDis).store.disasterPlmns = some [1]
/- The slice deregistration inactivity timer stops for each S-NSSAI deleted from the on-demand NSSAI. -/
def gOd : UeG := { mm := mm0, store := { onDemand := some [[2], [3]] } }
#guard (outs f0 { onDemand := some [[3]], ack := true } gOd).contains (.stopSliceDeregistrationTimer [2])
#guard !(outs f0 { onDemand := some [[3]], ack := true } gOd).contains (.stopSliceDeregistrationTimer [3])
#guard (outs f0 { configuredNssai := some [[1]], ack := true } gOd).contains (.stopSliceDeregistrationTimer [3])
#guard !(outs f0 { mico := some {}, ack := true } gOd).any (fun o => match o with | .stopSliceDeregistrationTimer _ => true | _ => false)

/-! ## Registration requested -/

#guard (outs f0 { regRequested := true, ack := true }) =
  [.stopT3346, .sendComplete, .startRegistration .afterN1Release false]
#guard (outs { hasEmergencyPdu := true } { regRequested := true, ack := true }).contains (.startRegistration .afterN1Release true)
#guard (outs { tsorCmStopped := true } { regRequested := true, ack := true }).contains .attemptHigherPriorityPlmn
#guard (outs f0 { regRequested := true, ack := true, allowedNssai := some [[1]], mico := some {} }).contains (.startRegistration .afterN1Release false)
/- MICO without NSSAI changes: registration via the existing N1 NAS signalling connection. -/
#guard (outs f0 { regRequested := true, ack := true, mico := some {} }).contains (.startRegistration .viaExistingN1 false)
#guard !(outs f0 { regRequested := true, ack := true, mico := some {}, configuredNssai := some [[1]] }).contains (.startRegistration .viaExistingN1 false)
/- "release of N1 not required". -/
#guard (outs f0 { regRequested := true, ack := true, scmr := some true, guti := some [1] }).contains (.startRegistration .viaExistingN1 false)
#guard !(outs f0 { regRequested := true, ack := true, scmr := some false, guti := some [1] }).any (fun o => match o with | .startRegistration _ _ => true | _ => false)
/- Radio capability ID deletion needs RACS and no NB-N1 mode. -/
#guard (outs { racsSupported := true } { regRequested := true, ack := true, ueRadioCapIdDeletion := true }).contains (.startRegistration .viaExistingN1 false) = true
#guard (outs { racsSupported := true } { regRequested := true, ack := true, ueRadioCapIdDeletion := true, guti := some [1] }).contains (.startRegistration .viaExistingN1 false)
#guard !(outs { racsSupported := true, nbN1 := true } { regRequested := true, ack := true, ueRadioCapIdDeletion := true, guti := some [1] }).contains (.startRegistration .viaExistingN1 false)
#guard (outs { racsSupported := true } { ack := true, ueRadioCapIdDeletion := true, guti := some [1] }).contains .deleteRadioCapabilityIds
/- Without "registration requested" no registration. -/
#guard !(outs f0 { ack := true, mico := some {} }).any (fun o => match o with | .startRegistration _ _ => true | _ => false)

/-! ## Collisions and abnormal cases (clause 5.4.4.5) -/

/- A DEREGISTRATION REQUEST for the same access: ignored. -/
#guard ueCommand cfg0 { deregistrationSentFor := [.threeGpp] } g0 { guti := some [1], ack := true } = (g0, [], [.ignored])
/- For another access: both procedures proceed. -/
#guard (outs { deregistrationSentFor := [.nonThreeGpp] } { ack := true, mico := some {} }).contains .sendComplete
#guard (outs { deregistrationSentFor := [.threeGpp, .nonThreeGpp] } { ack := true, mico := some {} }) = [.ignored]
/- A service request with release: ignored; without: both. -/
#guard (outs { serviceRequestOngoing := some true } { ack := true, mico := some {} }) = [.ignored]
#guard (outs { serviceRequestOngoing := some false } { ack := true, mico := some {} }).contains .sendComplete
/- Transmission failure of the COMPLETE. -/
#guard txFailure true false = [.abort, .startRegistration .afterCompletion false]
#guard txFailure true true = [.rerunOngoingProcedure]
#guard txFailure false false = [.rerunOngoingProcedure]

/-! ## CAG information list -/

def cagF (e : Option CagEntry) (via : Bool) (emerg : Bool := false) : UeFacts :=
  { cagBitSet := true, viaCagCell := via, cagEntry := e, hasEmergencyPdu := emerg }

#guard cagReaction (cagF (some { onlyViaCag := false }) true) = some .limitedServiceSearch
#guard cagReaction (cagF (some { onlyViaCag := false, cellAuthorized := true }) true) = none
#guard cagReaction (cagF (some { onlyViaCag := true, anyAuthorized := true }) true) = some .limitedServiceSearch
#guard cagReaction (cagF (some { onlyViaCag := true }) true) = some .plmnSearch
#guard cagReaction (cagF (some { onlyViaCag := true }) true true) = some .releaseExceptEmergencyLimited
#guard cagReaction (cagF (some { onlyViaCag := true }) false) = some .plmnSearch
#guard cagReaction (cagF (some { onlyViaCag := true, anyAuthorized := true }) false) = some .limitedServiceSearch
#guard cagReaction (cagF (some { onlyViaCag := false }) false) = none
#guard cagReaction (cagF none true) = some .limitedServiceSearch
#guard cagReaction (cagF none false) = none
#guard cagReaction { cagEntry := some { onlyViaCag := true }, viaCagCell := true } = none
/- The stored list and the state follow the reaction. -/
#guard (outs (cagF (some { onlyViaCag := true }) true) { cag := some [1], ack := true }).contains (.cag .plmnSearch)
#guard (outs (cagF (some { onlyViaCag := true }) true) { cag := some [1], ack := true }).contains (.storeCag .replaceAll)
#guard (res (cagF (some { onlyViaCag := true }) true) { cag := some [1], ack := true }).mm.tg.state = .registered .plmnSearch
#guard (res (cagF (some { onlyViaCag := false }) true) { cag := some [1], ack := true }).mm.tg.state = .registered .limitedService
#guard (outs { inHplmnOrEhplmn := false, servingVplmnEntry := false } { cag := some [1], ack := true }).contains (.storeCag .removeServingVplmn)
#guard (outs { inHplmnOrEhplmn := false } { cag := some [1], ack := true }).contains (.storeCag .replaceServingVplmn)
/- SNPN access operation mode: the content of the CAG information list IE is ignored. -/
def gSnpn : UeG := { mm := { mm0 with net := .snpn false false } }
#guard (outs (cagF (some { onlyViaCag := true }) true) { cag := some [1], ack := true } gSnpn) = [.stopT3346, .sendComplete]
#guard (res (cagF (some { onlyViaCag := true }) true) { cag := some [1], ack := true } gSnpn).mm.tg.state = .registered .normalService

/-! ## The machine over time -/

def ueM := ue cfg0 g0

#guard ((ueM.toMachine ExpiryOrder.canonical).run (ueM.toMachine ExpiryOrder.canonical).init
  [.input (.command f0 { ack := true, guti := some [8] }), .tick]).2.contains .sendComplete
#guard ((ueM.toMachine ExpiryOrder.canonical).run (ueM.toMachine ExpiryOrder.canonical).init
  [.input (.command f0 rej), .input (.t3526Expired [4])]).1.st.store.rejectedMaxUes = [[6]]

end FiveGLean.TS24501.MM.Gucu.Tests
