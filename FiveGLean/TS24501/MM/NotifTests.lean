/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.NotifProofs

/-!
# Executable checks of the paging and notification procedures

Runs of the AMF machines with timers (T3513, T3565) and of the UE reactions.
-/

namespace FiveGLean.TS24501.MM.Notif.Tests

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Notif

/-! ## Restriction table -/

#guard !(Restriction.allRestricted.permits (.userData true true))
#guard Restriction.exceptVoice.permits (.userData true false)
#guard !(Restriction.exceptVoice.permits (.userData false true))
#guard Restriction.exceptVoice.permits (.signalling true false false)
#guard Restriction.exceptVoice.permits (.signalling false true false)
#guard !(Restriction.exceptVoice.permits (.signalling false false true))
#guard Restriction.exceptPdu.permits (.userData false true)
#guard Restriction.exceptPdu.permits (.signalling true false false)
#guard Restriction.exceptVoiceAndPdu.permits (.userData true false)
#guard Restriction.exceptVoiceAndPdu.permits (.userData false true)
#guard !(Restriction.exceptVoiceAndPdu.permits (.userData false false))
-- voice user data is not an exception when the paging indication for voice is used
#guard !(Restriction.exceptVoice.permitsWith false (.userData true false))

/-! ## AMF paging -/

def pcfg : AmfConfig := { t3513 := 3, reinitiate := true, maxRepage := 1, provideCag := true }
def pf : PageFacts := { pending := .userData false false }

#guard decide pcfg pf == .page ⟨false, false, false, true⟩
#guard decide pcfg { pf with idle3gpp := false } == .skip .notIdle
#guard decide pcfg { pf with nonThreeGppAssoc := true } == .page ⟨true, false, false, true⟩
#guard decide pcfg { pf with emergencyPdu := true } == .page ⟨false, false, false, false⟩
#guard decide pcfg { pf with reestablishNon3gppUp := true, all3gppCpOnly := true } == .skip .blockedNon3gppUp
#guard decide pcfg { pf with reestablishNon3gppUp := true, nssaiNotAllowed := true } == .skip .blockedNon3gppUp
#guard decide pcfg { pf with reestablishNon3gppUp := true } == .page ⟨false, false, false, true⟩
#guard decide pcfg { pf with restriction := some .allRestricted } == .skip .restricted
#guard decide { pcfg with applyRestriction := false } { pf with restriction := some .allRestricted }
  == .page ⟨false, false, false, true⟩
def pfv : PageFacts := { pf with pending := .userData true false, restriction := some .exceptVoice, voiceIndSupported := true }
#guard decide pcfg pfv == .page ⟨false, false, true, true⟩
-- the Voice Service Indication does not need a stored restriction ("if any")
#guard decide pcfg { pfv with restriction := none } == .page ⟨false, false, true, true⟩
-- the ongoing paging is replaced when the drop choice is turned off
#guard (let M := (amf { pcfg with dropTriggerWhileOngoing := false }).toMachine ExpiryOrder.canonical
  (M.run M.init [.input (.trigger pf), .input (.trigger pf)]).2 == [.page ⟨false, false, false, true⟩, .page ⟨false, false, false, true⟩])

abbrev PM := (amf pcfg).toMachine ExpiryOrder.canonical

def prun (is : List (TInput AmfIn)) := PM.run PM.init is

-- paging starts T3513; it expires after 3 ticks and paging is reinitiated once, then fails
#guard (prun ([.input (.trigger pf)] ++ TimedMachine.ticks 3)).2 ==
  [.page ⟨false, false, false, true⟩, .page ⟨false, false, false, true⟩]
#guard (prun ([.input (.trigger pf)] ++ TimedMachine.ticks 6)).2.getLast? == some .pagingFailed
#guard (prun ([.input (.trigger pf)] ++ TimedMachine.ticks 6)).1.st.ongoing == none
-- an integrity protected response stops T3513
#guard (prun ([.input (.trigger pf), .input (.response { integrityOk := true })] ++
  TimedMachine.ticks 6)).2 == [.page ⟨false, false, false, true⟩, .responded]
-- an unprotected response keeps it running (the paging is reinitiated at expiry)
#guard (prun ([.input (.trigger pf), .input (.response { integrityOk := false })] ++
  TimedMachine.ticks 3)).2.length == 2
-- with an emergency PDU session an unprotected response stops it
#guard (prun [.input (.trigger pf), .input (.response { integrityOk := false, emergencyPdu := true })]).2
  == [.page ⟨false, false, false, true⟩, .responded]
-- the NGAP resume indication stops it
#guard (prun [.input (.trigger pf), .input .contextResume]).2 ==
  [.page ⟨false, false, false, true⟩, .responded]
-- paging with priority replaces a paging without priority, and restarts T3513
#guard (prun [.input (.trigger pf), .input (.trigger { pf with priority := true })]).2 ==
  [.page ⟨false, false, false, true⟩, .page ⟨false, true, false, true⟩]
-- a second paging without priority is not sent while one is ongoing
#guard (prun [.input (.trigger pf), .input (.trigger pf)]).2.getLast? == some (.notPaged .ongoing)

/-! ## UE reaction to paging -/

def uf : UeFacts := { state := .registered .normalService }
def ucfg : UeConfig := {}

#guard ueActions ucfg .sTmsi .threeGpp none uf == [.stopT3346, .serviceRequest .threeGpp false]
#guard ueActions ucfg .sTmsi .threeGpp none { uf with state := .registered .nonAllowedService }
  == [.stopT3346, .serviceRequest .threeGpp false]
#guard ueActions ucfg .sTmsi .threeGpp none { uf with cpCiot := true } ==
  [.stopT3346, .serviceRequest .threeGpp true]
#guard ueActions ucfg .sTmsi .threeGpp none { uf with suspend := true } == [.stopT3346, .resume]
#guard ueActions ucfg .sTmsi .threeGpp none { uf with state := .registered .attemptingRegistrationUpdate }
  == [.stopT3346, .mobilityRegistration]
#guard ueActions ucfg .sTmsi .nonThreeGpp none uf == [.stopT3346, .serviceRequest .nonThreeGpp false]
#guard ueActions ucfg .sTmsi .nonThreeGpp none { uf with connectedNon3gpp := true } ==
  [.stopT3346, .ignore .connectedNon3gpp]
#guard ueActions ucfg .tmgi .threeGpp none { uf with tmgiJoined := true } == [.stopT3346, .respondMbs]
#guard ueActions ucfg .tmgi .threeGpp none uf == [.stopT3346, .ignore .notForUe]
-- MUSIM UE
def mcfg : UeConfig := { musimPolicy := fun c => if c == some 1 then .reject else if c == some 2 then .ignore else .accept }
#guard ueActions mcfg .sTmsi .threeGpp (some 1) { uf with musim := true, networkSupportsReject := true } ==
  [.stopT3346, .rejectPaging]
#guard ueActions mcfg .sTmsi .threeGpp (some 1) { uf with musim := true } == [.stopT3346, .ignore .musim]
#guard ueActions mcfg .sTmsi .threeGpp (some 2) { uf with musim := true } == [.stopT3346, .ignore .musim]
#guard ueActions mcfg .sTmsi .threeGpp (some 3) { uf with musim := true } ==
  [.stopT3346, .serviceRequest .threeGpp false]

abbrev UM := (Notif.ue ucfg).toMachine ExpiryOrder.canonical
def urun (is : List (TInput UeIn)) := UM.run UM.init is

-- an ongoing procedure: proceed with it; barred: handle the paging; else ignore it
#guard (urun [.input (.paging .sTmsi .threeGpp none { uf with ongoing := true })]).2 ==
  [.stopT3346, .deferToOngoing]
#guard (urun [.input (.paging .sTmsi .threeGpp none { uf with ongoing := true }),
    .input (.attemptBarred uf)]).2 == [.stopT3346, .deferToOngoing, .serviceRequest .threeGpp false]
#guard (urun [.input (.paging .sTmsi .threeGpp none { uf with ongoing := true }),
    .input .connectionEstablished]).2 == [.stopT3346, .deferToOngoing, .ignore .covered]
#guard (urun [.input (.paging .sTmsi .threeGpp none { uf with ongoing := true }),
    .input .connectionEstablished, .input (.attemptBarred uf)]).2.length == 3

/-! ## AMF notification -/

def ncfg : Notification.AmfConfig :=
  { t3565 := 2, abortB := .page,
    pdus := [{ psi := 1 }, { psi := 2, multicast := true }, { psi := 3, ma := true, onNon3gpp := true },
      { psi := 4, ma := true }, { psi := 5, on3gpp := false }] }


def nfa : Notification.Facts := { kind := .overThreeGpp, pending := .userData false false }
def nfb : Notification.Facts := { kind := .overNonThreeGpp, pending := .userData false false }

#guard Notification.decide ncfg nfa == none
#guard Notification.decide ncfg { nfa with modesOk := false } == some .modes
#guard Notification.decide ncfg { nfa with reestablishNon3gppUp := true, all3gppCpOnly := true } == some .cpOnly
#guard Notification.decide ncfg { nfa with reestablishNon3gppUp := true } == none
#guard Notification.decide ncfg { nfb with unavailable := true } == some .unavailable
#guard Notification.decide ncfg { nfb with pending := .userData true false, musimVoiceInd := true, netVoiceInd := true }
  == some .voiceOverNon3gpp
#guard Notification.decide ncfg { nfb with pending := .userData true false, musimVoiceInd := true } == none
#guard Notification.decide ncfg { nfb with restriction := some .allRestricted } == some .restricted
-- voice is an exception only if the paging indication for voice is not in use
#guard Notification.decide ncfg { nfb with restriction := some .exceptVoice, pending := .userData true false } == none
#guard Notification.decide ncfg { nfb with restriction := some .exceptVoice, pending := .signalling false false true }
  == some .restricted
#guard Notification.decide ncfg { nfb with restriction := some .exceptPdu, pending := .signalling true false false } == none
-- the restrictions are for case b only
#guard Notification.decide ncfg { nfa with restriction := some .allRestricted } == none

abbrev NM := (Notification.amf ncfg).toMachine ExpiryOrder.canonical
def nrun (is : List (TInput Notification.AmfIn)) := NM.run NM.init is

def n_a : Notification.AmfOut := .notification .threeGpp .nonThreeGpp
def n_b : Notification.AmfOut := .notification .nonThreeGpp .threeGpp

-- five transmissions in all, then abort
#guard (nrun ([.input (.trigger nfa)] ++ TimedMachine.ticks 10)).2 ==
  [n_a, n_a, n_a, n_a, n_a, .aborted, .notifySmfUnreachable]
#guard (nrun ([.input (.trigger nfa)] ++ TimedMachine.ticks 8)).2.length == 5
#guard (nrun ([.input (.trigger nfa)] ++ TimedMachine.ticks 10)).1.st.pending == none
-- case b abort: page over 3GPP access
#guard (nrun ([.input (.trigger nfb)] ++ TimedMachine.ticks 10)).2 ==
  [n_b, n_b, n_b, n_b, n_b, .aborted, .page3gpp]
-- case a abort with idle
#guard (let M := (Notification.amf { ncfg with enterIdleOnAbort := true }).toMachine ExpiryOrder.canonical
  (M.run M.init ([.input (.trigger nfa)] ++ TimedMachine.ticks 10)).2.getLast? == some .enterIdle3gpp)
-- a service request stops T3565
#guard (nrun ([.input (.trigger nfa), .input (.request .serviceRequest true)] ++ TimedMachine.ticks 10)).2 ==
  [n_a, .proceedServiceRequest]
#guard (nrun ([.input (.trigger nfa), .input (.request .serviceRequest false)] ++ TimedMachine.ticks 10)).2 ==
  [n_a, .proceedServiceRequest, .notifySmfReachableNotAccepted]
#guard (nrun ([.input (.trigger nfa), .input (.request .registrationRequest false)] ++ TimedMachine.ticks 10)).2 ==
  [n_a, .proceedRegistration, .notifySmfReachableNotAccepted]
#guard (nrun ([.input (.trigger nfa), .input .contextResume] ++ TimedMachine.ticks 10)).2 == [n_a]
#guard (nrun ([.input (.trigger nfa), .input .deregistrationRequest] ++ TimedMachine.ticks 10)).2 ==
  [n_a, .proceedDeregistration]
-- a NOTIFICATION RESPONSE with the PDU session status: sessions 1 and 2 (single access
-- on 3GPP) and 3 (MA, both accesses) not listed, 4 (MA, only 3GPP) listed
#guard Notification.syncPdus ncfg.pdus [4] == { released := [1, 2], upReleased := [3], multicastRemoved := [2] }
#guard Notification.syncPdus ncfg.pdus [1, 2, 3, 4] == {}
#guard Notification.syncPdus ncfg.pdus [1, 2, 3] == { released := [4] }
#guard (nrun ([.input (.trigger nfb), .input (.response (some [4]))] ++ TimedMachine.ticks 10)).2 ==
  [n_b, .notifySmfUnreachable, .localRelease [1, 2], .smfLocalRelease [1, 2], .upLocalRelease [3],
    .smfUpLocalRelease [3], .multicastRemoved [2]]
#guard (nrun ([.input (.trigger nfb), .input (.response none)] ++ TimedMachine.ticks 10)).2 ==
  [n_b, .notifySmfUnreachable]
-- a busy AMF does not start a second procedure (default choice)
#guard (nrun [.input (.trigger nfa), .input (.trigger nfb)]).2 == [n_a, .notSent .busy]
-- with the choice turned off, the new NOTIFICATION replaces the procedure in progress
#guard (let M := (Notification.amf { ncfg with dropTriggerWhileBusy := false }).toMachine ExpiryOrder.canonical
  (M.run M.init [.input (.trigger nfa), .input (.trigger nfb)]).2 == [n_a, n_b])
-- the PDU session status of a late NOTIFICATION RESPONSE (after the fifth expiry) is still applied
#guard (nrun ([.input (.trigger nfb)] ++ TimedMachine.ticks 10 ++ [.input (.response (some [4]))])).2.getLast? ==
  some (.multicastRemoved [2])

/-! ## UE reaction to NOTIFICATION -/

def nf : Notification.UeNotifFacts := { base := uf }
def ncu : Notification.UeConfig := {}

#guard Notification.ueOuts ncu .nonThreeGpp nf == [.action .stopT3346, .action (.serviceRequest .threeGpp false)]
#guard Notification.ueOuts ncu .threeGpp nf == [.action .stopT3346, .action (.serviceRequest .threeGpp false)]
#guard Notification.ueOuts ncu .threeGpp { nf with base := { uf with cpCiot := true } } ==
  [.action .stopT3346, .action (.serviceRequest .threeGpp true)]
#guard Notification.ueOuts ncu .threeGpp { nf with base := { uf with state := .registered .attemptingRegistrationUpdate } } ==
  [.action .stopT3346, .action .mobilityRegistration]
#guard Notification.ueOuts ncu .threeGpp { nf with base := { uf with suspend := true } } == [.action .stopT3346, .action .resume]
-- not able to respond: NOTIFICATION RESPONSE over non-3GPP access, status IE optional
def pdus : List Notification.UePdu := [{ psi := 1 }, { psi := 2, active := false }, { psi := 3, on3gpp := false },
  { psi := 4, ma := true }]
#guard Notification.statusIe pdus == [1, 4]
#guard Notification.ueOuts ncu .threeGpp { nf with base := { uf with state := .registered .limitedService }, pdus := pdus } ==
  [.action .stopT3346, .response none]
#guard Notification.ueOuts ({ includeStatus := true } : Notification.UeConfig) .threeGpp
    { nf with base := { uf with state := .registered .updateNeeded }, pdus := pdus } ==
  [.action .stopT3346, .response (some [1, 4])]
#guard Notification.ueOuts ncu .threeGpp { nf with musimUnable := true } == [.action .stopT3346, .response none]
-- local release in NO-CELL-AVAILABLE: the status IE is included
def nfRel : Notification.UeNotifFacts := { nf with base := { uf with state := .registered .noCellAvailable }, pdus := [{ psi := 4, ma := true }], localReleaseDone := true }
#guard Notification.ueOuts ncu .threeGpp nfRel ==
  [.action .stopT3346, .response (some [4])]
-- unavailability period
#guard Notification.ueOuts ncu .threeGpp { nf with unavailability := true } == [.action .stopT3346, .response none]

abbrev NU := (Notification.ue ncu).toMachine ExpiryOrder.canonical
def nurun (is : List (TInput Notification.UeIn)) := NU.run NU.init is

#guard (nurun [.input (.notification .threeGpp { nf with base := { uf with ongoing := true } })]).2 ==
  [.action .stopT3346, .action .deferToOngoing]
#guard (nurun [.input (.notification .threeGpp { nf with base := { uf with ongoing := true } }),
    .input (.attemptBarred nf)]).2 ==
  [.action .stopT3346, .action .deferToOngoing, .action (.serviceRequest .threeGpp false)]
#guard (nurun [.input (.notification .threeGpp { nf with base := { uf with ongoing := true } }),
    .input .connectionEstablished]).2 ==
  [.action .stopT3346, .action .deferToOngoing, .action (.ignore .covered)]
#guard (nurun [.input .connectionEstablished]).2 == []

end FiveGLean.TS24501.MM.Notif.Tests
