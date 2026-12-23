/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Executable runs of the 5G AKA and identification procedures

The USIM is a toy: it accepts AUTN `[1]`, answers RES* = RAND ++ [0xAA] and
K_AMF = RAND ++ serving network identity, and fails with MAC failure for AUTN
`[2]`, synch failure for `[3]` and "non-5G" for `[4]`. It is NOT a real
USIM; the real functions come with milestone J3.
-/

namespace FiveGLean.TS24501.MM.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

def toyUsim : Aka.Usim := fun rand autn sn =>
  match autn with
  | [1] => .ok (rand ++ [0xAA]) (rand ++ sn)
  | [2] => .macFailure
  | [3] => .synchFailure [0x55]
  | _ => .non5g

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .notUpdated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 2, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def ueCfg : Aka.UeConfig :=
  { usim := toyUsim, timers := fun _ => 15, access := .threeGpp, emergency := false,
    trigger := .registration, mobility := .sinceConnected [0x21], t3245Configured := false,
    singleRegistration := false, t3247 := 2400 }

def ksi1 : Ksi := ⟨.native, 1⟩

def vec (autn : Bytes) : Aka.Vector := ⟨[0x10], autn, [0x10, 0xAA], [0x10, 0x21]⟩

abbrev Sys := Aka.system 6 ueCfg ExpiryOrder.canonical ExpiryOrder.canonical .lossy Store.empty none ue0

def run (is : List (NetInput (TInput Aka.AmfIn) (TInput Aka.UeIn))) :=
  Sys.run Sys.init is

def start (autn : Bytes) : NetInput (TInput Aka.AmfIn) (TInput Aka.UeIn) :=
  .envA (.input (.start ksi1 (vec autn)))

/-! ## Nominal run: both sides store the same partial native context -/

def nominal := run [start [1], .deliverAB, .deliverBA]

#guard (nominal.2.contains (.inl (.success ksi1)))
#guard (nominal.2.contains (.inl .initiateSecurityModeControl))
#guard nominal.1.a.st.store.nonCurrent = some (SecCtx.partialNative 1 [0x10, 0x21])
#guard nominal.1.b.st.1.tg.store.nonCurrent = some (SecCtx.partialNative 1 [0x10, 0x21])

/-! ## Lost request: retransmitted after T3560; the UE answers -/

def lost := run ([start [1], .loseAB] ++ List.replicate 6 (.envA .tick) ++ [.deliverAB, .deliverBA])

#guard (lost.2.contains (.inl (.success ksi1)))
#guard lost.1.sentAB.length = 2

/-! ## Lost response: the retransmitted challenge has the same RAND, answered
from the stored RES* -/

def lostResp := run ([start [1], .deliverAB, .loseBA] ++ List.replicate 6 (.envA .tick) ++
  [.deliverAB, .deliverBA])

#guard (lostResp.2.contains (.inl (.success ksi1)))
#guard lostResp.1.sentBA = [.response [0x10, 0xAA], .response [0x10, 0xAA]]

/-! ## Five losses: abort with release on the fifth expiry -/

def fiveLost := run ([start [1]] ++
  (List.range 5).flatMap (fun _ => [.loseAB] ++ List.replicate 6 (.envA .tick)))

#guard (fiveLost.2.contains (.inl (.aborted true)))
#guard fiveLost.1.sentAB.length = 5

/-! ## Three consecutive MAC failures: the UE deems that the network failed -/

def macThrice := run [start [2], .deliverAB, .deliverBA, start [2], .deliverAB, .deliverBA,
  start [2], .deliverAB, .deliverBA]

#guard (macThrice.2.contains (.inr .releaseAndBar))
#guard macThrice.1.sentBA.length = 3
#guard macThrice.1.b.st.2.failures = 0

/-! ## Two failures then success: no release -/

def twiceThenOk := run [start [2], .deliverAB, .deliverBA, start [3], .deliverAB, .deliverBA,
  start [1], .deliverAB, .deliverBA]

#guard !(twiceThenOk.2.contains (.inr .releaseAndBar))
#guard (twiceThenOk.2.contains (.inl (.success ksi1)))
#guard twiceThenOk.1.sentBA = [.failure 20 none, .failure 21 (some [0x55]), .response [0x10, 0xAA]]

/-! ## Integrity checked AUTHENTICATION REJECT -/

def rejected := run [start [2], .deliverAB, .deliverBA, .envA (.input .sendReject), .deliverAB]

-- The AMF sends an unchecked reject in this model; deliver a checked one directly.
def rejectedChecked :=
  ((Aka.ue ueCfg ue0).toMachine ExpiryOrder.canonical).run ((Aka.ue ueCfg ue0).toMachine
    ExpiryOrder.canonical).init [.input (.inl (.reject true))]

#guard rejectedChecked.1.st.1.tg.state = .deregistered .noSupi
#guard rejectedChecked.1.st.1.tg.updateStatus = .roamingNotAllowed
#guard rejectedChecked.1.st.1.tg.guti = none
#guard rejectedChecked.1.st.1.suci = none
#guard rejectedChecked.1.st.1.registrationAttempts = 0
#guard rejectedChecked.1.st.1.usimValid3gpp = false

/-! An unprotected reject while T3520 runs (after the MAC failure): T3247 and
cause #3 handling. -/
#guard (rejected.2.contains (.inr (.startT3247 2400)))
#guard (rejected.2.contains (.inr (.asCause3 .threeGpp)))

/-! An unprotected reject with neither T3516 nor T3520 running is discarded. -/
def rejectedIdle :=
  ((Aka.ue ueCfg ue0).toMachine ExpiryOrder.canonical).run ((Aka.ue ueCfg ue0).toMachine
    ExpiryOrder.canonical).init [.input (.inl (.reject false))]

#guard rejectedIdle.1.st.1 = ue0

/-! T3247 is drawn between 30 and 60 minutes and not restarted while running. -/
def t3520Running : TCtx UeTimer := ⟨⟨fun t => if t = .t3520 then some 1 else none⟩, 0⟩

#guard (Aka.ueHandle { ueCfg with t3247 := 10 } t3520Running (ue0, ⟨none, 1, []⟩)
  (.input (.inl (.reject false)))).2.2.contains (.inr (.startT3247 1800))
#guard !(Aka.ueHandle { ueCfg with t3247Running := true } t3520Running (ue0, ⟨none, 1, []⟩)
  (.input (.inl (.reject false)))).2.2.contains (.inr (.startT3247 2400))

/-! ## Identification: same SUCI while T3519 runs, a fresh one after -/

def identCfg : Ident.UeConfig :=
  { identity := fun t => if t = .imei then some [3, 5] else none,
    freshSuci := fun n => some [0xC0, n.toUInt8], t3519 := 4 }

abbrev IdUe := (Ident.ue identCfg).toMachine ExpiryOrder.canonical

def ident := IdUe.run IdUe.init [.input (.inl (.request .suci)), .input (.inl (.request .suci)),
  .tick, .tick, .tick, .tick, .input (.inl (.request .suci)), .input (.inl (.request .imei)),
  .input (.inl (.request .guti))]

#guard ident.2 = [.inl (.response .suci (some [0xC0, 0])), .inl (.response .suci (some [0xC0, 0])),
  .inl (.response .suci (some [0xC0, 1])), .inl (.response .imei (some [3, 5])),
  .inl (.response .noIdentity none)]

/-! ## States: periodic registration update only over 3GPP access; NO-CELL-AVAILABLE
allows procedures only with MICO mode active -/

#guard !(UeState.mayInitiate (.registered .attemptingRegistrationUpdate) .nonThreeGpp false .periodicRegistration)
#guard UeState.mayInitiate (.registered .attemptingRegistrationUpdate) .threeGpp false .periodicRegistration
#guard !(UeState.mayInitiate (.registered .noCellAvailable) .threeGpp false .serviceRequest)
#guard UeState.mayInitiate (.registered .noCellAvailable) .threeGpp true .serviceRequest

/-! ## No USIM: the challenge is not processed -/

def noUsim :=
  ((Aka.ue { ueCfg with usimPresent := false } ue0).toMachine ExpiryOrder.canonical).run
    ((Aka.ue { ueCfg with usimPresent := false } ue0).toMachine ExpiryOrder.canonical).init
    [.input (.inl (.request ⟨ksi1, [0, 0], [0x10], [1]⟩))]

#guard noUsim.2 = []

end FiveGLean.TS24501.MM.Tests
