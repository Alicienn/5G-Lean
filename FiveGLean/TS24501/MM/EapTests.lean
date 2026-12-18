/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.EapProofs

/-!
# Executable runs of the EAP based primary authentication

Everything below is a toy and is NOT secure. The EAP-AKA' codec uses a fixed
byte layout with one byte per field; the USIM accepts AUTN `[1]` and answers
RES = RAND ++ [0xAA] and the key material RAND ++ network name ++ [MSK flag],
fails with "AUTN not accepted" for AUTN `[2]`, with a synchronization failure for
`[3]` and with another error otherwise; the key derivations only prepend or
append marker bytes; the EAP server uses fixed vectors. None of these is a real
USIM, a real EAP-AKA' encoding or a real key derivation of TS 33.501.
-/

namespace FiveGLean.TS24501.MM.EapTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Eap

/-! ## Toy oracles (NOT secure) -/

def toyCodec : AkaPrimeCodec :=
  { parseReq := fun
      | [1] => some .eapIdentity
      | [2, p] => some (.akaIdentity (p != 0))
      | [3, kdf, nn, r, au, ri] => some (.challenge kdf.toNat [nn] [r] [au] (ri != 0))
      | [4, ok] => some (.notification (ok != 0))
      | _ => none
    encodeReq := fun
      | .eapIdentity => [1]
      | .akaIdentity p => [2, if p then 1 else 0]
      | .challenge kdf nn r au ri =>
        [3, kdf.toUInt8, nn.headD 0, r.headD 0, au.headD 0, if ri then 1 else 0]
      | .notification ok => [4, if ok then 1 else 0]
    parseRsp := fun
      | 0x11 :: i => some (.identity i)
      | 0x13 :: ri :: res => some (.challenge res (ri != 0))
      | [0x14] => some .authReject
      | 0x15 :: auts => some (.syncFailure auts)
      | [0x16, u] => some (.clientError (u != 0))
      | [0x17] => some .notification
      | _ => none
    encodeRsp := fun
      | .identity i => 0x11 :: i
      | .challenge res ri => 0x13 :: (if ri then 1 else 0) :: res
      | .authReject => [0x14]
      | .syncFailure auts => 0x15 :: auts
      | .clientError u => [0x16, if u then 1 else 0]
      | .notification => [0x17] }

def toyUsim : Bool → Bytes → Bytes → Bytes → UsimOutcome := fun useMsk rand autn nn =>
  match autn with
  | [1] => .ok (rand ++ [0xAA]) (rand ++ nn ++ [if useMsk then 1 else 0])
  | [2] => .autnRejected
  | [3] => .syncFailure [0x55]
  | _ => .otherError

def toyKeys : KeyDeriv :=
  { kausf := fun m => 0xA1 :: m, kseaf := fun k => 0xB1 :: k,
    kamf := fun ab ks => ab ++ ks ++ [0xC1], pmk := fun k => 0xD1 :: k }

/-- A server whose vector is accepted by the toy USIM (`good`) or whose AUTN is
refused by it. -/
def toyServer (autn : Bytes) (xres : Bytes) : AkaPrimeServer :=
  { codec := toyCodec, keys := toyKeys, resultInd := false, identification := none,
    vector := fun _ auts =>
      ⟨if auts.isSome then [0x11] else [0x10], autn, xres, [0x10, 0x21, 0]⟩ }

def goodServer : AkaPrimeServer := toyServer [1] [0x10, 0xAA]

def toyPeer : Peer :=
  akaPrimePeer { codec := toyCodec, usim := toyUsim, identity := [0x49], resultInd := false }

def acc0 : AccessData :=
  { state := .registeredInitiated, updateStatus := .notUpdated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 3, registrationAttempts := 2, serviceRequestAttempts := 0, suci := some [5],
    forbiddenOnboarding := [], servingNet := [0x21] }

def ueCfg : UeConfig :=
  { peer := toyPeer, keys := toyKeys, kind := .ue, usimPresent := true, snnOf := id,
    snpnMode := false, defaultCredsMsk := false, entryCredsMsk := false, generateEarly := false,
    timers := fun _ => 15, access := .threeGpp, emergency := false, trigger := .registration,
    mobility := .sinceConnected [0x21], t3245Configured := false, singleRegistration := false,
    t3247 := 2400, ticksPerMinute := 60, usimCredentials := true, taiInList := true, discardOnTaiChange := false,
    guardUnprotectedReject := false }

def amfCfg : AmfConfig :=
  { t3560 := 6, keys := toyKeys, kind := .ue, aun3KeyHierarchy := false, smcFollows := false,
    failureRoute := recommendedRoute false, rejectProtected := false }

def ksi1 : Ksi := ⟨.native, 1⟩
def ksi2 : Ksi := ⟨.native, 2⟩

abbrev Sys (srv : AkaPrimeServer) (cu : UeConfig) (ca : AmfConfig) (st : Store) :=
  system ca (akaPrimeServer srv) cu ExpiryOrder.canonical ExpiryOrder.canonical .lossy st none ue0

abbrev Inp := NetInput (TInput AmfIn) (TInput UeIn)

def run (srv : AkaPrimeServer) (cu : UeConfig) (ca : AmfConfig) (st : Store) (is : List Inp) :=
  (Sys srv cu ca st).run (Sys srv cu ca st).init is

def start (k : Ksi) (idt : IdentityUsed := .suci) : Inp := .envA (.input (.start k [0x21] idt))

/-- K_AMF of the toy derivations for the toy vector: ABBA, K_SEAF, marker. -/
def kamfExpected : Bytes := [0, 0] ++ [0xB1, 0xA1, 0x10, 0x21, 0] ++ [0xC1]

/-! ## Nominal run: request, response, EAP-success; both sides store the same
partial native context, the new K_AUSF becomes valid on the EAP-success -/

def nominal := run goodServer ueCfg amfCfg Store.empty [start ksi1, .deliverAB, .deliverBA, .deliverAB]

#guard nominal.2.contains (.inl (.success ksi1))
#guard nominal.2.contains (.inr (.complete .success))
#guard nominal.1.a.st.store.nonCurrent = some (SecCtx.partialNative 1 kamfExpected)
#guard nominal.1.b.st.1.tg.store.nonCurrent = some (SecCtx.partialNative 1 kamfExpected)
#guard nominal.1.b.st.2.valid = some ([0xA1, 0x10, 0x21, 0], [0xB1, 0xA1, 0x10, 0x21, 0])
#guard nominal.1.b.st.2.fresh = none
#guard nominal.1.sentAB.length = 2
#guard nominal.1.b.st.1.tg.store.current = none

/-- The same with the ME generating the new keys when it handles the request. -/
def nominalEarly :=
  run goodServer { ueCfg with generateEarly := true } amfCfg Store.empty
    [start ksi1, .deliverAB, .deliverBA, .deliverAB]

#guard nominalEarly.1.b.st.1.tg.store.nonCurrent = some (SecCtx.partialNative 1 kamfExpected)
#guard nominalEarly.1.a.st.store.nonCurrent = nominalEarly.1.b.st.1.tg.store.nonCurrent

/-- The EAP-success in a SECURITY MODE COMMAND, with an AAA-style notification
exchange (AT_RESULT_IND included by both sides). -/
def ueCfgInd : UeConfig :=
  { ueCfg with peer := akaPrimePeer { codec := toyCodec, usim := toyUsim, identity := [0x49], resultInd := true } }

def withResultInd :=
  run { goodServer with resultInd := true } ueCfgInd { amfCfg with smcFollows := true } Store.empty
    [start ksi1, .deliverAB, .deliverBA, .deliverAB, .deliverBA, .deliverAB]

#guard withResultInd.1.sentAB.length = 3
#guard withResultInd.1.recvAB.getLast? = some (.final .securityModeCommand ksi1 (some [0, 0]) .success none)
#guard withResultInd.1.b.st.1.tg.store.nonCurrent = some (SecCtx.partialNative 1 kamfExpected)

/-! ## Lost request: retransmitted after T3560 -/

def lost := run goodServer ueCfg amfCfg Store.empty
  ([start ksi1, .loseAB] ++ List.replicate 6 (.envA .tick) ++ [.deliverAB, .deliverBA, .deliverAB])

#guard lost.2.contains (.inl (.success ksi1))
#guard lost.1.sentAB.length = 3
#guard lost.1.b.st.1.tg.store.nonCurrent = lost.1.a.st.store.nonCurrent

/-! ## Lost response: the retransmitted request is a duplicate, answered with
the same EAP-response without calling the method again -/

def lostResp := run goodServer ueCfg amfCfg Store.empty
  ([start ksi1, .deliverAB, .loseBA] ++ List.replicate 6 (.envA .tick) ++
    [.deliverAB, .deliverBA, .deliverAB])

#guard lostResp.2.contains (.inl (.success ksi1))
#guard lostResp.1.sentBA.length = 2
#guard lostResp.1.sentBA[0]? = lostResp.1.sentBA[1]?

/-! ## Five losses: abort with release on the fifth expiry of T3560 -/

def fiveLost := run goodServer ueCfg amfCfg Store.empty
  ([start ksi1] ++ (List.range 5).flatMap (fun _ => [.loseAB] ++ List.replicate 6 (.envA .tick)))

#guard fiveLost.2.contains (.inl (.aborted true))
#guard fiveLost.1.sentAB.length = 5

/-! ## ngKSI already in use: cause #71, then the same request with a new ngKSI -/

def storeWithKsi1 : Store :=
  { current := some ⟨ksi1, [9], some ⟨1, 1⟩, Tx.fresh, Rx.fresh, none⟩, nonCurrent := none }

def inUse :=
  let ue1 : UeMm := { ue0 with tg := { acc0 with store := storeWithKsi1 } }
  let sys := system amfCfg (akaPrimeServer goodServer) ueCfg ExpiryOrder.canonical
    ExpiryOrder.canonical .lossy Store.empty none ue1
  sys.run sys.init [start ksi1, .deliverAB, .deliverBA, .envA (.input (.resendWithKsi ksi2)),
    .deliverAB, .deliverBA, .deliverAB]

#guard inUse.2.contains (.inl (.ksiInUse ksi1))
#guard inUse.2.contains (.inl (.success ksi2))
#guard inUse.1.sentBA.head? = some .ksiInUse
#guard inUse.1.b.st.1.tg.store.nonCurrent = some (SecCtx.partialNative 2 [0, 0, 0xB1, 0xA1, 0x10, 0x21, 0, 0xC1])
#guard inUse.1.b.st.1.tg.store.current = storeWithKsi1.current

/-! ## EAP-failure -/

/-- A wrong RES: the server sends a notification that implies failure, then the
EAP-failure in an AUTHENTICATION RESULT (5G-GUTI used, identification follows).
The ME had generated the keys early: the partial native context and the new
keys are deleted, and the valid keys are untouched. -/
def wrongRes := run (toyServer [1] [0, 0]) { ueCfg with generateEarly := true }
  { amfCfg with failureRoute := recommendedRoute true } Store.empty
  [start ksi1 .guti, .deliverAB, .deliverBA, .deliverAB, .deliverBA, .deliverAB]

#guard wrongRes.2.contains (.inl (.failed .authResultThenIdentify))
#guard wrongRes.2.contains (.inl .identifyAndRestart)
#guard wrongRes.2.contains (.inr (.complete .failure))
#guard wrongRes.1.b.st.1.tg.store.nonCurrent = none
#guard wrongRes.1.b.st.2.fresh = none
#guard wrongRes.1.b.st.2.created = none
#guard wrongRes.1.a.st.store.nonCurrent = none

/-- The USIM does not accept AUTN: authentication-reject, T3520 started; the SUCI
was used, so the network sends an AUTHENTICATION REJECT, which is not integrity
protected: T3247 is started and the reject is handled as cause #3. -/
def autnRejected := run (toyServer [2] [0, 0]) ueCfg amfCfg Store.empty
  [start ksi1, .deliverAB, .deliverBA, .deliverAB]

#guard autnRejected.1.sentBA = [.response 0 [0x14]]
#guard autnRejected.2.contains (.inl (.failed .reject))
#guard autnRejected.2.contains (.inr (.base (.startT3247 2400)))
#guard autnRejected.2.contains (.inr (.base (.asCause3 .threeGpp)))
#guard autnRejected.1.b.st.1.tg.state = .deregistered .limitedService
#guard autnRejected.1.b.st.1.suci = none

/-- Three consecutive failed challenges (T3520 running at the second and third):
the UE deems that the network failed the authentication check. -/
def thrice :=
  let one : List Inp := [start ksi1, .deliverAB, .deliverBA, .deliverAB]
  run (toyServer [2] [0, 0]) ueCfg { amfCfg with failureRoute := fun _ => .authResult }
    Store.empty (one ++ one ++ one)

#guard thrice.2.contains (.inr (.base .releaseAndBar))
#guard thrice.1.sentBA.length = 3
#guard thrice.1.b.st.2.failures = 0

/-! ## AUTHENTICATION REJECT handled directly -/

def ueMachine := (ue ueCfg ue0).toMachine ExpiryOrder.canonical

def rejectedChecked := ueMachine.run ueMachine.init [.input (.inl (.reject ksi1 true))]

#guard rejectedChecked.1.st.1.tg.state = .deregistered .noSupi
#guard rejectedChecked.1.st.1.tg.updateStatus = .roamingNotAllowed
#guard rejectedChecked.1.st.1.tg.guti = none
#guard rejectedChecked.1.st.1.suci = none
#guard rejectedChecked.1.st.1.usimValid3gpp = false
#guard rejectedChecked.1.st.1.registrationAttempts = 2
#guard !(rejectedChecked.2.contains (.inr (.base (.startT3247 2400))))

/-- An unprotected reject is handled even when no timer runs (the default). -/
def rejectedIdle := ueMachine.run ueMachine.init [.input (.inl (.reject ksi1 false))]

#guard rejectedIdle.2.contains (.inr (.base (.startT3247 2400)))
#guard rejectedIdle.2.contains (.inr (.complete .failure))

/-- With the 5G AKA style guard it is discarded. -/
def ueMachineGuard :=
  (ue { ueCfg with guardUnprotectedReject := true } ue0).toMachine ExpiryOrder.canonical

#guard (ueMachineGuard.run ueMachineGuard.init [.input (.inl (.reject ksi1 false))]).1.st.1 = ue0

/-! ## A 5G-RG acting on behalf of an AUN3 device derives the PMK -/

def tc0 : TCtx UeTimer := ⟨Timers.empty, 0⟩

#guard (onSuccess { ueCfg with kind := .rg } tc0 ue0 UeEap.init .authResult ksi1 (some [0, 0])
  (some [5])).1.2.pmk = some [0xD1, 5]

/-! ## The AMF selects the AUN3 device security key by the 5G key hierarchy support -/

def aun3Keys : Aun3Keys := ⟨some [0x4D], some [0x4B]⟩

def aun3Final (h : Bool) (kind : PeerKind) : List (Dl ⊕ AmfOut) :=
  let s : AmfEap Unit := ⟨Store.empty, none, (), .suci, none, none, false⟩
  (onReply { amfCfg with aun3KeyHierarchy := h, kind := kind } s ksi1 (.success none aun3Keys)).2.2

#guard aun3Final false .rg = [.inl (.final .authResult ksi1 (some abba) .success (some [0x4D])), .inr (.success ksi1)]
#guard aun3Final true .rg = [.inl (.final .authResult ksi1 (some abba) .success (some [0x4B])), .inr (.success ksi1)]
#guard aun3Final true .ue = [.inl (.final .authResult ksi1 (some abba) .success none), .inr (.success ksi1)]

/-! ## AT_KDF other than 1: handled as an incorrect AUTN (authentication-reject) -/

def pctx : PeerCtx := ⟨true, some [0x21], false⟩

-- AT_KDF 1, right SNN, good AUTN: challenge response
#guard toyPeer pctx [3, 1, 0x21, 0x10, 1, 0] = .ok [0x13, 0, 0x10, 0xAA] (some [0x10, 0x21, 0])
-- AT_KDF 2 or 0 with the right SNN and an AUTN the USIM would accept: authentication-reject
#guard toyPeer pctx [3, 2, 0x21, 0x10, 1, 0] = .error [0x14]
#guard toyPeer pctx [3, 0, 0x21, 0x10, 1, 0] = .error [0x14]
-- wrong SNN with AT_KDF 1: authentication-reject
#guard toyPeer pctx [3, 1, 0x22, 0x10, 1, 0] = .error [0x14]

/-! ## SNPN access operation mode: the SNN is that of the selected SNPN -/

def afterHo : Aka.Mobility := .afterHandover [0x33] false none none

#guard expectedSnn { ueCfg with mobility := afterHo } ue0 = some [0x33]
#guard expectedSnn { ueCfg with mobility := afterHo, snpnMode := true } ue0 = some [0x21]
#guard expectedSnn { ueCfg with mobility := afterHo, snpnMode := true, snnOf := fun b => 0x5A :: b } ue0
  = some [0x5A, 0x21]

/-! ## Every AUTHENTICATION RESPONSE stops T3560 -/

def amfTc : TCtx Aka.Timer := ⟨Timers.empty, 0⟩

def amfAfterStart :=
  let a := amf amfCfg (akaPrimeServer goodServer) Store.empty none
  (amfHandle amfCfg (akaPrimeServer goodServer) amfTc a.init (.input (.inr (.start ksi1 [0x21] .suci)))).1

-- the pending request has identifier 0: a response with another identifier is dropped, T3560 stops
#guard (amfHandle amfCfg (akaPrimeServer goodServer) amfTc amfAfterStart (.input (.inl (.response 7 [0x13])))).2.1
  = [.stop .t3560]
#guard (amfHandle amfCfg (akaPrimeServer goodServer) amfTc amfAfterStart (.input (.inl (.response 7 [0x13])))).1.pending
  = amfAfterStart.pending
-- nothing pending
#guard (amfHandle amfCfg (akaPrimeServer goodServer) amfTc
  { amfAfterStart with pending := none } (.input (.inl (.response 0 [0x13])))).2.1 = [.stop .t3560]

/-! ## Notifications: success after AT_RESULT_IND, failure after a wrong RES -/

#guard withResultInd.1.recvAB.contains (.request ksi1 [0, 0] 1 [4, 1])
#guard !(withResultInd.1.recvAB.contains (.request ksi1 [0, 0] 1 [4, 0]))
#guard wrongRes.1.recvAB.contains (.request ksi1 [0, 0] 1 [4, 0])
#guard !(wrongRes.1.recvAB.contains (.request ksi1 [0, 0] 1 [4, 1]))

/-! ## AUTHENTICATION REJECT: equivalent PLMNs, timers, T3247, USIM -/

-- the lists of equivalent PLMNs and SNPNs are kept
#guard rejectedChecked.1.st.1.ePlmns = [[9]]

def ueSnpnLists : UeMm := { ue0 with ePlmns := [[9]], eSnpns := [[8]] }

-- T3516 and T3520 are not stopped; T3510, T3517, T3519 and T3521 are
def rejCmds (ic : Bool) := (onReject ueCfg tc0 ue0 UeEap.init ic).2.1

#guard rejCmds true = [.stop .t3510, .stop .t3517, .stop .t3519, .stop .t3521]
#guard rejCmds false = [.stop .t3510, .stop .t3517, .stop .t3519, .stop .t3521]
#guard (onReject ueCfg tc0 ueSnpnLists UeEap.init true).1.1.eSnpns = [[8]]

-- T3247: the configured value is constrained to 30 .. 60 minutes
#guard t3247Ticks ueCfg = 2400
#guard t3247Ticks { ueCfg with t3247 := 10 } = 1800
#guard t3247Ticks { ueCfg with t3247 := 99999 } = 3600
#guard (onReject { ueCfg with t3247 := 10 } tc0 ue0 UeEap.init false).2.2.contains (.inr (.base (.startT3247 1800)))
#guard (onReject { ueCfg with t3247 := 99999 } tc0 ue0 UeEap.init false).2.2.contains (.inr (.base (.startT3247 3600)))

-- a method that does not use the USIM credentials leaves the USIM valid
#guard (onReject { ueCfg with usimCredentials := false } tc0 ue0 UeEap.init true).1.1.usimValid3gpp = true
#guard (onReject ueCfg tc0 ue0 UeEap.init true).1.1.usimValid3gpp = false
#guard !((onReject { ueCfg with usimCredentials := false, singleRegistration := true } tc0 ue0
  UeEap.init true).2.2.contains (.inr (.base .emmNotAccepted)))
#guard (onReject { ueCfg with singleRegistration := true } tc0 ue0 UeEap.init true).2.2.contains
  (.inr (.base .emmNotAccepted))


end FiveGLean.TS24501.MM.EapTests
