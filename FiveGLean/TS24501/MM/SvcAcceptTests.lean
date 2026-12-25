/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcAcceptProofs

/-!
# Executable runs of the accepted, rejected and abnormal cases of the service request procedure

Toy values only. Full runs of the UE machine `Svc.ue` with `Hooks.config`: a request answered by a
SERVICE ACCEPT or a SERVICE REJECT with several causes; the actions for the other layers through
`Accept.acceptActions` and `Reject.rejectActions`; the AMF functions.
-/

namespace FiveGLean.TS24501.MM.Svc.AcceptTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.MM.Svc.Request
open FiveGLean.TS24501.IE.Mm2 (ServiceType)
open FiveGLean.TS24501.IE.Mm1 (ControlPlaneServiceType)
open FiveGLean.TS24501.IE.Mm3 (PagingRestriction)
open FiveGLean.TS24501.MM.Reg.Reject (RejectFacts TimerValue Wireline)

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [0x21, 1],
    taiList := [[0x77]], lastVisitedTai := some [0x77], store := Store.empty }

def ue0 : UeMm :=
  { tg := acc0, ntg := acc0, net := .plmn, ePlmns := [[0x09]], eSnpns := [], usimValid3gpp := true,
    usimValidNon3gpp := true, usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true,
    counters := {}, counterMax := 3, registrationAttempts := 2, serviceRequestAttempts := 3,
    suci := none, forbiddenOnboarding := [], servingNet := [0x21] }

def p0 : Hooks.Params := {}
def cfg0 : Config := Hooks.config p0
def pCiot : Hooks.Params := { cpCiot := true }

/-- The context of the received message: integrity checked, the current TAI. -/
def ctx0 : Upd.Reject.Facts := { base := { currentTai := [0x77] } }
def pRej : Hooks.Params := { reject := { ctx := ctx0 } }
def cfgRej : Config := Hooks.config pRej
def pRejNoInteg : Hooks.Params := { reject := { ctx := { base := { currentTai := [0x77], integrityChecked := false } } } }

def run (cfg : Config) (u : UeMm) (is : List (TInput (Dl ⊕ UeIn))) :=
  let m := (ue cfg u).toMachine ExpiryOrder.canonical
  m.run m.init is

def trig (q : Req) (c : StartCtx := {}) : TInput (Dl ⊕ UeIn) := .input (.inr (.trigger q c))
def ev (e : UeIn) : TInput (Dl ⊕ UeIn) := .input (.inr e)

abbrev R := TState (UeMm × SvcUe) UeTimer × List (Ul ⊕ UeOut)
def stateOf (cfg : Config) (r : R) : UeState := state cfg r.1.st.1
def t3517Running (r : R) : Bool := r.1.timers.isRunning .t3517
def attempts (r : R) : Nat := r.1.st.1.serviceRequestAttempts

def idleData : Req :=
  { kind := .d, sessions := [{ id := 1, pendingData := true }, { id := 5, pendingData := true }] }
def cpData : Req :=
  { kind := .d, cp := true, sessions := [{ id := 5, pendingData := true }], upData := true }

/-! ## IE walker and decoder -/

-- PDU session status (PSI 1 and 5), reactivation result (PSI 5), error cause (PSI 4: #43), T3448 (2 minutes)
def acceptIes : Bytes :=
  [0x50, 2, 0x22, 0x00, 0x26, 2, 0x20, 0x00, 0x72, 0, 2, 4, 43, 0x6B, 1, 0xA2]

#guard (Accept.ies acceptIes).map (·.1) == [0x50, 0x26, 0x72, 0x6B]
#guard (Accept.ies acceptIes).map (·.2.length) == [2, 2, 2, 1]
#guard (Accept.decodeAccept 1 acceptIes).errorCauses == [(4, 43)]
#guard (Accept.decodeAccept 1 acceptIes).t3448 == some (TimerValue.ticks 120)
#guard (Accept.decodeAccept 10 acceptIes).t3448 == some (TimerValue.ticks 12)
#guard (Accept.decodeAccept 1 acceptIes).pduSessionStatus.map Accept.psis == some [1, 5]
#guard (Accept.decodeAccept 1 acceptIes).reactivationResult.map Accept.psis == some [5]
#guard (Accept.decodeAccept 1 []).t3448 == none
-- timers: 6 minutes of GPRS timer 2, deactivated, zero, 30 s of GPRS timer 3
#guard Accept.timer2 1 0x41 == TimerValue.ticks 360
#guard Accept.timer2 1 0xE3 == .deactivated
#guard Accept.timer2 1 0x20 == .zero
#guard Accept.timer3 1 0x81 == TimerValue.ticks 30
#guard Accept.timer3 1 0xE1 == .deactivated
-- a truncated IE is cut
#guard (Accept.ies [0x6B, 5, 1]).map (·.2) == [[1]]

/-! ## UE side: the SERVICE ACCEPT -/

def view3 : SvcUe → List Accept.Sess := fun _ =>
  [{ id := 1 }, { id := 2 }, { id := 3, state := .pending }, { id := 4, state := .inactive },
   { id := 5, ma := true, upThis := true, upOther := true },
   { id := 6, ma := true, upThis := true, upOther := false, mbs := true }]

def acceptCfgV : Accept.Cfg := { view := view3 }
def sUe : SvcUe := { ongoing := some idleData, sent := some (Request.requestOf idleData) }

-- status (PSI 1 only): sessions 2 (single), 6 (MA, only here, with MBS), and the user plane of 5 are released
#guard Accept.acceptActions acceptCfgV sUe [0x50, 2, 0x02, 0x00] ==
  [.releasePduSession 2, .releaseUpResources 5, .releaseMaPduSession 6, .leaveMbs 6]
-- the pending session 3 and the inactive session 4 are never released
#guard !(Accept.acceptActions acceptCfgV sUe [0x50, 2, 0x02, 0x00]).contains (.releasePduSession 3)
#guard !(Accept.acceptActions acceptCfgV sUe [0x50, 2, 0x02, 0x00]).contains (.releasePduSession 4)
-- indicated sessions are kept
#guard Accept.acceptActions acceptCfgV sUe [0x50, 2, 0x7E, 0x00] == []
-- no PDU session status IE: nothing to release
#guard Accept.acceptActions acceptCfgV sUe [] == []
-- reactivation result and error cause
#guard Accept.acceptActions acceptCfgV sUe [0x26, 2, 0x20, 0, 0x72, 0, 2, 4, 43] == [.reactivationResult [5] [(4, 43)]]
#guard Accept.acceptActions acceptCfgV sUe [0x78, 0, 4, 1, 2, 3, 4] == [.forwardEap [1, 2, 3, 4]]
-- T3448 of a UE in 5GMM-IDLE mode that sent a CONTROL PLANE SERVICE REQUEST
def sCp : SvcUe := { ongoing := some cpData, sent := some (Request.requestOf cpData) }
#guard Accept.acceptActions {} sCp [0x6B, 1, 0xA2] == [.stopT3448, .transportOfUserData true, .startT3448 120]
#guard Accept.acceptActions {} sCp [0x6B, 1, 0x00] == []
#guard Accept.acceptActions {} sCp [0x6B, 1, 0xE0] == []
#guard Accept.acceptActions {} sCp [] == []
#guard Accept.acceptActions {} { sCp with startCtx := { t3448Running := true } } [] == [.stopT3448]
-- not after a plain SERVICE REQUEST
#guard Accept.acceptActions {} { sUe with startCtx := { t3448Running := true } } [] == []
-- forbidden TAIs (one TAI, a list of one element each): 2 x 3 octets with the same PLMN
#guard Accept.taisOf none == []
-- two partial lists of 15 and 4 TAIs: only the first 16 TAIs are stored
#guard (Accept.taisOf (some (FiveGLean.TS24501.IE.Mm1.TaiList.mk [.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 1 15,
  .consecutive ⟨0, 0, 1, 0, 1, 15⟩ 100 4]).encode)).length == 16
-- registration after the accept (the UE's choice), for the cases a, b and e of a SERVICE REQUEST
def reqA : Req := { kind := .a }
def sUeA : SvcUe := { ongoing := some reqA, sent := some (Request.requestOf reqA) }
#guard Accept.acceptActions { registerWithoutConfigUpdate := true } sUeA [] == [.mayRegisterUpdate false]
#guard Accept.acceptActions { registerWithoutConfigUpdate := true, t3540Started := true } sUeA [] == [.mayRegisterUpdate true]
#guard Accept.acceptActions { registerWithoutConfigUpdate := true, configUpdateReceived := true } sUeA [] == []
-- not for case d of a SERVICE REQUEST, but for case d of a CONTROL PLANE SERVICE REQUEST
#guard Accept.acceptActions { registerWithoutConfigUpdate := true } sUe [] == []
#guard Accept.acceptActions { registerWithoutConfigUpdate := true } sCp [] == [.mayRegisterUpdate false]
#guard Accept.configCase false .e && !Accept.configCase true .e && Accept.configCase true .d
-- F6: a zero or deactivated T3448 value is ignored by a CIoT UE as if absent: a running T3448 is stopped
#guard Accept.acceptActions { cpCiot := true } { sCp with startCtx := { t3448Running := true } } [0x6B, 1, 0x00] == [.stopT3448]
#guard Accept.acceptActions { cpCiot := true } { sCp with startCtx := { t3448Running := true } } [0x6B, 1, 0xE0] == [.stopT3448]
#guard Accept.acceptActions { cpCiot := true } sCp [0x6B, 1, 0xE0] == []
-- F10: a forbidden TAI of the serving PLMN is stored and removed from the stored TAI list
#guard Accept.forbiddenActions {} { forbiddenRoaming := [[1, 2, 3, 4, 5, 6]] } ==
  [.storeForbiddenTais true [[1, 2, 3, 4, 5, 6]], .removeFromTaiList [[1, 2, 3, 4, 5, 6]]]
#guard Accept.forbiddenActions { storedRoaming := [[1, 2, 3, 4, 5, 6]] } { forbiddenRoaming := [[1, 2, 3, 4, 5, 6]] } == []
-- a CONTROL PLANE SERVICE REQUEST: only single access PDU sessions, and the CIoT user data is not sent
-- when its PDU session is released
#guard Accept.acceptActions acceptCfgV sCp [0x50, 2, 0x02, 0x00] ==
  [.releasePduSession 2]
def cpDataReq : Req := { kind := .d, cp := true, sessions := [{ id := 2, pendingData := true }], upData := true }
def sCp2 : SvcUe := { ongoing := some cpDataReq, sent := some { Request.requestOf cpDataReq with ciot := some (.small .ciotUserData (some 2) false none) } }
#guard Accept.acceptActions acceptCfgV sCp2 [0x50, 2, 0x02, 0x00] == [.releasePduSession 2, .ciotUserDataNotSent]
-- the PDU sessions of the Allowed PDU session status IE: re-established (3GPP) or not (non-3GPP)
def sAllowed : SvcUe := { sUeA with sent := some { Request.requestOf reqA with allowedPduSessionStatus := some [7, 8] } }
#guard Accept.acceptActions {} sAllowed [0x26, 2, 0x80, 0x00] == [.reactivationResult [7] [], .considerThreeGpp 7, .considerNon3gpp 8]
#guard Accept.acceptActions {} sAllowed [] == []

/-! ## Full runs of the machine with the hooks -/

def accepted := run cfg0 ue0 [trig idleData, .input (.inl (.accept []))]
#guard stateOf cfg0 accepted == .registered .normalService
#guard attempts accepted == 0
#guard !t3517Running accepted
#guard accepted.2.contains (.inr .accepted)
def acceptedStatus := run cfg0 ue0 [trig idleData, .input (.inl (.accept acceptIes))]
#guard stateOf cfg0 acceptedStatus == .registered .normalService
#guard attempts acceptedStatus == 0
#guard !t3517Running acceptedStatus
-- the request is outstanding before the accept
#guard t3517Running (run cfg0 ue0 [trig idleData])
#guard stateOf cfg0 (run cfg0 ue0 [trig idleData]) == .serviceRequestInitiated
-- an accept without a request does nothing
#guard attempts (run cfg0 ue0 [.input (.inl (.accept []))]) == 3
-- the change to S1 mode completes the procedure (case h; the core function of `SvcCore`)
def reqH : Req := { kind := .h }
-- case h: SERVICE ACCEPT does not complete the procedure and T3517 keeps running
def acceptedH : R := run cfg0 ue0 [trig reqH, .input (.inl (.accept []))]
#guard acceptedH.1.st.2.ongoing.isSome
#guard t3517Running acceptedH
#guard !acceptedH.2.contains (.inr .accepted)
def s1 : R := run cfg0 ue0 [trig reqH]
def s1Step := onChangedToS1Success cfg0 s1.1.st.1 s1.1.st.2
#guard s1Step.1.2.ongoing.isNone
#guard s1Step.2.1 == [.stop .t3517]
#guard s1Step.1.1.serviceRequestAttempts == 0
#guard (onChangedToS1Success { cfg0 with singleRegistration := true } s1.1.st.1 s1.1.st.2).2.2.contains (.inr .disableN1)
-- case d: the release of the RRC connection completes the procedure
def sD : R := run cfg0 ue0 [trig idleData]
#guard (onRrcReleasedCaseD cfg0 sD.1.st.1 sD.1.st.2).1.2.ongoing.isNone
#guard (onRrcReleasedCaseD cfg0 sD.1.st.1 { sD.1.st.2 with ongoing := some { kind := .c } }).1.2.ongoing.isSome

/-! ## Full runs with a SERVICE REJECT -/

def rej (n : Nat) (ies : Bytes := []) (u : UeMm := ue0) (cfg : Config := cfgRej) (q : Req := idleData) : R :=
  run cfg u [trig q, .input (.inl (.reject n ies))]

-- #9: 5U2, the identities are deleted, de-registered; the procedure ends, the counter is reset
def r9 := rej 9
#guard stateOf cfgRej r9 == .deregistered .normalService
#guard (r9.1.st.1.acc .threeGpp).updateStatus == .notUpdated
#guard (r9.1.st.1.acc .threeGpp).guti == none
#guard (r9.1.st.1.acc .threeGpp).taiList == []
#guard attempts r9 == 0
#guard !t3517Running r9
#guard r9.1.st.1.registrationAttempts == 2
#guard r9.2.contains (.inr (.rejected 9))
-- #3: 5GMM-DEREGISTERED.NO-SUPI, the USIM is invalid
def r3 := rej 3
#guard stateOf cfgRej r3 == .deregistered .noSupi
#guard r3.1.st.1.usimValid3gpp == false
#guard (r3.1.st.1.acc .threeGpp).updateStatus == .roamingNotAllowed
#guard attempts r3 == 0
-- #12: forbidden TA, 5GMM-DEREGISTERED.LIMITED-SERVICE
#guard stateOf cfgRej (rej 12) == .deregistered .limitedService
-- #13: registered, PLMN-SEARCH, the 5G-GUTI is kept; the TAI is removed from the TAI list
def r13 := rej 13
#guard stateOf cfgRej r13 == .registered .plmnSearch
#guard (r13.1.st.1.acc .threeGpp).guti == some [0x21, 1]
#guard (r13.1.st.1.acc .threeGpp).taiList == []
#guard (r13.1.st.1.acc .threeGpp).updateStatus == .roamingNotAllowed
-- #15: registered, LIMITED-SERVICE (the 5G-GUTI kept)
def r15 := rej 15
#guard stateOf cfgRej r15 == .registered .limitedService
#guard (r15.1.st.1.acc .threeGpp).guti == some [0x21, 1]
-- F14: #13: the forbidden TAI IE does not matter, the list of equivalent PLMNs is kept
def stores (l : List Reject.Action) (k : Reg.Reject.ForbiddenList) (t : Bytes) : Bool :=
  l.any fun | .upd (.base (.storeForbidden k' t' _)) => k' == k && t' == t | _ => false
#guard stores (Reject.rejectActions pRej.rejectCfg ue0 sUe 13 [0x1D, 1, 0]) .tai5gsRoaming [0x77]
#guard r13.1.st.1.ePlmns == [[0x09]]
#guard (r13.1.st.1.acc .threeGpp).lastVisitedTai == some [0x77]
-- F15: #12: the current TAI is stored whatever the forbidden regional TAI IE
#guard stores (Reject.rejectActions pRej.rejectCfg ue0 sUe 12 [0x1E, 1, 0]) .tai5gsRegional [0x77]
-- F16: #15: no update status change (5U3 is not in the text), the TAI is stored, the extended cause is not looked at
#guard stores (Reject.rejectActions pRej.rejectCfg ue0 sUe 15 []) .tai5gsRoaming [0x77]
#guard (r15.1.st.1.acc .threeGpp).updateStatus == .updated
#guard !stores (Reject.rejectActions pRej.rejectCfg ue0 sUe 15 [0x1D, 1, 0]) .tai5gsRoaming [0x77]
def pSat15 : Hooks.Params := { reject := { ctx := { base := { currentTai := [0x77], extendedCauseSatelliteNotAllowed := true } }, upd := { base := { satelliteDisablingAllowed15 := true } } } }
#guard !(Reject.rejectActions pSat15.rejectCfg ue0 sUe 15 []).contains (.upd (.base .disableSatelliteNgRan))
-- #22 with T3346 (3 minutes): the procedure ends in 5GMM-REGISTERED, the UE stays in the cell
def r22 := rej 22 [0x5F, 1, 0x23]
#guard stateOf cfgRej r22 == .registered .normalService
#guard attempts r22 == 0
#guard !t3517Running r22
#guard r22.2.contains (.inr .stayInCellReselect)
#guard r22.2.contains (.inr (.rejected 22))
#guard Reject.rejectActions pRej.rejectCfg ue0 { sUe with ongoing := some idleData } 22 [0x5F, 1, 0x23] ==
  [.abortServiceRequest, .upd (.base .stopT3346), .upd (.base (.startT3346 (some 180))), .upd (.base .stayInCellReselection)]
-- not integrity protected: a random value
#guard Reject.rejectActions pRejNoInteg.rejectCfg ue0 { sUe with ongoing := some idleData } 22 [0x5F, 1, 0x23] ==
  [.abortServiceRequest, .upd (.base .stopT3346), .upd (.base (.startT3346 none)), .upd (.base .stayInCellReselection)]
-- F12: for a request initiating an emergency PDU session the procedure is not aborted
#guard Reject.rejectActions pRej.rejectCfg ue0 { sUe with ongoing := some { idleData with emergencyPdu := true } } 22 [0x5F, 1, 0x23] ==
  [.upd (.base .stopT3346), .upd (.base (.startT3346 (some 180))), .upd (.base .stayInCellReselection)]
-- #22 without T3346: abnormal case i (the procedure ends, the counter is not reset by the hook)
def r22a := rej 22
#guard stateOf cfgRej r22a == .registered .normalService
#guard !t3517Running r22a
#guard r22a.2.contains (.inr .releaseLocally)
-- #22 for a MMTEL voice call: the upper layers are told
#guard (rej 22 [0x5F, 1, 0x23] (q := { idleData with accessCategory := 4 })).2.contains (.inr .notInitiatedCongestion)
-- #22 for the CIoT UE with T3448 only
def cfgCiot : Config := Hooks.config { pCiot with reject := { ctx := ctx0 } }
-- F13: the text makes a message without a usable T3346 value IE an abnormal case ...
#guard (Reject.handle ({ pCiot with reject := { ctx := ctx0 } }).rejectCfg ue0 { sCp with ongoing := some cpData } 22 [0x6B, 1, 0xA2]).2.1 == .abnormal
-- ... unless the UE treats the AMF's T3448-only #22 as a normal case (option)
def pCiotOnly : Hooks.Params := { pCiot with reject := { ctx := ctx0, t3448OnlyIsNormal := true } }
#guard Reject.rejectActions pCiotOnly.rejectCfg ue0 { sCp with ongoing := some cpData } 22 [0x6B, 1, 0xA2] ==
  [.abortServiceRequest, .stopT3448, .transportOfUserData false, .startT3448 (some 120)]
#guard stateOf (Hooks.config pCiotOnly) (rej 22 [0x6B, 1, 0xA2] (cfg := Hooks.config pCiotOnly) (q := cpData)) == .registered .normalService
-- a CIoT UE with T3346 and T3448: both are handled
#guard Reject.rejectActions pCiotOnly.rejectCfg ue0 { sCp with ongoing := some cpData } 22 [0x5F, 1, 0x23, 0x6B, 1, 0xA2] ==
  [.abortServiceRequest, .upd (.base .stopT3346), .upd (.base (.startT3346 (some 180))), .upd (.base .stayInCellReselection),
   .stopT3448, .transportOfUserData false, .startT3448 (some 120)]
-- the CIoT UE without T3448: abnormal
#guard Reject.rejectActions ({ pCiot with reject := { ctx := ctx0 } }).rejectCfg ue0 { sCp with ongoing := some cpData } 22 [0x5F, 1, 0x23] == []
-- #27: registered, LIMITED-SERVICE, N1 mode disabled for 3GPP
def r27 := rej 27
#guard stateOf cfgRej r27 == .registered .limitedService
#guard attempts r27 == 0
-- #28: 5GMM-REGISTERED.NON-ALLOWED-SERVICE, then registration after the release
def r28 := rej 28
#guard stateOf cfgRej r28 == .registered .nonAllowedService
#guard attempts r28 == 0
#guard !t3517Running r28
#guard Reject.rejectActions pRej.rejectCfg ue0 { sUe with ongoing := some idleData } 28 [] == [.registerAfterRelease]
#guard Reject.rejectActions pRej.rejectCfg ue0 { sUe with ongoing := some { idleData with elevatedSignalling := true, restrictedArea := true, kind := .c }, sent := some (Request.requestOf { idleData with elevatedSignalling := true, restrictedArea := true, kind := .c }) } 28 [] == [.noServiceRequestUntilAllowedArea]
-- #28 over non-3GPP access (not wireline) is abnormal
def pN : Hooks.Params := { access := .nonThreeGpp, reject := { ctx := ctx0 } }
#guard Reject.rejectActions pN.rejectCfg ue0 sUe 28 [] == []
-- #31 for a UE that indicated CIoT and S1 support
def pS1 : Hooks.Params := { reject := { ctx := ctx0, upd := { base := { indicatedCiot := true, indicatedS1 := true } } } }
def r31 := rej 31 [] ue0 (Hooks.config pS1)
#guard stateOf (Hooks.config pS1) r31 == .registered .limitedService
#guard attempts r31 == 0
-- ... and abnormal for one that did not
#guard (Reject.handle pRej.rejectCfg ue0 sUe 31 []).2.1 == .abnormal
-- F17: the text only needs the support of CIoT optimizations (no S1 mode condition)
def pCiotOnly31 : Hooks.Params := { reject := { ctx := ctx0, upd := { base := { indicatedCiot := true } } } }
#guard (Reject.handle pCiotOnly31.rejectCfg ue0 sUe 31 []).2.1 == .handled
def pS1only : Hooks.Params := { reject := { ctx := ctx0, upd := { base := { indicatedS1 := true } } } }
#guard (Reject.handle pS1only.rejectCfg ue0 sUe 31 []).2.1 == .abnormal
-- #62, #81 and the unlisted causes are abnormal cases that end the procedure
def r62 := rej 62
#guard stateOf cfgRej r62 == .registered .normalService
#guard r62.2.contains (.inr .releaseLocally)
#guard !t3517Running r62
#guard (Reject.handle pRej.rejectCfg ue0 sUe 81 []).2.1 == .abnormal
#guard (Reject.handle pRej.rejectCfg ue0 sUe 111 []).2.1 == .abnormal
-- #76 and #78 without integrity protection are discarded: the procedure goes on
def cfgNoInteg : Config := Hooks.config pRejNoInteg
def r76 := rej 76 [] ue0 cfgNoInteg
#guard stateOf cfgNoInteg r76 == .serviceRequestInitiated
#guard t3517Running r76
#guard attempts r76 == 3
#guard (rej 78 [] ue0 cfgNoInteg |> t3517Running)
-- with integrity protection #76 is handled
-- no CAG-ID is authorized (default facts): PLMN selection
#guard stateOf cfgRej (rej 76) == .registered .plmnSearch
-- the PDU session status IE of an integrity protected reject releases the sessions
def pV : Hooks.Params := { reject := { ctx := ctx0, view := view3 } }
#guard (Reject.rejectActions pV.rejectCfg ue0 sUe 12 [0x50, 2, 0x02, 0x00]).contains (.sess (.releasePduSession 2))
#guard (Reject.rejectActions pV.rejectCfg ue0 sUe 12 [0x50, 2, 0x02, 0x00]).contains (.sess (.releaseUpResources 5))
#guard !(Reject.rejectActions pV.rejectCfg ue0 sUe 12 [0x50, 2, 0x02, 0x00]).contains (.sess (.releasePduSession 3))
-- not from an unprotected message
def pVn : Hooks.Params := { reject := { ctx := { base := { currentTai := [0x77], integrityChecked := false } }, view := view3 } }
#guard !(Reject.rejectActions pVn.rejectCfg ue0 sUe 12 [0x50, 2, 0x02, 0x00]).contains (.sess (.releasePduSession 2))
-- ES fallback #9: E-UTRA selection, no new registration
def sEs : SvcUe := { ongoing := some { kind := .h }, sent := some (Request.requestOf { kind := .h }) }
#guard (Reject.rejectActions pRej.rejectCfg ue0 sEs 9 []).contains (.upd .selectEutraForEsFallback)
#guard !(Reject.rejectActions pRej.rejectCfg ue0 sEs 9 []).contains (.upd .initiateInitialRegistration)
#guard (Reject.rejectActions pRej.rejectCfg ue0 sUe 9 []).contains (.upd .initiateInitialRegistration)
-- F11: the TAIs of a satellite reject are stored if not already stored (serving PLMN only)
def satBase : Reg.Reject.RejectFacts := { satelliteAccess := true, forbiddenRoaming := some [[1, 2, 3, 4, 5, 6], [7]], forbiddenRegional := some [[8]], belongsToServing := fun t => t != [7] }
def satF : Reject.RFacts := { upd := { base := satBase } }
#guard Reject.satelliteStore {} satF ==
  [.upd (.base (.storeForbidden .tai5gsRoaming [1, 2, 3, 4, 5, 6] {})), .upd (.base (.storeForbidden .tai5gsRegional [8] {}))]
#guard Reject.satelliteStore { storedRoaming := [[1, 2, 3, 4, 5, 6]] } satF ==
  [.upd (.base (.storeForbidden .tai5gsRegional [8] {}))]
#guard Reject.satelliteStore {} { upd := { base := { satBase with satelliteAccess := false } } } == []
-- F21: the multicast MBS sessions of an MA PDU session whose user plane on both accesses is released are left over either access
def viewMbs : SvcUe → List Accept.Sess := fun _ => [{ id := 5, ma := true, upThis := true, upOther := true, mbs := true }]
def pMbs : Hooks.Params := { access := .nonThreeGpp, reject := { ctx := ctx0, view := viewMbs } }
#guard (Reject.rejectActions pMbs.rejectCfg ue0 sUe 12 [0x50, 2, 0x02, 0x00]).contains (.sess (.leaveMbs 5))
#guard ((FiveGLean.TS24501.IE.Mm2.PduSessionStatus.decode [0x02, 0x00]).map fun st => (Accept.ueReleases .nonThreeGpp (viewMbs sUe) st).contains (.leaveMbs 5)) == some false
-- the hook outputs
#guard (Reject.rejectHook pRej.rejectCfg ue0 sEs 9 []).outs == [.selectEutra]
#guard (Reject.rejectHook pRej.rejectCfg ue0 sUe 22 [0x5F, 1, 0x23]).outs == [.stayInCellReselect]
#guard (Reject.rejectHook pRej.rejectCfg ue0 sUe 22 [0x5F, 1, 0x23]).kind == .handled
#guard (Reject.rejectHook pRej.rejectCfg ue0 sUe 22 []).kind == .abnormal
#guard (Reject.rejectHook pRejNoInteg.rejectCfg ue0 sUe 76 []).kind == .discarded
-- the attempt counters are untouched by the hook
#guard (Reject.rejectHook pRej.rejectCfg ue0 sUe 13 []).ue.serviceRequestAttempts == 3
#guard (Reject.rejectHook pRej.rejectCfg ue0 sUe 13 []).ue.registrationAttempts == 2

/-! ## The AMF accepts -/

def pdu (id : Nat) : Accept.AmfPdu := { id := id }

def req0 : Content := { serviceType := some .data, uplinkDataStatus := some [1, 5], pduSessionStatus := some [1] }
def in0 : Accept.AmfIn :=
  { kind := .d, req := req0, sessions := [pdu 1, pdu 2, { pdu 3 with ma := true, upThis := true, upOther := true }, pdu 5] }

-- the sessions the UE reports inactive (2 and 5) are released locally; the MA session 3 (user plane on
-- both accesses) loses its user plane on this access only
#guard (Accept.amfAccept in0).smfLocalRelease == [2, 5]
#guard (Accept.amfAccept in0).smfReleaseUp == [3]
#guard (Accept.amfAccept in0).smfReleaseMa == []
-- F1: an MA PDU session with user plane only on this access and no PDN connection is released as a whole,
-- and its multicast MBS sessions are left (over either access); with a PDN connection only the user plane goes
def inMa : Accept.AmfIn :=
  { in0 with sessions := [{ pdu 3 with ma := true, upThis := true, mbs := true }, { pdu 4 with ma := true, upThis := true, pdnAsUp := true },
                          { pdu 5 with ma := true, upThis := true, upOther := true, mbs := true }],
             req := { req0 with pduSessionStatus := some [1] } }
#guard (Accept.amfAccept inMa).smfReleaseMa == [3]
#guard (Accept.amfAccept inMa).smfReleaseUp == [4, 5]
#guard (Accept.amfAccept inMa).mbsRemoved == [3, 5]
#guard (Accept.amfAccept { inMa with access := .nonThreeGpp }).mbsRemoved == [3]
-- a CONTROL PLANE SERVICE REQUEST has only the single access rule
#guard (Accept.amfAccept { inMa with req := { inMa.req with cp := true } }).smfReleaseMa == []
-- the PDU session status IE lists the active sessions after the releases (single access of this access, MA with user plane)
#guard (Accept.amfAccept in0).psStatus == some [1]
-- user-plane resources are re-established for the requested sessions that exist (5 was released but exists)
#guard (Accept.amfAccept in0).reestablish == [1, 5]
#guard (Accept.amfAccept in0).reactivationResult == some [1, 5]
#guard (Accept.amfAccept in0).sendAccept
#guard (Accept.amfAccept in0).cagChecked == true
-- F8: the AMF does not check CAG restrictions for case h
#guard (Accept.amfAccept { in0 with kind := .h }).cagChecked == false
#guard (Accept.amfAccept in0).deletePagingRestriction
-- failures
def up1 (id : Nat) : Accept.UpOutcome :=
  if id == 1 then .failed .ladnNotAvailable else if id == 5 then .failed .outsideNsAos else .established
def in1 : Accept.AmfIn := { in0 with upResult := up1 }
#guard (Accept.amfAccept in1).reactivationResult == some []
#guard (Accept.amfAccept in1).errorCauses == [(1, 43), (5, 69)]
#guard (Accept.amfAccept { in1 with optionalCause := false }).errorCauses == [(1, 43)]
#guard (Accept.amfAccept { in0 with upResult := fun _ => .failed .upfResourceNotAvailable }).errorCauses == [(1, 92), (5, 92)]
#guard (Accept.amfAccept { in0 with upResult := fun _ => .failed .nsac }).errorCauses == [(1, 69), (5, 69)]
#guard (Accept.amfAccept { in0 with upResult := fun _ => .failed .onlyPrioritizedServices }).errorCauses == [(1, 28), (5, 28)]
#guard (Accept.amfAccept { in0 with upResult := fun _ => .failed .other }).errorCauses == []
-- no PDU session status IE and no synchronisation: no status IE
def in2 : Accept.AmfIn := { in0 with req := { req0 with pduSessionStatus := none } }
#guard (Accept.amfAccept in2).psStatus == none
#guard (Accept.amfAccept { in2 with syncNeeded := true }).psStatus.isSome
-- NB-N1 CONTROL PLANE SERVICE REQUEST with more user-plane resources than the UE's maximum
def reqCp : Content := { req0 with cp := true, cpServiceType := some .mobileOriginating, uplinkDataStatus := some [1, 2, 5] }
def in3 : Accept.AmfIn := { in0 with kind := .d, req := reqCp, nbN1 := true, maxUp := 2 }
#guard (Accept.amfAccept in3).reestablish == []
#guard (Accept.amfAccept { in3 with maxUp := 3 }).reestablish == [1, 2, 5]
#guard (Accept.amfAccept { in3 with nbN1 := false }).reestablish == [1, 2, 5]
-- the error cause #92 of the NB-N1 limit
#guard (Accept.UpFailure.nbN1Limit.cause) == some 92
-- Allowed PDU session status IE: sessions of the non-3GPP access with downlink data
def in4 : Accept.AmfIn :=
  { kind := .a, req := { allowedPduSessionStatus := some [7] },
    sessions := [{ pdu 7 with sameAccess := false, pendingDl := true }, { pdu 8 with sameAccess := false, pendingDl := true }] }
#guard (Accept.amfAccept in4).notifyCannotReactivate == [8]
#guard (Accept.amfAccept in4).reestablish == [7]
#guard (Accept.amfAccept in4).reactivationResult == some [7]
-- F2: the 5GSM message is discarded only for an SMF with pending downlink signalling and data; for pending
-- downlink signalling only it is forwarded via 3GPP access after the SERVICE ACCEPT
#guard !(Accept.amfAccept in4).discardNon3gppSm
def in4b : Accept.AmfIn :=
  { in4 with sessions := [{ pdu 7 with sameAccess := false, pendingDl := true, pendingDlSignalling := true },
                          { pdu 9 with sameAccess := false, pendingDlSignalling := true }] }
#guard (Accept.amfAccept in4b).discardNon3gppSm
#guard (Accept.amfAccept in4b).forward5gsm == [9]
#guard (Accept.amfAccept { in4b with req := { allowedPduSessionStatus := none } }).forward5gsm == []
-- NB-N1 mode: the reactivation of the allowed sessions can be performed only within the UE's maximum
#guard (Accept.amfAccept { in4 with nbN1 := true, maxUp := 1, upCountBefore := 1 }).notifyCannotReactivate == [8, 7]
#guard (Accept.amfAccept { in4 with nbN1 := true, maxUp := 1, upCountBefore := 1 }).reestablish == []
#guard (Accept.amfAccept { in4 with nbN1 := true, maxUp := 2, upCountBefore := 1 }).reestablish == [7]
-- emergency PDU session and restricted access
def in5 : Accept.AmfIn :=
  { in0 with sessions := [pdu 1, { pdu 2 with emergency := true }, { pdu 3 with sameAccess := false }], acceptRestrictedEmergency := true }
#guard (Accept.amfAccept in5).smfReleaseNonEmergency == [1, 3]
#guard (Accept.amfAccept in5).asIfRegisteredForEmergency
#guard (Accept.amfAccept in5).psStatus == some [2]
#guard (Accept.amfAccept { in5 with restrictedDueToCag := true }).smfReleaseNonEmergency == [1]
#guard (Accept.amfAccept { in5 with acceptRestrictedEmergency := false }).smfReleaseNonEmergency == []
-- F26: the CAG violation of a UE with an emergency PDU session over 3GPP access: only the non-emergency
-- single access sessions of the 3GPP access are released; MA sessions and non-3GPP sessions are kept
def in6 : Accept.AmfIn :=
  { in0 with sessions := [pdu 1, { pdu 2 with emergency := true }, { pdu 3 with sameAccess := false },
      { pdu 4 with ma := true, upThis := true, upOther := true }], cagViolationWithEmergency := true }
#guard (Accept.amfAccept in6).smfReleaseNonEmergency == [1]
#guard (Accept.amfAccept in6).asIfRegisteredForEmergency
-- the emergency session must be associated with 3GPP access
#guard (Accept.amfAccept { in6 with sessions := [pdu 1, { pdu 2 with emergency := true, sameAccess := false }] }).smfReleaseNonEmergency == []
-- configuration update before the accept
#guard (Accept.amfAccept { in0 with kind := .a, serviceAreaOrLadnPending := true }).configUpdateFirst
#guard (Accept.amfAccept { in0 with kind := .e, sliceValidityPending := true }).configUpdateFirst
#guard !(Accept.amfAccept in0).configUpdateFirst
-- F7: not for the other cases (case d of a SERVICE REQUEST)
#guard !(Accept.amfAccept { in0 with serviceAreaOrLadnPending := true }).configUpdateFirst
#guard !(Accept.amfAccept { in0 with kind := .e, req := { req0 with cp := true }, serviceAreaOrLadnPending := true }).configUpdateFirst
-- MUSIM UE
def pr0 : PagingRestriction := { type := .allPaging, psi0to7 := 0, psi8to15 := 0 }
def inO : Accept.AmfIn :=
  { kind := .o, req := { ueRequestType := some .nasSignallingConnectionRelease, pagingRestriction := some pr0 } }
#guard (Accept.amfAccept inO).storePagingRestriction
#guard (Accept.amfAccept inO).additionalResult == some .accepted
#guard (Accept.amfAccept inO).releaseN1Afterwards
#guard !(Accept.amfAccept inO).deletePagingRestriction
#guard (Accept.amfAccept { inO with pagingDecision := .reject }).additionalResult == some .rejected
#guard !(Accept.amfAccept { inO with pagingDecision := .reject }).storePagingRestriction
#guard (Accept.amfAccept { inO with pagingDecision := .reject }).deletePagingRestriction
#guard (Accept.amfAccept { inO with req := { inO.req with pagingRestriction := none } }).deletePagingRestriction
#guard (Accept.amfAccept { inO with kind := .m, req := { inO.req with pagingRestriction := none } }).releaseN1Afterwards
-- F4: case p: the release follows the generic UE configuration update; "Rejection of paging" is covered
def inP : Accept.AmfIn :=
  { kind := .p, req := { ueRequestType := some .rejectionOfPaging, pagingRestriction := some pr0 } }
#guard !(Accept.amfAccept inP).releaseN1Afterwards
#guard (Accept.amfAccept inP).releaseN1AfterConfigUpdate
#guard (Accept.amfAccept { inP with kind := .o }).releaseN1Afterwards
#guard !(Accept.amfAccept { inO with req := { inO.req with pagingRestriction := none } }).releaseN1Afterwards
#guard (Accept.amfAccept { inO with releaseWithoutPagingRestriction := true, req := { inO.req with pagingRestriction := none } }).releaseN1Afterwards
-- T3448 of a CONTROL PLANE SERVICE REQUEST
-- F5: included when the DDX field says no further data, the AMF forwards the uplink data and activates
-- the congestion control
def in3t : Accept.AmfIn := { in3 with ddxNoFurther := true }
#guard (Accept.amfAccept { in3t with t3448 := some 600 }).t3448 == some 600
#guard (Accept.amfAccept { in3t with t3448 := some 600 }).sendAccept
#guard (Accept.amfAccept { in3t with t3448 := none }).t3448 == none
#guard (Accept.amfAccept { in3 with t3448 := some 600 }).t3448 == none
#guard (Accept.amfAccept { in3t with t3448 := some 600, forwardsUplinkData := false }).t3448 == none
#guard (Accept.amfAccept { in3t with t3448 := some 600, deactivateT3448 := true }).t3448 == none
#guard (Accept.amfAccept { in3t with t3448 := some 600, deactivateT3448 := true }).deleteBackoffTime
-- the SERVICE ACCEPT of the CONTROL PLANE SERVICE REQUEST: case d with "no further data": none sent
def cpReq (t : ControlPlaneServiceType) (ciot : Option Container := none) : Content :=
  { cp := true, cpServiceType := some t, ciot := ciot }
#guard (Accept.amfAccept { kind := .a, req := cpReq .mobileTerminating }).sendAccept
#guard (Accept.amfAccept { kind := .c, req := cpReq .mobileOriginating }).sendAccept
#guard (Accept.amfAccept { kind := .d, req := cpReq .mobileOriginating }).sendAccept
#guard !(Accept.amfAccept { kind := .d, req := cpReq .mobileOriginating, ddxNoFurther := true }).sendAccept
#guard !(Accept.amfAccept { kind := .a, req := cpReq .mobileOriginating }).sendAccept
#guard !(Accept.amfAccept { kind := .c, req := cpReq .mobileOriginating, commonProceduresDone := false }).sendAccept
-- the container is forwarded (and deciphered, for the cases a, c and d)
def ladn5 : Accept.AmfPdu := { id := 5, ladn := true }
def inLadn : Accept.AmfIn := { kind := .d, req := cpReq .mobileOriginating (some (.small .ciotUserData (some 5) false none)), sessions := [ladn5] }
#guard (Accept.amfAccept inLadn).forwards == [.smf 5 true]
-- F3: the CIoT small data container IE is deciphered, otherwise the NAS message container IE
#guard (Accept.amfAccept inLadn).decipher == some .ciotSmallDataContainer
#guard (Accept.amfAccept { kind := .c, req := cpReq .mobileOriginating (some (.payload .sms none false)) }).decipher == some .nasMessageContainer
#guard (Accept.amfAccept { kind := .c, req := { cpReq .mobileOriginating with nasMessageContainer := true } }).decipher == some .nasMessageContainer
#guard (Accept.amfAccept { kind := .c, req := cpReq .mobileOriginating }).decipher == none
#guard (Accept.amfAccept { kind := .m, req := cpReq .mobileOriginating (some (.small .sms none false none)) }).decipher == none
#guard (Accept.amfAccept { kind := .d, req := cpReq .mobileOriginating (some (.small .sms none false none)) }).forwards == [.smsf]
#guard (Accept.amfAccept { kind := .c, req := cpReq .mobileOriginating (some (.payload .locationServices none true)) }).forwards == [.lmf]
#guard (Accept.amfAccept { kind := .c, req := cpReq .mobileOriginating (some (.small .locationServices none false none)) }).forwards
  == [.locationApplication]
-- satellite NG-RAN: forbidden TAIs
#guard (Accept.amfAccept { in0 with forbiddenRoaming := [[1, 2, 3, 4, 5, 6]] }).forbiddenRoaming == [[1, 2, 3, 4, 5, 6]]

/-! ## The AMF rejects -/

def nin : Reject.NetIn := {}
#guard Reject.decide nin == none
def plan? (i : Reject.NetIn) : Option Reject.Plan := (Reject.decide i).bind Reject.NetDecision.plan?
#guard (plan? { nin with nasCongestion := true }).map (fun p => (p.cause, p.t3346)) == some (22, some 1)
#guard (plan? { nin with nasCongestion := true, mobileOriginated := false }) == none
#guard (plan? { nin with nasCongestion := true, localizedSnpn := true, localizedCause := some 11 }).map (fun p => (p.cause, p.t3346)) == some (11, none)
-- F22: #22 is not "another cause": the general rule applies (T3346 assigned)
#guard (plan? { nin with nasCongestion := true, localizedSnpn := true }).map (fun p => (p.cause, p.t3346)) == some (22, some 1)
#guard (plan? { nin with nasCongestion := true, localizedSnpn := true, localizedCause := some 22 }).map (fun p => (p.cause, p.t3346)) == some (22, some 1)
#guard (plan? { nin with nbN1 := true, operatorBarring := true }).map (·.cause) == some 22
#guard (plan? { nin with cagRestricted := true, ueSupportsExtendedCag := true }).map (fun p => (p.cause, p.cagList)) == some (76, some true)
#guard (plan? { nin with cagRestricted := true }).map (fun p => (p.cause, p.cagList)) == some (76, some false)
#guard (plan? { nin with cagRestricted := true, includeCagList := false }).map (·.cagList) == some none
-- F23: the AMF may use the CAG information list IE for a UE that supports the extended list
#guard (plan? { nin with cagRestricted := true, ueSupportsExtendedCag := true, preferExtendedCag := false }).map (·.cagList) == some (some false)
-- F8: no CAG check for case h
#guard (plan? { nin with cagRestricted := true, caseH := true }) == none
#guard (plan? { nin with cagRestricted := true, ueSupportsCag := false, nonCagCause := 76 }).map (·.cause) == some 7
#guard (plan? { nin with cagRestricted := true, ueSupportsCag := false, nonCagCause := 11 }).map (·.cause) == some 11
#guard (plan? { nin with cpDataCongestion := some 600 }).map (fun p => (p.cause, p.t3448)) == some (22, some 600)
#guard (plan? { nin with restrictedArea := true, serviceType := .data }).map (·.cause) == some 28
#guard (plan? { nin with restrictedArea := true, serviceType := .highPriorityAccess, hpaRestricted := true }).map (·.cause) == some 28
#guard Reject.decide { nin with restrictedArea := true, serviceType := .highPriorityAccess } == some .continueAccept
#guard Reject.decide { nin with restrictedArea := true, serviceType := .emergencyServices } == some .continueAccept
#guard Reject.decide { nin with restrictedArea := true, serviceType := .elevatedSignalling } == some .continueAccept
-- F19: the other reasons stay in force for a service type the area restriction does not apply to
#guard (plan? { nin with restrictedArea := true, serviceType := .emergencyServices, serviceGap := true }).map (·.cause) == some 22
#guard (plan? { nin with restrictedArea := true, serviceType := .mobileTerminatedServices, nasCongestion := true, mobileOriginated := false }) == none
#guard (plan? { nin with restrictedArea := true, serviceType := .highPriorityAccess, nasCongestion := true }).map (·.cause) == some 22
#guard (plan? { nin with serviceGap := true, t3447Remaining := some 90 }).map (fun p => (p.cause, p.t3346)) == some (22, some 90)
#guard (plan? { nin with serviceGap := true }).map (fun p => (p.cause, p.t3346)) == some (22, none)
#guard (plan? { nin with ciotRedirection := true }).map (·.cause) == some 31
#guard (plan? { nin with locationNotAllowed := true }).map (·.cause) == some 78
#guard (plan? { nin with mintDisasterEnded := true, plmnForbiddenForUe := true, includeDisasterReturnWait := true }).map
  (fun p => (p.cause, p.disasterReturnWait)) == some (11, true)
#guard (plan? { nin with mintDisasterEnded := true }).map (·.cause) == some 13
#guard (plan? { nin with atcApplies := true }).map (fun p => (p.cause, p.atc, p.integrityProtected)) == some (15, true, true)
#guard (plan? { nin with nasCongestion := true, syncNeeded := true }).map (·.pduStatus) == some true
#guard (plan? { nin with nasCongestion := true, requestHadPduStatus := true }).map (·.pduStatus) == some true
#guard (plan? { nin with nasCongestion := true }).map (·.pduStatus) == some false
-- F20: the PDU session status IE lists the sessions active in the AMF for the access
#guard (plan? { nin with nasCongestion := true, syncNeeded := true, activeSessions := [1, 5] }).map (·.pduStatusSessions) == some [1, 5]
#guard (plan? { nin with nasCongestion := true, activeSessions := [1, 5] }).map (·.pduStatusSessions) == some []
#guard (plan? { nin with ciotRedirection := true, forbiddenRoaming := [[1, 2, 3, 4, 5, 6]] }).map (·.forbiddenRoaming) == some [[1, 2, 3, 4, 5, 6]]

/-! ## The AMF abnormal cases (clause 5.6.1.8) -/

open Amf in
def s0 : Amf.State := {}
def cA : Content := { serviceType := some .data, uplinkDataStatus := some [1] }
def cB : Content := { serviceType := some .data, uplinkDataStatus := some [1, 2] }

-- b) protocol error
#guard (Amf.step s0 (.protocolError .invalidMandatoryInformation)).2 == [.sendReject 96]
#guard (Amf.step s0 (.protocolError .informationElementNonExistent)).2 == [.sendReject 99]
#guard (Amf.step s0 (.protocolError .conditionalIeError)).2 == [.sendReject 100]
#guard (Amf.step s0 (.protocolError .protocolErrorUnspecified)).2 == [.sendReject 111]
#guard (Amf.step s0 (.protocolError .conditionalIeError)).1 == s0
-- c) a second request
def sA : Amf.State := (Amf.step s0 (.request cA)).1
#guard sA.ongoing == some cA
#guard (Amf.step s0 (.request cA)).2 == [.progress]
#guard (Amf.step sA (.request cA)).2 == [.ignore]
#guard (Amf.step sA (.request cA)).1 == sA
#guard (Amf.step sA (.request cB)).2 == [.abortPrevious, .progress]
#guard (Amf.step sA (.request cB)).1.ongoing == some cB
-- f) a mobile originating CONTROL PLANE SERVICE REQUEST after paging
def cMo : Content := { cp := true, cpServiceType := some .mobileOriginating }
#guard (Amf.step (Amf.step s0 .pagingInitiated).1 (.request cMo)).2 == [.treatAsPagingResponse]
#guard (Amf.step s0 (.request cMo)).2 == [.progress]
-- a) lower layer failure
#guard (Amf.step sA .lowerLayerFailure).1.mode == .idle
#guard (Amf.step sA .lowerLayerFailure).1.ongoing == none
#guard (Amf.step s0 .lowerLayerFailure).1 == s0
-- d), e) REGISTRATION REQUEST during the procedure
#guard (Amf.step sA (.registrationRequest .initial (some .akaAuthentication))).2 == [.action (.initiate .akaAuthentication)]
#guard (Amf.step sA (.registrationRequest .mobilityUpdating none)).2 == []
def sReg : Amf.State := (Amf.step sA (.registrationRequest .initial (some .akaAuthentication))).1
#guard (Amf.step sReg .commonProcedureSucceeded).2 ==
  [.abortProcedure, .delete5gmmContext, .indicateSmfContextDeleted, .progressRegistration .initial]
#guard (Amf.step sReg .commonProcedureSucceeded).1.ongoing == none
def sReg2 : Amf.State := (Amf.step sA (.registrationRequest .periodicUpdating (some .eapAuthentication))).1
#guard (Amf.step sReg2 .commonProcedureSucceeded).2 == [.abortProcedure, .progressRegistration .periodicUpdating]
#guard (Amf.step s0 (.registrationRequest .initial none)).2 == []
-- F24: the abort is the AMF's choice
#guard (Amf.step { sReg with abortOnRegistration := false } .commonProcedureSucceeded) == ({ sReg with abortOnRegistration := false }, [])
-- g) data that cannot be forwarded
#guard (Amf.step sA (.payloadIssue .noRoutingContext true)).2 == [.sendBackData]
#guard (Amf.step sA (.payloadIssue .forwardFailed false)).2 == []
#guard (Amf.step sA (.payloadIssue .noSmsf true)).2 == [.discardPayload]
#guard (Amf.step sA (.payloadIssue (.satelliteNotAllowed true) true)).2 == [.discardPayload]
#guard (Amf.step sA (.payloadIssue .lmfCannotForward true)).2 == [.discardPayload]
#guard (Amf.step sA (.payloadIssue .pruNoSubscription false)).2 == []
#guard (Amf.step sA (.payloadIssue (.serviceGap true true false false) true)).2 == [.discardPayload]
#guard (Amf.step sA (.payloadIssue (.serviceGap true true true false) true)).2 == []
#guard (Amf.step sA (.payloadIssue (.serviceGap true true false true) true)).2 == []
#guard (Amf.step sA (.payloadIssue (.serviceGap false true false false) true)).2 == []
-- h) CAG
#guard (Amf.step s0 (.cagRejection true 7)).2 == [.sendReject 76]
#guard (Amf.step s0 (.cagRejection false 76)).2 == [.sendReject 7]
#guard (Amf.step s0 (.cagRejection false 73)).2 == [.sendReject 73]
-- i) CIoT user data for an inactive PDU session
#guard (Amf.step s0 (.inactiveCiotData 5 [1, 5, 6])).2 == [.discardCiotData, .sendAcceptWithPduStatus [1, 6]]
-- a whole sequence
#guard (Amf.run s0 [.request cA, .request cA, .request cB, .lowerLayerFailure]).2 ==
  [.progress, .ignore, .abortPrevious, .progress]
#guard (Amf.run s0 [.request cA, .request cA, .request cB, .lowerLayerFailure]).1.mode == .idle

-- Single-registration mode: the EMM parameters are handled as for a rejected service request
-- (clause 5.6.1.5), not as for a rejected tracking area updating.
#guard (Reject.ofUpd (.emm (.tauRejected 22))) == .emmAsServiceRejected 22

end FiveGLean.TS24501.MM.Svc.AcceptTests
