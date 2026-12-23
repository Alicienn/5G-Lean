/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportProofs

/-!
# Executable tests of the NAS transport, 5GMM status and NSSAA models
-/

namespace FiveGLean.TS24501.MM.Transport.Tests

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2 FiveGLean.TS24501.IE.Common2
  FiveGLean.TS24501.MM.Transport

def psi5 : PduSessionIdentity2 := ⟨5⟩
def dnn1 : Dnn := ⟨[3, 0x61, 0x62, 0x63]⟩
def smMsg : Bytes := [0xC1, 0xFF]
/-- A 16 octet MAC of the security layer. -/
def mac16 : Bytes := List.replicate 16 0xAB
def tai1 : Bytes := [0, 0xF1, 0x10, 0, 0, 1]
def tai2 : Bytes := [0, 0xF1, 0x10, 0, 0, 2]
def dnnLadn : Dnn := ⟨[2, 0x6C, 0x64]⟩

/-- A 5GSM message for a new PDU session. -/
def initialReq : UlNasTransport :=
  { payloadType := .n1SmInformation, payload := plainContainer smMsg,
    info := { psi := some psi5, requestType := some .initialRequest, snssai := some (.sst 1), dnn := some dnn1 } }

def withRt (rt : RequestType) : UlNasTransport :=
  { initialReq with info := { initialReq.info with requestType := some rt } }

def cfg0 : AmfCfg := { backoff := fun _ => ⟨0x21⟩ }

def disp (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : Disp := (n1Handle cfg c m).disp

def replyCause (d : Disp) : Option UInt8 :=
  match d with
  | .reply r => r.cause.map (·.value)
  | _ => none

/-! ## UE: contents -/

def ueEnv : UeBuildEnv :=
  { ueSupportsNaps := true, amfSupportsNaps := true, supportsSnpnCredentials := true,
    snpnAccessMode := true, sorSnpnSiOptional := false, supportsLocalizedSnpn := false, supportsUhp := true }

#guard (ueEnv.build (.n1Sm smMsg initialReq.info)).map (fun (b : UlBuilt) => b.msg.info.naps) = some (some true)
#guard (({ ueEnv with amfSupportsNaps := false }).build (.n1Sm smMsg initialReq.info)).map (fun (b : UlBuilt) => b.msg.info.naps) = some none
#guard (ueEnv.build (.n1Sm smMsg initialReq.info)).map (fun (b : UlBuilt) => b.msg.payloadType) = some .n1SmInformation
#guard (ueEnv.build (.sor mac16)).bind (fun (b : UlBuilt) => b.sor) = some ⟨true, true, false⟩
#guard (({ ueEnv with snpnAccessMode := false }).build (.sor mac16)).bind (fun (b : UlBuilt) => b.sor) = some ⟨true, false, false⟩
#guard (({ ueEnv with snpnAccessMode := false, sorSnpnSiOptional := true }).build (.sor mac16)).bind (fun (b : UlBuilt) => b.sor)
  = some ⟨true, true, false⟩
#guard (ueEnv.build (.ueParamsUpdate mac16)).map (fun (b : UlBuilt) => b.uhp) = some (some true)
#guard (ueEnv.build (.lpp [1] (some [9]))).map (fun (b : UlBuilt) => b.msg.additionalInfo) = some (some [9])
#guard (ueEnv.build (.lcs [1] none true)).map (fun (b : UlBuilt) => b.msg.pru) = some (some true)
#guard (ueEnv.build (.ciot [7] psi5 (some .noFurtherTransmission) false)).map (fun (b : UlBuilt) => b.msg.payloadType) = some .ciotUserData
#guard (ueEnv.build (.ciot [7] psi5 none true)).isNone
#guard (ueEnv.build (.multiple [.sms [1], .uePolicy [2]])).map (fun (b : UlBuilt) => b.msg.payloadType) = some .multiplePayloads
#guard (ueEnv.build (.multiple [.sms [1], .multiple []])).isNone
#guard (initialReq.toView.opt.length = 11) && (initialReq.toView.imp.length = 3)
#guard UlNasTransport.ofEntry initialReq.toEntry = initialReq

/-! ## UE: abnormal cases -/

def m1 : UlNasTransport := initialReq
def eEmerg : UlNasTransport := withRt .initialEmergencyRequest

#guard ({} : UeTxEnv).gate m1 = .send
#guard ({ rrcSuspended := true } : UeTxEnv).gate m1 = .abort
#guard ({ barred := true } : UeTxEnv).gate m1 = .wait .barringAlleviated
#guard ({ barredAllExcept02 := true, accessCategory := 2 } : UeTxEnv).gate m1 = .send
#guard ({ barredAllExcept02 := true, accessCategory := 3 } : UeTxEnv).gate m1 = .wait .barringAlleviated
#guard ({ barred := true, smsOverNas := true, accessCategory := 6, registeredBothAccesses := true,
          non3gppAvailable := true } : UeTxEnv).gate m1 = .sendNon3gpp
#guard ({ t3447Running := true } : UeTxEnv).gate m1 = .wait .t3447Stopped
#guard ({ t3447Running := true } : UeTxEnv).gate eEmerg = .send
#guard ({ t3447Running := true, highPriority := true } : UeTxEnv).gate m1 = .send
#guard ({ t3447Running := true, pagingTriggered := true } : UeTxEnv).gate m1 = .send
#guard ({ t3346Running := true } : UeTxEnv).gate m1 = .wait .t3346Expired
#guard ({ t3346Running := true } : UeTxEnv).gate eEmerg = .send
#guard ({ t3346Running := true, psDataOffChange := true } : UeTxEnv).gate
  { m1 with info := { m1.info with requestType := none } } = .send
#guard ({ regUpdatePendingNewSlicing := true, emergencyPduSessionExists := true } : UeTxEnv).gate m1
  = .wait .afterRegistrationUpdate
#guard txFailure true false false false = .abortAndRegister
#guard txFailure true true true false = .abort
#guard txFailure true true false false = .implementationDefined
#guard txFailure false false false false = .implementationDefined
#guard nasMac 37 = { lsb5 := 5, newCount := 38 }

/-! ## AMF: N1 SM information -/

def ctxExisting : AmfCtx := { hasCtxPsi := true }

#guard (disp cfg0 {} initialReq) matches .forward { target := .smf, .. }
#guard (n1Handle cfg0 {} initialReq).pre = [.storeRoutingContext false]
#guard (n1Handle cfg0 ctxExisting initialReq).pre = [.localReleaseOfPduSession, .storeRoutingContext false]
#guard (disp cfg0 { smfSelectionOk := false } initialReq) matches .reply _
#guard replyCause (disp cfg0 { smfSelectionOk := false } initialReq) = some 90
#guard (n1Handle cfg0 { supportsSliceReplacement := true, snssaiToBeReplaced := true } initialReq).pre
  = [.genericUeConfigurationUpdate, .storeRoutingContext false]
-- congestion control
#guard replyCause (disp cfg0 { dnnCongestion := true } initialReq) = some 22
#guard replyCause (disp cfg0 { snssaiDnnCongestion := true } initialReq) = some 67
#guard replyCause (disp cfg0 { snssaiCongestion := true } initialReq) = some 69
#guard (disp cfg0 { dnnCongestion := true, highPriority := true } initialReq) matches .forward _
#guard (disp cfg0 { dnnCongestion := true } eEmerg) matches .forward _
#guard (disp cfg0 { dnnCongestion := true, hasCtxPsi := true } (withRt .modificationRequest)) matches .reply _
#guard (disp cfg0 { dnnCongestion := true, hasCtxPsi := true, ctxEmergency := true } (withRt .modificationRequest))
  matches .forward _
#guard (match disp cfg0 { dnnCongestion := true } initialReq with
        | .reply d => d.backoff = some ⟨0x21⟩ && d.payload == initialReq.payload && d.psi == some psi5
        | _ => false)
-- T3447
#guard replyCause (disp cfg0 { t3447Running := true } initialReq) = some 22
#guard (disp cfg0 { t3447Running := true, triggeredByPaging := true } initialReq) matches .forward _
#guard (disp { cfg0 with includeT3447Backoff := false }
  { t3447Running := true } initialReq) matches .reply { backoff := none, .. }
-- maximum number of PDU sessions
#guard replyCause (disp cfg0 { maxPduSessionsReached := true } initialReq) = some 65
#guard (disp cfg0 { maxPduSessionsReached := true, hasCtxPsi := true } (withRt .modificationRequest)) matches .forward _
-- CIoT user plane limit
def ciotCtx : AmfCtx := { nbN1 := true, prefersUpCiot := true, networkAcceptedUpCiot := true, upSessionsAtMax := true }
#guard replyCause (disp cfg0 ciotCtx initialReq) = some 92
#guard replyCause (disp cfg0 ciotCtx (withRt .existingPduSession)) = some 92
#guard (match (n1Handle { cfg0 with ciotProceedWithCp := true } ciotCtx initialReq).disp with
        | .forward { smf := some s, .. } => s.cpCiot
        | _ => false)
-- slice and UAS
#guard replyCause (disp cfg0 { snssaiSubjectToNsAoS := true, ueInNsAoS := false } initialReq) = some 69
#guard (disp cfg0 { snssaiSubjectToNsAoS := true, ueInNsAoS := false, supportsSliceLocationValidity := true }
  initialReq) matches .forward _
#guard replyCause (disp cfg0 { nssaaOngoing := true, nssaaRejectByLocalPolicy := true } initialReq) = some 90
#guard replyCause (disp cfg0 { dnnOrSnssaiForUas := true, uasNotAllowed := true } initialReq) = some 79
-- service area, satellite
#guard replyCause (disp cfg0 { inRestrictedArea := true } initialReq) = some 28
#guard (disp cfg0 { inRestrictedArea := true, highPriority := true } initialReq) matches .forward _
#guard replyCause (disp cfg0 { satelliteNotAllowed := true } initialReq) = some 78
#guard (disp { cfg0 with replyOnSatellite := false } { satelliteNotAllowed := true } initialReq) matches .forward _
-- S-NSSAI not allowed, MA PDU, LADN
#guard replyCause (disp cfg0 { snssaiAllowedByNetwork := false } initialReq) = some 90
#guard replyCause (disp cfg0 { snssaiAllowedByNetwork := false, maxUesForSliceReached := true } initialReq) = some 69
#guard replyCause (disp cfg0 { ladn := [(dnn1, [tai1])] } (withRt .maPduRequest)) = some 90
-- "MA PDU request": the SMF of the subscription context if any, else SMF selection
#guard (n1Handle cfg0 { smfSelectionOk := false } (withRt .maPduRequest)).disp matches .forward _
#guard replyCause (disp cfg0 { subscriptionSmfId := false, smfSelectionOk := false }
  (withRt .maPduRequest)) = some 90
#guard (match (n1Handle cfg0 { ladn := [(dnn1, [tai1])], ueTai := some tai1 }
    { initialReq with info := { initialReq.info with maInfo := some .networkUpgradeAllowed } }).disp with
    | .forward { smf := some s, .. } => s.info.maInfo.isNone && s.ladnPresence == some true
    | _ => false)
#guard (match (n1Handle cfg0 {}
    { initialReq with info := { initialReq.info with maInfo := some .networkUpgradeAllowed } }).disp with
    | .forward { smf := some s, .. } => s.info.maInfo.isSome
    | _ => false)
-- existing contexts and request types
#guard (disp cfg0 ctxExisting (withRt .modificationRequest)) matches .forward _
-- "initial request" on an existing context: local release, then as without context
#guard (n1Handle cfg0 { ctxExisting with supportsSliceReplacement := true, snssaiToBeReplaced := true }
  initialReq).pre.take 2 = [.localReleaseOfPduSession, .genericUeConfigurationUpdate]
#guard (disp cfg0 ctxExisting (withRt .existingPduSession)) matches .forward _
#guard (disp cfg0 { ctxExisting with snssaiAllowedForTarget := false } (withRt .existingPduSession)) matches .reply _
#guard (disp cfg0 ctxExisting (withRt .existingEmergencyPduSession)) matches .reply _
#guard (disp cfg0 { ctxExisting with ctxEmergency := true } (withRt .existingEmergencyPduSession)) matches .forward _
#guard (disp cfg0 {} (withRt .existingPduSession)) matches .forward _
#guard (disp cfg0 { subscriptionSmfId := false } (withRt .existingPduSession)) matches .reply _
#guard (disp { cfg0 with replyOnNoSubscriptionSmf := false } { subscriptionSmfId := false }
  (withRt .existingPduSession)) = .abort
#guard (n1Handle cfg0 {} eEmerg).pre = [.storeRoutingContext true]
#guard (match (n1Handle { cfg0 with emergencyDnn := some dnn1, emergencySnssai := none } {} eEmerg).disp with
        | .forward { smf := some s, .. } => s.info.snssai.isNone && s.info.dnn == some dnn1
        | _ => false)
#guard replyCause (disp cfg0 { emergencySmfId := false } (withRt .existingEmergencyPduSession)) = some 90
#guard (disp cfg0 {} { initialReq with info := { initialReq.info with requestType := none } }) matches .reply _
#guard (match (n1Handle cfg0 { hasCtxPsi := true, dnnCongestion := true }
    { initialReq with info := { initialReq.info with requestType := none } }).disp with
    | .forward { smf := some s, .. } => s.exemption == some .dnn
    | _ => false)
#guard (match (n1Handle cfg0 { hasCtxPsi := true, dnnCongestion := true, highPriority := true }
    { initialReq with info := { initialReq.info with requestType := none } }).disp with
    | .forward { smf := some s, .. } => s.exemption.isNone
    | _ => false)
-- forward failure
#guard (disp cfg0 { smfForwardFails := true } initialReq) matches .reply _
#guard (disp { cfg0 with replyOnForwardFailure := false } { smfForwardFails := true } initialReq) = .abort
-- old PDU session ID
def withOld : UlNasTransport := { initialReq with info := { initialReq.info with oldPsi := some ⟨4⟩ } }
#guard (n1Handle cfg0 { hasCtxOld := true, realloc := .reuse } withOld).pre = [.storeRoutingContext false]
#guard (match (n1Handle cfg0 { hasCtxOld := true, realloc := .reuse } withOld).disp with
        | .forward { smf := some s, .. } => s.info.oldPsi == some ⟨4⟩
        | _ => false)
#guard (disp cfg0 { hasCtxOld := true, realloc := .reallocate, smfSelectionOk := false } withOld) matches .reply _
#guard (disp cfg0 { smfSelectionOk := false } withOld) matches .reply _

/-! ## AMF: other payloads -/

def mk (t : PayloadType) (ai : Option Bytes := none) : UlNasTransport :=
  { payloadType := t, payload := plainContainer [1, 2], additionalInfo := ai }

def tgt (o : AmfOut) : Option Target :=
  match o.disp with
  | .forward f => some f.target
  | _ => none

def h1 (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  match amfHandle cfg0 c m with
  | o :: _ => o
  | [] => { disp := .abort }

#guard tgt (h1 {} (mk .sms)) = some .smsf
#guard (h1 {} (mk .sms)).disp = (h1 {} (mk .sms)).disp
#guard (h1 { smsfAddress := false } (mk .sms)).disp = .abort
#guard (h1 { smsfForwardOk := false } (mk .sms)).disp = .abort
#guard (h1 { t3447Running := true } (mk .sms)).disp = .abort
#guard (h1 { t3447Running := true, supportsServiceGapControl := true } (mk .sms)).disp = .abort
#guard tgt (h1 { t3447Running := true, highPriority := true } (mk .sms)) = some .smsf
#guard (h1 { satelliteNotAllowed := true } (mk .sms)).disp = .abort
#guard tgt (h1 {} (mk .lpp (some [1]))) = some .lmf
#guard (h1 {} (mk .lpp)).disp = .abort
#guard (h1 { lmfForwardOk := false } (mk .slpp (some [1]))).disp = .abort
#guard tgt (h1 {} (mk .sorTransparent)) = some .udm
#guard tgt (h1 {} (mk .ueParametersUpdate)) = some .udm
#guard tgt (h1 {} (mk .uePolicy)) = some .pcf
#guard (h1 { pcfAddress := false } (mk .uePolicy)).disp = .abort
#guard (h1 { satelliteNotAllowed := true } (mk .sorTransparent)).disp = .abort
#guard tgt (h1 {} (mk .locationServices)) = some .locationApp
#guard tgt (h1 {} (mk .locationServices (some [3]))) = some .lmf
#guard (h1 { lmfForwardOk := false } (mk .locationServices (some [3]))).disp = .abort
#guard (h1 { validPruSubscription := false } { mk .locationServices with pru := some true }).disp = .abort
#guard (match (h1 { validPruSubscription := true } { mk .locationServices (some [3]) with pru := some true }).disp with
        | .forward f => f.selectedLmf
        | _ => false)
#guard tgt (h1 {} (mk .uppCmi)) = some .locationApp
#guard tgt (h1 {} (mk .uppCmi (some [3]))) = some .lmf
#guard (h1 { t3447Running := true } (mk .uppCmi)).disp = .abort
#guard tgt (h1 { serviceLevelDeviceIdPresent := true, serviceLevelDeviceIdIsCaa := true } (mk .serviceLevelAa)) = some .uasNf
#guard tgt (h1 { caaUavIdInContext := true } (mk .serviceLevelAa)) = some .uasNf
#guard (h1 {} (mk .serviceLevelAa)).disp = .abort
#guard (h1 {} (mk .eventNotification)).disp = .abort
-- CIoT user data
def ciotMsg (r : Option Ddx) : UlNasTransport :=
  { mk .ciotUserData with info := { psi := some psi5 }, releaseAssistance := r }
#guard tgt (h1 { hasCtxPsi := true } (ciotMsg none)) = some .smf
#guard (h1 { hasCtxPsi := true } (ciotMsg (some .noFurtherTransmission))).pre = [.releaseN1Now]
#guard (h1 { hasCtxPsi := true, downlinkPending := true } (ciotMsg (some .noFurtherTransmission))).pre = []
#guard (h1 { hasCtxPsi := true } (ciotMsg (some .singleDownlink))).pre = [.releaseN1AtNextDownlink]
#guard replyCause (h1 {} (ciotMsg none)).disp = some 90
#guard (h1 { hasCtxPsi := true, t3447Running := true } (ciotMsg none)).disp matches .reply { cause := some ⟨22⟩, backoff := some _, .. }
#guard replyCause (h1 { hasCtxPsi := true, t3447Running := true, supportsServiceGapControl := true } (ciotMsg none)).disp = some 90
#guard (h1 { hasCtxPsi := false } (ciotMsg none)).disp matches .reply _
#guard (h1 { hasCtxPsi := false } (ciotMsg none)).disp = (h1 { hasCtxPsi := false } (ciotMsg none)).disp
#guard (match (amfHandle { cfg0 with replyCiotOnRoutingFailure := false } {} (ciotMsg none)) with
        | [o] => o.disp == .abort
        | _ => false)
-- multiple payloads
def multi : UlNasTransport :=
  { payloadType := .multiplePayloads,
    payload := .multiple [(mk .sms).toEntry, initialReq.toEntry, (mk .uePolicy).toEntry] }
#guard (amfHandle cfg0 {} multi).map tgt = [some .smsf, some .smf, some .pcf]
#guard (amfHandle cfg0 { smsfAddress := false } multi).map tgt = [none, some .smf, some .pcf]
#guard (amfHandle cfg0 {} { multi with payload := plainContainer [] }).length = 1

/-! ## UE: payload containers of the acknowledgements, mandatory IEs -/

#guard (ueEnv.build (.sor mac16)).map (fun (b : UlBuilt) => b.msg.payload.encode.length) = some 17
#guard (ueEnv.build (.sor mac16)).map (fun (b : UlBuilt) => b.msg.payload.encode.head?) = some (some 7)
#guard (ueEnv.build (.sor mac16)).map (fun (b : UlBuilt) => b.msg.payload.encode.tail) = some mac16
#guard (ueEnv.build (.sor [1])).isNone
#guard (ueEnv.build (.ueParamsUpdate mac16)).map (fun (b : UlBuilt) => b.msg.payload.encode) = some (3 :: mac16)
#guard (({ ueEnv with supportsUhp := false }).build (.ueParamsUpdate mac16)).map
  (fun (b : UlBuilt) => b.msg.payload.encode) = some (1 :: mac16)
#guard (ueEnv.build (.ueParamsUpdate [1])).isNone
#guard (ueEnv.build (.multiple [.sor mac16])).map (fun (b : UlBuilt) => b.msg.payload.encode.length) ≠ some 0
#guard (ueEnv.build (.n1Sm smMsg { initialReq.info with psi := none })).isNone
#guard (ueEnv.build (.n1Sm smMsg { initialReq.info with alternativeSnssai := some (.sst 2), snssai := none })).isNone
#guard (ueEnv.build (.n1Sm smMsg { initialReq.info with alternativeSnssai := some (.sst 2) })).isSome

/-! ## AMF: S-NSSAI selection, DNN determination, LADN presence -/

def sn1 : SNssai := .sst 1
def sn2 : SNssai := .sst 2
def sn3 : SNssai := .sst 3
def dnnDef : Dnn := ⟨[1, 0x64]⟩
def dnnLocal : Dnn := ⟨[1, 0x6C]⟩
def noSel : UlNasTransport :=
  { initialReq with info := { initialReq.info with snssai := none, dnn := none } }
def selOf (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (mode : SelMode := .fresh) : Selection := select cfg c m mode
def fwdInfo (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : Option SmfFwd :=
  match (n1Handle cfg c m).disp with
  | .forward { smf := some s, .. } => some s
  | _ => none
def cfgLast : AmfCfg := { cfg0 with operatorPick := fun l => l.getLast? }

-- the UE sent an S-NSSAI and a DNN: they are used
#guard (selOf cfg0 { allowedNssai := [sn2] } initialReq).snssai = some (.sst 1)
#guard (selOf cfg0 { allowedNssai := [sn2] } initialReq).dnn = some dnn1
-- one S-NSSAI in the allowed NSSAI
#guard (selOf cfg0 { allowedNssai := [sn2] } noSel).snssai = some sn2
-- a UE with a NS-AoS: the S-NSSAI only when the UE is inside the NS-AoS
#guard (selOf cfg0 { allowedNssai := [sn2], nsAoSProvided := true } noSel).snssai = none
#guard (selOf cfg0 { allowedNssai := [sn2], nsAoSProvided := true, insideNsAoS := [sn2] } noSel).snssai = some sn2
-- two or more S-NSSAIs: the only default S-NSSAI in the allowed NSSAI
#guard (selOf cfg0 { allowedNssai := [sn1, sn2], subscribedDefaultSnssais := [sn2, sn3] } noSel).snssai = some sn2
-- two or more default S-NSSAIs in the allowed NSSAI: the choice of the operator policy
#guard (selOf cfg0 { allowedNssai := [sn1, sn2], subscribedDefaultSnssais := [sn1, sn2] } noSel).snssai = some sn1
#guard (selOf cfgLast { allowedNssai := [sn1, sn2], subscribedDefaultSnssais := [sn1, sn2] } noSel).snssai = some sn2
-- a policy that picks a value outside of the list is not followed
#guard (selOf { cfg0 with operatorPick := fun _ => some sn3 }
  { allowedNssai := [sn1, sn2], subscribedDefaultSnssais := [sn1, sn2] } noSel).snssai = some sn1
-- partially allowed NSSAI and allowed NSSAI: operator policy decides the source
def pctx : AmfCtx :=
  { allowedNssai := [sn1], partiallyAllowedNssai := [sn2, sn3], partialAllowedInCurrentTai := [sn3] }
#guard (selOf cfg0 pctx noSel).snssai = some sn1
#guard (selOf { cfg0 with preferPartiallyAllowed := true } pctx noSel).snssai = some sn3
#guard (selOf { cfg0 with preferPartiallyAllowed := true } { pctx with partialAllowedInCurrentTai := [] } noSel).snssai = none
#guard (selOf cfg0 { pctx with nsAoSProvided := true } noSel).snssai = none
-- reallocation and the old PDU session ID ignore the partially allowed NSSAI
#guard (selOf cfg0 pctx noSel .reallocate).snssai = some sn1
-- DNN determination
#guard (selOf cfg0 { allowedNssai := [sn2], subscribedDefaultDnn := [(sn2, dnnDef)], localDnn := some dnnLocal } noSel).dnn = some dnnDef
#guard (selOf cfg0 { allowedNssai := [sn2], subscribedDefaultDnn := [(sn1, dnnDef)], localDnn := some dnnLocal } noSel).dnn = some dnnLocal
#guard (selOf cfg0 { allowedNssai := [sn2] } noSel).dnn = none
#guard (selOf cfg0 { allowedNssai := [sn2], subscribedDefaultDnn := [(sn2, dnnDef)] } noSel .reallocate).dnn = none
#guard (selOf cfg0 { allowedNssai := [sn2], subscribedDefaultDnn := [(sn2, dnnDef)] } noSel .oldCtx).dnn = some dnnDef
-- the DNN selected by the network is only given when it differs
#guard (selOf cfg0 { networkDnn := some dnnDef } initialReq).networkDnn = some dnnDef
#guard (selOf cfg0 { networkDnn := some dnn1 } initialReq).networkDnn = none
-- what is forwarded to the SMF
#guard (fwdInfo cfg0 { allowedNssai := [sn2], subscribedDefaultDnn := [(sn2, dnnDef)] } noSel).map
  (fun s => (s.info.snssai, s.info.dnn)) = some (some sn2, some dnnDef)
#guard (fwdInfo cfg0 { networkDnn := some dnnDef } initialReq).map (·.networkDnn) = some (some dnnDef)
-- onboarding
def onbCtx : AmfCtx := { registeredOnboarding := true, allowedNssai := [sn2] }
def onbCfg (o : OnboardingCfg) : AmfCfg := { cfg0 with onboardingData := o }
#guard (selOf (onbCfg { snssai := some sn3 }) onbCtx noSel).snssai = some sn3
#guard (selOf (onbCfg { dnn := some dnnLocal }) onbCtx noSel).dnn = some dnnLocal
#guard (selOf (onbCfg { dnn := some dnnLocal }) onbCtx noSel).snssai = some sn2
#guard (selOf (onbCfg { smfConfigured := true }) onbCtx noSel).configuredSmf
#guard !(selOf (onbCfg { snssai := some sn3, smfConfigured := true }) onbCtx noSel).configuredSmf
#guard (selOf (onbCfg { snssai := some sn3, smfConfigured := true }) onbCtx noSel).snssai = some sn3
#guard (selOf (onbCfg { snssai := some sn3, smfConfigured := true, useSnssaiDnn := false }) onbCtx noSel).configuredSmf
#guard !(selOf (onbCfg {}) onbCtx noSel).configuredSmf
#guard (selOf (onbCfg {}) onbCtx initialReq).snssai = some (.sst 1)
#guard (fwdInfo (onbCfg { smfConfigured := true }) onbCtx noSel).map (fun s => (s.onboarding, s.onboardingSmf))
  = some (true, true)
-- LADN presence: determined from the DNN, the LADN service area and the location of the UE
def ladnCtx : AmfCtx := { ladn := [(dnn1, [tai1])] }
#guard ladnCtx.ladnPresence (some dnn1) = some false
#guard { ladnCtx with ueTai := some tai1 }.ladnPresence (some dnn1) = some true
#guard { ladnCtx with ueTai := some tai2 }.ladnPresence (some dnn1) = some false
#guard { ladnCtx with ueTai := some tai1 }.ladnPresence (some dnnDef) = none
#guard { ladnCtx with ueTai := some tai1 }.ladnPresence none = none
#guard (fwdInfo cfg0 { ladnCtx with ueTai := some tai1 } initialReq).map (·.ladnPresence) = some (some true)
#guard (fwdInfo cfg0 { ladnCtx with ueTai := some tai2 } initialReq).map (·.ladnPresence) = some (some false)
#guard (fwdInfo cfg0 { ladnCtx with ueTai := some tai1 } { initialReq with info := { initialReq.info with dnn := some dnnDef } }).map
  (·.ladnPresence) = some none
-- a LADN DNN determined by the AMF (not sent by the UE)
def ladnDefCtx : AmfCtx := { ladn := [(dnnDef, [tai1])], ueTai := some tai1, allowedNssai := [sn2], subscribedDefaultDnn := [(sn2, dnnDef)] }
#guard (fwdInfo cfg0 ladnDefCtx noSel).map (·.ladnPresence) = some (some true)
-- modification request: the DNN of the PDU session decides the MA PDU session information
def modInfo : PduSessionInfo := { initialReq.info with requestType := some .modificationRequest, dnn := none, maInfo := some .networkUpgradeAllowed }
#guard (match (n1Handle cfg0 { hasCtxPsi := true, ladn := [(dnn1, [tai1])], ctxDnn := some dnn1 }
    { initialReq with info := modInfo }).disp with
    | .forward { smf := some s, .. } => s.info.maInfo.isNone
    | _ => false)

/-! ## AMF: replies (cause #91, back-off timers, service gap control, preliminary actions) -/

-- cause #91 when the DNN is not supported in the slice or not subscribed, else #90
#guard replyCause (disp cfg0 { smfSelectionOk := false, dnnNotSupportedInSlice := true } initialReq) = some 91
#guard replyCause (disp cfg0 { smfSelectionOk := false, dnnNotSubscribed := true } initialReq) = some 91
#guard replyCause (disp cfg0 { smfSelectionOk := false } initialReq) = some 90
#guard (disp { cfg0 with backoffOnCause91 := some ⟨0x22⟩ } { smfSelectionOk := false, dnnNotSupportedInSlice := true } initialReq)
  matches .reply { backoff := some ⟨0x22⟩, .. }
#guard (disp { cfg0 with backoffOnCause91 := some ⟨0x22⟩ } { smfSelectionOk := false, dnnNotSubscribed := true } initialReq)
  matches .reply { backoff := none, .. }
-- case h4: the Back-off timer value IE is included
#guard (disp { cfg0 with backoffMaxUes := ⟨0x2A⟩ } { snssaiAllowedByNetwork := false, maxUesForSliceReached := true } initialReq)
  matches .reply { cause := some ⟨69⟩, backoff := some ⟨0x2A⟩, .. }
-- T3447 running and a UE that supports service gap control: not forwarded
def sgc : AmfCtx := { t3447Running := true, supportsServiceGapControl := true }
#guard replyCause (disp cfg0 sgc initialReq) = some 90
#guard replyCause (disp cfg0 sgc (withRt .existingPduSession)) = some 90
#guard replyCause (disp cfg0 { sgc with hasCtxPsi := true } (withRt .modificationRequest)) = some 90
#guard (disp cfg0 { sgc with hasCtxPsi := true, ctxEmergency := true } (withRt .modificationRequest)) matches .forward _
#guard replyCause (disp { cfg0 with serviceGapAsCongestion := true } sgc initialReq) = some 22
#guard (disp cfg0 { sgc with triggeredByPaging := true } initialReq) matches .forward _
#guard (disp cfg0 { sgc with highPriority := true } initialReq) matches .forward _
#guard (disp cfg0 sgc eEmerg) matches .forward _
-- the back-off timer of the T3447 reply is the remaining time of T3447
#guard timer3OfSeconds 90 = ⟨4 * 32 + 3⟩
#guard timer3OfSeconds 60 = ⟨3 * 32 + 30⟩
#guard timer3OfSeconds 600 = ⟨4 * 32 + 20⟩
#guard timer3Seconds (timer3OfSeconds 90) = some 90
#guard (timer3Seconds (timer3OfSeconds 91)).any (91 ≤ ·)
#guard (List.range 20000).all fun s => (timer3Seconds (timer3OfSeconds s)).any (s ≤ ·)
#guard (disp cfg0 { t3447Running := true, t3447RemainingSeconds := 90 } initialReq)
  matches .reply { backoff := some ⟨131⟩, .. }
#guard (h1 { hasCtxPsi := true, t3447Running := true, t3447RemainingSeconds := 600 } (ciotMsg none)).disp
  matches .reply { cause := some ⟨22⟩, backoff := some ⟨148⟩, .. }
-- the preliminary actions are performed when the SMF selection fails
#guard (n1Handle cfg0 { smfSelectionOk := false, hasCtxPsi := true } initialReq).pre = [.localReleaseOfPduSession]
#guard (n1Handle cfg0 { smfSelectionOk := false, supportsSliceReplacement := true, snssaiToBeReplaced := true } initialReq).pre
  = [.genericUeConfigurationUpdate]
#guard (n1Handle cfg0 { smfSelectionOk := false, hasCtxPsi := true } initialReq).disp matches .reply _

/-! ## 5GMM status and NSSAA -/

open FiveGLean.TS24501.MM.Status FiveGLean.TS24501.MM.Nssaa

#guard (onStatus (5 : Nat) ⟨96⟩).1 = 5
#guard (onStatus (5 : Nat) ⟨96⟩).2.1 = []
#guard authenticatorRetransmissionTimer = none

def ncfg : Nssaa.AmfCfg := { snssai := .sst 1, t3575 := 6 }
def nm := Nssaa.amf ncfg
def step (s : Nssaa.AmfState) (e : TEvent Nssaa.AmfIn Nssaa.Timer) := (nm.handle ⟨Timers.empty, 0⟩ s e)

#guard (step {} (.input (.start [1]))).2.2 = [.command (.sst 1) [1]]
#guard (step {} (.input (.start [1]))).1.pending = some ([1], 0)
#guard (step { pending := some ([1], 0) } (.expiry .t3575)).1.pending = some ([1], 1)
#guard (step { pending := some ([1], 3) } (.expiry .t3575)).2.2 = [.command (.sst 1) [1]]
#guard (step { pending := some ([1], 4) } (.expiry .t3575)).2.2 = [.abortedAsFailure (.sst 1)]
#guard (step { pending := some ([1], 4) } (.expiry .t3575)).1.result = some false
#guard (step { pending := some ([1], 0) } (.input (.complete [2]))).2.1 = [.stop .t3575]
#guard (step { pending := some ([1], 0) } (.input (.complete [2]))).2.2 = [.eapResponse (.sst 1) [2] true]
#guard (step { pending := some ([1], 0) } (.input (.eapResult [3] true))).1.result = some true
#guard (step { pending := some ([1], 0) } (.input (.eapResult [3] true))).2.2 = [.result (.sst 1) [3]]
#guard (step { result := some true } (.input .ueDeregistered)).1.result = none
#guard (step { pending := some ([1], 2) } (.input (.intraHandoverDone true))).2.2 = [.command (.sst 1) [1]]
#guard (step { pending := some ([1], 2) } (.input (.intraHandoverDone false))).2.2 = []
#guard (step { pending := some ([1], 2) } (.input (.handoverFailure true))).2.2 = [.command (.sst 1) [1]]
#guard (step { pending := some ([1], 2) } (.input (.deregistrationRequest true))).2.2 = [.abortAndProgress .deregistration]
#guard (step { pending := some ([1], 2) } (.input (.deregistrationRequest false))).2.2 = [.progressBoth .deregistration]
#guard (step { pending := some ([1], 2) } (.input (.serviceRequest true))).2.2 = [.abortAndProgress .serviceRequest]
#guard (step { pending := some ([1], 2) } (.input (.serviceRequest false))).2.2 = [.progressBoth .serviceRequest]
#guard (step { pending := some ([1], 2) } (.input (.registrationRequest .unavailabilityWithoutStart))).2.2
  = [.abortAndProgress .registration]
#guard (step { pending := some ([1], 2) } (.input (.registrationRequest .releaseRequest))).2.2
  = [.abortAndProgress .registration]
#guard (step { pending := some ([1], 2) } (.input (.registrationRequest .plain))).2.2 = [.progressBoth .registration]
#guard (step { pending := some ([1], 2) } (.input (.registrationRequest .unavailabilityWithStart))).2.2
  = [.progressBoth .registration]
#guard (step {} (.input (.deregistrationRequest true))).2.2 = []

#guard ueOnCommand .none (.sst 1) [1] = [.stopT3346, .passToUpper (.sst 1) [1]]
#guard ueOnCompleteFailure true false = [.abortAndRegister true]
#guard ueOnCompleteFailure false false = [.abortAndRegister false]
#guard ueOnCommand (.deregistration true) (.sst 1) [1] = [.stopT3346, .ignoreAndProceed]
#guard ueOnCommand (.deregistration false) (.sst 1) [1] = [.stopT3346, .passToUpper (.sst 1) [1], .proceedBoth]
#guard ueOnCommand (.serviceRequest true) (.sst 1) [1] = [.stopT3346, .ignoreAndProceed]
#guard ueOnCommand (.serviceRequest false) (.sst 1) [1] = [.stopT3346, .passToUpper (.sst 1) [1], .proceedBoth]
#guard ueOnCommand (.registration .unavailabilityWithoutStart) (.sst 1) [1] = [.stopT3346, .ignoreAndProceed]
#guard ueOnCommand (.registration .plain) (.sst 1) [1] = [.stopT3346, .passToUpper (.sst 1) [1], .proceedBoth]
#guard ueOnCommand (.registration .unavailabilityWithStart) (.sst 1) [1]
  = [.stopT3346, .passToUpper (.sst 1) [1], .proceedBoth]
#guard ueOnCompleteFailure true true = [.rerunOngoingByImplementation]
#guard ueComplete (.sst 1) [2] = .sendComplete (.sst 1) [2]
#guard ueOnCommand (.registration .unavailabilityWithStartAndRelease) (.sst 1) [1]
  = [.stopT3346, .passToUpper (.sst 1) [1], .proceedBoth]
-- the dereg collision with the "may" re-initiation yields the reinitiate output
#guard (nm.handle ⟨Timers.empty, 0⟩ { pending := some ([1], 2) } (.input (.deregistrationRequest true))).2.2
  = [.abortAndProgress .deregistration]
def ncfgR : Nssaa.AmfCfg := { snssai := .sst 1, t3575 := 6, reinitiateAfterFailure := true }
#guard ((Nssaa.amf ncfgR).handle ⟨Timers.empty, 0⟩ { pending := some ([1], 2) } (.input (.deregistrationRequest true))).2.2
  = [.abortAndProgress .deregistration, .reinitiate (.sst 1)]
-- the retained result survives a new start (clause 5.4.7.3.1)
#guard (step { result := some true } (.input (.start [1]))).1.result = some true
-- release + start of unavailability: parameter
#guard (step { pending := some ([1], 2) } (.input (.registrationRequest .unavailabilityWithStartAndRelease))).2.2
  = [.abortAndProgress .registration]
#guard ((Nssaa.amf { ncfg with startAndReleaseAborts := false }).handle ⟨Timers.empty, 0⟩ { pending := some ([1], 2) } (.input (.registrationRequest .unavailabilityWithStartAndRelease))).2.2
  = [.progressBoth .registration]
#guard ueOnResult (.sst 1) [4] = .passToUpper (.sst 1) [4]

end FiveGLean.TS24501.MM.Transport.Tests
