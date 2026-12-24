/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnProofs

/-!
# Tests for the unaccepted PDU session establishment (clauses 6.4.1.4 to 6.4.1.7)
-/

namespace FiveGLean.TS24501.SM.EstAbn.Tests

open FiveGLean.Core FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.SM

/-! ## SMF side -/

def c6 : ReqCtx := { reqType := some .ipv6, supported := [.ipv4] }

#guard (mandated c6).map Cause5GSM.num = [50]
#guard (mandated { c6 with supported := [] }).map Cause5GSM.num = [28]
#guard (mandated ({ reqType := some .ipv4, supported := [.ipv6] } : ReqCtx)).map Cause5GSM.num = [51]
#guard (mandated ({ reqType := some .unstructured, supported := [.ipv4] } : ReqCtx)).map
  Cause5GSM.num = [28]
#guard (mandated ({ reqType := some .unstructured, isMa := true, supported := [.unstructured], smfSupportsUnstructuredMa := false } : ReqCtx)).map Cause5GSM.num = [28, 33].take 1
-- A multi-access request needs the type in the subscription too, not only in the SMF.
def maUnstructured : ReqCtx :=
  { reqType := some .unstructured, isMa := true, supported := [.ipv4],
    smfSupportsUnstructuredMa := true }
#guard (mandated maUnstructured).map Cause5GSM.num = [28]
#guard (mandated ({ isMa := true, maAllowed := false } : ReqCtx)).map Cause5GSM.num = [33]
#guard (mandated ({ ssc := some .mode3, sscAllowed := [.mode1] } : ReqCtx)).map Cause5GSM.num = [68]
#guard (mandated ({ c2 := true, hasCaaId := true, hasAaPayload := false } : ReqCtx)).map
  Cause5GSM.num = [86]
#guard (mandated ({ ladn := true, insideLadnArea := false } : ReqCtx)).map Cause5GSM.num = [46]
#guard (mandated ({ upfResourcesUnavailable := true } : ReqCtx)).map Cause5GSM.num = [26]
#guard (mandated ({ dnAuthFailure := .pduAa [4] } : ReqCtx)).map Cause5GSM.num = [29]
#guard (mandated ({} : ReqCtx)) = []
#guard (reject Policy.first ({} : ReqCtx) {}) = none

-- #29 after a failed PDU session authentication carries the EAP failure.
#guard ((reject Policy.first ({ dnAuthFailure := .pduAa [4] } : ReqCtx) {}).map (·.eapFailure)) =
  some (some [4])
#guard ((reject Policy.first ({ dnAuthFailure := .serviceAa [7] } : ReqCtx) {}).map
  (·.serviceAaResponse)) = some (some [7])
-- #68 carries the allowed SSC modes.
#guard ((reject Policy.first ({ ssc := some .mode3, sscAllowed := [.mode1, .mode2] } : ReqCtx) {}).map
  (·.allowedSsc)) = some (some [.mode1, .mode2])

-- Back-off timer value rules.
#guard backoffForbidden (cause 26) true .initialRequest
#guard backoffForbidden (cause 69) false .initialEmergency
#guard !backoffForbidden (cause 26) false .initialRequest
#guard backoffForbidden (cause 8) true .initialRequest
#guard !backoffForbidden (cause 33) true .initialRequest
#guard backoffRecommended (cause 29)
-- The extras are filtered by the rules.
#guard (build { highPriority := true } (cause 26) { backoff := some (.seconds 30) }).backoff = none
#guard (build {} (cause 26) { backoff := some (.seconds 30) }).backoff = some (.seconds 30)
#guard (build {} (cause 26) { backoff := some (.seconds 30), reattempt := some ⟨true, true⟩ }).reattempt = none
#guard (build {} (cause 8) { backoff := some (.seconds 30), reattempt := some ⟨true, true⟩ }).reattempt = some ⟨true, true⟩
#guard (build {} (cause 50) { reattempt := some ⟨false, true⟩ }).reattempt = some ⟨false, true⟩

-- Clause 6.4.1.7.
#guard abnormal { requestType := .initialEmergency, existingEmergency := true } = .releaseAndProceed
#guard abnormal { requestType := .initialRequest, sameIdExists := true } = .releaseAndProceed
#guard abnormal { sameIdExists := true, aaRequired := true, aaNonCompliant := true } =
  .releaseAndReject (cause 29)
-- A release is not lost when the ACCEPT of the new session is not forwarded.
#guard abnormal { sameIdExists := true, acceptNotForwarded := true } =
  .releaseAndReject (cause 26)
#guard abnormal { sameIdExists := true, isMa := true, steeringSupported := false } =
  .releaseAndReject (cause 95)
#guard abnormal { requestType := .existingPduSession, knowsSession := false } = .reject (cause 54)
#guard abnormal { requestType := .existingEmergency, knowsSession := false } = .reject (cause 54)
#guard abnormal { aaRequired := true, aaNonCompliant := true } = .reject (cause 29)
-- Without a required authentication the container information does not matter.
#guard abnormal { aaNonCompliant := true } = .proceed
#guard abnormal { acceptNotForwarded := true } = .reject (cause 26)
#guard abnormal { isMa := true, steeringSupported := false } = .reject (cause 95)
#guard abnormal {} = .proceed

/-! ## UE side -/

def cfg : Cfg := { t3580 := 16 }
-- "may": the UE can also neither inform the upper layers nor de-register.
#guard emergencyOut { cfg with emergency := .nothing } = []
abbrev M (c : Cfg := cfg) := (ue c).toMachine ExpiryOrder.canonical

def p0 : Pending := { pti := 1, psi := 5 }
def run (c : Cfg) (is : List (TInput In)) := (M c).run (M c).init is

#guard (run cfg [.input (.start p0)]).2 = [.sendRequest 1 false]
#guard ((run cfg [.input (.start p0)]).1.timers.remaining .t3580) = some 16
-- Four retransmissions, then abort on the fifth expiry.
#guard (run cfg (.input (.start p0) :: TimedMachine.ticks (16 * 4))).2 =
  [.sendRequest 1 false, .sendRequest 1 true, .sendRequest 1 true, .sendRequest 1 true,
   .sendRequest 1 true]
#guard (run cfg (.input (.start p0) :: TimedMachine.ticks (16 * 5))).2.length = 7
#guard ((run cfg (.input (.start p0) :: TimedMachine.ticks (16 * 5))).1.st.pending).isNone
#guard (run cfg (.input (.start p0) :: TimedMachine.ticks (16 * 5))).2.contains (.releasePti 1)
-- A reject stops T3580.
#guard ((run cfg [.input (.start p0), .input (.reject 5 ⟨29⟩ {})]).1.timers.remaining .t3580) = none
#guard (run cfg [.input (.start p0), .input (.reject 5 ⟨54⟩ {})]).2.contains
  (.directive { ignoreBackoff := true, ignoreReattempt := true })
-- A reject with another PDU session ID is ignored.
#guard ((run cfg [.input (.start p0), .input (.reject 6 ⟨29⟩ {})]).1.st.pending).isSome
-- #39 during a transfer from EPS: re-initiate.
#guard (run cfg [.input (.start { p0 with reqType := .existingPduSession, fromEps := true }),
  .input (.reject 5 ⟨39⟩ {})]).2.contains .reinitiate
-- #86 without the CAA-level UAV ID.
#guard (run cfg [.input (.start p0), .input (.reject 5 ⟨86⟩ {})]).2.contains .requireCaaId
-- Not forwarded.
#guard (run cfg [.input (.start p0), .input (.notForwarded .routingFailure true)]).2 =
  [.sendRequest 1 false, .abortProcedure]
#guard (run cfg [.input (.start p0), .input (.notForwarded .uasNotAllowed true)]).2.contains
  .barUntilDeregistered
#guard ((run cfg [.input (.start p0), .input (.notForwarded .uasNotAllowed true),
  .input (.start p0)]).1.st.pending).isNone
-- Collisions.
#guard (run cfg [.input (.start p0), .input (.releaseCommand 5 true)]).2.contains
  .ignoreNetworkRelease
#guard (run cfg [.input (.start { p0 with maSecondAccess := true }),
  .input (.releaseCommand 5 true)]).2.contains .proceedNetworkRelease
#guard (run cfg [.input (.start { p0 with reqType := .existingPduSession, handover := true }),
  .input (.modificationCommand 5)]).2.contains .abortNetworkModification
#guard (run cfg [.input (.start { p0 with maSecondAccess := true }),
  .input (.modificationCommand 5)]).2.contains .proceedNetworkModification
-- An "existing PDU session" request that is no handover (transfer from EPS) ignores the release
-- command and goes on.
#guard (run cfg [.input (.start { p0 with reqType := .existingPduSession, fromEps := true }),
  .input (.releaseCommand 5 true)]).2.contains .ignoreNetworkRelease
#guard (run cfg [.input (.acceptOtherAccess true false)]).2 =
  [.localReleaseMa false, .registrationUpdate false]
#guard (run cfg [.input (.start { p0 with handover := true, handoverToNon3gpp3gpp := true }),
  .input .notificationNon3gpp]).2.contains .serviceRequestHandover
#guard (run cfg [.input (.start p0), .input .n1Released]).2 =
  [.sendRequest 1 false, .sendRequest 1 true]
#guard (run cfg [.input (.start p0), .input .relatedMessage, .input .n1Released]).2 =
  [.sendRequest 1 false]
-- Emergency request: first expiry informs the upper layers, no retransmission.
#guard (run cfg (.input (.start { p0 with reqType := .initialEmergency })
  :: TimedMachine.ticks 16)).2 = [.sendRequest 1 false, .informUpperLayers]

/-! ## Back-off timers -/

def e0 : Store := []
def plmn1 : Net := .plmn 1
def rj : RejInfo := { net := plmn1, dnn := some 10, snssai := some 20 }
def dir0 : Directive := {}

-- #26 starts T3396 on the DNN; the same DNN is blocked, another is not.
def s26 : Store := e0.onReject 1 ⟨26⟩ rj dir0 (some (.ticks 30))
#guard s26.blocked { net := plmn1, dnn := some 10, snssai := some 99 }
#guard !s26.blocked { net := plmn1, dnn := some 11 }
-- It is not stopped by a network change.
#guard s26.networkChange.blocked { net := plmn1, dnn := some 10 }
-- 30 ticks later it has expired.
#guard !((List.range 30).foldl (fun s _ => s.tick) s26).blocked { net := plmn1, dnn := some 10 }
#guard ((List.range 29).foldl (fun s _ => s.tick) s26).blocked { net := plmn1, dnn := some 10 }
-- #67 starts T3584 per [S-NSSAI, DNN].
def s67 : Store := e0.onReject 1 ⟨67⟩ rj dir0 (some (.ticks 30))
#guard s67.blocked { net := plmn1, dnn := some 10, snssai := some 20 }
#guard !s67.blocked { net := plmn1, dnn := some 10, snssai := some 21 }
-- #69 starts T3585 per S-NSSAI.
def s69 : Store := e0.onReject 1 ⟨69⟩ rj dir0 (some (.ticks 30))
#guard s69.blocked { net := plmn1, dnn := some 77, snssai := some 20 }
#guard !s69.blocked { net := plmn1, dnn := some 77, snssai := some 21 }
-- Re-attempt in equivalent PLMNs not allowed: the general timer covers each of them.
#guard (e0.onReject 1 ⟨29⟩ { rj with eplmnc := true, equivalents := [plmn1, .plmn 2] } dir0
  (some (.ticks 30))).blocked { net := .plmn 2, dnn := some 10, snssai := some 20 }
-- CATBO: a REJECT over one access does not stop the T3585 of the other access.
def rjNon3gpp : RejInfo := { rj with access3gpp := false, catbo := true }
def s69two : Store :=
  (e0.onReject 1 ⟨69⟩ rjNon3gpp dir0 (some (.ticks 30))).onReject 1 ⟨69⟩ { rj with catbo := true }
    dir0 (some (.ticks 30))
#guard s69two.blocked { net := plmn1, snssai := some 20, access3gpp := false }
#guard s69two.blocked { net := plmn1, snssai := some 20 }
-- Without CATBO the other access is stopped, but only in the networks of the new timer.
#guard (s69two.onReject 1 ⟨69⟩ rj dir0 (some .zero)) = []
#guard ((e0.onReject 1 ⟨69⟩ rjNon3gpp dir0 (some (.ticks 30))).onReject 1 ⟨69⟩
  { rj with net := .plmn 2 } dir0 (some .zero)).blocked
    { net := plmn1, snssai := some 20, access3gpp := false }
-- A network command over 3GPP access keeps the T3585 of non-3GPP access only.
#guard (s69two.networkCommand (some 10) (some 20)).blocked
  { net := plmn1, snssai := some 20, access3gpp := false }
#guard !(s69two.networkCommand (some 10) (some 20)).blocked { net := plmn1, snssai := some 20 }
-- Emergency requests without S-NSSAI are exempt from T3585 without S-NSSAI.
def s69n : Store := e0.onReject 1 ⟨69⟩ { rj with snssai := none } dir0 (some (.ticks 30))
#guard s69n.blocked { net := plmn1, snssai := none }
#guard !s69n.blocked { net := plmn1, snssai := none, emergency := true }
-- T3584 does not forbid an establishment request for emergency services.
#guard !s67.blocked { net := plmn1, dnn := some 10, snssai := some 20, emergency := true }
-- Without S-NSSAI, T3584 is started for an emergency request with that DNN, and it forbids the
-- modification request.
def s67d : Store :=
  e0.onReject 1 ⟨67⟩ { rj with snssai := none, emergency := true } dir0 (some (.ticks 30))
#guard s67d.blocked { net := plmn1, dnn := some 10, modification := true, emergency := true }
#guard !s67d.blocked { net := plmn1, dnn := some 10, emergency := true }
-- #27: the timer is for the DNN, whatever the S-NSSAI.
def s27 : Store := e0.onReject 1 ⟨27⟩ rj dir0 (some (.ticks 30))
#guard s27.blocked { net := plmn1, dnn := some 10, snssai := some 21 }
#guard s27.blocked { net := plmn1, dnn := some 10 }
#guard !s27.blocked { net := plmn1, dnn := some 11, snssai := some 20 }
#guard !s27.blocked { net := .plmn 2, dnn := some 10, snssai := some 21 }
#guard (s27.onReject 1 ⟨27⟩ { rj with snssai := some 21 } dir0 (some .zero)) = []
-- A modification exception of clause 6.4.2.1 is not blocked.
#guard !s69.blocked { net := plmn1, snssai := some 20, modification := true, exception := true }
-- Zero value: not blocked. Deactivated: blocked until the USIM is removed.
#guard !(e0.onReject 1 ⟨26⟩ rj dir0 (some .zero)).blocked { net := plmn1, dnn := some 10 }
def sDeact : Store := e0.onReject 1 ⟨29⟩ rj dir0 (some .deactivated)
#guard sDeact.blocked { net := plmn1, dnn := some 10, snssai := some 20 }
#guard ((List.range 1000).foldl (fun s _ => s.tick) sDeact).blocked
  { net := plmn1, dnn := some 10, snssai := some 20 }
#guard !sDeact.usimRemoved.blocked { net := plmn1, dnn := some 10, snssai := some 20 }
-- A general timer applies in the registered PLMN only.
#guard !sDeact.blocked { net := .plmn 2, dnn := some 10, snssai := some 20 }
-- Re-attempt not allowed in equivalent PLMNs (EPLMNC set): the timer applies there as well.
def sEq : Store := e0.onReject 1 ⟨29⟩
  { rj with equivalents := [.plmn 1, .plmn 2], eplmnc := true } dir0 (some .deactivated)
#guard sEq.blocked { net := .plmn 2, dnn := some 10, snssai := some 20 }
-- Re-attempt allowed in equivalent PLMNs: the timer applies in the registered PLMN only.
#guard !(e0.onReject 1 ⟨29⟩ { rj with equivalents := [.plmn 1, .plmn 2] } dir0
  (some .deactivated)).blocked { net := .plmn 2, dnn := some 10, snssai := some 20 }
-- Cause #27 without Back-off timer value IE: default 12 minutes, or the SM Retry Timer value.
#guard (e0.onReject 1 ⟨27⟩ { rj with inHplmnOrEhplmn := false, smRetry := some 5 } dir0
  none) = [{ (entryFor ⟨27⟩ rj) with status := .running 720 }]
#guard (e0.onReject 1 ⟨27⟩ { rj with smRetry := some 5 } dir0 none) =
  [{ (entryFor ⟨27⟩ rj) with status := .running 5 }]
-- Cause with ignored back-off: nothing.
#guard (e0.onReject 1 ⟨54⟩ rj { ignoreBackoff := true } (some (.ticks 5))) = []
-- Switch off and on: T3396 restarts with the remaining time.
#guard (Store.switchOn (s26.switchOff) (some 10) true (fun _ => false)).map (·.status) =
  [.running 20]
#guard (Store.switchOn (s26.switchOff) (some 40) true (fun _ => false)) = []
#guard (Store.switchOn (s26.switchOff) none true (fun _ => false)).map (·.status) = [.running 30]
#guard Store.switchOn (s26.switchOff) none false (fun _ => false) = []
-- Modification command for the same DNN stops T3396.
#guard !(s26.networkCommand (some 10) none).blocked { net := plmn1, dnn := some 10 }
-- DNN not supported in a slice, with a value from the 5GMM sublayer.
#guard ((e0.onDnnNotInSlice rj (some (.ticks 9))).blocked
  { net := plmn1, dnn := some 10, snssai := some 20 })

/-! ## Maximum number of PDU sessions -/

def ss : List Session := [{ id := 1 }, { id := 2, emergency := true }, { id := 3, ma := true, pdnUp := true }]
def u0 : UeMax := { sessions := ss, implMax := 8 }

#guard u0.effective plmn1 = 8
#guard (u0.determine plmn1).effective plmn1 = 3
#guard !(u0.determine plmn1).maySend plmn1
#guard (u0.determine plmn1).maySend (.plmn 2)
#guard ((u0.determine plmn1).switchOff).effective plmn1 = 8
#guard ((u0.determine (.snpn 1 2)).snpnEntryUpdated 1 2).determined = []
#guard u0.candidates.map (·.id) = [1, 3]
#guard releaseFor { id := 3, ma := true, pdnUp := true } .local =
  [.registrationUpdate true, .trackingAreaUpdate]
#guard releaseFor { id := 1 } .local = [.registrationUpdate false]
#guard releaseFor { id := 1 } .explicit = [.explicitRelease 1]
#guard exceptionDataRoom { sessions := [{ id := 1, exceptionData := true }, { id := 2 }] }
  (fun l => l.head?) = [.explicitRelease 2]


/-! ## Bars -/

def b50 : Option Bar := Bar.ofReject ⟨50⟩ plmn1 [plmn1, .plmn 2] (some true) (some 10) (some 20)
#guard b50.isSome
#guard (Bar.ofReject ⟨29⟩ plmn1 [] none none none).isNone
#guard b50.all (·.blocks { net := plmn1, dnn := some 10, snssai := some 20, differentType := true })
#guard b50.all (fun b => !b.blocks { net := plmn1, dnn := some 11, snssai := some 20, differentType := true })
-- Equivalent PLMN with EPLMNC set: still barred; a new unrelated PLMN lifts the bar.
#guard b50.all (fun b => !b.lifted (.register (.plmn 2)))
#guard b50.all (fun b => b.lifted (.register (.plmn 3)))
#guard b50.all (fun b => b.lifted .switchOff)
-- SNPN: the same SNPN with another selected entry is not a new SNPN.
def b50Snpn : Option Bar := Bar.ofReject ⟨50⟩ (.snpn 1 1) [] none (some 10) (some 20)
#guard b50Snpn.all (fun b => !b.lifted (.register (.snpn 1 2)))
#guard b50Snpn.all (fun b => b.lifted (.register (.snpn 2 1)))
def b68 : Option Bar :=
  Bar.ofReject ⟨68⟩ plmn1 [] none (some 10) (some 20) (some .mode3) [.mode1]
#guard b68.isSome
#guard b68.all (fun b => b.lifted (.sscChanged (some 10) (some 20) (some .mode1)))
#guard b68.all (fun b => b.lifted (.sscChanged (some 10) (some 20) none))
#guard b68.all (fun b => !b.lifted (.sscChanged (some 10) (some 20) (some .mode2)))
#guard b68.all (fun b => !b.lifted (.sscChanged (some 11) (some 20) (some .mode1)))
-- The rejected mode and the modes outside the Allowed SSC mode IE are barred, the others not.
#guard b68.all (·.blocks { net := plmn1, dnn := some 10, snssai := some 20, ssc := some .mode3 })
#guard b68.all (·.blocks { net := plmn1, dnn := some 10, snssai := some 20, ssc := some .mode2 })
#guard b68.all (fun b => !b.blocks { net := plmn1, dnn := some 10, snssai := some 20, ssc := some .mode1 })
#guard b68.all (fun b => !b.blocks { net := plmn1, dnn := some 10, snssai := some 20 })
#guard ladnBlocked true false
#guard !ladnBlocked true true

/-! ## Timers of the same key in other networks -/

def general (nets : List Net) (status : Status := .running 30) : Entry :=
  { kind := .general, dnn := some 7, snssai := some 1, nets := some nets, status := status }

-- a timer started in another PLMN does not stop the one of the first PLMN
#guard (Store.start [general [.plmn 1]] (general [.plmn 2])).map (·.nets)
  == [some [.plmn 1], some [.plmn 2]]
#guard (Store.apply [general [.plmn 1, .plmn 2]] (general [.plmn 2]) .zero).map (·.nets)
  == [some [.plmn 1]]
#guard Store.apply [general [.plmn 1]] (general [.plmn 1]) .zero == []
-- an update of the SNPN entry stops the timer applied to its equivalent SNPNs too
#guard Store.snpnEntryUpdated [general [.snpn 1 2, .snpn 3 2]] 1 2 == []
#guard (Store.snpnEntryUpdated [general [.snpn 3 2]] 1 2).length == 1

end FiveGLean.TS24501.SM.EstAbn.Tests
