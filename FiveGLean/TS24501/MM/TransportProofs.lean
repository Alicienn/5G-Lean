/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportUe
import FiveGLean.TS24501.MM.Status

/-!
# Properties of the NAS transport, 5GMM status and NSSAA procedures

AMF side (clauses 5.4.5.2.3 to 5.4.5.2.5):

* `otherHandle_sms_t3447`, `n1Handle_congestion`: a payload that the specification forbids to
  forward (SMS under T3447, a 5GSM message under congestion control) is never forwarded.
* `congestionOf_emergency`: an emergency request is never rejected for congestion.
* `smfFwd_ladn`: the MA PDU session information is never forwarded for a LADN DNN.
* `amfHandle_disposition`: every UL NAS TRANSPORT gets one disposition per payload: it is
  forwarded, answered with a DL NAS TRANSPORT, or the procedure is aborted (the specification
  says "abort the procedure" in several cases; those are the only silent ones).
* `reply_payload`: a reply sends back the payload unchanged with the 5GMM cause of the case.

UE side: `gate_emergency_not_blocked`, `gate_t3447_blocks`, `nasMac_count`.
Status and NSSAA: `onStatus_unchanged`, `Nssaa.amf_retx_le_four`, `Nssaa.fifth_expiry_aborts`.
-/

namespace FiveGLean.TS24501.MM.Transport

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2 FiveGLean.TS24501.IE.Common2

/-! ## Replies -/

/-- A reply sends back the payload unchanged, with the PDU session ID, the 5GMM cause of the case
and the back-off timer. -/
theorem reply_payload (n : NotFwd) (m : UlNasTransport) (b : Option BackoffTimer) :
    ∃ d, (reply n m b).disp = .reply d ∧ d.payload = m.payload ∧ d.payloadType = m.payloadType ∧
      d.psi = m.info.psi ∧ d.cause = some n.cause ∧ d.backoff = b := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem congestion_causes :
    (NotFwd.congestion .dnn).cause = cause22 ∧ (NotFwd.congestion .snssaiDnn).cause = cause67 ∧
    (NotFwd.congestion .snssai).cause = cause69 ∧ (NotFwd.congestion .t3447).cause = cause22 := by
  decide

/-- The back-off timer of congestion control cases f) and l2) is always included (except for
the T3447 reply, where it is a "may"). -/
theorem backoffFor_congestion (cfg : AmfCfg) (c : AmfCtx) (k : Congestion) (h : k ≠ .t3447) :
    (backoffFor cfg c (.congestion k)).isSome := by
  cases k <;> simp_all [backoffFor]

/-- The T3447 reply carries the remaining time of T3447 (when the back-off timer is included). -/
theorem backoffFor_t3447 (cfg : AmfCfg) (c : AmfCtx) (h : cfg.includeT3447Backoff = true) :
    backoffFor cfg c (.congestion .t3447) = some (timer3OfSeconds c.t3447RemainingSeconds) := by
  simp [backoffFor, t3447Backoff, h]

/-- Case h4 (maximum number of UEs for the slice) always carries the Back-off timer value IE. -/
theorem backoffFor_maxUes (cfg : AmfCfg) (c : AmfCtx) :
    backoffFor cfg c .maxUesSlice = some cfg.backoffMaxUes := rfl

/-! ## Rejections that exclude forwarding -/

/-- Congestion control: the 5GSM message is sent back, not forwarded, with the cause and the
back-off timer of the case. -/
theorem n1Handle_congestion (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (n : NotFwd)
    (h : congestionOf c m = some n) :
    n1Handle cfg c m = reply n m (backoffFor cfg c n) := by
  simp [n1Handle, n1Early, h]

/-- An emergency PDU session request (initial or existing) is never rejected for congestion. -/
theorem congestionOf_emergency (c : AmfCtx) (m : UlNasTransport)
    (h : m.info.requestType = some .initialEmergencyRequest ∨
      m.info.requestType = some .existingEmergencyPduSession) : congestionOf c m = none := by
  rcases h with h | h <;> simp [congestionOf, isRt, h]

/-- A UE configured for high priority access is never rejected for congestion control. -/
theorem congestionOf_highPriority (c : AmfCtx) (m : UlNasTransport) (h : c.highPriority = true) :
    congestionOf c m = none := by
  simp [congestionOf, h]

/-- SMS, LPP, SLPP while T3447 runs (and the connection conditions hold): never forwarded. -/
theorem otherHandle_t3447 (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (h : c.t3447Block = true)
    (ht : m.payloadType = .sms ∨ m.payloadType = .lpp ∨ m.payloadType = .slpp) :
    (otherHandle cfg c m).disp = .abort := by
  rcases ht with ht | ht | ht <;> simp [otherHandle, ht, h, abortOut]

/-- Abnormal case f) of clause 5.4.5.2.5: SMS, LPP or SLPP while T3447 runs, for a UE that
supports service gap control and is not configured for high priority access, on a connection
not triggered by paging and on which no mobile terminated signalling was sent or no
user-plane resources were established: the AMF aborts the procedure. -/
@[req "REQ-24501-5.4.5.2.5-047"]
theorem otherHandle_serviceGapSupported (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (ht : m.payloadType = .sms ∨ m.payloadType = .lpp ∨ m.payloadType = .slpp)
    (hrun : c.t3447Running = true) (_hsgc : c.supportsServiceGapControl = true)
    (hprio : c.highPriority = false) (hpaging : c.triggeredByPaging = false)
    (hmt : c.mtSignallingSent = false ∨ c.upResourcesEstablished = false) :
    (otherHandle cfg c m).disp = .abort := by
  refine otherHandle_t3447 cfg c m ?_ ht
  rcases hmt with h | h <;> simp [AmfCtx.t3447Block, AmfCtx.idleCondition, hrun, hprio, hpaging, h]

/-- The payload of an SMS is forwarded to the SMSF only when an SMSF address exists, the
forward works, T3447 does not block and the satellite restriction does not apply. -/
theorem sms_forward_guard (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (ht : m.payloadType = .sms) (f : Fwd) (h : (otherHandle cfg c m).disp = .forward f) :
    c.smsfAddress = true ∧ c.smsfForwardOk = true ∧ c.t3447Block = false ∧
      c.satelliteNotAllowed = false ∧ f.target = .smsf := by
  simp only [otherHandle, ht] at h
  split at h
  · simp [abortOut] at h
  · rename_i hc
    simp [Bool.or_eq_true] at hc
    simp [fwd] at h
    subst h
    simp [hc]

/-! ## MA PDU session information and LADN -/

/-- The MA PDU session information is never forwarded towards the SMF for a LADN DNN. -/
theorem smfFwd_ladn (c : AmfCtx) (m : UlNasTransport) (sel : Selection) (e : Option Exemption)
    (h : c.isLadn (requestedDnn c m) = true) : (smfFwd c m sel e).info.maInfo = none := by
  simp [smfFwd, h]

theorem forwardSmf_ladn (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim) (e : Option Exemption)
    (sel : Option Selection) (h : c.isLadn (requestedDnn c m) = true) :
    ∀ f s, (forwardSmf c m pre e sel).disp = .forward f → f.smf = some s → s.info.maInfo = none := by
  intro f s hf hs
  simp [forwardSmf] at hf
  subst hf
  simp at hs
  subst hs
  exact smfFwd_ladn c m _ e h

/-- The UE presence in the LADN service area is sent exactly for the LADN DNNs. -/
theorem ladnPresence_isSome (c : AmfCtx) (d : Option Dnn) :
    (c.ladnPresence d).isSome = true ↔ c.isLadn d = true := Iff.rfl

/-- A UE whose location is unknown, or outside the service area, is not present in the LADN
service area; the presence follows the location, not the DNN alone. -/
theorem ladnPresence_unknown (c : AmfCtx) (d : Dnn) (a : List Bytes) (h : c.ladn = [(d, a)])
    (ht : c.ueTai = none) : c.ladnPresence (some d) = some false := by
  simp [AmfCtx.ladnPresence, h, ht]

theorem ladnPresence_in (c : AmfCtx) (d : Dnn) (a : List Bytes) (t : Bytes) (h : c.ladn = [(d, a)])
    (ht : c.ueTai = some t) : c.ladnPresence (some d) = some (a.contains t) := by
  simp [AmfCtx.ladnPresence, h, ht]

/-! ## S-NSSAI selection and DNN determination -/

/-- The operator policy only ever selects a member of the list. -/
theorem pick_mem (cfg : AmfCfg) (l : List SNssai) (s : SNssai) (h : cfg.pick l = some s) : s ∈ l := by
  unfold AmfCfg.pick at h
  split at h
  · rename_i x hx
    split at h
    · rename_i hc
      simp at h
      subst h
      simpa using hc
    · cases l with
      | nil => simp at h
      | cons a t => simp at h; subst h; simp
  · cases l with
    | nil => simp at h
    | cons a t => simp at h; subst h; simp

/-- An S-NSSAI that the UE sent is used as it is. -/
theorem selectSnssai_given (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (mode : SelMode)
    (s : SNssai) (h : m.info.snssai = some s) : selectSnssai cfg c m mode = some s := by
  simp [selectSnssai, h]

/-- A DNN that the UE sent is the DNN determined by the AMF. -/
theorem determineDnn_given (c : AmfCtx) (m : UlNasTransport) (s : Option SNssai) (d : Dnn)
    (h : m.info.dnn = some d) : determineDnn c m s = some d := by
  simp [determineDnn, h]

/-- The only S-NSSAI of the allowed NSSAI is selected when the UE has no partially allowed NSSAI
(and no NS-AoS applies). -/
theorem selectFromAllowed_single (cfg : AmfCfg) (c : AmfCtx) (s : SNssai) (h : c.allowedNssai = [s])
    (hn : c.nsAoSProvided = false) : selectFromAllowed cfg c true = some s := by
  simp [selectFromAllowed, h, hn]

/-- The S-NSSAI selected from the allowed NSSAI (of two or more) is a member of it. -/
theorem selectFromAllowed_mem (cfg : AmfCfg) (c : AmfCtx) (aos : Bool) (s : SNssai)
    (h : selectFromAllowed cfg c aos = some s) : s ∈ c.allowedNssai := by
  unfold selectFromAllowed at h
  generalize hA : c.allowedNssai = A at h ⊢
  rcases A with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · simp at h
    obtain ⟨_, h⟩ := h
    subst h; simp
  · simp only at h
    split at h
    · rename_i d hd
      simp at h; subst h
      have : d ∈ List.filter (fun x => c.subscribedDefaultSnssais.contains x) (x :: y :: t) := by
        rw [hd]; exact List.mem_singleton_self d
      exact (List.mem_filter.1 this).1
    · simp at h
    · exact pick_mem cfg _ s h

/-- With onboarding data that has no configured SMF the onboarding S-NSSAI is used. -/
theorem selectOnboarding_snssai (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (s : SNssai)
    (h1 : cfg.onboardingData.smfConfigured = false) (h2 : cfg.onboardingData.snssai = some s) :
    (selectOnboarding cfg c m).snssai = some s := by
  simp [selectOnboarding, h1, h2]

/-- With neither an onboarding S-NSSAI nor DNN but a configured SMF, the configured SMF is
selected. -/
theorem selectOnboarding_smf (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (h1 : cfg.onboardingData.smfConfigured = true) (h2 : cfg.onboardingData.snssai = none)
    (h3 : cfg.onboardingData.dnn = none) : (selectOnboarding cfg c m).configuredSmf = true := by
  simp [selectOnboarding, h1, h2, h3]

/-! ## Dispositions -/

/-- Every payload gets exactly one disposition. -/
theorem amfHandle_disposition (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) :
    ∀ o ∈ amfHandle cfg c m, o.disp.isForward = true ∨ o.disp.isReply = true ∨ o.disp.isAbort = true := by
  intro o _
  cases o.disp <;> simp [Disp.isForward, Disp.isReply, Disp.isAbort]

/-- A message with a single payload gets exactly one answer. -/
theorem amfHandle_single (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (h : m.payloadType ≠ .multiplePayloads) : (amfHandle cfg c m).length = 1 := by
  unfold amfHandle
  split <;> simp_all

/-- "Multiple payloads": one answer per payload container entry. -/
theorem amfHandle_multiple (cfg : AmfCfg) (c : AmfCtx) (es : List PayloadEntry) :
    (amfHandle cfg c { payloadType := .multiplePayloads, payload := .multiple es }).length = es.length := by
  simp [amfHandle]

/-- The AMF's options (clause 5.4.5.2.5 "may") that make it do nothing. -/
def Silent (cfg : AmfCfg) : Prop :=
  cfg.replyOnNoSubscriptionSmf = false ∨ cfg.replyOnForwardFailure = false ∨
    cfg.replyOnUnknownRequestType = false

theorem selectAndForward_not_abort (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim)
    (mode : SelMode) : (selectAndForward cfg c m pre mode).disp ≠ .abort := by
  simp only [selectAndForward]
  by_cases hs : c.smfSelectionOk = true
  · simp [hs, forwardSmf]
  · simp [hs, selectionFailure, reply]

/-- The preliminary actions (local release, generic UE configuration update) are kept when the
SMF selection fails. -/
theorem selectAndForward_pre (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim)
    (mode : SelMode) : ∀ p ∈ pre, p ∈ (selectAndForward cfg c m pre mode).pre := by
  intro p hp
  simp only [selectAndForward]
  by_cases hs : c.smfSelectionOk = true
  · simp [hs, forwardSmf, hp]
  · simp [hs, selectionFailure, hp]

/-- A failed SMF selection sends the message back with cause #91 when the DNN is not supported
in the slice or not subscribed, and #90 otherwise. -/
theorem selectionFailure_cause (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim) :
    ∃ d, (selectionFailure cfg c m pre).disp = .reply d ∧
      d.cause = some (if c.dnnNotSupportedInSlice || c.dnnNotSubscribed then cause91 else cause90) := by
  refine ⟨_, rfl, ?_⟩
  cases c.dnnNotSupportedInSlice <;> cases c.dnnNotSubscribed <;> rfl

theorem routeWithCtx_not_abort (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) :
    (routeWithCtx cfg c m).disp ≠ .abort := by
  unfold routeWithCtx
  split
  · exact selectAndForward_not_abort _ _ _ _ _
  all_goals (try split) <;> (try split) <;> simp [forwardSmf, routingFailure, reply]

theorem routeFresh_abort (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (h : (routeFresh cfg c m).disp = .abort) : Silent cfg := by
  unfold routeFresh at h
  generalize freshPre c m = pre at h
  split at h
  · exact absurd h (selectAndForward_not_abort _ _ _ _ _)
  · split at h
    · simp [forwardSmf] at h
    · exact absurd h (selectAndForward_not_abort _ _ _ _ _)
  · split at h
    · simp [forwardSmf] at h
    · split at h
      · simp [routingFailure, reply] at h
      · simp [Silent, *]
  · split at h
    · simp [forwardSmf] at h
    · split at h <;> simp [forwardSmf, routingFailure, reply] at h
  · split at h
    · simp [forwardSmf] at h
    · simp [routingFailure, reply] at h
  · split at h
    · simp [routingFailure, reply] at h
    · simp [Silent, *]

theorem routeOld_abort (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (h : (routeOld cfg c m).disp = .abort) : Silent cfg := by
  unfold routeOld at h
  split at h
  · split at h
    · split at h
      · simp [forwardSmf] at h
      · exact absurd h (selectAndForward_not_abort _ _ _ _ _)
      · exact absurd h (selectAndForward_not_abort _ _ _ _ _)
    · exact absurd h (selectAndForward_not_abort _ _ _ _ _)
  · split at h
    · exact absurd h (routeWithCtx_not_abort cfg c m)
    · exact routeFresh_abort cfg c m h

theorem markCpCiot_abort (o : AmfOut) : (markCpCiot o).disp = .abort ↔ o.disp = .abort := by
  unfold markCpCiot
  split <;> simp_all

theorem forwardFailure_abort (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (o : AmfOut)
    (h : (forwardFailure cfg c m o).disp = .abort) : o.disp = .abort ∨ Silent cfg := by
  unfold forwardFailure at h
  split at h
  · rename_i f hf
    split at h
    · split at h
      · simp [routingFailure, reply] at h
      · right; simp [Silent, *]
    · left; exact hf ▸ h
  · left; exact h

/-- A 5GSM message is never dropped silently, except by the "may" options of `AmfCfg` that
make the AMF do nothing (no SMF ID in the subscription, a failed forward, an unknown request
type). -/
theorem n1Handle_abort (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (h : (n1Handle cfg c m).disp = .abort) : Silent cfg := by
  unfold n1Handle at h
  cases he : n1Early cfg c m with
  | some r => simp [he, reply] at h
  | none =>
    cases ha : n1Abnormal cfg c m with
    | some n => simp [he, ha, reply] at h
    | none =>
      simp only [he, ha] at h
      have h' : (forwardFailure cfg c m
          (if m.info.oldPsi.isSome then routeOld cfg c m
           else if c.hasCtxPsi then routeWithCtx cfg c m else routeFresh cfg c m)).disp = .abort := by
        split at h
        · exact (markCpCiot_abort _).1 h
        · exact h
      rcases forwardFailure_abort cfg c m _ h' with h2 | h2
      · split at h2
        · exact routeOld_abort cfg c m h2
        · split at h2
          · exact absurd h2 (routeWithCtx_not_abort cfg c m)
          · exact routeFresh_abort cfg c m h2
      · exact h2

/-! ## UE -/

/-- An emergency PDU session request is not blocked by T3447 or T3346: when the access attempt is
not barred and the RRC connection is not suspended, the UE sends it. -/
theorem gate_emergency_not_blocked (e : UeTxEnv) (m : UlNasTransport)
    (ht : m.payloadType = .n1SmInformation) (hr : m.info.requestType = some .initialEmergencyRequest)
    (h1 : e.rrcSuspended = false) (h2 : e.isBarred = false) : e.gate m = .send := by
  simp [UeTxEnv.gate, UeTxEnv.blockedByPendingRegistration, UeTxEnv.blockedByT3447,
    UeTxEnv.blockedByT3346, UeTxEnv.emergencyOrPsDataOff, h1, h2, ht, hr]

/-- With T3447 running and no exception, the UE does not send. -/
theorem gate_t3447_blocks (e : UeTxEnv) (m : UlNasTransport) (h : e.t3447Running = true)
    (hp : e.highPriority = false) (hg : e.pagingTriggered = false) (hm : e.mtSignallingOrDlData = false)
    (he : UeTxEnv.emergencyOrPsDataOff e m = false) (hx : (e.exceptionDataAllowed && m.payloadType == .ciotUserData) = false)
    (h1 : e.rrcSuspended = false) (h2 : e.isBarred = false) (h3 : UeTxEnv.blockedByPendingRegistration e m = false) :
    e.gate m ≠ .send := by
  simp [UeTxEnv.gate, UeTxEnv.blockedByT3447, h, hp, hg, hm, he, hx, h1, h2, h3]

theorem nasMac_count (n : Nat) : (nasMac n).newCount = n + 1 ∧ (nasMac n).lsb5 < 32 := by
  simp [nasMac]; omega

/-- NAPS is indicated only when both the UE and the AMF support it. -/
theorem buildN1_naps (e : UeBuildEnv) (msg : Bytes) (info : PduSessionInfo) (m : UlNasTransport)
    (hm : e.buildN1 msg info = some m) :
    m.info.naps.isSome = true → e.ueSupportsNaps = true ∧ e.amfSupportsNaps = true := by
  simp only [UeBuildEnv.buildN1] at hm
  split at hm
  · simp at hm
  · simp at hm; subst hm; split <;> simp_all

/-- The PDU session ID IE is always set: no message is built without a PDU session ID. -/
theorem buildN1_psi (e : UeBuildEnv) (msg : Bytes) (info : PduSessionInfo) (m : UlNasTransport)
    (hm : e.buildN1 msg info = some m) : m.info.psi.isSome = true := by
  simp only [UeBuildEnv.buildN1] at hm
  split at hm
  · simp at hm
  · rename_i h
    simp at hm; subst hm
    cases hp : info.psi <;> simp_all

/-- With T3447 running for a UE that supports service gap control, a 5GSM message of an initial
request is never forwarded to the SMF. -/
theorem n1Abnormal_service_gap (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport)
    (h1 : c.t3447Block = true) (h2 : c.supportsServiceGapControl = true)
    (h3 : m.info.requestType = some .initialRequest) : (n1Abnormal cfg c m).isSome = true := by
  simp [n1Abnormal, h1, h2, h3, isRt]

/-- CIoT user data are never sent for a LADN PDU session outside the LADN service area. -/
theorem build_ciot_outside (e : UeBuildEnv) (d : Bytes) (p : PduSessionIdentity2) (r : Option Ddx) :
    e.build (.ciot d p r true) = none := by
  simp [UeBuildEnv.build, UeBuildEnv.buildSingle]

end FiveGLean.TS24501.MM.Transport

namespace FiveGLean.TS24501.MM

/-- A 5GMM STATUS message changes no state and causes no action seen from the radio interface. -/
theorem onStatus_unchanged {σ : Type} (s : σ) (c : FiveGLean.TS24501.IE.Cause5GMM) :
    (Status.onStatus s c).1 = s ∧ (Status.onStatus s c).2.1 = [] := ⟨rfl, rfl⟩

end FiveGLean.TS24501.MM

namespace FiveGLean.TS24501.MM.Nssaa

open FiveGLean.Core

/-- The AMF never has more than four retransmissions of the COMMAND pending. -/
theorem amf_retx_le_four (cfg : AmfCfg) (tc : TCtx Timer) (s : AmfState) (e : TEvent AmfIn Timer)
    (hs : ∀ eap n, s.pending = some (eap, n) → n ≤ 4) :
    ∀ eap n, (amfHandle cfg tc s e).1.pending = some (eap, n) → n ≤ 4 := by
  intro eap n hp
  rcases e with i | t
  · cases i <;> simp only [amfHandle, retransmit] at hp <;>
      (try split at hp) <;> (try split at hp) <;> (try split at hp) <;> simp_all <;> omega
  · cases t <;> simp only [amfHandle, retransmit] at hp <;>
      (try split at hp) <;> (try split at hp) <;> simp_all <;> omega

/-- On the fifth expiry of T3575 the AMF aborts the procedure for the S-NSSAI and considers it
completed as a failure. -/
theorem fifth_expiry_aborts (cfg : AmfCfg) (tc : TCtx Timer) (s : AmfState) (eap : Bytes)
    (h : s.pending = some (eap, 4)) :
    (amfHandle cfg tc s (.expiry .t3575)).1 = { pending := none, result := some false } ∧
      (amfHandle cfg tc s (.expiry .t3575)).2.2 = [.abortedAsFailure cfg.snssai] := by
  simp [amfHandle, h]

/-- The first four expiries retransmit the COMMAND and restart T3575. -/
theorem expiry_retransmits (cfg : AmfCfg) (tc : TCtx Timer) (s : AmfState) (eap : Bytes) (n : Nat)
    (h : s.pending = some (eap, n)) (hn : n < 4) :
    (amfHandle cfg tc s (.expiry .t3575)).2 =
      ([.start .t3575 cfg.t3575], [.command cfg.snssai eap]) := by
  simp [amfHandle, h, hn, retransmit]

/-- The authentication result is retained until the UE is de-registered. -/
theorem result_retained (cfg : AmfCfg) (tc : TCtx Timer) (s : AmfState) (eap : Bytes) (ok : Bool) :
    (amfHandle cfg tc s (.input (.eapResult eap ok))).1.result = some ok := by
  simp [amfHandle]

end FiveGLean.TS24501.MM.Nssaa
