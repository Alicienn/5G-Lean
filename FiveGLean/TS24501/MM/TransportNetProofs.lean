/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportNet

/-!
# Properties of the network-initiated NAS transport procedure

AMF side (clause 5.4.5.3.2):

* `buildN1Sm_skip_idle`: a 5GSM message with the N1 SM delivery skip allowed indication is not
  sent to a UE that is not in 5GMM-CONNECTED mode (guard).
* `buildEvent_unsupported`: no event notification for a UE that does not support it (guard).
* `notFwdMsg_backoff_absent`: the cases without a back-off timer never carry the IE (guard);
  `notFwdMsg_required_missing`: the cases that include it are not built without it.
* `notFwdMsg_cause`, `notFwdMsg_m3_no_psi`: the cause of the case and the unchanged payload.
* `buildMultiple_nested`: no entry of "Multiple payloads" is itself a "Multiple payloads".

UE side (clause 5.4.5.3.3):

* `handle_stops_t3346`: T3346 is stopped on every DL NAS TRANSPORT.
* `handle_total`: every received DL NAS TRANSPORT is delivered to an entity or discarded with a
  stated reason (`DiscardReason`).
* `indOf_90_backoff`: the back-off timer of cause #90 is ignored (guard).
* `sorActs_failed`, `upuActs_failed`: a failed check never stores a counter and never
  acknowledges (guard).
* `notAllowedAtLocation_*`, `restrictedArea_*`: the state changes of causes #78 and #28.
* `upuActs_ack_le_one`: at most one acknowledgement of the UE parameters update.
-/

namespace FiveGLean.TS24501.MM.Transport

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2 FiveGLean.TS24501.IE.Common2

/-! ## AMF -/

theorem buildN1Sm_skip_idle (e : DlEnv) (msg : Bytes) (psi : PduSessionIdentity2)
    (h : e.connected = false) : e.buildN1Sm msg psi true = none := by
  simp [DlEnv.buildN1Sm, h]

theorem buildN1Sm_connected (e : DlEnv) (msg : Bytes) (psi : PduSessionIdentity2) (skip : Bool)
    (h : e.connected = true) :
    e.buildN1Sm msg psi skip =
      some { payloadType := .n1SmInformation, payload := plainContainer msg, psi := some psi } := by
  simp [DlEnv.buildN1Sm, h, DlEnv.plain]

theorem buildEvent_unsupported (e : DlEnv) (ind : List EventIndicator)
    (h : e.ueEventNotification = false) : e.buildEvent ind = none := by
  simp [DlEnv.buildEvent, h]

theorem resendAccess_other (e : DlEnv) (h : e.resendSms = true) (hb : e.registeredBoth = true) :
    e.resendAccess .threeGpp = some .nonThreeGpp ∧ e.resendAccess .nonThreeGpp = some .threeGpp := by
  simp [DlEnv.resendAccess, h, hb]

/-- A built message is the returned payload, with or without the PDU session ID. -/
theorem notFwdMsg_some (n : NotFwd) (ul : UlNasTransport) (b : Option BackoffTimer)
    (m : DlNasTransport) (h : notFwdMsg n ul b = some m) :
    (n.includesPsi = true ∧ ul.info.psi.isSome = true ∧
      m = DlNasTransport.sendBack n ul (n.backoffIe ul.payloadType b)) ∨
    (n.includesPsi = false ∧
      m = { DlNasTransport.sendBack n ul (n.backoffIe ul.payloadType b) with psi := none }) := by
  unfold notFwdMsg at h
  by_cases hc : (!n.admits ul.payloadType || (n.includesPsi && ul.info.psi.isNone) ||
      (n.backoffUseFor ul.payloadType == .required && (n.backoffIe ul.payloadType b).isNone)) = true
  · simp [hc] at h
  · simp only [hc, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    by_cases hp : n.includesPsi = true
    · refine Or.inl ⟨hp, ?_, by simp [hp]⟩
      cases hps : ul.info.psi with
      | some _ => rfl
      | none => exact absurd (by simp [hp, hps]) hc
    · have hp' : n.includesPsi = false := by simpa using hp
      exact Or.inr ⟨hp', by simp [hp']⟩

/-- The cause IE and payload of a message that sends an uplink payload back. -/
theorem notFwdMsg_cause (n : NotFwd) (ul : UlNasTransport) (b : Option BackoffTimer)
    (m : DlNasTransport) (h : notFwdMsg n ul b = some m) :
    m.cause = some n.cause ∧ m.payload = ul.payload ∧ m.payloadType = ul.payloadType := by
  rcases notFwdMsg_some n ul b m h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [DlNasTransport.sendBack]

/-- Guard: the cases that do not use the Back-off timer value IE never carry it. -/
theorem notFwdMsg_backoff_absent (n : NotFwd) (ul : UlNasTransport) (b : Option BackoffTimer)
    (m : DlNasTransport) (hn : n.backoffUseFor ul.payloadType = .absent) (h : notFwdMsg n ul b = some m) :
    m.backoff = none := by
  rcases notFwdMsg_some n ul b m h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [DlNasTransport.sendBack, NotFwd.backoffIe, hn]

/-- The cases that include the Back-off timer value IE are not built without a value. -/
theorem notFwdMsg_required_missing (n : NotFwd) (ul : UlNasTransport)
    (hn : n.backoffUseFor ul.payloadType = .required) : notFwdMsg n ul none = none := by
  simp [notFwdMsg, hn, NotFwd.backoffIe]

/-- Case l2: CIoT user data that was not forwarded because of T3447 always carries the Back-off
timer value IE (while for a 5GSM message it is optional). -/
theorem notFwdMsg_ciot_t3447_needs_backoff (ul : UlNasTransport) (h : ul.payloadType = .ciotUserData) :
    notFwdMsg (.congestion .t3447) ul none = none := by
  apply notFwdMsg_required_missing
  simp [NotFwd.backoffUseFor, h]

theorem notFwdMsg_n1_t3447_optional (ul : UlNasTransport) (h : ul.payloadType = .n1SmInformation)
    (hp : ul.info.psi.isSome = true) : (notFwdMsg (.congestion .t3447) ul none).isSome = true := by
  cases hps : ul.info.psi with
  | none => simp [hps] at hp
  | some _ => simp [notFwdMsg, NotFwd.admits, NotFwd.includesPsi, NotFwd.backoffUseFor, NotFwd.backoffUse,
      NotFwd.backoffIe, h, hps]

/-- Case m3): the UPP-CMI container that was not forwarded goes back without a PDU session
ID, with cause #94. -/
theorem notFwdMsg_m3_no_psi (ul : UlNasTransport) (b : Option BackoffTimer) (m : DlNasTransport)
    (h : notFwdMsg .uppNotAuthorized ul b = some m) :
    m.psi = none ∧ m.cause = some cause94 := by
  rcases notFwdMsg_some _ ul b m h with ⟨hp, _⟩ | ⟨_, rfl⟩
  · exact absurd hp (by decide)
  · simp [DlNasTransport.sendBack, NotFwd.cause]

/-- The cases e) to l2) with a PDU session ID carry the one of the uplink message. -/
theorem notFwdMsg_psi (n : NotFwd) (ul : UlNasTransport) (b : Option BackoffTimer)
    (m : DlNasTransport) (hp : n.includesPsi = true) (h : notFwdMsg n ul b = some m) :
    m.psi = ul.info.psi ∧ m.psi.isSome = true := by
  rcases notFwdMsg_some n ul b m h with ⟨_, hs, rfl⟩ | ⟨hf, _⟩
  · simp [DlNasTransport.sendBack, hs]
  · rw [hp] at hf; exact absurd hf (by decide)

theorem buildMultiple_nested (e : DlEnv) (rest tail : List DlRequest)
    (items : List DlRequest) (hi : items = .multiple rest :: tail) : e.buildMultiple items = none := by
  subst hi
  simp [DlEnv.buildMultiple, List.mapM_cons, DlEnv.buildSingle]

theorem buildSingle_types (e : DlEnv) :
    (e.buildSingle (.sms [1])).map (·.payloadType) = some .sms ∧
    (e.buildSingle (.lpp [1] [2])).map (·.payloadType) = some .lpp ∧
    (e.buildSingle (.slpp [1] [2])).map (·.payloadType) = some .slpp ∧
    (e.buildSingle (.sor [1])).map (·.payloadType) = some .sorTransparent ∧
    (e.buildSingle (.uePolicy [1])).map (·.payloadType) = some .uePolicy ∧
    (e.buildSingle (.ueParamsUpdate [1])).map (·.payloadType) = some .ueParametersUpdate ∧
    (e.buildSingle (.lcsApp [1])).map (·.payloadType) = some .locationServices ∧
    (e.buildSingle (.lcsLmf [1] [2])).map (·.additionalInfo) = some (some [2]) ∧
    (e.buildSingle (.ciot [1] ⟨5⟩)).map (·.payloadType) = some .ciotUserData ∧
    (e.buildSingle (.serviceAa [1])).map (·.payloadType) = some .serviceLevelAa ∧
    (e.buildSingle (.uppCmi [1] [2])).map (·.payloadType) = some .uppCmi := by
  simp [DlEnv.buildSingle, DlEnv.buildSms, DlEnv.buildLpp, DlEnv.buildSlpp, DlEnv.buildSor,
    DlEnv.buildUePolicy, DlEnv.buildUpu, DlEnv.buildLcsApp, DlEnv.buildLcsLmf, DlEnv.buildCiot,
    DlEnv.buildServiceAa, DlEnv.buildUpp, DlEnv.plain]

/-! ## UE -/

namespace Ue

open FiveGLean.TS24501.MM

theorem sorActs_failed (cfg : UeCfg) (s : SorFacts) (h : s.checksPass = false) :
    sorActs cfg s = [.discard .sorCheckFailed, .sorAnnexC] := by
  simp [sorActs, h]

theorem upuActs_failed (p : UpuFacts) (h : p.checksPass = false) :
    upuActs p = [.discard .upuCheckFailed] := by
  simp [upuActs, h]

/-- Guard: nothing is acknowledged or stored when the checks of the SOR container fail. -/
theorem sorActs_failed_no_ack (cfg : UeCfg) (s : SorFacts) (h : s.checksPass = false)
    (a : DlAct) (ha : a ∈ sorActs cfg s) :
    a = .discard .sorCheckFailed ∨ a = .sorAnnexC := by
  rw [sorActs_failed cfg s h] at ha
  simpa using ha

theorem indOf_90_backoff : (indOf false ⟨90⟩).usesBackoff = false := rfl

theorem indOf_78_not_satellite : indOf false ⟨78⟩ = .unexpectedCause := rfl

theorem indOf_78_satellite : indOf true ⟨78⟩ = .plmnNotAllowedAtLocation := rfl

/-- Guard: for cause #90 the Back-off timer value IE is ignored. -/
theorem notFwdAct_90_backoff (f : DlFacts) (m : DlNasTransport) :
    ∃ psi msg, notFwdAct f m ⟨90⟩ = .to5gsmNotFwd .routingFailure psi msg none := by
  exact ⟨_, _, rfl⟩

/-- Cause #28 over 3GPP access: NON-ALLOWED-SERVICE and a registration procedure. -/
theorem restrictedArea_3gpp (f : DlFacts) (u : UeMm) (h : f.access = .threeGpp) :
    (restrictedArea f u).1.tg.state = .registered .nonAllowedService ∧
    (restrictedArea f u).2 = [.mobilityRegistrationNow] := by
  simp [restrictedArea, h, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

/-- Cause #28 over non-3GPP access: no change (the substate is not applicable). -/
theorem restrictedArea_non3gpp (f : DlFacts) (u : UeMm) (h : f.access = .nonThreeGpp) :
    restrictedArea f u = (u, []) := by
  simp [restrictedArea, h]

theorem notAllowedAtLocation_acc (f : DlFacts) (u : UeMm) :
    (notAllowedAtLocation f u).1.acc f.access = locUpd f (u.acc f.access) := by
  unfold notAllowedAtLocation
  by_cases h : f.notSamePlmnOtherAccess = true <;>
    cases hf : f.access <;> simp [h, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

/-- Cause #78 with satellite features: PLMN-SEARCH, 5U3, no more UL NAS TRANSPORT. -/
theorem notAllowedAtLocation_state (f : DlFacts) (u : UeMm) :
    ((notAllowedAtLocation f u).1.acc f.access).state = .deregistered .plmnSearch ∧
    ((notAllowedAtLocation f u).1.acc f.access).updateStatus = .roamingNotAllowed ∧
    ((notAllowedAtLocation f u).1.acc f.access).taiList = [] ∧
    DlAct.noUlTransportOfData ∈ (notAllowedAtLocation f u).2 ∧
    DlAct.plmnSelection ∈ (notAllowedAtLocation f u).2 := by
  rw [notAllowedAtLocation_acc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (by_cases h : f.notSamePlmnOtherAccess = true <;>
        simp [locUpd, h, Reg.Reject.delTai, Reg.Reject.set5U3, Reg.Reject.delGutiKsi])
    | (unfold notAllowedAtLocation; simp)

/-- The 5G-GUTI and the equivalent PLMNs are deleted only when the UE is not registered to the
same PLMN over the other access. -/
theorem notAllowedAtLocation_keeps_plmns (f : DlFacts) (u : UeMm)
    (h : f.notSamePlmnOtherAccess = false) :
    (notAllowedAtLocation f u).1.ePlmns = u.ePlmns := by
  cases hf : f.access <;> simp [notAllowedAtLocation, h, hf, UeMm.modAcc, UeMm.setAcc]

theorem notAllowedAtLocation_keeps_guti (f : DlFacts) (u : UeMm)
    (h : f.notSamePlmnOtherAccess = false) :
    ((notAllowedAtLocation f u).1.acc f.access).guti = (u.acc f.access).guti := by
  rw [notAllowedAtLocation_acc]
  simp [locUpd, h, Reg.Reject.delTai, Reg.Reject.set5U3]

/-- At most one acknowledgement of the UE parameters update is sent. -/
theorem upuActs_ack_le_one (p : UpuFacts) : (upuActs p).count .upuAck ≤ 1 := by
  unfold upuActs
  have hr : ∀ l : List DlAct, (l.filter (· != DlAct.upuAck)).count .upuAck = 0 := by
    intro l
    apply List.count_eq_zero.2
    intro hm
    simp [List.mem_filter] at hm
  split
  · simp
  · rw [List.count_append]
    have h0 : ([DlAct.upuStoreCounter, if p.protectedHeader = true then DlAct.upuUseProtectedHeader
        else DlAct.upuUseContainerHeader]).count .upuAck = 0 := by
      split <;> simp
    rw [h0]
    split
    · rw [List.count_cons_self, hr]; omega
    · rw [hr]; omega

/-! ## Every DL NAS TRANSPORT is delivered or discarded -/

theorem sorActs_total (cfg : UeCfg) (s : SorFacts) :
    ∃ a ∈ sorActs cfg s, a.isDelivery = true ∨ a.isDiscard = true := by
  unfold sorActs
  split
  · exact ⟨.discard .sorCheckFailed, by simp, Or.inr rfl⟩
  · exact ⟨.sorAnnexC, by simp, Or.inl rfl⟩

theorem upuActs_total (p : UpuFacts) :
    ∃ a ∈ upuActs p, a.isDelivery = true ∨ a.isDiscard = true := by
  unfold upuActs
  split
  · exact ⟨.discard .upuCheckFailed, by simp, Or.inr rfl⟩
  · exact ⟨.upuStoreCounter, by simp, Or.inl rfl⟩

theorem n1SmWithCause_total (f : DlFacts) (u : UeMm) (m : DlNasTransport) (c : MmCause) :
    ∃ a ∈ (n1SmWithCause f u m c).2, a.isDelivery = true ∨ a.isDiscard = true := by
  unfold n1SmWithCause
  split <;> exact ⟨notFwdAct f m c, by simp, Or.inl rfl⟩

theorem ciotNotFwdAct_delivery (m : DlNasTransport) (c : MmCause) :
    (ciotNotFwdAct m c).isDelivery = true ∨ (ciotNotFwdAct m c).isDiscard = true := by
  left
  unfold ciotNotFwdAct
  split <;> rfl

/-- Cases l) and la): CIoT user data with the causes #22, #67, #69 or #90 goes to the 5GSM
sublayer with its PDU session ID. -/
theorem ciotNotFwdAct_known (m : DlNasTransport) :
    ciotNotFwdAct m ⟨22⟩ = .to5gsmNotFwd .congestionDnn m.psi (plainBytes m.payload) m.backoff ∧
    ciotNotFwdAct m ⟨67⟩ = .to5gsmNotFwd .congestionSnssaiDnn m.psi (plainBytes m.payload) m.backoff ∧
    ciotNotFwdAct m ⟨69⟩ = .to5gsmNotFwd .congestionSnssai m.psi (plainBytes m.payload) m.backoff ∧
    ciotNotFwdAct m ⟨90⟩ = .to5gsmNotFwd .routingFailure m.psi (plainBytes m.payload) none := by
  simp [ciotNotFwdAct, indOf, SmInd.usesBackoff]

/-- Any other cause: an unexpected-cause indication with the user data goes to the upper layer;
the causes of the 5GSM messages (#28, #65, #78, #79, #91, #92) have no other effect. -/
theorem ciotNotFwdAct_unexpected (m : DlNasTransport) (c : MmCause)
    (h : c.value.toNat ≠ 22 ∧ c.value.toNat ≠ 67 ∧ c.value.toNat ≠ 69 ∧ c.value.toNat ≠ 90) :
    ciotNotFwdAct m c = .ciotUnexpectedCause (plainBytes m.payload) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold ciotNotFwdAct
  split <;> first | rfl | (exfalso; omega)

/-- C1) to C3) of case i): a UE registered over both accesses gets the procedure of each
access; the 5G-GUTI is deleted after both de-registrations when both are to the same PLMN or
SNPN. -/
theorem reRegPlanI_both (p : UpuFacts) (h1 : p.registered3gpp = true) (h2 : p.registeredNon3gpp = true)
    (h3 : p.sameNet = true) (he : p.emergencyNon3gpp = false) :
    reRegPlanI p = [.upuReRegistration .via3gpp false, .upuReRegistration .viaNon3gpp false,
      .upuDeleteGutiAfterBoth] := by
  simp [reRegPlanI, h1, h2, h3, he]

theorem reRegPlanI_both_different (p : UpuFacts) (h1 : p.registered3gpp = true)
    (h2 : p.registeredNon3gpp = true) (h3 : p.sameNet = false) (he : p.emergencyNon3gpp = false) :
    reRegPlanI p = [.upuReRegistration .via3gpp true, .upuReRegistration .viaNon3gpp true] := by
  simp [reRegPlanI, h1, h2, h3, he]

theorem reRegPlanI_non3gpp_only (p : UpuFacts) (h1 : p.registered3gpp = false)
    (h2 : p.registeredNon3gpp = true) (he : p.emergencyNon3gpp = true) :
    reRegPlanI p = [.upuReRegistration .viaNon3gppAfterEmergency true] := by
  simp [reRegPlanI, h1, h2, he]

theorem single_total (cfg : UeCfg) (f : DlFacts) (u : UeMm) (m : DlNasTransport) :
    ∃ a ∈ (single cfg f u m).2, a.isDelivery = true ∨ a.isDiscard = true := by
  unfold single
  split
  · exact ⟨.to5gsm m.psi (plainBytes m.payload), by simp, Or.inl rfl⟩
  · exact n1SmWithCause_total f u m _
  · exact ⟨.toSms (plainBytes m.payload), by simp, Or.inl rfl⟩
  · exact ⟨.toLcs .lpp (plainBytes m.payload) m.additionalInfo, by simp, Or.inl rfl⟩
  · exact ⟨.toLcs .slpp (plainBytes m.payload) m.additionalInfo, by simp, Or.inl rfl⟩
  · exact sorActs_total cfg f.sor
  · exact ⟨.uePolicy (plainBytes m.payload), by simp, Or.inl rfl⟩
  · exact upuActs_total f.upu
  · exact ⟨.toLcs .locationServices (plainBytes m.payload) m.additionalInfo, by simp, Or.inl rfl⟩
  · exact ⟨.discard .causeNotExpected, by simp, Or.inr rfl⟩
  · exact ⟨.to5gsm m.psi (plainBytes m.payload), by simp, Or.inl rfl⟩
  · rename_i c _ _
    exact ⟨ciotNotFwdAct m c, by simp, ciotNotFwdAct_delivery m c⟩
  · exact ⟨.upperLayers .serviceLevelAa (plainBytes m.payload), by simp, Or.inl rfl⟩
  · exact ⟨.eventNotification (eventsOf m.payload), by simp, Or.inl rfl⟩
  · exact ⟨.toLcs .uppCmi (plainBytes m.payload) m.additionalInfo, by simp, Or.inl rfl⟩
  · split
    · exact ⟨.lcsNotAuthorized, by simp, Or.inl rfl⟩
    · exact ⟨.discard .causeNotExpected, by simp, Or.inr rfl⟩
  · exact ⟨.discard .nestedMultiple, by simp, Or.inr rfl⟩

theorem entries_total (cfg : UeCfg) (f : DlFacts) (u : UeMm) (e : PayloadEntry)
    (es : List PayloadEntry) :
    ∃ a ∈ (entries cfg f u (e :: es)).2, a.isDelivery = true ∨ a.isDiscard = true := by
  obtain ⟨a, ha, h⟩ := single_total cfg f u (ofEntry e)
  exact ⟨a, by simp only [entries, List.mem_append]; exact Or.inl ha, h⟩

/-- Every received DL NAS TRANSPORT is delivered to an entity of the UE or its content is
discarded with a stated reason. -/
theorem handle_total (cfg : UeCfg) (f : DlFacts) (u : UeMm) (m : DlNasTransport) :
    ∃ a ∈ (handle cfg f u m).2, a.isDelivery = true ∨ a.isDiscard = true := by
  unfold handle
  split
  · rename_i _ _ es _ _
    by_cases hes : es.isEmpty = true
    · exact ⟨.discard .emptyMultiple, by simp [hes], Or.inr rfl⟩
    · obtain ⟨e, es', rfl⟩ : ∃ e es', es = e :: es' := by
        cases es with
        | nil => simp at hes
        | cons e es' => exact ⟨e, es', rfl⟩
      obtain ⟨a, ha, h⟩ := entries_total cfg f u e es'
      exact ⟨a, by simp [hes]; exact Or.inr ha, h⟩
  · exact ⟨.discard .emptyMultiple, by simp, Or.inr rfl⟩
  · obtain ⟨a, ha, h⟩ := single_total cfg f u m
    exact ⟨a, by simp; exact Or.inr ha, h⟩

/-- T3346 is stopped upon reception of any DL NAS TRANSPORT. -/
theorem handle_stops_t3346 (cfg : UeCfg) (f : DlFacts) (u : UeMm) (m : DlNasTransport) :
    DlAct.stopT3346 ∈ (handle cfg f u m).2 := by
  unfold handle
  simp

/-- The timers T3396, T3584 and T3585 that are stopped. -/
theorem timersToStop_length (d : Option Dnn) (s : Option SNssai) : (timersToStop d s).length = 3 := rfl

end Ue

end FiveGLean.TS24501.MM.Transport
