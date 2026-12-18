/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Notification

/-!
# Properties of the paging and notification procedures

Paging (`Paging.lean`):

* `decide_not_page_blocked`: the network never pages to re-establish non-3GPP
  user-plane resources when all 3GPP PDU sessions are control plane only or the
  S-NSSAIs are not allowed (a "shall not").
* `decide_not_page_all_restricted`: with "All paging is restricted" and the
  restriction applied, there is no paging.
* `cagProvided_emergency`: no CAG information with an emergency PDU session.
* `Paging.amf_repage_le`, `Paging.amf_terminates`: reinitiated pagings are bounded
  by `maxRepage`, and repeated T3513 expiries end the procedure.
* `ueActions_head`: the UE always stops T3346 first.

Notification (`Notification.lean`):

* `Notification.amf_retx_le_four`: a NOTIFICATION is retransmitted at most four
  times (five transmissions).
* `Notification.amf_terminates`: five consecutive T3565 expiries end the
  procedure.
* `Notification.decide_cpOnly`, `Notification.decide_voice`: the two "shall not" of
  clause 5.6.3.1.
* `Notification.trigger_starts_t3565`, `Notification.response_stops_t3565`.
* `Notification.mem_released`: an active single access PDU session of 3GPP access
  that the UE does not list is released.
-/

namespace FiveGLean.TS24501.MM.Notif

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Paging -/

/-- The network shall not page to re-establish non-3GPP user-plane resources if all
3GPP PDU sessions are control plane only or the S-NSSAIs are not allowed. -/
theorem decide_not_page_blocked (cfg : AmfConfig) (f : PageFacts)
    (h1 : f.reestablishNon3gppUp = true) (h2 : f.all3gppCpOnly = true ∨ f.nssaiNotAllowed = true)
    (r : PageReq) : decide cfg f ≠ .page r := by
  unfold decide
  by_cases hi : f.idle3gpp = true
  · have : (f.reestablishNon3gppUp && (f.all3gppCpOnly || f.nssaiNotAllowed)) = true := by
      rcases h2 with h | h <;> simp [h1, h]
    simp [hi, this]
  · simp at hi
    simp [hi]

/-- With "All paging is restricted" applied by the AMF, the UE is not paged. -/
theorem decide_not_page_all_restricted (cfg : AmfConfig) (f : PageFacts)
    (hc : cfg.applyRestriction = true) (hr : f.restriction = some .allRestricted)
    (r : PageReq) : decide cfg f ≠ .page r := by
  unfold decide restrictedBy
  have hx : (cfg.applyRestriction && (match f.restriction with
      | some r => !r.permits f.pending | none => false)) = true := by
    simp [hc, hr, Restriction.permits, Restriction.permitsWith]
  by_cases hi : f.idle3gpp = true
  · by_cases hb : (f.reestablishNon3gppUp && (f.all3gppCpOnly || f.nssaiNotAllowed)) = true
    · simp [hi, hb]
    · simp [hi, hb, hc, hr, Restriction.permits, Restriction.permitsWith]
  · simp at hi; simp [hi]

/-- No CAG information is provided with an active emergency PDU session. -/
theorem cagProvided_emergency (cfg : AmfConfig) : cagProvided cfg true = false := by
  simp [cagProvided]

/-- A page that the AMF decides carries the non-3GPP association of the pending
data. -/
theorem decide_page_nonThreeGpp (cfg : AmfConfig) (f : PageFacts) (r : PageReq)
    (h : decide cfg f = .page r) : r.nonThreeGppAssoc = f.nonThreeGppAssoc := by
  unfold decide at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp at h; subst h; rfl

/-- A response with a successful integrity check stops T3513, whatever else holds. -/
theorem stopsT3513_of_integrity (r : Response) (h : r.integrityOk = true) : r.stopsT3513 = true := by
  simp [Response.stopsT3513, h]

/-- An unprotected response with none of the exceptions leaves T3513 running. -/
theorem not_stopsT3513 (r : Response) (h1 : r.integrityOk = false) (h2 : r.emergencyReg = false)
    (h3 : r.emergencyPdu = false) (h4 : r.mobilityRegSecured = false) : r.stopsT3513 = false := by
  simp [Response.stopsT3513, h1, h2, h3, h4]

/-- The UE stops T3346 first on a paging indication. -/
theorem ueActions_head (cfg : UeConfig) (id : PagingId) (a : Access) (c : Option Nat) (f : UeFacts) :
    (ueActions cfg id a c f).head? = some .stopT3346 := rfl

/-- A TMGI that does not match a joined multicast MBS session gets no response. -/
theorem tmgi_not_joined (cfg : UeConfig) (a : Access) (c : Option Nat) (f : UeFacts)
    (h : f.tmgiJoined = false) :
    ueActions cfg .tmgi a c f = [.stopT3346, .ignore .notForUe] := by
  simp [ueActions, decideReaction, h]

/-- A UE in 5GMM-CONNECTED mode over non-3GPP access does not respond to a paging
for non-3GPP access. -/
theorem no_response_connected_non3gpp (f : UeFacts) (h : f.connectedNon3gpp = true) :
    respondAccess f .nonThreeGpp = [.ignore .connectedNon3gpp] := by
  simp [respondAccess, h]

namespace Paging

/-- The number of reinitiated pagings never exceeds `maxRepage`. -/
theorem amf_repage_le (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfPaging)
    (e : TEvent AmfIn AmfTimer) (hs : ∀ o, s.ongoing = some o → o.repage ≤ cfg.maxRepage) :
    ∀ o, (amfHandle cfg tc s e).1.ongoing = some o → o.repage ≤ cfg.maxRepage := by
  intro o ho
  unfold amfHandle at ho
  split at ho
  · split at ho
    · exact hs o ho
    · split at ho
      · simp [startPaging] at ho; subst ho; simp
      · split at ho
        · simp [startPaging] at ho; subst ho; simp
        · exact hs o ho
  · split at ho
    · split at ho
      · simp at ho
      · exact hs o ho
    · exact hs o ho
  · split at ho
    · simp at ho
    · exact hs o ho
  · split at ho
    · rename_i o' h'
      split at ho
      · rename_i hc
        simp at ho; subst ho
        simp at hc; simp; omega
      · simp at ho
    · exact hs o ho
  · exact hs o ho

/-- Iterate a function. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iter f n (f s)

/-- One expiry of T3513. -/
def expire (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfPaging) : AmfPaging :=
  (amfHandle cfg tc s (.expiry .t3513)).1

theorem expire_none (cfg : AmfConfig) (tc : TCtx AmfTimer) : expire cfg tc ⟨none⟩ = ⟨none⟩ := by
  simp [expire, amfHandle]

theorem iter_none (cfg : AmfConfig) (tc : TCtx AmfTimer) :
    ∀ k, iter (expire cfg tc) k ⟨none⟩ = ⟨none⟩ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iter, expire_none]
    exact ih

/-- Repeated expiries of T3513 end the paging procedure: after at most
`maxRepage + 1` expiries, no paging is ongoing. -/
theorem amf_terminates (cfg : AmfConfig) (tc : TCtx AmfTimer) :
    ∀ d (s : AmfPaging) (o : Ongoing), s.ongoing = some o → o.repage + d = cfg.maxRepage →
      (iter (expire cfg tc) (d + 1) s).ongoing = none := by
  intro d
  induction d with
  | zero =>
    intro s o ho hd
    have : ¬ o.repage < cfg.maxRepage := by omega
    simp [iter, expire, amfHandle, ho, this]
  | succ d ih =>
    intro s o ho hd
    by_cases hr : cfg.reinitiate = true
    · have h1 : expire cfg tc s = ⟨some ⟨o.req, o.repage + 1⟩⟩ := by
        have : o.repage < cfg.maxRepage := by omega
        simp [expire, amfHandle, ho, hr, this]
      simp only [iter, h1]
      exact ih _ ⟨o.req, o.repage + 1⟩ rfl (by simp; omega)
    · have h1 : expire cfg tc s = ⟨none⟩ := by
        have : cfg.reinitiate = false := by simpa using hr
        simp [expire, amfHandle, ho, this]
      simp only [iter, h1, expire_none]
      rw [iter_none]

end Paging

namespace Notification

/-- A NOTIFICATION is retransmitted at most four times. -/
theorem amf_retx_le_four (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfNotif)
    (e : TEvent AmfIn AmfTimer) (hs : ∀ k n, s.pending = some (k, n) → n ≤ 4) :
    ∀ k n, (amfHandle cfg tc s e).1.pending = some (k, n) → n ≤ 4 := by
  intro k n hp
  unfold amfHandle at hp
  split at hp
  · split at hp <;> (try split at hp) <;> (try split at hp) <;> (try split at hp) <;> first | exact hs k n hp | (simp at hp; have := hp.2; omega) | simp at hp
  · split at hp <;> first | exact hs k n hp | simp at hp
  · split at hp <;> first | exact hs k n hp | simp at hp
  · simp at hp
  · split at hp <;> first | exact hs k n hp | simp at hp
  · split at hp
    · rename_i q hq
      split at hp
      · rename_i hlt
        simp at hp; omega
      · simp at hp
    · exact hs k n hp
  · exact hs k n hp

/-- One expiry of T3565. -/
def expire (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfNotif) : AmfNotif :=
  (amfHandle cfg tc s (.expiry .t3565)).1

/-- Iterate a function. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iter f n (f s)

/-- A retransmission: with `n < 4` retransmissions so far, an expiry sends the
NOTIFICATION again and restarts T3565. -/
theorem expire_retransmit (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfNotif) (k : Kind)
    (n : Nat) (hp : s.pending = some (k, n)) (hn : n < 4) :
    amfHandle cfg tc s (.expiry .t3565) =
      (⟨some (k, n + 1)⟩, [.start .t3565 cfg.t3565], [.notification k.via k.accessType]) := by
  simp [amfHandle, hp, hn]

/-- On the fifth expiry the procedure is aborted. -/
theorem expire_abort (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfNotif) (k : Kind)
    (hp : s.pending = some (k, 4)) :
    amfHandle cfg tc s (.expiry .t3565) = (⟨none⟩, [], .aborted :: abortActions cfg k) := by
  simp [amfHandle, hp]

theorem expire_none (cfg : AmfConfig) (tc : TCtx AmfTimer) : expire cfg tc ⟨none⟩ = ⟨none⟩ := by
  simp [expire, amfHandle]

/-- Five expiries end the procedure, from any state with a procedure in progress
(`d + n = 4` for `n` retransmissions so far). -/
theorem amf_terminates (cfg : AmfConfig) (tc : TCtx AmfTimer) :
    ∀ d (s : AmfNotif) (k : Kind) (n : Nat), s.pending = some (k, n) → n + d = 4 →
      (iter (expire cfg tc) (d + 1) s).pending = none := by
  intro d
  induction d with
  | zero =>
    intro s k n hp hd
    have : n = 4 := by omega
    subst this
    simp [iter, expire, amfHandle, hp]
  | succ d ih =>
    intro s k n hp hd
    have h1 : expire cfg tc s = ⟨some (k, n + 1)⟩ := by
      have : n < 4 := by omega
      simp [expire, amfHandle, hp, this]
    simp only [iter, h1]
    exact ih _ k (n + 1) rfl (by omega)

/-- A started procedure terminates after five expiries of T3565. -/
theorem amf_terminates_from_start (cfg : AmfConfig) (tc : TCtx AmfTimer) (k : Kind) :
    (iter (expire cfg tc) 5 ⟨some (k, 0)⟩).pending = none :=
  amf_terminates cfg tc 4 _ k 0 rfl rfl

/-- The NOTIFICATION shall not be used to re-establish non-3GPP user-plane resources
over 3GPP access if all 3GPP PDU sessions are control plane only. -/
theorem decide_cpOnly (cfg : AmfConfig) (f : Facts) (hk : f.kind = .overThreeGpp)
    (h1 : f.reestablishNon3gppUp = true) (h2 : f.all3gppCpOnly = true) :
    decide cfg f ≠ none := by
  unfold decide
  by_cases hm : f.modesOk = true <;> simp [hm, hk, h1, h2]

/-- The NOTIFICATION shall not be used over non-3GPP access for voice service data
when the MUSIM UE supports and the network indicated the paging indication for voice
services. -/
theorem decide_voice (cfg : AmfConfig) (f : Facts) (hk : f.kind = .overNonThreeGpp)
    (hv : f.pending.isVoiceData = true) (h1 : f.musimVoiceInd = true) (h2 : f.netVoiceInd = true) :
    decide cfg f ≠ none := by
  have hb : voiceBlocked f = true := by simp [voiceBlocked, hv, h1, h2]
  unfold decide
  by_cases hm : f.modesOk = true <;> by_cases hu : f.unavailable = true <;> simp [hm, hu, hk, hb]

/-- With "All paging is restricted" applied, no NOTIFICATION is sent in case b. -/
theorem decide_all_restricted (cfg : AmfConfig) (f : Facts) (hk : f.kind = .overNonThreeGpp)
    (hc : cfg.applyRestriction = true) (hr : f.restriction = some .allRestricted) :
    decide cfg f ≠ none := by
  have hx : restricted cfg f = true := by
    simp [restricted, hc, hr, Restriction.permitsWith]
  unfold decide
  by_cases hm : f.modesOk = true <;> by_cases hu : f.unavailable = true <;>
    by_cases hb : voiceBlocked f = true <;> simp [hm, hu, hk, hb, hx]

/-- Sending a NOTIFICATION starts T3565. -/
theorem trigger_starts_t3565 (cfg : AmfConfig) (tc : TCtx AmfTimer) (f : Facts)
    (hd : decide cfg f = none) :
    amfHandle cfg tc ⟨none⟩ (.input (.trigger f)) =
      (⟨some (f.kind, 0)⟩, [.start .t3565 cfg.t3565],
        [.notification f.kind.via f.kind.accessType]) := by
  simp [amfHandle, hd]

/-- A NOTIFICATION RESPONSE stops T3565. -/
theorem response_stops_t3565 (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfNotif) (p : Kind × Nat)
    (hp : s.pending = some p) (st : Option (List Nat)) :
    (amfHandle cfg tc s (.input (.response st))).1.pending = none ∧
      TimerCmd.stop .t3565 ∈ (amfHandle cfg tc s (.input (.response st))).2.1 := by
  simp [amfHandle, hp]

/-- A DEREGISTRATION REQUEST during the procedure stops T3565 and proceeds with the
de-registration. -/
theorem dereg_stops_t3565 (cfg : AmfConfig) (tc : TCtx AmfTimer) (s : AmfNotif) (p : Kind × Nat)
    (hp : s.pending = some p) :
    amfHandle cfg tc s (.input .deregistrationRequest) = (⟨none⟩, [.stop .t3565], [.proceedDeregistration]) := by
  simp [amfHandle, hp]

/-- An active single access PDU session of 3GPP access that the UE does not list
as active is locally released. -/
theorem mem_released (pdus : List Pdu) (ue : List Nat) (p : Pdu) (hp : p ∈ pdus)
    (hma : p.ma = false) (ha : p.active = true) (h3 : p.on3gpp = true) (hn : p.psi ∉ ue) :
    p.psi ∈ (syncPdus pdus ue).released := by
  simp only [syncPdus, List.mem_map, List.mem_append, List.mem_filter]
  refine ⟨p, Or.inl ⟨⟨hp, ?_⟩, ?_⟩, rfl⟩
  · simp [ha, h3, hn]
  · simp [hma]

/-- A PDU session that the UE lists as active is never released. -/
theorem not_released_of_listed (pdus : List Pdu) (ue : List Nat) (psi : Nat) (h : psi ∈ ue) :
    psi ∉ (syncPdus pdus ue).released ∧ psi ∉ (syncPdus pdus ue).upReleased := by
  constructor <;>
  · simp only [syncPdus, List.mem_map, List.mem_append, List.mem_filter]
    rintro ⟨p, hp, rfl⟩
    simp_all

/-- The UE stops T3346 first on a NOTIFICATION. -/
theorem ueOuts_head (cfg : UeConfig) (t : Access) (f : UeNotifFacts) :
    (ueOuts cfg t f).head? = some (.action .stopT3346) := rfl

/-- In case a the UE initiates a service request over 3GPP access. -/
theorem ueOuts_caseA (cfg : UeConfig) (f : UeNotifFacts) :
    ueOuts cfg .nonThreeGpp f = [.action .stopT3346, .action (.serviceRequest .threeGpp f.base.cpCiot)] := rfl

/-- A UE with the unavailability period activated answers with inability. -/
theorem unavailability_responds (cfg : UeConfig) (f : UeNotifFacts) (h : f.unavailability = true) :
    ueOuts cfg .threeGpp f = [.action .stopT3346, .response none] := by
  simp [ueOuts, reactCaseB, h]

end Notification

end FiveGLean.TS24501.MM.Notif
