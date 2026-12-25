/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegRequest
import FiveGLean.TS24501.Security.Gaps
import FiveGLean.TS24501.MM.RegAmf
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Properties of the REGISTRATION REQUEST builder and of the AMF side

REGISTRATION REQUEST (`MM/RegRequest.lean`):

* `build_reuses_suci`: while T3519 runs, the stored SUCI is sent and stays stored.
* `selectIdentity_suci_stored`: the SUCI sent while T3519 runs is always the stored one.
* `storeSuci_keeps`: a stored SUCI is never overwritten.
* `requestTimers_no_t3519`: T3519 is not restarted while it runs.
* `gutiChoice_same`, `gutiChoice_equiv`: the 5G-GUTI order (same PLMN or SNPN, then
  equivalent, then any other).
* `emergency_pei`: an emergency registration without 5G-GUTI and SUCI sends the PEI.
* `onboarding_no_nssai`: no requested NSSAI for onboarding services.

AMF (`MM/RegAmf.lean`):

* `handle_retx_le_four`, `amf_retx_run`: the REGISTRATION ACCEPT is retransmitted at
  most four times.
* `onT3550_fifth`: on the fifth expiry of T3550 the procedure is aborted.
* `onDecideReject_noCag`: a UE not supporting CAG never gets cause #76.
* `onLowerLayerFailure_no_accept`: no resend of the ACCEPT after a lower layer failure.
-/

namespace FiveGLean.TS24501.MM.Reg.Request

open FiveGLean.Core FiveGLean.TS24501.Security

theorem selectIdentity_suci_stored (cfg : Config) (u : UeMm) (k : Kind) {s s' : Bytes}
    (hs : u.suci = some s) (h : (selectIdentity cfg u k).identity = .suci s') : s' = s := by
  unfold selectIdentity at h
  simp only [hs] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> simp_all

/-- While T3519 runs with a stored SUCI, with the stored SUCI preempting the
5G-GUTI (implementation choice), the request carries the stored SUCI, which
stays stored. -/
theorem build_reuses_suci (cfg : Config) (u : UeMm) (k : Kind) {s : Bytes}
    (hs : u.suci = some s) (hp : cfg.storedSuciPreempts = true) (hk : k ≠ .snpnOnboarding) :
    (build cfg u k).1.mobileIdentity = .suci s ∧ (build cfg u k).2.suci = some s := by
  have hb : (k == Kind.snpnOnboarding) = false := by cases k <;> simp_all
  simp [build, requestOf, selectIdentity, storeSuci, hs, hp, hb]

/-- A stored SUCI is never overwritten. -/
theorem storeSuci_keeps (cfg : Config) (u : UeMm) (id : MobileIdentity) {s : Bytes}
    (hs : u.suci = some s) : (storeSuci cfg u id).suci = some s := by
  simp [storeSuci, hs]

/-- T3519 is not started while it runs (a stored SUCI exists). -/
theorem requestTimers_no_t3519 (cfg : Config) (u : UeMm) (k : Kind) {s : Bytes}
    (hs : u.suci = some s) (v : Nat) : TimerCmd.start .t3519 v ∉ requestTimers cfg u k := by
  simp [requestTimers, startsT3519, hs]

/-- Any 5G-GUTI of the same PLMN or SNPN that can be indicated is preferred. -/
theorem gutiChoice_same (cfg : Config) (u : UeMm) (onb : Bool)
    (h : ∃ g ∈ heldGutis u, eligible cfg u onb g = true ∧ sameNet cfg u g = true) :
    ∃ x n, gutiChoice cfg u onb = some (x, n) ∧ sameNet cfg u x = true := by
  obtain ⟨g, hg, he, hsn⟩ := h
  have hm : g ∈ (heldGutis u).filter (eligible cfg u onb) := List.mem_filter.mpr ⟨hg, he⟩
  have hsome : (((heldGutis u).filter (eligible cfg u onb)).find? (sameNet cfg u)).isSome = true :=
    List.find?_isSome.mpr ⟨g, hm, hsn⟩
  unfold gutiChoice
  dsimp only
  cases hf : ((heldGutis u).filter (eligible cfg u onb)).find? (sameNet cfg u) with
  | none => simp [hf] at hsome
  | some x => exact ⟨x, _, rfl, List.find?_some hf⟩

/-- With no 5G-GUTI of the same PLMN or SNPN, a 5G-GUTI of an equivalent one is
preferred to any other. -/
theorem gutiChoice_equiv (cfg : Config) (u : UeMm) (onb : Bool)
    (hn : ∀ g ∈ heldGutis u, eligible cfg u onb g = true → sameNet cfg u g = false)
    (h : ∃ g ∈ heldGutis u, eligible cfg u onb g = true ∧ equivNet cfg u g = true) :
    ∃ x n, gutiChoice cfg u onb = some (x, n) ∧ equivNet cfg u x = true := by
  obtain ⟨g, hg, he, hsn⟩ := h
  have hm : g ∈ (heldGutis u).filter (eligible cfg u onb) := List.mem_filter.mpr ⟨hg, he⟩
  have hnone : ((heldGutis u).filter (eligible cfg u onb)).find? (sameNet cfg u) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := List.mem_filter.mp hx
    simp [hn x this.1 this.2]
  have hsome : (((heldGutis u).filter (eligible cfg u onb)).find? (equivNet cfg u)).isSome = true :=
    List.find?_isSome.mpr ⟨g, hm, hsn⟩
  unfold gutiChoice
  dsimp only
  rw [hnone]
  dsimp only
  cases hf : ((heldGutis u).filter (eligible cfg u onb)).find? (equivNet cfg u) with
  | none => simp [hf] at hsome
  | some x => exact ⟨x, _, rfl, List.find?_some hf⟩

/-- An initial registration for emergency services, with neither a 5G-GUTI nor
a SUCI available and not preempted, sends the PEI. -/
theorem emergency_pei (cfg : Config) (u : UeMm) (hu : u.suci = none) (hs : cfg.suci = none)
    (hg : gutiChoice cfg u false = none) (hm : mappedGutiOf cfg = none) :
    (selectIdentity cfg u .emergency).identity = .pei cfg.pei := by
  have hb : (Kind.emergency == Kind.snpnOnboarding) = false := by decide
  simp [selectIdentity, hu, hs, hg, hm, hb]

/-- No requested NSSAI for onboarding services in SNPN. -/
theorem onboarding_no_nssai (cfg : Config) : (requestedNssai cfg .snpnOnboarding).1 = none := by
  simp [requestedNssai]

/-- An emergency registration is not initiated over the current access when the
UE is registered for emergency services over the other access, except for the
handover of an emergency PDU session. -/
theorem mayInitiate_emergency (cfg : Config) (u : UeMm) (h : cfg.registeredEmergencyOtherAccess = true)
    (hh : cfg.handoverEmergencyPdu = false) : mayInitiate cfg u .emergency = false := by
  simp [mayInitiate, h, hh]

/-- In case a) (mapped 5G-GUTI after a registration in S1 mode), the Additional
GUTI IE carries a valid 5G-GUTI the UE holds: one assigned by the same PLMN or SNPN
if there is one, otherwise one of an equivalent PLMN or SNPN if there is one,
otherwise any other one. -/
@[req "REQ-24501-5.5.1.2.2-008" "REQ-24501-5.5.1.2.2-009" "REQ-24501-5.5.1.2.2-010"]
theorem additionalGuti_mapped_case (cfg : Config) (u : UeMm) (k : Kind) (m : Bytes)
    (hm : mappedGutiOf cfg = some m) (hs : cfg.storedSuciPreempts = false) :
    (selectIdentity cfg u k).identity = .mappedGuti m ∧
      (∀ g ∈ heldGutis u, sameNet cfg u g = true →
        ∃ x ∈ heldGutis u, (selectIdentity cfg u k).additionalGuti = some x ∧
          sameNet cfg u x = true) ∧
      ((∀ g ∈ heldGutis u, sameNet cfg u g = false) → ∀ g ∈ heldGutis u, equivNet cfg u g = true →
        ∃ x ∈ heldGutis u, (selectIdentity cfg u k).additionalGuti = some x ∧
          equivNet cfg u x = true) ∧
      ((∀ g ∈ heldGutis u, sameNet cfg u g = false ∧ equivNet cfg u g = false) →
        ∀ g ∈ heldGutis u, ∃ x ∈ heldGutis u, (selectIdentity cfg u k).additionalGuti = some x) := by
  have hid : (selectIdentity cfg u k).identity = .mappedGuti m ∧
      (selectIdentity cfg u k).additionalGuti = additionalGutiOf cfg u := by
    simp [selectIdentity, hm, hs]
  have hnone (p : Bytes → Bool) (h : ∀ g ∈ heldGutis u, p g = false) :
      (heldGutis u).find? p = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp [h x hx]
  refine ⟨hid.1, ?_, ?_, ?_⟩ <;> rw [hid.2] <;> unfold additionalGutiOf <;> dsimp only
  · intro g hg h
    cases hf : (heldGutis u).find? (sameNet cfg u) with
    | none => exact absurd h (by simpa using List.find?_eq_none.mp hf g hg)
    | some x => exact ⟨x, List.mem_of_find?_eq_some hf, rfl, List.find?_some hf⟩
  · intro hn g hg h
    rw [hnone _ hn]
    dsimp only
    cases hf : (heldGutis u).find? (equivNet cfg u) with
    | none => exact absurd h (by simpa using List.find?_eq_none.mp hf g hg)
    | some x => exact ⟨x, List.mem_of_find?_eq_some hf, rfl, List.find?_some hf⟩
  · intro hn g hg
    rw [hnone _ (fun x hx => (hn x hx).1), hnone _ (fun x hx => (hn x hx).2)]
    dsimp only
    cases hl : heldGutis u with
    | nil => simp [hl] at hg
    | cons x l => exact ⟨x, List.mem_cons_self, rfl⟩

/-- The follow-on request indicator is always set for emergency services. -/
theorem followOn_emergency (cfg : Config) (u : UeMm) : (requestOf cfg u .emergency).followOnRequest = true := by
  simp [requestOf]

/-- With a valid 5G NAS security context and non-cleartext IEs to send, the
REGISTRATION REQUEST includes the NAS message container IE, which carries the
entire message ciphered (clause 4.4.6). -/
@[req "REQ-24501-5.5.1.2.2-093"]
theorem nasContainer_carries_whole_request (cfg : Config) (u : UeMm)
    (cipher : Bytes → Bytes) (cleartext whole nonClear : Bytes)
    (hc : (u.acc cfg.access).store.current.isSome = true)
    (hn : cfg.needsNonCleartextIes = true) :
    nasContainerIncluded cfg u = true ∧
      (Gaps.splitInitial cipher (u.acc cfg.access).store.current.isSome .registration cleartext
        whole nonClear none cfg.needsNonCleartextIes).container = some (cipher whole) := by
  simp [nasContainerIncluded, Gaps.splitInitial, hc, hn]

/-- A UE that supports V2X communication over PC5, or both 5G ProSe direct
discovery and direct communication, sets the RSLPVU and RSLPPU bits when it
supports ranging and sidelink positioning with V2X or 5G ProSe capable UEs. -/
@[req "REQ-24501-5.5.1.2.2-154" "REQ-24501-5.5.1.2.2-155"]
theorem rslp_peer_bits (cfg : Config) (k : Kind)
    (_h : cfg.sup.v2xcepc5 = true ∨ cfg.sup.v2xcnpc5 = true ∨
      (cfg.sup.proseDd = true ∧ cfg.sup.proseDc = true)) :
    (capabilityOf cfg k).rslpvu = cfg.sup.rslpvu ∧
      (capabilityOf cfg k).rslppu = cfg.sup.rslppu :=
  ⟨rfl, rfl⟩

/-- A UE with an available default configured NSSAI and no allowed, partially allowed
or configured NSSAI sets the Default configured NSSAI indication bit of the Network
slicing indication IE of the REGISTRATION REQUEST. -/
@[req "REQ-24501-5.5.1.2.2-046"]
theorem requestOf_defaultConfiguredIndication (cfg : Config) (u : UeMm) (k : Kind)
    (hk : k ≠ .snpnOnboarding)
    (hp : (!cfg.nssai.intended.isEmpty && cfg.nssai.intended.all cfg.nssai.pending.contains) = false)
    (he : cfg.nssai.allowed ++ cfg.nssai.partiallyAllowed ++ cfg.nssai.configured = [])
    (hd : cfg.nssai.defaultConfigured.filter (fun s => !cfg.nssai.timeUnavailable s) ≠ []) :
    (requestOf cfg u k).defaultConfiguredNssaiIndication = some true := by
  have ht : ∀ l : List Bytes, l ≠ [] → (l.eraseDups.take maxRequestedNssai).isEmpty = false := by
    intro l hl
    cases l with
    | nil => exact absurd rfl hl
    | cons a t => simp [List.eraseDups_cons, maxRequestedNssai]
  have hk' : (k == .snpnOnboarding) = false := by simpa using hk
  simp only [requestOf, requestedNssai, hk', hp, he, ht _ hd, List.isEmpty_nil, ite_true,
    Bool.false_eq_true, ite_false]

/-- Without a valid 5G NAS security context the REGISTRATION REQUEST is sent without
the NAS message container IE. -/
@[req "REQ-24501-5.5.1.2.2-091"]
theorem requestOf_no_container_without_context (cfg : Config) (u : UeMm) (k : Kind)
    (h : (u.acc cfg.access).store.current = none) :
    (requestOf cfg u k).nasMessageContainer = false := by
  simp [requestOf, nasContainerIncluded, h]

/-- A UE with no non-cleartext IE to send sends the REGISTRATION REQUEST without the
NAS message container IE. -/
@[req "REQ-24501-5.5.1.2.2-094"]
theorem requestOf_no_container_cleartext_only (cfg : Config) (u : UeMm) (k : Kind)
    (h : cfg.needsNonCleartextIes = false) :
    (requestOf cfg u k).nasMessageContainer = false := by
  simp [requestOf, nasContainerIncluded, h]

end FiveGLean.TS24501.MM.Reg.Request

namespace FiveGLean.TS24501.MM.Reg.Amf

open FiveGLean.Core

/-- The retransmission counter of a pending ACCEPT is at most four. -/
def RetxOk (s : AmfReg) : Prop :=
  match s.phase with
  | .awaitingComplete _ _ _ r _ => r ≤ 4
  | _ => True

theorem RetxOk_ite {X : Type} (p : Prop) [Decidable p] (a b : AmfReg × X)
    (ha : RetxOk a.1) (hb : RetxOk b.1) : RetxOk (if p then a else b).1 := by
  split <;> assumption

theorem onRequest_retx (cfg : Config) (s : AmfReg) (t : RegType) (ies : Bytes) (c : Option Bytes) (v : Verdict)
    (h : RetxOk s) : RetxOk (onRequest cfg s t ies c v).1 := by
  unfold onRequest
  repeat' split
  all_goals (try apply RetxOk_ite)
  all_goals (try simp_all [RetxOk, reject, startProcessing, afterReject])

theorem onT3550_retx (cfg : Config) (s : AmfReg) (h : RetxOk s) : RetxOk (onT3550 cfg s).1 := by
  unfold onT3550
  split <;> (try split) <;> simp_all [RetxOk, maxRetx] <;> omega

theorem onAccept_retx (cfg : Config) (s : AmfReg) (v : AcceptView) (ies : Bytes) (n o : Bool)
    (h : RetxOk s) : RetxOk (onAccept cfg s v ies n o).1 := by
  unfold onAccept
  split <;> (try split) <;> simp_all [RetxOk]

theorem handle_retx_le_four (cfg : Config) (tc : TCtx AmfTimer) (s : AmfReg) (e : TEvent In AmfTimer)
    (h : RetxOk s) : RetxOk (handle cfg tc s e).1 := by
  unfold handle
  split
  · exact onRequest_retx _ _ _ _ _ _ h
  · split <;> simp_all [RetxOk]
  · unfold onDeregistration; split <;> simp_all [RetxOk]
  · unfold onStartCommon; split <;> simp_all [RetxOk]
  · split <;> simp_all [RetxOk]
  · exact onAccept_retx _ _ _ _ _ _ h
  · unfold onDecideReject; split <;> simp_all [RetxOk, reject, afterReject]
  · split <;> (try split) <;> simp_all [RetxOk]
  · unfold onLowerLayerFailure; split <;> simp_all [RetxOk]
  · unfold onOldGutiUsed; split <;> simp_all [RetxOk]
  · simp_all [RetxOk]
  · exact onT3550_retx _ _ h
  · exact h

theorem amf_retx_run (cfg : Config) (ord : ExpiryOrder AmfTimer) (is : List (TInput In)) :
    RetxOk ((((amf cfg).toMachine ord).run ((amf cfg).toMachine ord).init is).1.st) :=
  TimedMachine.invariant_of_handle (P := RetxOk)
    (fun tc s e hs => handle_retx_le_four cfg tc s e hs) (by simp [amf, init, RetxOk]) ord is

/-- On the fifth expiry of T3550 the procedure is aborted, the AMF enters
5GMM-REGISTERED and the ACCEPT is not resent. -/
theorem onT3550_fifth (cfg : Config) (s : AmfReg) {a b c d} (h : s.phase = .awaitingComplete a b c maxRetx d) :
    (onT3550 cfg s).1.st = .registered ∧ (onT3550 cfg s).1.phase = .idle ∧
      (∀ m, Out.dl m ∉ (onT3550 cfg s).2.2) := by
  simp [onT3550, h, maxRetx]

/-- Before the fifth expiry the ACCEPT is retransmitted and T3550 restarted, with
the counter incremented. -/
theorem onT3550_retransmit (cfg : Config) (s : AmfReg) {a b c r d} (h : s.phase = .awaitingComplete a b c r d)
    (hr : r < maxRetx) :
    (onT3550 cfg s).2.2 = [.dl (.accept b c)] ∧ (onT3550 cfg s).2.1 = [.start .t3550 (cfg.timers .t3550)] ∧
      (onT3550 cfg s).1.phase = .awaitingComplete a b c (r + 1) d := by
  simp [onT3550, h, hr]

/-- A UE that does not support CAG is not rejected with cause #76 (case j),
whatever the caller's `dueToCag` flag: the replacement cause differs from #76 by
construction. -/
theorem onDecideReject_noCag (cfg : Config) (s : AmfReg) {k ies} (h : s.phase = .processing k ies false)
    (cause : Nat) :
    ∃ c', (onDecideReject cfg s cause).2.2 = [.dl (.reject c' [])] ∧ (cause = 76 → c' ≠ 76) := by
  by_cases h76 : cause = 76
  · exact ⟨cfg.nonCagCause, by simp [onDecideReject, h, reject, h76], fun _ => cfg.nonCagCause_ne⟩
  · exact ⟨cause, by simp [onDecideReject, h, reject, h76], fun h' => absurd h' h76⟩

/-- After a lower layer failure the ACCEPT is not resent. -/
theorem onLowerLayerFailure_no_accept (s : AmfReg) (m : Dl) : Out.dl m ∉ (onLowerLayerFailure s).2.2 := by
  unfold onLowerLayerFailure
  split <;> (try split) <;> simp

end FiveGLean.TS24501.MM.Reg.Amf
