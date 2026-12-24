/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegAccept

/-!
# Network slicing information in the REGISTRATION ACCEPT (clauses 5.5.1.2.4 and 5.5.1.3.4)

Sentences whose conditions are computed by the helpers of the NSSAI IEs and of the
UE's storage actions, stated on `Reg.Accept.nssaiIes` (AMF) and
`Reg.Accept.nssaiActions` (UE). Both are also the rules of the registration
procedure for mobility and periodic update.
-/

namespace FiveGLean.TS24501.MM.AcceptNssaiClauses

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Reg.Accept

theorem someIfNonempty_getD {α : Type} (l : List α) : (someIfNonempty l).getD [] = l := by
  cases l <;> rfl

/-- An S-NSSAI of the allowed NSSAI is not one of the replaced S-NSSAIs outside their
area of service, unless it is an alternative S-NSSAI. -/
theorem mem_allowedList (s : SliceCfg) (f : ReqFacts) (x : Bytes) (h : x ∈ allowedList s f) :
    x ∉ s.replacedOutsideAos ∨ x ∈ alternativeSnssais s f := by
  have split : ∀ (b : Bool) (sel alt : List Bytes),
      x ∈ (if b then sel ++ alt else sel) → x ∈ sel ∨ x ∈ alt := by
    intro b sel alt h
    cases b
    · exact Or.inl h
    · exact List.mem_append.1 h
  unfold allowedList at h
  rcases split _ _ _ h with h | h
  · exact Or.inl (of_decide_eq_true (List.mem_filter.1 h).2)
  · exact Or.inr (List.mem_filter.1 h).1

/-- Within the NSSRG restrictions, an alternative S-NSSAI that is not already in the
partially allowed NSSAI is in the allowed NSSAI. -/
theorem alternative_mem_allowedList (s : SliceCfg) (f : ReqFacts) (x : Bytes)
    (hg : ∀ l, s.nssrgCommon l = true) (hx : x ∈ alternativeSnssais s f)
    (hp : x ∉ s.partiallyAllowed) : x ∈ allowedList s f := by
  unfold allowedList
  dsimp only
  simp only [hg, ite_true]
  rw [List.mem_append]
  exact (Classical.em _).elim Or.inl
    (fun hs => Or.inr (List.mem_filter.2 ⟨hx, Bool.and_eq_true_iff.2 ⟨decide_eq_true hs, decide_eq_true hp⟩⟩))

/-! ## AMF -/

/-- All default S-NSSAIs are subject to NSSAA without a successful procedure and no
S-NSSAI of the requested NSSAI is allowed (or none was requested): the "NSSAA to be
performed" indicator is set. An alternative S-NSSAI would be an allowed one, so none
is provided. -/
@[req "REQ-24501-5.5.1.2.4-163" "REQ-24501-5.5.1.3.4-189"]
theorem nssaa_for_default_snssais (c : AmfConfig) (f : ReqFacts) (hk : f.kind ≠ .snpnOnboarding)
    (hc : f.caps.nssaa = true) (hreq : allowedFromRequested c.slice f = [])
    (hne : c.slice.defaultSnssais ≠ [])
    (hall : ∀ x ∈ c.slice.defaultSnssais, x ∈ c.slice.nssaaSubject ∧ x ∉ c.slice.nssaaSucceeded)
    (halt : alternativeSnssais c.slice f = []) :
    (nssaiIes c f).nssaaToBePerformed = true := by
  have hnon : nonNssaa c.slice c.slice.defaultSnssais = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    simp [(hall x hx).1, (hall x hx).2]
  have hallowed : allowedList c.slice f = [] := by
    simp [allowedList, hreq, hk, hnon, halt]
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hp : x ∈ pendingList c.slice f := by
    have hd : x ∈ pendingDefaults c.slice f := by
      simp [pendingDefaults, defaultFallback, hreq, hk, hx, (hall x hx).1, (hall x hx).2]
    simp [pendingList, hc, List.mem_eraseDups, hd]
  have hpne : (pendingList c.slice f).isEmpty = false := by
    cases h : pendingList c.slice f with
    | nil => rw [h] at hp; cases hp
    | cons _ _ => rfl
  simp [nssaiIes, hallowed, hpne]

/-- A requested S-NSSAI is not available now according to the S-NSSAI time validity
information but will be again, for a UE supporting that information: the configured
NSSAI and the time validity information are sent. -/
@[req "REQ-24501-5.5.1.2.4-188"]
theorem time_validity_available (c : AmfConfig) (f : ReqFacts) (x : Bytes)
    (hx : x ∈ c.slice.timeUnavailable) (hr : x ∈ f.requestedNssai.getD [])
    (hc : f.caps.timeValidity = true) :
    (nssaiIes c f).configured.isSome = true ∧ (nssaiIes c f).timeValidity.isSome = true := by
  have hu : x ∈ timeUnavailableRequested c.slice f := by
    simp [timeUnavailableRequested, hx, hr]
  have hne : (timeUnavailableRequested c.slice f).isEmpty = false := by
    cases h : timeUnavailableRequested c.slice f with
    | nil => rw [h] at hu; cases hu
    | cons _ _ => rfl
  have hany : c.slice.timeUnavailable.any (· ∈ f.requestedNssai.getD []) = true :=
    List.any_eq_true.2 ⟨x, hx, by simpa using hr⟩
  constructor
  · simp only [nssaiIes, configuredIe, hc, hne, Bool.not_false, Bool.and_self, ite_true]
    split <;> split <;> rfl
  · simp only [nssaiIes, hc, hany, ite_true]
    rfl

/-- The AMF provides alternative S-NSSAIs to a UE supporting network slice
replacement, within the NSSRG restrictions: the Alternative NSSAI IE is included, each
alternative S-NSSAI is in the allowed NSSAI or already in the partially allowed NSSAI,
and in the Configured NSSAI IE if it is not already in the configured NSSAI. -/
@[req "REQ-24501-5.5.1.2.4-202"]
theorem alternative_included (c : AmfConfig) (f : ReqFacts) (hc : f.caps.sliceReplacement = true)
    (hm : alternativeSnssais c.slice f ≠ []) (hg : ∀ l, c.slice.nssrgCommon l = true) :
    (nssaiIes c f).alternative.isSome = true ∧
    ∀ x ∈ alternativeSnssais c.slice f,
      (x ∈ (nssaiIes c f).allowed.getD [] ∨ x ∈ c.slice.partiallyAllowed) ∧
      (x ∉ (if c.slice.hasNssrg && !f.caps.nssrg then c.slice.configuredWithoutNssrg
            else c.slice.configured).filter (· ∉ c.slice.neverAvailable) →
        ∃ l, (nssaiIes c f).configured = some l ∧ x ∈ l) := by
  have hne : c.slice.alternative.isEmpty = false := by
    cases h : c.slice.alternative with
    | nil => exact absurd (by simp [alternativeSnssais, h]) hm
    | cons _ _ => rfl
  refine ⟨by simp [nssaiIes, alternativeIe, hc, hne], fun x hx => ⟨?_, fun hn => ?_⟩⟩
  · simp only [nssaiIes, someIfNonempty_getD]
    by_cases hp : x ∈ c.slice.partiallyAllowed
    · exact Or.inr hp
    · exact Or.inl (alternative_mem_allowedList c.slice f x hg hx hp)
  · have hmiss : x ∈ (alternativeSnssais c.slice f).filter
        (· ∉ (if c.slice.hasNssrg && !f.caps.nssrg then c.slice.configuredWithoutNssrg
              else c.slice.configured).filter (· ∉ c.slice.neverAvailable)) :=
      List.mem_filter.2 ⟨hx, decide_eq_true hn⟩
    have hmne : ((alternativeSnssais c.slice f).filter
        (· ∉ (if c.slice.hasNssrg && !f.caps.nssrg then c.slice.configuredWithoutNssrg
              else c.slice.configured).filter (· ∉ c.slice.neverAvailable))).isEmpty = false := by
      revert hmiss
      generalize (alternativeSnssais c.slice f).filter _ = m
      cases m with
      | nil => intro h; cases h
      | cons _ _ => intro _; rfl
    refine ⟨_, ?_, List.mem_append_right ((if c.slice.hasNssrg && !f.caps.nssrg then
        c.slice.configuredWithoutNssrg else c.slice.configured).filter
        (· ∉ c.slice.neverAvailable)) hmiss⟩
    simp only [nssaiIes, configuredIe, hmne, Bool.not_false, Bool.or_true, ite_true]

/-- A replaced S-NSSAI outside its area of service is excluded from the allowed NSSAI
and from the partially allowed NSSAI. -/
@[req "REQ-24501-5.5.1.2.4-206"]
theorem replaced_excluded (c : AmfConfig) (f : ReqFacts) (x : Bytes)
    (hx : x ∈ c.slice.replacedOutsideAos) (ha : x ∉ alternativeSnssais c.slice f) :
    x ∉ (nssaiIes c f).allowed.getD [] ∧ x ∉ (nssaiIes c f).partiallyAllowed.getD [] := by
  constructor
  · simp only [nssaiIes, someIfNonempty_getD]
    exact fun h => (mem_allowedList c.slice f x h).elim (fun h => h hx) ha
  · simp only [nssaiIes]
    split
    · simp [someIfNonempty_getD, List.mem_filter, hx]
    · simp

/-! ## UE -/

/-- The received pending NSSAI is stored for the registered network and for each
equivalent PLMN that has a TAI in the registration area. -/
@[req "REQ-24501-5.5.1.2.4-214" "REQ-24501-5.5.1.3.4-233"]
theorem pending_equivalent (cfg : UeConfig) (m : RegistrationAccept) (l : List Bytes)
    (p : Bytes) (t : Bytes) (hl : m.pendingNssai = some l) (hp : p ∈ m.equivalentPlmns.getD [])
    (ht : t ∈ m.taiList.getD []) (htp : cfg.taiPlmn t = p) :
    ∃ nets, .storePendingNssai nets l ∈ nssaiActions cfg m ∧ p ∈ nets ∧ cfg.registeredNet ∈ nets := by
  refine ⟨nssaiNetsOf cfg m, by simp [nssaiActions, hl], ?_, by simp [nssaiNetsOf, List.mem_eraseDups]⟩
  simp only [nssaiNetsOf, List.mem_eraseDups, List.mem_cons, List.mem_filter, List.any_eq_true]
  exact Or.inr ⟨hp, t, ht, by simpa using htp⟩

/-- The received allowed NSSAI is stored in the allowed NSSAI of each equivalent PLMN
that has a TAI in the registration area. -/
@[req "REQ-24501-5.5.1.2.4-239" "REQ-24501-5.5.1.3.4-262"]
theorem allowed_equivalent (cfg : UeConfig) (m : RegistrationAccept) (l : List Bytes)
    (p : Bytes) (t : Bytes) (hl : m.allowedNssai = some l) (hp : p ∈ m.equivalentPlmns.getD [])
    (ht : t ∈ m.taiList.getD []) (htp : cfg.taiPlmn t = p) :
    ∃ nets, .storeAllowedNssai nets (m.taiList.getD []) l ∈ nssaiActions cfg m ∧ p ∈ nets := by
  refine ⟨nssaiNetsOf cfg m, by simp [nssaiActions, hl], ?_⟩
  simp only [nssaiNetsOf, List.mem_eraseDups, List.mem_cons, List.mem_filter, List.any_eq_true]
  exact Or.inr ⟨hp, t, ht, by simpa using htp⟩

/-- No pending NSSAI and no "NSSAA to be performed" indicator: the pending NSSAI is
deleted for the current network and all its equivalent PLMNs. -/
@[req "REQ-24501-5.5.1.2.4-215" "REQ-24501-5.5.1.3.4-234"]
theorem pending_deleted (cfg : UeConfig) (m : RegistrationAccept) (hn : m.pendingNssai = none)
    (hi : m.registrationResult.nssaaToBePerformed = false) :
    ∃ nets, .deletePendingNssai nets ∈ nssaiActions cfg m ∧ cfg.registeredNet ∈ nets ∧
      ∀ p ∈ m.equivalentPlmns.getD [], p ∈ nets := by
  refine ⟨equivalentNetsOf cfg m, by simp [nssaiActions, hn, hi], ?_, fun p hp => ?_⟩
  · simp [equivalentNetsOf, List.mem_eraseDups]
  · simp [equivalentNetsOf, List.mem_eraseDups, hp]

end FiveGLean.TS24501.MM.AcceptNssaiClauses
