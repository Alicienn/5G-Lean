/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.GucuUe
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Properties of the generic UE configuration update procedure

Network side:
* `amf_retx_le_four`, `amf_retx_run`: the AMF never has a command with more than four
  retransmissions (clause 5.4.4.6 a).
* `expiry_aborts`, `expiry_retransmits`: T3555 expiry retransmits and restarts T3555
  while below the bound, and aborts afterwards; `terminates`: after five expiries
  without other events a pending procedure has ended.
* `build_ack`, `build_onboarding`, `build_cag_not_extended`: acknowledgement is
  requested unless only NITZ is included; no NSSAI towards an onboarding UE; no
  Extended CAG information list IE for a UE that does not support it.
* `commit_guti`, `dual_guti`: the COMPLETE makes the new 5G-GUTI the only valid one, a
  failure keeps both.

UE side:
* `ue_complete_iff_ack`: the UE sends the COMPLETE exactly when acknowledgement is
  requested (and the command is not ignored).
* `ue_ignores_collision`: the command is ignored (no COMPLETE, nothing changed) after a
  DEREGISTRATION REQUEST for the same access.
* `ue_new_guti`, `ue_snpn_ignores_cag`, `reg_requested_only`.
-/

namespace FiveGLean.TS24501.MM.Gucu

open FiveGLean.Core

/-! ## Network side -/

theorem maxRetx_le_four (cfg : NetConfig) : maxRetx cfg ≤ 4 := by
  unfold maxRetx; split <;> omega

/-- The retransmission counter of the pending command is at most four. -/
def RetxInv (s : AmfGucu) : Prop := ∀ p, s.pending = some p → p.retx ≤ 4

theorem retxLimit_le_four (cfg : NetConfig) (p : Pending) : retxLimit cfg p ≤ 4 := by
  have := maxRetx_le_four cfg
  unfold retxLimit; split <;> omega

theorem inv_start (t3555 : Nat) (s : AmfGucu) (c : Cmd) (rel : Bool) : RetxInv (amfStart t3555 s c rel).1 := by
  intro p hp
  unfold amfStart at hp
  dsimp only at hp
  split at hp
  · simp at hp; subst hp; simp
  · simp at hp

theorem inv_complete (s : AmfGucu) : RetxInv (amfComplete s).1 := by
  intro p hp
  unfold amfComplete at hp
  split at hp
  · rename_i h; simp [h] at hp
  · simp at hp

theorem inv_lower (cfg : NetConfig) (s : AmfGucu) (hs : RetxInv s) : RetxInv (amfLowerFailure cfg s).1 := by
  intro p hp
  unfold amfLowerFailure at hp
  split at hp
  · exact hs p hp
  · rename_i q h
    split at hp
    · simp at hp
    · split at hp
      · simp at hp; subst hp; exact hs q h
      · simp at hp

theorem inv_response (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu) (hs : RetxInv s) (b n : Bool) :
    RetxInv (amfResponse cfg t3555 s b n).1 := by
  intro p hp
  unfold amfResponse at hp
  split at hp
  · exact hs p hp
  · dsimp only at hp
    split at hp
    · simp at hp; subst hp; simp
    · cases n <;> exact hs p hp

theorem inv_collision (s : AmfGucu) (hs : RetxInv s) (i : AmfIn) : RetxInv (amfCollision s i).1 := by
  intro p hp
  unfold amfCollision at hp
  split at hp
  · exact hs p hp
  · rename_i q _
    split at hp <;> first | exact hs p hp | simp at hp

theorem inv_expiry (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu) (hs : RetxInv s) :
    RetxInv (amfExpiry cfg t3555 s).1 := by
  have hm := retxLimit_le_four cfg
  intro p hp
  unfold amfExpiry at hp
  split at hp
  · exact hs p hp
  · rename_i q hq
    split at hp
    · simp at hp; subst hp; simp; have := hm q; omega
    · simp at hp

theorem inv_paged (t3555 : Nat) (s : AmfGucu) (hs : RetxInv s) (g : Bytes) (d : Bool) :
    RetxInv (amfPaged t3555 s g d).1 := by
  unfold amfPaged
  split
  · intro p hp; exact hs p hp
  · exact inv_start _ _ _ _

theorem inv_gutiDue (t3555 : Nat) (s : AmfGucu) (hs : RetxInv s) : RetxInv (amfGutiDue t3555 s).1 := by
  unfold amfGutiDue
  split
  · exact inv_start _ _ _ _
  · exact hs

/-- The AMF never has a command with more than four retransmissions. -/
theorem amf_retx_le_four (cfg : NetConfig) (t3555 : Nat) (tc : TCtx AmfTimer) (s : AmfGucu)
    (e : TEvent AmfIn AmfTimer) (hs : ∀ p, s.pending = some p → p.retx ≤ 4) :
    ∀ p, (amfHandle cfg t3555 tc s e).1.pending = some p → p.retx ≤ 4 := by
  unfold amfHandle
  split
  · exact inv_start _ _ _ _
  · exact inv_complete s
  · exact inv_lower cfg s hs
  · exact inv_response cfg t3555 s hs _ _
  · exact inv_paged t3555 s hs _ _
  · exact inv_gutiDue t3555 s hs
  · exact inv_gutiDue t3555 s hs
  · exact inv_collision s hs _
  · exact inv_expiry cfg t3555 s hs
  · exact hs

theorem amf_retx_run (cfg : NetConfig) (t3555 : Nat) (s0 : AmfGucu) (h0 : s0.pending = none)
    (ord : ExpiryOrder AmfTimer) (is : List (TInput AmfIn)) :
    ∀ p, (((amf cfg t3555 s0).toMachine ord).run ((amf cfg t3555 s0).toMachine ord).init is).1.st.pending
      = some p → p.retx ≤ 4 :=
  TimedMachine.invariant_of_handle (P := fun s : AmfGucu => ∀ p, s.pending = some p → p.retx ≤ 4)
    (fun tc s e hs => amf_retx_le_four cfg t3555 tc s e hs) (by simp [amf, h0]) ord is

/-- Below the bound, T3555 expiry retransmits the command and restarts T3555. -/
theorem expiry_retransmits (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu) (p : Pending)
    (hp : s.pending = some p) (h : p.retx < retxLimit cfg p) :
    amfExpiry cfg t3555 s = ({ s with pending := some { p with retx := p.retx + 1 } },
      [.start .t3555 t3555], [.sendCommand p.cmd]) := by
  simp [amfExpiry, hp, h]

/-- After the retransmissions, the (fifth) expiry aborts the procedure. -/
theorem expiry_aborts (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu) (p : Pending)
    (hp : s.pending = some p) (h : ¬ p.retx < retxLimit cfg p) :
    (amfExpiry cfg t3555 s).1.pending = none ∧ AmfOut.aborted ∈ (amfExpiry cfg t3555 s).2.2 := by
  simp [amfExpiry, hp, h]

/-- With the default configuration, the fifth expiry aborts: `retx = 4` means four
retransmissions were made. -/
theorem fifth_expiry_aborts (t3555 : Nat) (s : AmfGucu) (p : Pending) (hp : s.pending = some p)
    (h : p.retx = 4) :
    (amfExpiry {} t3555 s).1.pending = none ∧ AmfOut.aborted ∈ (amfExpiry {} t3555 s).2.2 :=
  expiry_aborts {} t3555 s p hp (by unfold retxLimit maxRetx; split <;> simp [h])

/-- `n` T3555 expiries without other events. -/
def expN (cfg : NetConfig) (t3555 : Nat) : Nat → AmfGucu → AmfGucu
  | 0, s => s
  | n + 1, s => expN cfg t3555 n (amfExpiry cfg t3555 s).1

theorem expN_none (cfg : NetConfig) (t3555 : Nat) (n : Nat) (s : AmfGucu) (h : s.pending = none) :
    (expN cfg t3555 n s).pending = none := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (by simp [amfExpiry, h])

/-- Termination: a pending procedure ends after five expiries of T3555 if no other
event intervenes. -/
theorem terminates (cfg : NetConfig) (t3555 : Nat) :
    ∀ (n : Nat) (s : AmfGucu), (∀ p, s.pending = some p → p.retx ≤ 4 ∧ 5 ≤ p.retx + n) →
      (expN cfg t3555 n s).pending = none := by
  intro n
  induction n with
  | zero =>
    intro s h
    cases hp : s.pending with
    | none => exact hp
    | some p => have := h p hp; omega
  | succ n ih =>
    intro s h
    simp only [expN]
    cases hp : s.pending with
    | none => exact expN_none cfg t3555 n _ (by simp [amfExpiry, hp])
    | some p =>
      have hq := h p hp
      have hm := retxLimit_le_four cfg p
      by_cases hlt : p.retx < retxLimit cfg p
      · apply ih
        intro q hq'
        rw [expiry_retransmits cfg t3555 s p hp hlt] at hq'
        simp at hq'; subst hq'
        simp only; omega
      · exact expN_none cfg t3555 n _ (expiry_aborts cfg t3555 s p hp hlt).1

theorem five_expiries (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu)
    (h : ∀ p, s.pending = some p → p.retx ≤ 4) : (expN cfg t3555 5 s).pending = none :=
  terminates cfg t3555 5 s (fun p hp => ⟨h p hp, by omega⟩)

/-- A command that requests acknowledgement starts T3555 and is awaited. -/
theorem start_ack (t3555 : Nat) (s : AmfGucu) (c : Cmd) (rel : Bool) (h : c.ackRequired = true) :
    (amfStart t3555 s c rel).2.1 = [.start .t3555 t3555] ∧
      (amfStart t3555 s c rel).1.pending = some { cmd := { c with ack := true }, releaseAfter := rel } := by
  simp [amfStart, h]

/-- The COMPLETE stops T3555. -/
theorem complete_stops (s : AmfGucu) : TimerCmd.stop AmfTimer.t3555 ∈ (amfComplete s).2.1 := by
  unfold amfComplete; split <;> simp

theorem build_eq (cfg : NetConfig) (n : Need) (c : Cmd) (h : build cfg n = some c) :
    c = buildCore cfg n := by
  unfold build at h
  dsimp only at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

/-- Acknowledgement is requested unless only the NITZ information is included. -/
theorem build_ack (cfg : NetConfig) (n : Need) (c : Cmd) (h : build cfg n = some c) :
    c.ack = c.ackRequired := by
  rw [build_eq cfg n c h]; rfl

theorem ackRequired_iff (c : Cmd) : c.ackRequired = true ↔ ¬ (c.nitz = true ∧ c.hasOtherParams = false) := by
  simp only [Cmd.ackRequired, Cmd.onlyNitz]
  cases c.nitz <;> cases c.hasOtherParams <;> simp

/-- A command with only NITZ information does not request acknowledgement. -/
theorem nitz_only_no_ack (c : Cmd) (h : c.onlyNitz = true) : c.ackRequired = false := by
  simp [Cmd.ackRequired, h]

/-- Shall not: towards a UE registered for onboarding services in an SNPN the command
carries no configured, allowed or rejected NSSAI. -/
theorem build_onboarding (cfg : NetConfig) (n : Need) (h : n.onboarding = true) (c : Cmd)
    (hc : build cfg n = some c) :
    c.allowedNssai = none ∧ c.configuredNssai = none ∧ c.rejected = [] := by
  rw [build_eq cfg n c hc]
  simp [buildCore, buildContent, h, onboardingFilter, cagIe]

/-- Shall not: no Extended CAG information list IE for a UE that does not support it. -/
theorem build_cag_not_extended (cfg : NetConfig) (n : Need) (h : n.caps.extendedCag = false)
    (c : Cmd) (hc : build cfg n = some c) : c.cagExtendedIe = false := by
  rw [build_eq cfg n c hc]
  simp [buildCore, buildContent, cagIe, h]

/-- The UE radio capability ID deletion is always accompanied by "registration
requested". -/
theorem build_deletion_regRequested (cfg : NetConfig) (n : Need) (c : Cmd) (hc : build cfg n = some c)
    (hd : c.ueRadioCapIdDeletion = true) : c.regRequested = true := by
  rw [build_eq cfg n c hc] at hd ⊢
  simp only [buildCore, indicationBits, regRequestedBit] at hd ⊢
  simp [hd]

/-- The COMPLETE makes the new 5G-GUTI the only valid one. -/
theorem commit_guti (s : NetStore) (c : Cmd) (g : Bytes) (h : c.guti = some g) :
    (s.commit c).gutis = [g] := by simp [NetStore.commit, h]

/-- After a failure, the old and the new 5G-GUTI are valid. -/
theorem dual_guti (s : NetStore) (c : Cmd) (g old : Bytes) (h : c.guti = some g)
    (ho : old ∈ s.gutis) : old ∈ (s.dual c).gutis ∧ g ∈ (s.dual c).gutis := by
  simp only [NetStore.dual, h]
  split
  · exact ⟨ho, by assumption⟩
  · exact ⟨by simp [ho], by simp⟩

/-- A DEREGISTRATION REQUEST during a pending procedure aborts it and progresses the
de-registration. -/
theorem collision_dereg (s : AmfGucu) (p : Pending) (hp : s.pending = some p) :
    amfCollision s .deregistrationRequest = ({ s with pending := none }, [.stop .t3555],
      [.aborted, .progressDeregistration]) := by
  simp [amfCollision, hp]

/-- After a plain expiry of T3555 the specification fixes four retransmissions, whatever the
AMF's choice for the failure case. -/
theorem retxLimit_plain (cfg : NetConfig) (p : Pending) (h : p.afterFailure = false) : retxLimit cfg p = 4 := by
  simp [retxLimit, h]

/-- A UE radio capability ID reaches only a UE that supports RACS and is not in NB-N1 mode. -/
theorem gate_racs (k : UeCaps) (c : Cmd) (h : (k.racs && !k.nbN1) = false) :
    (gate k c).ueRadioCapId = none ∧ (gate k c).ueRadioCapIdDeletion = false := by
  unfold gate
  cases hr : k.racs <;> cases hn : k.nbN1 <;> simp_all

/-- Success of the NSSAA never produces a rejected S-NSSAI. -/
theorem nssaa_success_not_rejected (a : Access) (al pa : List Bytes) (s : Bytes) (po : Bool) :
    (nssaaResult a al pa s true po).rejected = none := by
  unfold nssaaResult
  cases po <;> simp

/-- Shall not: the AMF never indicates the release of an emergency PDU session to the SMF. -/
theorem smfReleases_not_emergency (cfg : NetConfig) (n : Need) (a : SmfAction) (h : a ∈ smfReleases cfg n) :
    ∃ p ∈ n.sessions, p.emergency = false ∧ (a = .localRelease p.id ∨ a = .releaseUserPlane3gpp p.id) := by
  unfold smfReleases at h
  split at h
  · simp only [List.mem_filterMap] at h
    obtain ⟨p, hp, hq⟩ := h
    refine ⟨p, hp, ?_⟩
    cases he : p.emergency
    · simp only [he] at hq
      refine ⟨rfl, ?_⟩
      cases hk : p.kind <;> simp [hk] at hq <;> simp [← hq]
    · simp [he] at hq
  · simp at h

/-- "No other parameters" counts the NITZ information. -/
theorem regGroup_nitz (c : Cmd) (hn : c.nitz = true) (ha : c.allowedNssai = none) (hc : c.configuredNssai = none)
    (hs : c.slicingSubscriptionChanged = false) : c.regGroup = false := by
  simp [Cmd.regGroup, hn, ha, hc, hs]

/-- A new 5G-GUTI to assign before the release of the N1 NAS signalling connection is sent. -/
theorem guti_due_sent (t3555 : Nat) (s : AmfGucu) (g : Bytes) (h : s.gutiDue = some g) :
    AmfOut.sendCommand { guti := some g, ack := true } ∈ (amfGutiDue t3555 s).2.2 := by
  have : ({ guti := some g } : Cmd).ackRequired = true := by
    simp [Cmd.ackRequired, Cmd.onlyNitz, Cmd.hasOtherParams, Cmd.otherParams]
  simp [amfGutiDue, h, amfStart, this]

/-! ## UE side -/

/-- An output that is neither the COMPLETE nor a CAG output. -/
def Plain (x : UeOut) : Prop :=
  x ≠ .sendComplete ∧ (∀ r, x ≠ .cag r) ∧ ∀ h, x ≠ .storeCag h

theorem sel_plain (l : List (Bool × UeOut)) (h : ∀ p ∈ l, Plain p.2) : ∀ x ∈ sel l, Plain x := by
  intro x hx
  simp only [sel, List.mem_map, List.mem_filter] at hx
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
  exact h p hp

theorem otherOuts_plain (f : UeFacts) (g : UeG) (c : Cmd) : ∀ x ∈ otherOuts f g c, Plain x := by
  intro x hx
  unfold otherOuts at hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨y, -, rfl⟩
  · exact sel_plain _ (by simp [Plain]) x hx
  · simp [Plain]

theorem rejectedOuts_plain (cfg : UeConfig) (c : Cmd) : ∀ x ∈ rejectedOuts cfg c, Plain x := by
  intro x hx
  simp only [rejectedOuts, List.mem_flatMap] at hx
  obtain ⟨r, -, h⟩ := hx
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (first | (rcases h with rfl | rfl) | subst h) <;> simp [Plain]

theorem firstOf_plain (l : List (Bool × List UeOut)) (h : ∀ p ∈ l, ∀ y ∈ p.2, Plain y) :
    ∀ x ∈ firstOf l, Plain x := by
  intro x hx
  unfold firstOf at hx
  split at hx
  · rename_i p hp
    exact h p (List.mem_of_find?_eq_some hp) x hx
  · simp at hx

theorem regDecision_plain (cfg : UeConfig) (f : UeFacts) (c : Cmd) : ∀ x ∈ regDecision cfg f c, Plain x :=
  firstOf_plain _ (by simp [Plain])

/-- The COMPLETE is not produced by any other part of the handler. -/
theorem sendComplete_not_in_parts (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd) :
    UeOut.sendComplete ∉ otherOuts f g c ∧ UeOut.sendComplete ∉ rejectedOuts cfg c ∧
      UeOut.sendComplete ∉ regDecision cfg f c :=
  ⟨fun h => (otherOuts_plain f g c _ h).1 rfl, fun h => (rejectedOuts_plain cfg c _ h).1 rfl,
    fun h => (regDecision_plain cfg f c _ h).1 rfl⟩

/-- The UE sends the CONFIGURATION UPDATE COMPLETE exactly when acknowledgement is
requested, unless it ignores the command because of a collision (clause 5.4.4.3: "if
'acknowledgement requested' is indicated ... the UE shall send"; clause 5.4.4.5). -/
theorem ue_complete_iff_ack (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd)
    (h : ignoredBy f = false) :
    UeOut.sendComplete ∈ (ueCommand cfg f g c).2.2 ↔ c.ack = true := by
  unfold ueCommand
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  generalize hc1 : (if snpnMode g.mm = true then ({ c with cag := none } : Cmd) else c) = c1
  have hack : c1.ack = c.ack := by rw [← hc1]; split <;> rfl
  obtain ⟨h1, h2, h3⟩ := sendComplete_not_in_parts cfg f g c1
  simp only [List.mem_append, List.mem_singleton, hack]
  cases hk : c.ack <;> simp [h1, h2, h3]
  split <;> simp


/-- Shall not: after a DEREGISTRATION REQUEST for the access over which the command is
received, the UE ignores the command: nothing changes, no COMPLETE is sent. -/
theorem ue_ignores_collision (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd)
    (h : f.access ∈ f.deregistrationSentFor) :
    ueCommand cfg f g c = (g, [], [.ignored]) := by
  have : ignoredBy f = true := by simp [ignoredBy, h]
  simp [ueCommand, this]

/-- Shall not: during a service request that releases the N1 NAS signalling connection
the command is ignored. -/
theorem ue_ignores_service_release (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd)
    (h : f.serviceRequestOngoing = some true) : ueCommand cfg f g c = (g, [], [.ignored]) := by
  have : ignoredBy f = true := by simp [ignoredBy, h]
  simp [ueCommand, this]

theorem foldl_guti (gu : Bytes) (a : Access) : ∀ (l : List Access) (v : UeMm),
    (((setGuti gu l v).acc a).guti = if a ∈ l then some gu else (v.acc a).guti) := by
  intro l
  induction l with
  | nil => intro v; simp [setGuti]
  | cons b t ih =>
    intro v
    simp only [setGuti, List.foldl_cons] at ih ⊢
    rw [ih]
    cases a <;> cases b <;> simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc]

/-- A new 5G-GUTI: valid on the access, the stored SUCI deleted. -/
theorem updMm_guti (f : UeFacts) (c : Cmd) (u : UeMm) (gu : Bytes) (h : c.guti = some gu) :
    ((updMm f c u).acc f.access).guti = some gu ∧ (updMm f c u).suci = none := by
  have hmem : f.access ∈ gutiAccs f := by
    unfold gutiAccs; cases f.registeredBoth <;> cases f.access <;> simp
  have hg := foldl_guti gu f.access (gutiAccs f) u
  simp only [hmem, ↓reduceIte] at hg
  cases ht : c.taiList with
  | none => simp only [updMm, h, ht]; cases a : f.access <;> simp_all [UeMm.acc]
  | some t =>
    simp only [updMm, h, ht]
    refine ⟨?_, by cases f.access <;> simp [UeMm.modAcc, UeMm.setAcc]⟩
    cases a : f.access <;> simp_all [UeMm.modAcc, UeMm.setAcc, UeMm.acc]

/-- Without a new 5G-GUTI, the old one stays valid, and likewise the TAI list. -/
theorem updMm_none (f : UeFacts) (c : Cmd) (u : UeMm) (h : c.guti = none) (ht : c.taiList = none) :
    updMm f c u = u := by
  simp [updMm, h, ht]

/-- A new 5G-GUTI stops T3519 (and a command without one does not). -/
theorem ue_t3519 (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd) (h : ignoredBy f = false)
    (hg : c.guti.isSome = true) : TimerCmd.stop UeTimer.t3519 ∈ (ueCommand cfg f g c).2.1 := by
  unfold ueCommand
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

/-- Without a CAG information list IE (or in SNPN access operation mode, where its
content is ignored) there is no CAG reaction and no change of the stored CAG information
list. -/
theorem ue_no_cag (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd)
    (h : ignoredBy f = false) (hcag : (c.cag.isSome && !snpnMode g.mm) = false) :
    (∀ r, UeOut.cag r ∉ (ueCommand cfg f g c).2.2) ∧
      ∀ how, UeOut.storeCag how ∉ (ueCommand cfg f g c).2.2 := by
  unfold ueCommand
  simp only [h, hcag, Bool.false_eq_true, ↓reduceIte]
  generalize hc1 : (if snpnMode g.mm = true then ({ c with cag := none } : Cmd) else c) = c1
  constructor <;> intro x hm <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  all_goals
    rcases hm with ((((hm | hm) | hm) | hm) | hm) | hm
    all_goals first
      | cases hm
      | exact absurd hm (by simp)
      | exact (otherOuts_plain _ _ _ _ hm).2.1 _ rfl
      | exact (otherOuts_plain _ _ _ _ hm).2.2 _ rfl
      | exact (rejectedOuts_plain _ _ _ hm).2.1 _ rfl
      | exact (rejectedOuts_plain _ _ _ hm).2.2 _ rfl
      | exact (regDecision_plain _ _ _ _ hm).2.1 _ rfl
      | exact (regDecision_plain _ _ _ _ hm).2.2 _ rfl

/-- Shall not: in SNPN access operation mode the content of the CAG information list IE is
ignored (clause 5.4.4.5 f)). -/
theorem ue_snpn_ignores_cag (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd)
    (h : ignoredBy f = false) (hs : snpnMode g.mm = true) :
    (∀ r, UeOut.cag r ∉ (ueCommand cfg f g c).2.2) ∧
      ∀ how, UeOut.storeCag how ∉ (ueCommand cfg f g c).2.2 :=
  ue_no_cag cfg f g c h (by simp [hs])

/-- A command that indicates only "registration requested" (no other IE, not even
NITZ) makes the UE start the registration procedure after the release of the N1 NAS
signalling connection, unless Tsor-cm timers have stopped. -/
theorem reg_requested_only (cfg : UeConfig) (f : UeFacts) (c : Cmd) (hr : c.regRequested = true)
    (ho : c.hasOtherParams = false) (hn : c.nitz = false) (ht : f.tsorCmStopped = false) :
    regDecision cfg f c = [.startRegistration .afterN1Release f.hasEmergencyPdu] := by
  simp [regDecision, firstOf, hr, ho, hn, ht]

/-- Every S-NSSAI added to the rejected NSSAI for the maximum number of UEs reached comes
from a rejected S-NSSAI with that cause whose back-off timer value is not zero. -/
theorem maxUes_added_nonzero (c : Cmd) (x : Bytes) (hx : x ∈ UeStore.maxUesAdded c) :
    ∃ r ∈ c.rejected, r.snssai = x ∧ r.cause = .maxUes ∧ r.backoff ≠ some (Reg.Accept.Gt.ticks 0) := by
  simp only [UeStore.maxUesAdded, List.mem_map, List.mem_filter] at hx
  obtain ⟨r, ⟨hr, hb⟩, rfl⟩ := hx
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
  exact ⟨r, hr, rfl, hb.1, hb.2⟩

/-- The T3526 expiry removes the S-NSSAI from the rejected NSSAI for the maximum number of
UEs reached. -/
@[req "REQ-24501-5.5.2.3.2-050" "REQ-24501-5.5.2.3.2-138" "REQ-24501-5.5.1.3.5-172"]
theorem t3526_expiry_removes (s : UeStore) (x : Bytes) : x ∉ (onT3526Expiry s x).rejectedMaxUes := by
  simp [onT3526Expiry]

/-- The list of PLMNs to be used in disaster condition is not touched by a command without the IE. -/
theorem disasterPlmns_kept (cfg : UeConfig) (f : UeFacts) (s : UeStore) (c : Cmd) (h : c.disasterPlmns = none) :
    (UeStore.applyOther cfg f s c).disasterPlmns = s.disasterPlmns := by
  simp [UeStore.applyOther, h]

/-- The IE deletes the stored list, and the UE that chooses not to store the new one keeps none. -/
theorem disasterPlmns_replaced (f : UeFacts) (s : UeStore) (c : Cmd) (l : Bytes) (h : c.disasterPlmns = some l)
    (hm : f.supportsMint = true) :
    (UeStore.applyOther {} f s c).disasterPlmns = some l ∧
      (UeStore.applyOther { storeDisasterPlmns := false } f s c).disasterPlmns = none := by
  simp [UeStore.applyOther, h, hm]

/-- The UE radio capability ID is only stored by a UE that supports RACS outside NB-N1 mode. -/
theorem radio_cap_id_needs_racs (cfg : UeConfig) (f : UeFacts) (s : UeStore) (c : Cmd) (h : racsOk f = false) :
    (UeStore.applyOther cfg f s c).ueRadioCapId = s.ueRadioCapId := by
  simp [UeStore.applyOther, h]

/-- A S-NSSAI of the on-demand NSSAI that a new On-demand NSSAI IE omits has its slice
deregistration inactivity timer stopped. -/
theorem on_demand_timer_stopped (f : UeFacts) (g : UeG) (c : Cmd) (old new : List Bytes) (x : Bytes)
    (ho : g.store.onDemand = some old) (hn : c.onDemand = some new) (hx : x ∈ old) (hnx : x ∉ new) :
    UeOut.stopSliceDeregistrationTimer x ∈ otherOuts f g c := by
  unfold otherOuts
  simp only [List.mem_append, List.mem_map]
  right
  refine ⟨x, ?_, rfl⟩
  simp [droppedOnDemand, ho, hn, hx, hnx]

end FiveGLean.TS24501.MM.Gucu
