/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregNet
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Properties of the network-initiated de-registration (clause 5.5.2.3)

* `amf_retx_le_four`: the AMF never has a request with more than four
  retransmissions; `amf_expiry_abort`: on the fifth expiry of T3522 the procedure is
  aborted and the AMF enters 5GMM-DEREGISTERED; `amf_expiry_retransmit`: before that
  it retransmits and restarts T3522.
* `amf_accept_stops_t3522`: a DEREGISTRATION ACCEPT stops T3522 and completes.
* `plan_non_cag_not_76`, `plan_cag_76`, `plan_nsaa_62`: the cause the AMF sets.
* `ueHandle_sends_accept`: the UE always sends the DEREGISTRATION ACCEPT.
* `ueHandle_reReg_ignores_cause`: with "re-registration required" the 5GMM cause
  does not matter.
* `causeHandler_unlisted`: a cause that clause 5.5.2.3.2 does not list is abnormal.
* `cause11_5U3`, `cause22_needs_t3346`, `cause72_abnormal_threeGpp`,
  `cause27_disables_n1`: per-cause properties.
* `abnormalB_*`: the abnormal case b sets 5U2, starts T3502 and deletes the TAI list.
-/

namespace FiveGLean.TS24501.MM.Dereg.Net

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject

/-! ## The AMF -/

theorem enter_pending (s : AmfDereg) (t : Target) (v : AmfState) : (s.enter t v).pending = s.pending := by
  cases t <;> rfl

/-- Every pending request has at most four retransmissions. -/
def RetxLe (s : AmfDereg) : Prop := ∀ r n, s.pending = some (r, n) → n ≤ 4

theorem retx_enter (s : AmfDereg) (t : Target) (v : AmfState) (h : RetxLe s) : RetxLe (s.enter t v) := by
  intro r n hp
  rw [enter_pending] at hp
  exact h r n hp

theorem retx_start (t : Nat) (s : AmfDereg) (r : Request) (h : RetxLe s) :
    RetxLe (amfStart t s r).1 := by
  unfold amfStart
  split
  · exact h
  · intro r' n hp
    simp [enter_pending] at hp
    omega

theorem retx_expiry (t : Nat) (s : AmfDereg) (h : RetxLe s) : RetxLe (amfExpiry t s).1 := by
  unfold amfExpiry
  split
  · rename_i r n hr
    split
    · intro r' n' hp
      simp at hp
      omega
    · intro r' n' hp
      simp [enter_pending] at hp
  · exact h

theorem retx_accept (s : AmfDereg) (h : RetxLe s) : RetxLe (amfAccept s).1 := by
  unfold amfAccept
  split
  · intro r' n' hp
    simp [enter_pending] at hp
  · exact h

theorem retx_lower (s : AmfDereg) (h : RetxLe s) : RetxLe (amfLowerFailure s).1 := by
  unfold amfLowerFailure
  split
  · intro r' n' hp
    simp [enter_pending] at hp
  · exact h

theorem retx_ueDereg (t : Nat) (s : AmfDereg) (so : Bool) (a : Target) (re : Bool) (h : RetxLe s) :
    RetxLe (amfUeDereg t s so a re).1 := by
  unfold amfUeDereg
  split
  · exact h
  · split
    · exact h
    · split
      · intro r' n' hp
        simp [enter_pending] at hp
      · simp only []
        split
        · exact h
        · split
          · intro r' n' hp
            simp at hp
            omega
          · intro r' n' hp
            simp at hp

theorem retx_registration (s : AmfDereg) (k : RegKind) (a : Access) (h : RetxLe s) :
    RetxLe (amfRegistration s k a).1 := by
  unfold amfRegistration
  split
  · exact h
  · split
    · exact h
    · cases k
      · intro r' n' hp
        simp [enter_pending] at hp
      · simp only []
        split
        · exact h
        · intro r' n' hp
          simp [enter_pending] at hp

theorem retx_service (s : AmfDereg) (a : Access) (h : RetxLe s) : RetxLe (amfService s a).1 := by
  unfold amfService
  split <;> exact h

/-- The handler keeps the invariant. -/
theorem retx_handle (t : Nat) (tc : TCtx AmfTimer) (s : AmfDereg) (e : TEvent AmfIn AmfTimer)
    (h : RetxLe s) : RetxLe (amfHandle t tc s e).1 := by
  unfold amfHandle
  split
  · exact retx_start _ _ _ h
  · exact retx_accept _ h
  · exact retx_lower _ h
  · exact retx_ueDereg _ _ _ _ _ h
  · exact retx_registration _ _ _ h
  · exact retx_service _ _ h
  · exact retx_expiry _ _ h
  · exact h

/-- The AMF never has a request with more than four retransmissions. -/
theorem amf_retx_le_four (t3522 : Nat) (tc : TCtx AmfTimer) (s : AmfDereg) (e : TEvent AmfIn AmfTimer)
    (hs : ∀ r n, s.pending = some (r, n) → n ≤ 4) :
    ∀ r n, (amfHandle t3522 tc s e).1.pending = some (r, n) → n ≤ 4 :=
  retx_handle t3522 tc s e hs

/-- The initial state satisfies the invariant, so it holds in every reachable
state of the executable machine. -/
theorem amf_reachable_retx_le_four (t3522 : Nat) (tg ntg : AmfState) (ord : ExpiryOrder AmfTimer) :
    (((amf t3522 tg ntg).toMachine ord).Stable (fun s => RetxLe s.st)) :=
  FiveGLean.Core.TimedMachine.stable_of_handle (m := amf t3522 tg ntg) (P := RetxLe)
    (fun tc s e hs => retx_handle t3522 tc s e hs) ord

/-- The fifth expiry of T3522 (after four retransmissions) aborts the procedure,
enters 5GMM-DEREGISTERED for the access type of the request and sends nothing. -/
theorem amf_expiry_abort (t3522 : Nat) (s : AmfDereg) (r : Request) (h : s.pending = some (r, 4)) :
    (amfExpiry t3522 s).1.pending = none ∧ (amfExpiry t3522 s).2.1 = []
      ∧ (amfExpiry t3522 s).2.2 = [AmfOut.aborted r.target] := by
  unfold amfExpiry
  rw [h]
  simp [enter_pending]

/-- Before the fifth expiry the AMF retransmits the request and starts T3522. -/
theorem amf_expiry_retransmit (t3522 : Nat) (s : AmfDereg) (r : Request) (n : Nat)
    (h : s.pending = some (r, n)) (hn : n < 4) :
    (amfExpiry t3522 s).1.pending = some (r, n + 1)
      ∧ (amfExpiry t3522 s).2.1 = [TimerCmd.start AmfTimer.t3522 t3522]
      ∧ (amfExpiry t3522 s).2.2 = [AmfOut.sendRequest r] := by
  unfold amfExpiry
  rw [h]
  simp [hn]

/-- The DEREGISTRATION ACCEPT stops T3522, completes the procedure and enters
5GMM-DEREGISTERED. -/
theorem amf_accept_stops_t3522 (s : AmfDereg) (r : Request) (n : Nat) (h : s.pending = some (r, n)) :
    (amfAccept s).1.pending = none ∧ (amfAccept s).2.1 = [TimerCmd.stop AmfTimer.t3522]
      ∧ (amfAccept s).2.2 = [AmfOut.completed r.target] := by
  unfold amfAccept
  rw [h]
  simp [enter_pending]

/-- The first transmission starts T3522 and enters 5GMM-DEREGISTERED-INITIATED for
the access of the request. -/
theorem amf_start_t3522 (t3522 : Nat) (s : AmfDereg) (r : Request) (h : s.pending = none) :
    (amfStart t3522 s r).2.1 = [TimerCmd.start AmfTimer.t3522 t3522]
      ∧ (amfStart t3522 s r).2.2 = [AmfOut.releasePduSessions r.target, AmfOut.removeFromMulticastMbs r.target, AmfOut.sendRequest r]
      ∧ (amfStart t3522 s r).1.pending = some (r, 0) := by
  unfold amfStart
  rw [h]
  simp
  cases r.target <;> simp [AmfDereg.enter]

/-! ## The content of the request -/

/-- A UE that does not support CAG never gets #76. -/
theorem plan_non_cag_not_76 (i : NetFacts) (l : Bool) (c : Nat) (hi : i.trigger = .cag false l c)
    (p : Plan) (hp : plan i = some p) : p.req.cause ≠ some 76 := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    simp [nonCagCause]
    split <;> simp_all

/-- A UE that supports CAG gets #76. -/
theorem plan_cag_76 (i : NetFacts) (l : Bool) (c : Nat) (hi : i.trigger = .cag true l c)
    (p : Plan) (hp : plan i = some p) : p.req.cause = some 76 := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    rfl

/-- NSSAA failure or revocation: #62, "re-registration not required". -/
theorem plan_nsaa_62 (i : NetFacts) (m : Bool) (hi : i.trigger = .nsaa m)
    (p : Plan) (hp : plan i = some p) : p.req.cause = some 62 ∧ p.req.reReg = false := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    exact ⟨rfl, rfl⟩

/-- The IAB-node trigger sends cause #36 and does not ask for re-registration (the
cause would be ignored otherwise). -/
theorem plan_iab_reReg (i : NetFacts) (hi : i.trigger = Trigger.iab)
    (p : Plan) (hp : plan i = some p) : p.req.reReg = false ∧ p.req.cause = some 36 := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    exact ⟨rfl, rfl⟩

/-! ## The UE -/

/-- The UE always sends the DEREGISTRATION ACCEPT. -/
theorem ueHandle_sends_accept (cfg : DConfig) (f : DFacts) (u : UeMm) :
    DeregAction.sendAccept ∈ (ueHandle cfg f u).2 := by
  unfold ueHandle
  dsimp only
  split <;> (try split) <;> (try split) <;> simp

/-- With "re-registration required" the UE ignores the 5GMM cause IE. -/
theorem ueHandle_reReg_ignores_cause (cfg : DConfig) (f : DFacts) (u : UeMm) (c₁ c₂ : Option Nat)
    (h : f.reReg = true) :
    ueHandle cfg { f with cause := c₁ } u = ueHandle cfg { f with cause := c₂ } u := by
  have h1 : ({ f with cause := c₁ } : DFacts).reReg = true := h
  have h2 : ({ f with cause := c₂ } : DFacts).reReg = true := h
  unfold ueHandle
  dsimp only
  rw [ite_eq_left h1, ite_eq_left h2]
  rfl

/-- A 5GMM cause that clause 5.5.2.3.2 does not list is an abnormal case. -/
theorem causeHandler_unlisted (cfg : DConfig) (f : DFacts) (u : UeMm) (c : Nat)
    (h : c ∉ explicitCauses) : causeHandler cfg f u c = none := by
  simp [explicitCauses] at h
  unfold causeHandler
  split <;> simp_all

/-- Without a 5GMM cause IE (and "re-registration not required") the UE handles the
abnormal case b. -/
theorem ueHandle_no_cause (cfg : DConfig) (f : DFacts) (u : UeMm) (h : f.reReg = false)
    (hc : f.cause = none) :
    (ueHandle cfg f u).1 = (abnormalB cfg f (enterDeregistered f u)).1 := by
  simp [ueHandle, h, hc]

theorem adapt_threeGpp (s : UeState) : adapt .threeGpp s = s := by
  have : s.applicableTo .threeGpp = true := by
    cases s with
    | deregistered x => cases x <;> rfl
    | registered x => cases x <;> rfl
    | _ => rfl
  simp [adapt, this]

/-- For a request for 3GPP access only, `onT` updates the 3GPP access data. -/
theorem onT_threeGpp (f : DFacts) (u : UeMm) (upd : AccessData → AccessData) (s : UeState)
    (ht : f.target = .threeGpp) :
    onT f u upd s false = u.modAcc .threeGpp fun d => { upd d with state := s } := by
  simp [onT, ht, Target.accs, adapt_threeGpp]

/-- #11 (outside an SNPN): 5U3 for 3GPP access, the 5G-GUTI and TAI list are deleted,
the counter is reset and the state is PLMN-SEARCH. -/
theorem cause11_5U3 (cfg : DConfig) (f : DFacts) (u : UeMm) (ht : f.target = .threeGpp)
    (hn : (f.cellSnpn && snpnMode u) = false) (u' : UeMm) (as : List DeregAction)
    (h : cause11 cfg f u = some (u', as)) :
    u'.tg.updateStatus = .roamingNotAllowed ∧ u'.tg.guti = none ∧ u'.tg.taiList = []
      ∧ u'.registrationAttempts = 0 ∧ u'.ePlmns = [] ∧ u'.tg.state = .deregistered .plmnSearch := by
  unfold cause11 at h
  rw [hn] at h
  simp only [Bool.false_eq_true, ite_false] at h
  have h' := (Prod.mk.inj (Option.some.inj h)).1
  subst h'
  simp only [resetAttempts]
  cases hb : oth cfg f true
  · rw [onT_threeGpp f u _ _ ht]
    simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc, delAllIds, delGutiKsi, delTai, set5U3]
  · simp [onT, UeMm.modAcc, UeMm.setAcc, UeMm.acc, delAllIds, delGutiKsi, delTai, set5U3, adapt, UeState.applicableTo]

/-- #22 without a T3346 value is an abnormal case. -/
theorem cause22_needs_t3346 (cfg : DConfig) (f : DFacts) (u : UeMm) (h : f.t3346 = none) :
    cause22 cfg f u = none := by
  simp [cause22, h]

/-- #22 with a T3346 value of zero is an abnormal case. -/
theorem cause22_zero (cfg : DConfig) (f : DFacts) (u : UeMm) (h : f.t3346 = some (.ticks 0)) :
    cause22 cfg f u = none := by
  simp [cause22, h]

/-- #22 with a usable T3346 value starts T3346 with that value. -/
theorem cause22_starts_t3346 (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nat) (hn : n ≠ 0)
    (h : f.t3346 = some (.ticks n)) :
    ∃ u', cause22 cfg f u = some (u', lift [UeAction.stopT3346, .startT3346 (some n)] ++ emmE cfg f .eu2Deregistered)
      := by
  simp [cause22, h, hn]

/-- #72 received over 3GPP access for 3GPP access only is an abnormal case. -/
theorem cause72_abnormal_threeGpp (cfg : DConfig) (f : DFacts) (u : UeMm) (ha : cfg.access = .threeGpp)
    (ht : f.target = .threeGpp) : cause72 cfg f u = none := by
  simp [cause72, ha, ht]

/-- #27 disables the N1 mode capability for both accesses. -/
theorem cause27_disables_n1 (cfg : DConfig) (f : DFacts) (u : UeMm) :
    ∃ u', cause27 cfg f u = some (u', lift [UeAction.disableN1 .threeGpp, .disableN1 .nonThreeGpp] ++ emmE cfg f .eu3Deregistered)
      ∧ u'.registrationAttempts = 0 := by
  refine ⟨_, rfl, ?_⟩
  simp [resetAttempts]

/-- #76 over non-3GPP access is an abnormal case. -/
theorem cause76_abnormal_non3gpp (cfg : DConfig) (f : DFacts) (u : UeMm) (ha : cfg.access = .nonThreeGpp) :
    cause76 cfg f u = none := by
  simp [cause76, ha]

/-- #79 is abnormal for a UE that does not support UAS services. -/
theorem cause79_abnormal (cfg : DConfig) (f : DFacts) (u : UeMm) (h : cfg.supportsUas = false) :
    cause79 cfg f u = none := by
  simp [cause79, h]

/-- The abnormal case b starts T3502 and deletes the equivalent PLMNs and SNPNs. -/
theorem abnormalB_t3502 (cfg : DConfig) (f : DFacts) (u : UeMm) :
    DeregAction.startT3502 ∈ (abnormalB cfg f u).2 ∧ (abnormalB cfg f u).1.ePlmns = []
      ∧ (abnormalB cfg f u).1.eSnpns = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [abnormalB]

/-- The abnormal case b sets 5U2 (for 3GPP access) and deletes the TAI list and last
visited registered TAI. -/
theorem abnormalB_5U2 (cfg : DConfig) (f : DFacts) (u : UeMm) (ht : f.target = .threeGpp) :
    (abnormalB cfg f u).1.tg.updateStatus = .notUpdated ∧ (abnormalB cfg f u).1.tg.taiList = []
      ∧ (abnormalB cfg f u).1.tg.lastVisitedTai = none := by
  unfold abnormalB
  dsimp only
  rw [onT_threeGpp f u _ _ ht]
  refine ⟨?_, ?_, ?_⟩ <;> simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc, delGutiKsi, delTai, set5U2] <;> split <;> simp

/-- The #62 de-registration after a network slice-specific authentication and
authorization failure or revocation carries the Extended rejected NSSAI IE if the
UE supports extended rejected NSSAI, otherwise the Rejected NSSAI IE. -/
@[req "REQ-24501-5.5.2.3.1-006"]
theorem plan_nsaa_rejected_nssai_ie (i : NetFacts) (m : Bool) (h : i.trigger = .nsaa m)
    (p : Plan) (hp : plan i = some p) :
    p.nssaiIe = some (if i.extendedRejectedNssai then .extendedRejectedNssai else .rejectedNssai) := by
  unfold plan at hp
  split at hp
  · simp at hp
  · simp only [h] at hp
    injection hp with hp
    subst hp
    rfl

end FiveGLean.TS24501.MM.Dereg.Net
