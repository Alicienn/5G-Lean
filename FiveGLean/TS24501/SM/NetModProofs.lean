/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModUe
import Mathlib.Tactic.SplitIfs

/-!
# TS 24.501 clause 6.3.2: theorems

* the command: the PTI, the cause #39 only for SSC mode 3, the RQ timer only with reflective QoS,
  the Port management information container only with the TPMIC bit;
* the SMF machine: T3591 is started by the initiation, stopped by the COMPLETE and the COMMAND
  REJECT, the retransmission counter never exceeds four, the fifth expiry aborts;
* the UE: the back-off timers are stopped (idempotently), the always-on status, the causes of the
  rejection and of the follow-up requests are the ones of the clause, the re-establishment uses a
  fresh PDU session ID, and a command for an inactive PDU session only gives #43.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.IE.Sm
  FiveGLean.Spec

/-! ## The command -/

theorem buildCommand_pti (f : CmdFacts) : (buildCommand f).pti = commandPti f.trigger := rfl

@[req "REQ-24501-6.3.2.2-035"]
theorem commandPti_ue (p : Pti) : commandPti (.ueRequested p) = p := rfl

@[req "REQ-24501-6.3.2.2-048"]
theorem commandPti_network : commandPti .network = 0 := rfl

/-- The cause #39 is only sent for an SSC mode 3 PDU session. -/
theorem buildCommand_cause39 (f : CmdFacts) (h : (buildCommand f).cause = some Cause.reactivationRequested) :
    f.ssc = .mode3 := by
  simp only [buildCommand, reactivation] at h
  by_cases hs : f.ssc == .mode3 && (f.anchorRelocation || (f.snssaiReplace && f.reestablishOnAlternative))
  · simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1
  · simp [hs] at h

/-- The RQ timer is only included when the SMF considers reflective QoS supported. -/
theorem buildCommand_rqTimer (f : CmdFacts) (v : Nat) (h : (buildCommand f).rqTimer = some v) :
    (considerCaps f.trigger f.sessCaps f.ueCaps).rqos = true := by
  simp only [buildCommand] at h
  by_cases hr : (considerCaps f.trigger f.sessCaps f.ueCaps).rqos = true
  · exact hr
  · simp [hr] at h

/-- The Port management information container is only sent when the UE set the TPMIC bit. -/
theorem buildCommand_port (f : CmdFacts) (h : (buildCommand f).portContainer.isSome = true) :
    f.ueTpmic = true ∧ f.portInfo.isSome = true := by
  simp only [buildCommand] at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- A QoS flow for URLLC, without an earlier "required" indication: the command includes the
Always-on PDU session indication "required". -/
@[req "REQ-24501-6.3.2.2-033"]
theorem buildCommand_alwaysOn_urllc (f : CmdFacts) (h1 : f.urllcFlow = true)
    (h2 : f.alwaysOnRequiredBefore = false) : (buildCommand f).alwaysOn = some .required := by
  simp [buildCommand, alwaysOnInd, h1, h2]

/-- First UE-requested modification after the change from S1 mode, the session needs to be
always-on: the command includes the indication "required". -/
@[req "REQ-24501-6.3.2.2-027"]
theorem buildCommand_alwaysOn_required (f : CmdFacts) (h : f.firstUeModAfterS1 = true)
    (hw : f.alwaysOnWanted = true) : (buildCommand f).alwaysOn = some .required := by
  simp [buildCommand, alwaysOnInd, h, hw]

/-- The same, the session shall not be always-on and the UE asked for it: "not allowed" (a URLLC
flow would force "required"). -/
@[req "REQ-24501-6.3.2.2-029"]
theorem buildCommand_alwaysOn_notAllowed (f : CmdFacts) (h : f.firstUeModAfterS1 = true)
    (hw : f.alwaysOnWanted = false) (hr : f.alwaysOnRequestedByUe = true)
    (hu : f.urllcFlow = false) : (buildCommand f).alwaysOn = some .notAllowed := by
  simp [buildCommand, alwaysOnInd, h, hw, hr, hu]

/-- The same, the UE did not ask: the command does not include the indication. -/
@[req "REQ-24501-6.3.2.2-030"]
theorem buildCommand_alwaysOn_absent (f : CmdFacts) (h : f.firstUeModAfterS1 = true)
    (hw : f.alwaysOnWanted = false) (hr : f.alwaysOnRequestedByUe = false)
    (hu : f.urllcFlow = false) : (buildCommand f).alwaysOn = none := by
  simp [buildCommand, alwaysOnInd, h, hw, hr, hu]

/-- First UE-requested modification after the change from S1 mode, the UE supports EDC and the
network allows but does not require it: the "EDC usage allowed" indicator is included. -/
@[req "REQ-24501-6.3.2.2-031"]
theorem buildCommand_edcAllowed (f : CmdFacts) (h : f.firstUeModAfterS1 = true)
    (hu : f.ueEdc = true) (ha : f.edcAllowed = true) (hr : f.edcRequired = false) :
    (buildCommand f).epco.edcAllowed = true := by
  simp [buildCommand, epcoOf, h, hu, ha, hr]

/-- The same when the network requires EDC: the "EDC usage required" indicator is included. -/
@[req "REQ-24501-6.3.2.2-032"]
theorem buildCommand_edcRequired (f : CmdFacts) (h : f.firstUeModAfterS1 = true)
    (hu : f.ueEdc = true) (hr : f.edcRequired = true) :
    (buildCommand f).epco.edcRequired = true := by
  simp [buildCommand, epcoOf, h, hu, hr]

/-- SSC mode 3, the S-NSSAI is replaced and the session is to be re-established on the alternative
S-NSSAI: the command includes the Alternative S-NSSAI IE and #39. -/
@[req "REQ-24501-6.3.2.2-050"]
theorem buildCommand_reestablish_alternative (f : CmdFacts) (hs : f.ssc = .mode3)
    (h1 : f.snssaiReplace = true) (h2 : f.reestablishOnAlternative = true)
    (hr : f.replacedAvailable = false) :
    (buildCommand f).altSnssai = some .alternative ∧
      (buildCommand f).cause = some Cause.reactivationRequested := by
  simp [buildCommand, reactivation, hs, h1, h2, hr]

/-- The S-NSSAI is replaced and the session is retained: the command includes the Alternative
S-NSSAI IE. -/
@[req "REQ-24501-6.3.2.2-073"]
theorem buildCommand_retain_alternative (f : CmdFacts) (h1 : f.snssaiReplace = true)
    (h2 : f.reestablishOnAlternative = false) (hr : f.replacedAvailable = false) :
    (buildCommand f).altSnssai = some .alternative := by
  simp only [buildCommand, reactivation, h1, h2, hr]
  split <;> rfl

/-- Without the UE-requested modification upon the change from S1 mode, the indication is only
sent for URLLC. -/
theorem alwaysOnInd_none (f : CmdFacts) (h : f.firstUeModAfterS1 = false)
    (hu : f.urllcFlow = false) :
    alwaysOnInd f = none := by
  simp [alwaysOnInd, h, hu]

/-- The SMF never asks the UE for more filters than it supports. -/
theorem filtersWithinMax_iff (u m : Nat) : filtersWithinMax u m = true ↔ u ≤ m := by
  simp [filtersWithinMax]

/-- The maximum is 16 when the UE did not give one, in the S1 mode to N1 mode situation. -/
theorem maxFilters_default (f : CmdFacts) (h : f.firstUeModAfterS1 = true)
    (ty : FiveGLean.TS24501.IE.Sm.PduSessionType) (known : Option Nat) :
    maxFilters f ty none known = 16 := by
  simp [maxFilters, h]

/-- An EAS rediscovery indication only contains ranges the UE supports. -/
theorem easIndication_supported (n u : Bool) (w : EasInd) (e : EasSupport) (i : EasInd)
    (h : easIndication n u w e = some i) : (i.v4 ≠ [] → e.v4 = true) ∧
      (i.v6 ≠ [] → e.v6 = true) ∧ (i.fqdn ≠ [] → e.fqdn = true) := by
  unfold easIndication at h
  split at h
  · simp only at h
    split at h
    · cases h
      simp
    · cases h
      simp only [EasInd.restrict]
      refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> split at hx <;> simp_all
  · cases h

/-- The indication is either without indicated impact or names at least one impacted range. -/
theorem easIndication_alternative (n u : Bool) (w : EasInd) (e : EasSupport) (i : EasInd)
    (h : easIndication n u w e = some i) :
    (i.noImpact = true ∧ i.v4 = [] ∧ i.v6 = [] ∧ i.fqdn = []) ∨
      (i.noImpact = false ∧ (i.v4 ≠ [] ∨ i.v6 ≠ [] ∨ i.fqdn ≠ [])) := by
  unfold easIndication at h
  split at h
  · simp only at h
    split at h
    · cases h
      simp
    · rename_i hn
      cases h
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, not_or] at hn
      refine Or.inr ⟨by simpa using hn.1, ?_⟩
      by_cases h4 : (w.restrict e).v4 = []
      · by_cases h6 : (w.restrict e).v6 = []
        · exact Or.inr (Or.inr fun hf => hn.2 ⟨⟨h4, h6⟩, hf⟩)
        · exact Or.inr (Or.inl h6)
      · exact Or.inl h4
  · cases h

/-! ## The SMF machine -/

/-- The initiation starts T3591 and enters the state PDU SESSION MODIFICATION PENDING. -/
@[req "REQ-24501-6.3.2.2-052"]
theorem start_starts_t3591 (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (c : Command)
    (s3 : Bool) (h : st.state = .pduSessionActive) :
    let r := Smf.handle cfg ctx st (.input (.start c s3))
    r.1.state = .pduSessionModificationPending ∧ r.2.1 = [.start .t3591 cfg.t3591] ∧
      r.2.2 = [.send c] := by
  simp [Smf.handle, h]

/-- The COMPLETE stops T3591 and the procedure ends in the state PDU SESSION ACTIVE. -/
@[req "REQ-24501-6.3.2.3-113"]
theorem complete_stops (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (p : Option Bytes)
    (h : st.state = .pduSessionModificationPending) :
    let r := Smf.handle cfg ctx st (.input (.complete p))
    r.1.state = .pduSessionActive ∧ TimerCmd.stop .t3591 ∈ r.2.1 := by
  simp [Smf.handle, Smf.abortProc, h]

/-- After the COMPLETE of a command of an SSC mode 3 PDU session with the cause #39, T3593 is
started with the PDU session address lifetime that the command carried, and with the default value
when it carried none. -/
@[req "REQ-24501-6.3.2.3-114" "REQ-24501-6.3.2.3-115"]
theorem complete_t3593 (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (p : Option Bytes)
    (c : Command) (h : st.state = .pduSessionActive)
    (hcause : c.cause = some Cause.reactivationRequested) :
    let r := Smf.handle cfg ctx st (.input (.start c true))
    TimerCmd.start .t3593 (c.epco.addressLifetime.getD cfg.t3593Default) ∈
      (Smf.handle cfg ctx r.1 (.input (.complete p))).2.1 := by
  simp [Smf.handle, h, hcause]

/-- The COMMAND REJECT stops T3591 and aborts the procedure. -/
@[req "REQ-24501-6.3.2.4-040"]
theorem reject_stops (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (c : Nat)
    (h : st.state = .pduSessionModificationPending) :
    let r := Smf.handle cfg ctx st (.input (.commandReject c))
    r.1.state = .pduSessionActive ∧ r.2.1 = [.stop .t3591] ∧ r.2.2 = [.aborted] := by
  simp [Smf.handle, Smf.abortProc, h]

/-- The retransmission counter never exceeds four. -/
theorem retx_le (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (e : TEvent SmfIn SmfTimer)
    (h : st.retx ≤ maxRetransmissions) : (Smf.handle cfg ctx st e).1.retx ≤ maxRetransmissions := by
  have hm : maxRetransmissions = 4 := rfl
  rw [hm] at h ⊢
  rcases e with i | t
  · cases i <;> simp only [Smf.handle, Smf.abortProc] <;> split_ifs <;> simp <;> omega
  · cases t <;> simp only [Smf.handle, Smf.abortProc] <;> (try split_ifs) <;> (try split) <;>
      (try split_ifs) <;> simp <;> omega

/-- On the first four expiries of T3591 the command is resent and the timer restarted. -/
@[req "REQ-24501-6.3.2.5-001"]
theorem expiry_resend (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (c : Command)
    (hs : st.state = .pduSessionModificationPending) (hc : st.cmd = some c)
    (hr : st.retx < maxRetransmissions) :
    let r := Smf.handle cfg ctx st (.expiry .t3591)
    r.1.state = .pduSessionModificationPending ∧ r.2.1 = [.start .t3591 cfg.t3591] ∧
      r.2.2 = [.resend c] ∧ r.1.retx = st.retx + 1 := by
  simp [Smf.handle, hs, hc, hr]

/-- On the fifth expiry the procedure is aborted and no timer is started. -/
@[req "REQ-24501-6.3.2.5-002"]
theorem expiry_abort (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (c : Command)
    (hs : st.state = .pduSessionModificationPending) (hc : st.cmd = some c)
    (hr : st.retx = maxRetransmissions) :
    let r := Smf.handle cfg ctx st (.expiry .t3591)
    r.1.state = .pduSessionActive ∧ r.2.1 = [] ∧ SmfOut.aborted ∈ r.2.2 := by
  have : ¬ st.retx < maxRetransmissions := by omega
  simp [Smf.handle, Smf.abortProc, hs, hc, this]

/-- A collision with a PDU SESSION RELEASE REQUEST for the same PDU session aborts the procedure
and proceeds with the release. -/
@[req "REQ-24501-6.3.2.5-006"]
theorem collision_release (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt)
    (hs : st.state = .pduSessionModificationPending) :
    let r := Smf.handle cfg ctx st (.input (.releaseRequest true))
    r.1.state = .pduSessionActive ∧ SmfOut.proceedRelease ∈ r.2.2 := by
  simp [Smf.handle, Smf.abortProc, hs]

/-- A PDU SESSION MODIFICATION REQUEST of the UE for the same PDU session does not change the
state: the SMF proceeds with its own procedure. -/
theorem collision_modRequest (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt) (u : Bool)
    (hs : st.state = .pduSessionModificationPending) :
    let r := Smf.handle cfg ctx st (.input (.modRequest true u))
    r.1 = st ∧ r.2.1 = [] := by
  simp [Smf.handle, hs]

/-- The expiry of T3591 outside of the pending state does nothing. -/
theorem expiry_idle (cfg : SmfConfig) (ctx : TCtx SmfTimer) (st : SmfSt)
    (hs : st.state = .pduSessionActive) :
    Smf.handle cfg ctx st (.expiry .t3591) = (st, [], []) := by
  simp [Smf.handle, hs]

/-! ## The UE -/

theorem stopFor_subset (c : Ctx) (k : BoKind) (t : Table) : ∀ e ∈ stopFor c k t, e ∈ t := by
  intro e he
  simp only [stopFor, List.mem_filter] at he
  exact he.1

theorem stopFor_removes (c : Ctx) (k : BoKind) (t : Table) :
    ∀ e ∈ stopFor c k t, e.hits c k = false := by
  intro e he
  simp only [stopFor, List.mem_filter, Bool.not_eq_true'] at he
  exact he.2

theorem stopFor_idem (c : Ctx) (k : BoKind) (t : Table) :
    stopFor c k (stopFor c k t) = stopFor c k t := by
  simp only [stopFor, List.filter_filter, Bool.and_self]

/-- The back-off timer T3584 of the session is stopped, and T3396 when a DNN was provided
(NOTE 1 and NOTE 2 of clause 6.3.2.3: both timers are stopped together). -/
theorem stopBackoffs_both (c : Ctx) (t : Table) (hd : c.key.dnn.isSome = true) :
    (∀ e ∈ stopBackoffs c t, e.hits c .t3584 = false) ∧
    (∀ e ∈ stopBackoffs c t, e.hits c .t3396 = false) := by
  unfold stopBackoffs
  simp only [hd, Bool.true_or, ite_true]
  split
  · refine ⟨fun e he => stopFor_removes c .t3584 _ e (stopFor_subset _ _ _ e he), fun e he => ?_⟩
    have h2 := stopFor_subset c .t3585 _ e he
    have h3 := stopFor_subset c .t3584 _ e h2
    exact stopFor_removes c .t3396 t e h3
  · refine ⟨fun e he => stopFor_removes c .t3584 _ e he, fun e he => ?_⟩
    have h3 := stopFor_subset c .t3584 _ e he
    exact stopFor_removes c .t3396 t e h3

/-- An emergency PDU session without DNN does not stop the timer T3396 associated with no DNN. -/
theorem stopBackoffs_emergency_no_dnn (c : Ctx) (t : Table) (hd : c.key.dnn = none)
    (he : c.key.emergency = true) :
    ∀ e ∈ t, e.kind = .t3396 → e ∈ stopBackoffs c t := by
  intro e hm hk
  have h84 : e.hits c .t3584 = false := by simp [BoEntry.hits, hk]
  have h85 : e.hits c .t3585 = false := by simp [BoEntry.hits, hk]
  have hc : (c.key.dnn.isSome || !c.key.emergency) = false := by simp [hd, he]
  unfold stopBackoffs
  rw [hc]
  simp only [Bool.false_eq_true, ite_false]
  split
  · simp [stopFor, h84, h85, hm]
  · simp [stopFor, h84, hm]

@[req "REQ-24501-6.3.2.3-072"]
theorem alwaysOn_required (s : AlwaysOnSt) (b : Bool) :
    (alwaysOnAfter s b (some .required)).2 = true := rfl

@[req "REQ-24501-6.3.2.3-073"]
theorem alwaysOn_notAllowed (s : AlwaysOnSt) (b : Bool) :
    (alwaysOnAfter s b (some .notAllowed)).2 = false := rfl

@[req "REQ-24501-6.3.2.3-074"]
theorem alwaysOn_isc_absent (s : AlwaysOnSt) :
    (alwaysOnAfter s true none).2 = false := rfl

@[req "REQ-24501-6.3.2.3-075" "REQ-24501-6.3.2.3-076"]
theorem alwaysOn_absent (s : AlwaysOnSt) :
    (alwaysOnAfter s false none).2 = s.requiredReceived := rfl

/-- The re-establishment uses a PDU session ID different from the old one, and the old one is
sent in the UL NAS TRANSPORT. -/
@[req "REQ-24501-6.3.2.3-053"]
theorem reestablish_fresh (used : List Nat) (o : OldSession) (alt : Option AltIe)
    (n : NewEstablishment) (h : reestablish used o alt = some n) :
    n.psi ≠ o.psi ∧ n.psi ∉ used ∧ n.oldPsi = o.psi := by
  unfold reestablish at h
  obtain ⟨p, hp, hn⟩ := Option.map_eq_some_iff.mp h
  have hf0 := List.find?_some (show List.find? (fun p => !(o.psi :: used).contains p)
    (List.range' 1 15) = some p from hp)
  have hf : ¬p = o.psi ∧ p ∉ used := by simpa using hf0
  have hpsi : n.psi = p := by rw [← hn]
  have hold : n.oldPsi = o.psi := by rw [← hn]
  rw [hpsi]
  exact ⟨hf.1, hf.2, hold⟩

/-- The PDU session type, SSC mode and DNN are those of the present PDU session. -/
@[req "REQ-24501-6.3.2.3-054" "REQ-24501-6.3.2.3-055" "REQ-24501-6.3.2.3-056"]
theorem reestablish_params (used : List Nat) (o : OldSession) (alt : Option AltIe)
    (n : NewEstablishment) (h : reestablish used o alt = some n) :
    n.pduType = o.pduType ∧ n.sscMode = o.sscMode ∧ n.dnn = o.dnn := by
  unfold reestablish at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl⟩

/-- A single access PDU session is re-established on its own access only. -/
@[req "REQ-24501-6.3.2.3-052"]
theorem reestablish_single (o : OldSession) (h : o.ma = false) :
    reestablishAccesses o = [o.assocAccess] := by
  simp [reestablishAccesses, h]

theorem reestablish_le_two (o : OldSession) : (reestablishAccesses o).length ≤ 2 := by
  unfold reestablishAccesses
  split_ifs <;> simp

/-- The T3587 restart after a power cycle follows the rule of the other back-off timers. -/
theorem t3587_restart_pos (t1 t r : Nat) (h : t3587AfterPowerOff t1 t = some r) : 0 < r := by
  unfold t3587AfterPowerOff restoreAfterPowerOff at h
  by_cases hh : t < t1
  · simp [hh] at h; omega
  · simp [hh] at h

/-- A join accepted by the SMF is passed to the lower layers. -/
theorem applyMbs_join_lower (s : MbsSt) (i : MbsInfo) (h : i.decision = .joinAccepted) :
    MbsOut.tmgiToLower i.tmgi ∈ (applyMbs s i).2 := by
  simp [applyMbs, h]

/-- A removal deletes the stored TMGI in the lower layers. -/
@[req "REQ-24501-6.3.2.3-090"]
theorem applyMbs_remove_lower (s : MbsSt) (i : MbsInfo) (h : i.decision = .removed) :
    MbsOut.deleteTmgiInLower i.tmgi ∈ (applyMbs s i).2 := by
  simp [applyMbs, h]

/-- A deactivated back-off prevents any new attempt for the TMGI. -/
theorem mayJoin_blocked (s : MbsSt) (t : Nat) (a : Bool) (h : (t, T3587.deactivated) ∈ s.backoffs) :
    mayJoin s t a = false := by
  simp only [mayJoin, Bool.and_eq_false_iff, Bool.not_eq_false']
  left
  simp only [List.any_eq_true]
  exact ⟨_, h, by simp⟩

/-! ## Mapped EPS bearer contexts and combined deletions -/

theorem contextVerdict_cause (f : EpsFacts) (c : Nat) (h : contextVerdict f = .deleteContext c) :
    c ∈ Cause.deletionCauses := by
  unfold contextVerdict at h
  split at h
  · cases h; simp [Cause.deletionCauses, Cause.invalidMappedEbi]
  · split at h
    · rename_i d hd
      cases h
      unfold tftCause at hd
      split_ifs at hd <;> try (cases hd; done)
      all_goals simp_all [Cause.deletionCauses, Cause.semanticTft, Cause.syntacticalTft,
        Cause.semanticPacketFilter, Cause.syntacticalPacketFilter]
    · cases h

theorem combinedCause_mem (cs : List Nat) (c : Nat) (h : combinedCause cs = some c) :
    c ∈ Cause.deletionCauses := by
  unfold combinedCause at h
  have := List.mem_of_mem_head? h
  simp only [List.mem_filter] at this
  simpa using this.2

/-- The update of the association discards the associations of a deleted mapped EPS bearer context. -/
theorem updateAssoc_deleted (a : Assoc) (n : List (Nat × Nat)) (d : List Nat) :
    ∀ p ∈ updateAssoc a n d, p.2 ∉ d := by
  intro p hp
  simp only [updateAssoc, List.mem_filter, Bool.not_eq_true'] at hp
  simpa using hp.2

/-- An error in a mapped EPS bearer context makes the UE delete it, never the QoS rules. -/
theorem epsDeletions_causes (cs : List (Nat × EpsFacts)) :
    ∀ p ∈ epsDeletions cs, p.2 ∈ Cause.deletionCauses := by
  intro p hp
  simp only [epsDeletions, List.mem_filterMap] at hp
  obtain ⟨q, _, hq⟩ := hp
  split at hq
  · rename_i c hc
    cases hq
    exact contextVerdict_cause _ _ hc
  · cases hq

/-! ## The QoS checks and the UE decision -/

theorem ruleReaction_reject (cur : List QosRule) (o : Bool) (r : QosRule) (e : QErr) (c : Nat)
    (h : ruleReaction cur o r e = some (.reject c)) : c = 83 ∨ c = 84 ∨ c = 44 ∨ c = 45 := by
  cases e <;> simp only [ruleReaction] at h <;> (try split_ifs at h) <;>
    first
      | (cases h; simp)
      | (cases h)
      | (obtain ⟨_, _, hm⟩ := Option.map_eq_some_iff.1 h; cases hm)

theorem flowReaction_reject (q : Option Nat) (o : Bool) (d : QosFlowDescription) (e : QErr) (c : Nat)
    (h : flowReaction q o d e = some (.reject c)) : c = 83 ∨ c = 84 := by
  cases e <;> simp only [flowReaction] at h <;> (try split_ifs at h) <;>
    first | (cases h; simp) | (cases h)

/-- A command for a PDU session in state PDU SESSION INACTIVE only gets a 5GSM STATUS with #43. -/
theorem ueHandle_inactive (i : UeIn) (h : i.state = .pduSessionInactive) :
    ueHandle i = { state := .pduSessionInactive, outs := [.status 43] } := by
  simp [ueHandle, h, Cause.invalidPsi]

theorem uePre_mem (i : UeIn) : ∀ x ∈ uePre i, x = .abortOwnModification ∨ x = .stopT3581 := by
  intro x hx
  simp only [uePre, List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx <;> simp_all
  · split at hx <;> simp_all

theorem uePre_no_answer (i : UeIn) :
    (∀ p, UeOut.complete p ∉ uePre i) ∧ (∀ c d, UeOut.commandReject c d ∉ uePre i) ∧
    (∀ c, UeOut.release c ∉ uePre i) ∧ (∀ c d e, UeOut.followUpRequest c d e ∉ uePre i) := by
  refine ⟨fun p h => ?_, fun c d h => ?_, fun c h => ?_, fun c d e h => ?_⟩ <;>
    (rcases uePre_mem i _ h with h | h <;> cases h)

theorem resourceReject_eq (i : UeIn) (c : Nat) (h : resourceReject i = some c) : c = 26 := by
  unfold resourceReject at h
  split at h
  · cases h; rfl
  · cases h

/-- A command that is accepted (COMPLETE) is not rejected, and the PDU session is released with it
only when a check defers the release to the completion of the procedure. -/
theorem ueActive_complete_exclusive (i : UeIn) (p : Bool)
    (h : UeOut.complete p ∈ (ueActive i).outs) :
    (∀ c d, UeOut.commandReject c d ∉ (ueActive i).outs) ∧
    (∀ c, UeOut.release c ∈ (ueActive i).outs →
      ∃ after, i.qos = .accept after ∧ after.findSome? Reac.releaseCause? = some c) := by
  obtain ⟨_, h2, h3, h4⟩ := uePre_no_answer i
  unfold ueActive at h ⊢
  split <;> rename_i hr <;> simp only [hr] at h ⊢
  · simp at h
    exact absurd h (by simpa using (uePre_no_answer i).1 p)
  · split <;> rename_i hq <;> simp only [hq] at h ⊢
    · simp at h
      exact absurd h (by simpa using (uePre_no_answer i).1 p)
    · simp at h
      exact absurd h (by simpa using (uePre_no_answer i).1 p)
    · refine ⟨fun c d hm => ?_, fun c hm => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | hm) | hm
        · exact h2 c d hm
        · simp at hm
        · split at hm
          · simp at hm
          · split_ifs at hm <;> (try simp at hm); split at hm <;> simp at hm
      · simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | hm) | hm
        · exact absurd hm (h3 c)
        · simp at hm
        · refine ⟨_, rfl, ?_⟩
          split at hm
          · rename_i c' hc'
            simp only [List.mem_singleton, UeOut.release.injEq] at hm
            rw [hm]; exact hc'
          · split_ifs at hm <;> (try simp at hm); split at hm <;> simp at hm

/-- A rejection only has the causes of the clause when the checks only produce them: #26 for the
resources, and the causes of the QoS checks. -/
theorem ueActive_reject_cause (i : UeIn)
    (hq : ∀ c, i.qos = .reject c → c = 83 ∨ c = 84 ∨ c = 44 ∨ c = 45)
    (c : Nat) (d : Bool) (h : UeOut.commandReject c d ∈ (ueActive i).outs) :
    c = 26 ∨ c = 83 ∨ c = 84 ∨ c = 44 ∨ c = 45 := by
  obtain ⟨_, h2, _, _⟩ := uePre_no_answer i
  unfold ueActive at h
  split at h <;> rename_i hr
  · simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact absurd h (h2 c d)
    · cases h
      exact Or.inl (resourceReject_eq i _ hr)
  · split at h <;> rename_i hq'
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact absurd h (h2 c d)
      · cases h
        rcases hq _ hq' with h | h | h | h <;> simp [h]
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact absurd h (h2 c d)
      · cases h
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact absurd h (h2 c d)
      · cases h
      · rename_i after
        split at h
        · simp at h
        · by_cases hc : ((followUpCauses i after).isEmpty && i.createNoFlow == 0) = true
          · simp [hc] at h
          · rw [ite_eq_right hc] at h
            split at h <;> simp at h

/-- A mapped EPS bearer context whose new request holds duplicate packet filter identifiers (and
no error of an earlier item) is deleted by a PDU SESSION MODIFICATION REQUEST with the cause #45,
sent after the PDU SESSION MODIFICATION COMPLETE. -/
@[req "REQ-24501-6.3.2.3-036"]
theorem duplicateIds_followUp (i : UeIn) (ebi : Nat) (f : EpsFacts)
    (hop : operationError f = false) (htft : f.hasTft = true)
    (hdel : f.deleteTftOnDedicated = false) (hempty : f.deleteFiltersEmptiesTft = false)
    (hfl : f.emptyFilterList = false) (hne : f.nonEmptyForDeleteOrNoOp = false)
    (hcode : f.tftCodingError = false) (hconf : f.conflictingFilter = false)
    (hul : f.dedicatedWithoutUl = false) (hdup : f.duplicateIdsInRequest = true)
    (heps : i.epsDeletions = epsDeletions [(ebi, f)]) (h85 : i.ebi85 = false)
    (hres : resourceReject i = none) (hqos : i.qos = .accept []) :
    (ueActive i).outs = uePre i ++
      [.complete i.portToDeliver,
       .followUpRequest Cause.syntacticalPacketFilter [] [(ebi, Cause.syntacticalPacketFilter)]] := by
  have hv : contextVerdict f = .deleteContext Cause.syntacticalPacketFilter := by
    simp [contextVerdict, tftCause, hop, htft, hdel, hempty, hfl, hne, hcode, hconf, hul, hdup]
  have he : i.epsDeletions = [(ebi, Cause.syntacticalPacketFilter)] := by
    simp [heps, epsDeletions, hv]
  have hc : combinedCause [Cause.syntacticalPacketFilter] =
      some Cause.syntacticalPacketFilter := by decide
  simp [ueActive, hres, hqos, followUpCauses, he, h85, hc]

/-! ## Errors in QoS flow descriptions, up to the messages sent -/

open FiveGLean.TS24501.IE.Sm in
/-- Cases 15 and 16: after the COMPLETE, the UE sends a PDU SESSION MODIFICATION REQUEST with the
cause #83 that deletes the QoS flow description. -/
@[req "REQ-24501-6.3.2.4-022"]
theorem flow_a15_a16_deletion (defQfi : Option Nat) (other : Bool) (d : QosFlowDescription)
    (e : QErr) (he : e = .a15 ∨ e = .a16) (i : UeIn) (hres : resourceReject i = none)
    (hqos : i.qos = verdictOf (flowReaction defQfi other d e).toList)
    (heps : i.epsDeletions = []) (h85 : i.ebi85 = false) :
    (ueActive i).outs = uePre i ++
      [.complete i.portToDeliver, .followUpRequest 83 [.deleteFlow d.qfi.val 83] []] := by
  have hq : i.qos = .accept [.deleteFlow d.qfi.val 83] := by
    rcases he with rfl | rfl <;> exact hqos
  have hc : combinedCause [83] = some 83 := by decide
  simp [ueActive, hres, hq, followUpCauses, heps, h85, Reac.cause, Reac.releaseCause?, hc]

open FiveGLean.TS24501.IE.Sm in
/-- Case 8 on the default QoS rule: the UE sends a PDU SESSION RELEASE REQUEST with the cause
#84. -/
@[req "REQ-24501-6.3.2.4-029"]
theorem flow_b8_default_release (other : Bool) (d : QosFlowDescription) (i : UeIn)
    (hres : resourceReject i = none)
    (hqos : i.qos = verdictOf (flowReaction (some d.qfi.val) other d .b8).toList) :
    (ueActive i).outs = uePre i ++ [.release 84] := by
  have hq : i.qos = .release 84 := by
    rw [hqos]
    simp [flowReaction, verdictOf, Reac.isTerminal]
  simp [ueActive, hres, hq]

open FiveGLean.TS24501.IE.Sm in
/-- Case 8 on another rule, when another QoS rule or QoS flow description is valid: no rejection
and no release, the command is processed further. -/
@[req "REQ-24501-6.3.2.4-030"]
theorem flow_b8_other_valid (c : QCtx) (defQfi : Option Nat) (rules : List QosRule)
    (flows : List QosFlowDescription) (d : QosFlowDescription) (hd : defQfi ≠ some d.qfi.val)
    (hv : (∃ o ∈ rules, ruleErrs c c.existingRules (c.existingFlows ++ flows) o = []) ∨
      (∃ o ∈ flows, o ≠ d ∧ flowErrs c defQfi (c.existingFlows ++ flows) o = [])) :
    verdictOf (flowReaction defQfi (otherValidItem c defQfi rules flows d) d .b8).toList =
      .accept [.deleteFlowAndRules d.qfi.val 84] := by
  have ho : otherValidItem c defQfi rules flows d = true := by
    simp only [otherValidItem, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
      List.isEmpty_iff]
    rcases hv with ⟨o, hm, he⟩ | ⟨o, hm, hne, he⟩
    · exact Or.inr ⟨o, hm, he⟩
    · exact Or.inl ⟨o, ⟨hm, by simpa using hne⟩, he⟩
  simp [flowReaction, hd, ho, verdictOf, Reac.isTerminal, List.eraseDups_cons]

open FiveGLean.TS24501.IE.Sm in
/-- Then, after the completion, the UE deletes the flow description and its QoS rules and sends a
PDU SESSION MODIFICATION REQUEST with the cause #84 to delete them. -/
@[req "REQ-24501-6.3.2.4-031"]
theorem flow_b8_deletion (defQfi : Option Nat) (d : QosFlowDescription)
    (hd : defQfi ≠ some d.qfi.val) (s : StoredQos) (i : UeIn) (hres : resourceReject i = none)
    (hqos : i.qos = verdictOf (flowReaction defQfi true d .b8).toList)
    (heps : i.epsDeletions = []) (h85 : i.ebi85 = false) :
    (ueActive i).outs = uePre i ++ [.complete i.portToDeliver,
      .followUpRequest 84 [.deleteFlowAndRules d.qfi.val 84] []] ∧
    (∀ x ∈ (deleteLocally s [.deleteFlowAndRules d.qfi.val 84]).flows, x.qfi.val ≠ d.qfi.val) ∧
    (∀ x ∈ (deleteLocally s [.deleteFlowAndRules d.qfi.val 84]).rules,
      x.qfi? ≠ some d.qfi.val) := by
  have hq : i.qos = .accept [.deleteFlowAndRules d.qfi.val 84] := by
    rw [hqos]
    simp [flowReaction, hd, verdictOf, Reac.isTerminal, List.eraseDups_cons]
  have hc : combinedCause [84] = some 84 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [ueActive, hres, hq, followUpCauses, heps, h85, Reac.cause, Reac.releaseCause?, hc]
  · intro x hx h
    simp [deleteLocally, h] at hx
  · intro x hx h
    simp [deleteLocally, h] at hx

open FiveGLean.TS24501.IE.Sm in
/-- Case 5, old rule not the default one: no error is diagnosed, the new rule is stored and the old
rule with the same precedence value is deleted. -/
@[req "REQ-24501-6.3.2.4-011"]
theorem case5_old_rule_deleted (s : StoredQos) (flows : Option (List QosFlowDescription))
    (ambr : Option Nat) (o r : QosRule) (otherValid : Bool) (ho : o ∈ s.rules)
    (hop : r.op = .create) (hq : o.qri ≠ r.qri) (hp : r.precedence?.isSome)
    (hsame : o.precedence? = r.precedence?)
    (hnd : ∀ x ∈ s.rules, x.qri ≠ r.qri → x.precedence? = r.precedence? → x.dqr = false) :
    (ruleReaction s.rules otherValid r .a5).any Reac.isTerminal = false ∧
    r ∈ (replaceStored s (some [r]) flows ambr).rules ∧
    o ∉ (replaceStored s (some [r]) flows ambr).rules := by
  have hd : o.dqr = false := hnd o ho hq hsame
  have hq' : r.qri ≠ o.qri := Ne.symm hq
  refine ⟨?_, ?_, ?_⟩
  · have hc : (s.rules.filter fun x => x.qri != r.qri && x.precedence? == r.precedence?).any
        (·.dqr) = false := by
      rw [List.any_eq_false]
      intro x hx
      simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx
      simp [hnd x hx.1 hx.2.1 hx.2.2]
    simp only [ruleReaction, hc, Bool.false_eq_true, ite_false]
    cases (s.rules.filter fun x => x.qri != r.qri && x.precedence? == r.precedence?).head? <;>
      simp [Reac.isTerminal]
  · simp [replaceStored, processSequentially, stepRules, hop, displaced]
  · simp [replaceStored, processSequentially, stepRules, hop, displaced, hd, hq', hp, hsame]
    exact fun h => hq (congrArg QosRule.qri h)

open FiveGLean.TS24501.IE.Sm in
/-- Case 7 of the syntactical errors, rule that is not the default one, another rule valid: after the
completion, the UE deletes the rule without QoS flow description and requests its deletion with the
cause #84. -/
@[req "REQ-24501-6.3.2.4-028"]
theorem rule_b7_deletion (s : StoredQos) (cur : List QosRule) (r : QosRule) (hd : r.dqr = false)
    (i : UeIn) (hres : resourceReject i = none)
    (hqos : i.qos = verdictOf (ruleReaction cur true r .b7).toList)
    (heps : i.epsDeletions = []) (h85 : i.ebi85 = false) :
    (ueActive i).outs = uePre i ++ [.complete i.portToDeliver,
      .followUpRequest 84 [.deleteRule r.qri.toNat 84] []] ∧
    (∀ x ∈ (deleteLocally s [.deleteRule r.qri.toNat 84]).rules, x.qri ≠ r.qri) := by
  have hq : i.qos = .accept [.deleteRule r.qri.toNat 84] := by
    rw [hqos]
    simp [ruleReaction, hd, verdictOf, Reac.isTerminal, List.eraseDups_cons]
  have hc : combinedCause [84] = some 84 := by decide
  refine ⟨?_, ?_⟩
  · simp [ueActive, hres, hq, followUpCauses, heps, h85, Reac.cause, Reac.releaseCause?, hc]
  · intro x hx h
    simp [deleteLocally, h] at hx

end FiveGLean.TS24501.SM.NetMod
