/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelUe
import FiveGLean.TS24501.SM.ModRelProofs
import Mathlib.Tactic.SplitIfs

/-!
# TS 24.501 clause 6.3.3: theorems about the UE handler and the back-off timers

* the release: the effect of the command on single access, MA PDU sessions and #46; a command for
  an inactive PDU session is answered by #43 only; a command always gets a PDU SESSION RELEASE
  COMPLETE with its PTI; retransmitted commands change nothing; T3582 stops;
* the back-off timers: stopping is idempotent and removes exactly the hit timers, an emergency PDU
  session never stops the timers associated with no DNN or no S-NSSAI, #39 ignores the Back-off
  timer value, the zero value leaves no timer, a deactivated or running value blocks, the events
  that never stop a timer.
-/

namespace FiveGLean.TS24501.SM.NetRel.Ue

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.SM.NetRel
  FiveGLean.Spec

/-! ## Effect of the command -/

@[req "REQ-24501-6.3.3.3-001"]
theorem effectOf_single (i : UeInfo) (c : Cmd) (h : i.ma = false) : effectOf i c = .whole := by
  simp [effectOf, h]

@[req "REQ-24501-6.3.3.3-006"]
theorem effectOf_noAccess (i : UeInfo) (c : Cmd) (h : c.accessType = none) : effectOf i c = .whole := by
  unfold effectOf; split <;> simp [h]

@[req "REQ-24501-6.3.3.2-013"]
theorem effectOf_ladn (i : UeInfo) (c : Cmd) (h : c.cause = ModRel.Cause.outOfLadnArea) :
    effectOf i c = .whole := by
  simp [effectOf, h, ModRel.Cause.outOfLadnArea]

@[req "REQ-24501-6.3.3.3-003"]
theorem effectOf_both (i : UeInfo) (c : Cmd) (a b : Access) (hm : i.ma = true) (hc : c.accessType = some a)
    (hn : c.cause ≠ ModRel.Cause.outOfLadnArea) (ha : a ∈ i.up) (hb : b ∈ i.up) (hne : b ≠ a) :
    effectOf i c = .oneAccess a := by
  have h1 : (i.up.any (· != a)) = true := by
    simp only [List.any_eq_true]; exact ⟨b, hb, by simpa using hne⟩
  have hn' : (c.cause == ModRel.Cause.outOfLadnArea) = false := by simpa using hn
  simp [effectOf, hn', hm, hc, ha, h1]

@[req "REQ-24501-6.3.3.3-005"]
theorem effectOf_onlyAccess (i : UeInfo) (c : Cmd) (a : Access) (hm : i.ma = true)
    (hc : c.accessType = some a) (hu : i.up = [a]) : effectOf i c = .whole := by
  unfold effectOf
  split
  · rfl
  · simp [hm, hc, hu]

@[req "REQ-24501-6.3.3.6-002"]
theorem effectOf_otherAccess (i : UeInfo) (c : Cmd) (a b : Access) (hm : i.ma = true)
    (hn : c.cause ≠ ModRel.Cause.outOfLadnArea) (hc : c.accessType = some a) (hu : i.up = [b])
    (hne : b ≠ a) : effectOf i c = .alreadyReleased a := by
  have hn' : (c.cause == ModRel.Cause.outOfLadnArea) = false := by simpa using hn
  have : a ≠ b := fun h => hne h.symm
  simp [effectOf, hn', hm, hc, hu, this]

/-! ## The handler -/

/-- A command for a PDU session in state PDU SESSION INACTIVE is answered by a 5GSM STATUS with
#43 and nothing else happens. -/
@[req "REQ-24501-6.3.3.6-001"]
theorem rxCmd_inactive (cfg : Config) (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess = .pduSessionInactive) :
    rxCmd cfg st c = (st, [], [.sendStatus c.psi ModRel.Cause.invalidPsi]) := by
  simp [rxCmd, hp, h]

/-- Every command for an active PDU session that is not a retransmission is answered by the PDU
SESSION RELEASE COMPLETE with the PTI of the command. -/
@[req "REQ-24501-6.3.3.3-156" "REQ-24501-6.3.3.3-001"]
theorem rxCmd_complete (cfg : Config) (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) :
    Out.sendComplete c.psi c.pti ∈ (rxCmd cfg st c).2.2 := by
  unfold rxCmd
  simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have : (st.sess == .pduSessionInactive) = false := by simpa using h
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · simp

/-- A retransmitted command (same PTI as an accepted one) changes nothing and is answered by the
PDU SESSION RELEASE COMPLETE again (clause 7.3.1). -/
theorem rxCmd_retransmission (cfg : Config) (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) (hn : c.pti ≠ noPti) (hr : c.pti ∈ st.retained) :
    rxCmd cfg st c = (st, [], [.sendComplete c.psi c.pti]) := by
  have h1 : (st.sess == .pduSessionInactive) = false := by simpa using h
  simp [rxCmd, hp, h1, hn, hr]

/-- The command whose PTI is the one of the UE-requested release stops T3582. -/
@[req "REQ-24501-6.3.3.3-011"]
theorem rxCmd_stops_t3582 (cfg : Config) (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) (hn : c.pti ≠ noPti) (hu : st.uePti = some c.pti)
    (hr : c.pti ∉ st.retained) :
    TimerCmd.stop UeTimer.t3582 ∈ (rxCmd cfg st c).2.1 := by
  have h1 : (st.sess == .pduSessionInactive) = false := by simpa using h
  have h2 : (st.retained.contains c.pti) = false := by simpa using hr
  simp [rxCmd, hp, h1, hn, hu, h2, hr]

/-- The PTI of the command is retained (when the UE chooses to) so that a retransmission is
recognised. -/
@[req "REQ-24501-6.3.3.3-012"]
theorem rxCmd_retains (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) (hn : c.pti ≠ noPti) (hr : c.pti ∉ st.retained) :
    c.pti ∈ (rxCmd {} st c).1.retained := by
  have h1 : (st.sess == .pduSessionInactive) = false := by simpa using h
  have h2 : (st.retained.contains c.pti) = false := by simpa using hr
  simp [rxCmd, hp, h1, hn, h2, hr]

/-- A command for another PDU session does nothing. -/
theorem rxCmd_other (cfg : Config) (st : UeSt) (c : Cmd) (h : c.psi ≠ st.info.psi) :
    rxCmd cfg st c = (st, [], []) := by
  simp [rxCmd, h]

/-- The release of one access keeps the PDU session active, a whole release makes it inactive. -/
theorem rxCmd_sess (cfg : Config) (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) (hr : c.pti ∉ st.retained) :
    (rxCmd cfg st c).1.sess = if effectOf st.info c = .whole then .pduSessionInactive else .pduSessionActive := by
  have h1 : (st.sess == .pduSessionInactive) = false := by simpa using h
  have h2 : (st.retained.contains c.pti) = false := by simpa using hr
  simp [rxCmd, hp, h1, h2, hr]

/-- #39 triggers the re-establishment of the released PDU session, when the UE chooses to. -/
@[req "REQ-24501-6.3.3.3-013" "REQ-24501-6.3.3.3-018"]
theorem rxCmd_reactivate (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) (hr : c.pti ∉ st.retained)
    (hc : c.cause = ModRel.Cause.reactivationRequested) :
    Out.reestablish (reestReq st.info c) ∈ (rxCmd {} st c).2.2 := by
  have h1 : (st.sess == .pduSessionInactive) = false := by simpa using h
  have h2 : (st.retained.contains c.pti) = false := by simpa using hr
  simp [rxCmd, hp, h1, h2, hc, hr]

/-- The re-establishment keeps the Alternative S-NSSAI of the command and the S-NSSAI of the
released session (to be replaced). -/
@[req "REQ-24501-6.3.3.3-018"]
theorem reestReq_alt (i : UeInfo) (c : Cmd) :
    (reestReq i c).alt = c.altSnssai ∧ (reestReq i c).snssai = i.bo.key.snssai := by
  simp [reestReq]

/-- The service-level-AA response of #29 is forwarded to the upper layers. -/
@[req "REQ-24501-6.3.3.3-155"]
theorem rxCmd_slaa (cfg : Config) (st : UeSt) (c : Cmd) (hp : c.psi = st.info.psi)
    (h : st.sess ≠ .pduSessionInactive) (hr : c.pti ∉ st.retained)
    (hc : c.cause = ModRel.Cause.authFailed) (hs : c.slaa = some .slarFailed) :
    Out.forwardSlaa ∈ (rxCmd cfg st c).2.2 := by
  have h1 : (st.sess == .pduSessionInactive) = false := by simpa using h
  have h2 : (st.retained.contains c.pti) = false := by simpa using hr
  simp [rxCmd, hp, h1, h2, hc, hs, hr, ModRel.Cause.authFailed]

/-- No slice timer without an on-demand S-NSSAI. -/
theorem sliceTimers_none (i : UeInfo) (e : Effect) (h : i.onDemandOthers = none) :
    sliceTimers i e = [] := by
  simp [sliceTimers, h]

/-- The slice deregistration inactivity timer starts only when no other PDU session is
associated with the S-NSSAI. -/
@[req "REQ-24501-6.3.3.3-007" "REQ-24501-6.3.3.3-008" "REQ-24501-6.3.3.3-009"]
theorem sliceTimers_noOthers (i : UeInfo) (e : Effect) (os : List (Bool × List Access))
    (h : i.onDemandOthers = some os) (a : Access) (ha : a ∈ sliceTimers i e) : os = [] := by
  unfold sliceTimers at ha
  rw [h] at ha
  cases e <;> cases hm : i.ma <;> simp_all <;> (try split at ha) <;> simp_all
  all_goals (try (cases os <;> simp_all))

/-- The multicast MBS sessions are left when the whole PDU session is released. -/
@[req "REQ-24501-6.3.3.3-010"]
theorem mbsLeft_whole (i : UeInfo) : mbsLeft i .whole = i.hasMbs := rfl

/-! ## Back-off timers -/

/-- A timer associated with no DNN or no S-NSSAI is not stopped for an emergency PDU session. -/
@[req "REQ-24501-6.3.3.3-021" "REQ-24501-6.3.3.3-024" "REQ-24501-6.3.3.3-028"
  "REQ-24501-6.3.3.3-030"]
theorem stopT_exempt (c : Ctx) (k : BoKind) (t : Table) (h : exempt k c.key = true) :
    stopT c k t = t := by
  simp [stopT, h]

theorem stopT_sub (c : Ctx) (k : BoKind) (t : Table) : ∀ e ∈ stopT c k t, e ∈ t := by
  intro e he
  unfold stopT at he
  split at he
  · exact he
  · exact (List.mem_filter.mp he).1

theorem stopT_no_hit (c : Ctx) (k : BoKind) (t : Table) (h : exempt k c.key = false) :
    ∀ e ∈ stopT c k t, hit c k e = false := by
  intro e he
  simp only [stopT, h] at he
  simpa using (List.mem_filter.mp he).2

theorem stopT_idem (c : Ctx) (k : BoKind) (t : Table) : stopT c k (stopT c k t) = stopT c k t := by
  unfold stopT
  split
  · rfl
  · rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp

/-- Without a Back-off timer value IE, or with #39, the three timers of the session are stopped
(and none is started). -/
@[req "REQ-24501-6.3.3.3-019" "REQ-24501-6.3.3.3-022" "REQ-24501-6.3.3.3-025"]
theorem onCommand_noValue (c : Ctx) (cmd : Cmd) (t : Table) (h : cmd.backoff = none) :
    onCommand c cmd t = stopAll c t := by
  simp [onCommand, h]

@[req "REQ-24501-6.3.3.3-055" "REQ-24501-6.3.3.3-019"]
theorem onCommand_reactivation (c : Ctx) (cmd : Cmd) (t : Table)
    (h : cmd.cause = ModRel.Cause.reactivationRequested) : onCommand c cmd t = stopAll c t := by
  simp [onCommand, h, ModRel.Cause.reactivationRequested]

/-- The value zero stops the timer and starts none. -/
@[req "REQ-24501-6.3.3.3-044" "REQ-24501-6.3.3.3-046" "REQ-24501-6.3.3.3-079"
  "REQ-24501-6.3.3.3-107"]
theorem congestion_zero (c : Ctx) (r : Reject) (k : BoKind) (t : Table) :
    congestion c r k .zero t = stopT c k t := by
  simp [congestion, congestionEntry]

/-- A value that is neither zero nor deactivated starts a running timer, a deactivated one a
deactivated timer, unless the session identification is exempt. -/
@[req "REQ-24501-6.3.3.3-036" "REQ-24501-6.3.3.3-065" "REQ-24501-6.3.3.3-099"]
theorem congestion_start (c : Ctx) (r : Reject) (k : BoKind) (n : Nat) (t : Table) (e : ModRel.BoEntry)
    (he : congestionEntry c r k (.secs n) = some e) (hx : exempt k c.key = false) :
    e ∈ congestion c r k (.secs n) t ∧ e.status = .running := by
  simp only [congestion, he, hx]
  refine ⟨by simp, ?_⟩
  simp only [congestionEntry] at he
  split at he
  · injection he with h; rw [← h]; simp
  · simp at he

@[req "REQ-24501-6.3.3.3-040" "REQ-24501-6.3.3.3-071"]
theorem congestion_deactivated (c : Ctx) (r : Reject) (k : BoKind) (t : Table) (e : ModRel.BoEntry)
    (he : congestionEntry c r k .deactivated = some e) (hx : exempt k c.key = false) :
    e ∈ congestion c r k .deactivated t ∧ e.status = .deactivated := by
  simp only [congestion, he, hx]
  refine ⟨by simp, ?_⟩
  simp only [congestionEntry] at he
  split at he
  · injection he with h; rw [← h]; simp
  · simp at he

/-- The scope of T3584 and T3585: all networks if the ABO bit is set, else the registered one. -/
@[req "REQ-24501-6.3.3.3-087" "REQ-24501-6.3.3.3-088" "REQ-24501-6.3.3.3-111" "REQ-24501-6.3.3.3-112"]
theorem scope_abo (c : Ctx) (cmd : Cmd) (k : BoKind) (hk : k = .t3584 ∨ k = .t3585) :
    scopeOf c cmd.reject k = if cmd.congestionAbo.getD false then .allNets else .registered := by
  rcases hk with rfl | rfl <;> cases hh : cmd.congestionAbo.getD false <;>
    simp [scopeOf, Cmd.reject, hh]

/-- The scope of T3396 in an SNPN: all equivalent SNPNs if the UE supports them, the registered
SNPN otherwise; in a PLMN the registered PLMN. -/
@[req "REQ-24501-6.3.3.3-048" "REQ-24501-6.3.3.3-049"]
theorem scope_t3396 (c : Ctx) (cmd : Cmd) :
    scopeOf c cmd.reject .t3396 = if c.snpn && c.supportsEqSnpn then .allNets else .registered := by
  simp [scopeOf]

/-- The congestion re-attempt indicator is ignored for #26. -/
@[req "REQ-24501-6.3.3.3-031"]
theorem scope_t3396_ignores_abo (c : Ctx) (r r' : Reject) :
    scopeOf c r .t3396 = scopeOf c r' .t3396 := rfl

/-- Cause #29: the combination is blocked for establishment requests while the timer runs or is
deactivated. -/
@[req "REQ-24501-6.3.3.3-119" "REQ-24501-6.3.3.3-121" "REQ-24501-6.3.3.3-123" "REQ-24501-6.3.3.3-139"]
theorem onAuth_blocks (c : Ctx) (cmd : Cmd) (a : List AuthEntry) (v : BoVal) (hv : v ≠ .zero)
    (hc : cmd.cause = ModRel.Cause.authFailed) (hb : cmd.backoff = some v) :
    authBlocks (onAuth c cmd a) c.net c.key.dnn c.key.snssai = true := by
  cases v with
  | zero => exact absurd rfl hv
  | deactivated => simp [onAuth, hc, hb, authBlocks, ModRel.Cause.authFailed]
  | secs n => simp [onAuth, hc, hb, authBlocks, ModRel.Cause.authFailed]

@[req "REQ-24501-6.3.3.3-151" "REQ-24501-6.3.3.3-152" "REQ-24501-6.3.3.3-153"]
theorem onAuth_zero (c : Ctx) (cmd : Cmd) (a : List AuthEntry) (hb : cmd.backoff = some .zero) :
    onAuth c cmd a = a := by
  cases h : (cmd.cause == ModRel.Cause.authFailed) <;> simp [onAuth, h, hb]

theorem onAuth_other (c : Ctx) (cmd : Cmd) (a : List AuthEntry) (hc : cmd.cause ≠ ModRel.Cause.authFailed) :
    onAuth c cmd a = a := by
  have : (cmd.cause == ModRel.Cause.authFailed) = false := by simpa using hc
  simp [onAuth, this]

/-- A timer of cause #29 started is for the same network: other networks are not affected. -/
theorem authBlocks_other_net (a : List AuthEntry) (net : Nat) (dnn snssai : Option Nat)
    (h : ∀ e ∈ a, e.net ≠ net) : authBlocks a net dnn snssai = false := by
  simp only [authBlocks, List.any_eq_false]
  intro e he
  have := h e he
  simp [this]

/-- A PLMN or SNPN change, an inter-system change and the registration over another access never
stop a back-off timer. -/
@[req "REQ-24501-6.3.3.3-039" "REQ-24501-6.3.3.3-070" "REQ-24501-6.3.3.3-102" "REQ-24501-6.3.3.3-154"]
theorem event_noStop (t : Table) (a : List AuthEntry) (e : BoEvent)
    (h : e = .plmnChange ∨ e = .interSystemChange ∨ e = .otherAccessRegistration) :
    event t a e = (t, a) := by
  rcases h with rfl | rfl | rfl <;> simp [event, applyEvent, applyAuth]

/-- Switching off or removing the USIM ends the timers of cause #29. -/
theorem applyAuth_switchOff (a : List AuthEntry) : applyAuth a .switchOff = [] := rfl

/-- After a switch off the timer is restarted with the remaining time minus the elapsed time. -/
@[req "REQ-24501-6.3.3.3-053" "REQ-24501-6.3.3.3-054"]
theorem restoreTimer_le (t1 v : Nat) (t : Option Nat) (h : restoreTimer t1 t = some v) : v ≤ t1 := by
  exact ModRel.restoreAfterPowerOff_le t1 t v h

/-- Without Back-off timer value IE or with a zero value the UE may send again. -/
theorem mayResend_noValue (c : Cmd) (h : c.backoff = none) : mayResend c = true := by
  simp [mayResend, h]

end FiveGLean.TS24501.SM.NetRel.Ue
