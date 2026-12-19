/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelUeProofs

/-!
# TS 24.501 clauses 6.4.2 and 6.4.3: behaviour theorems of the UE side

One theorem per rule of the abnormal cases and of the reject handling: what the handlers output
and which timers they command.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-- The first four expiries of T3581 retransmit the request and restart T3581. -/
@[req "REQ-24501-6.4.2.5-001"]
theorem modExpiry_retransmit (cfg : Config) (st : UeSt) (m : ModCtx) (hm : st.mod = some m)
    (h : m.retx < maxRetransmissions) :
    (modExpiry cfg st).2.1 = [.start .t3581 (cfg.timers .t3581)] ∧
      (modExpiry cfg st).2.2 = [.sendMod m.tx true] ∧
      ((modExpiry cfg st).1.mod.map (·.retx)) = some (m.retx + 1) := by
  simp [modExpiry, hm, h]

/-- The fifth expiry of T3581 aborts the procedure and releases the PTI. -/
@[req "REQ-24501-6.4.2.5-002"]
theorem modExpiry_abort (cfg : Config) (st : UeSt) (m : ModCtx) (hm : st.mod = some m)
    (h : ¬ m.retx < maxRetransmissions) :
    (modExpiry cfg st).1.mod = none ∧ Out.releasePti m.pti ∈ (modExpiry cfg st).2.2 ∧
      (modExpiry cfg st).1.used = st.used.erase m.pti := by
  simp [modExpiry, hm, h, abortMod]

/-- A PDU SESSION MODIFICATION REJECT for the PTI of the request stops T3581, releases the PTI
and ends the procedure. -/
@[req "REQ-24501-6.4.2.4.1-011"]
theorem rxModReject_ends (cfg : Config) (st : UeSt) (m : ModCtx) (r : Reject)
    (hm : st.mod = some m) :
    (rxModReject cfg st m.pti r).2.1 = [.stop .t3581] ∧
      (rxModReject cfg st m.pti r).1.mod = none ∧
      Out.releasePti m.pti ∈ (rxModReject cfg st m.pti r).2.2 := by
  simp [rxModReject, hm]

/-- The cause #43 "invalid PDU session identity": local release of the PDU session. -/
@[req "REQ-24501-6.4.2.5-003"]
theorem rxModReject_invalidPsi (cfg : Config) (st : UeSt) (m : ModCtx) (r : Reject)
    (hm : st.mod = some m) (hc : r.cause = Cause.invalidPsi) :
    Out.localRelease ∈ (rxModReject cfg st m.pti r).2.2 ∧
      (rxModReject cfg st m.pti r).1.sess = .pduSessionInactive := by
  simp [rxModReject, hm, hc, Cause.invalidPsi]

/-- A reject for another PTI is ignored. -/
theorem rxModReject_otherPti (cfg : Config) (st : UeSt) (m : ModCtx) (p : Pti) (r : Reject)
    (hm : st.mod = some m) (hp : m.pti ≠ p) :
    rxModReject cfg st p r = (st, [], [.ignoreMsg]) := by
  simp [rxModReject, hm, hp]

/-- A reject of a join request is a rejected join; of a leave request, a local leave. -/
@[req "REQ-24501-6.4.2.4.1-012" "REQ-24501-6.4.2.4.1-013"]
theorem rxModReject_mbs (cfg : Config) (st : UeSt) (m : ModCtx) (r : Reject) (c : MbsContainer)
    (hm : st.mod = some m) (hc : m.tx.msg.mbs = some c) :
    (c.op = .join → Out.mbsJoinRejected ∈ (rxModReject cfg st m.pti r).2.2) ∧
      (c.op = .leave → Out.leaveMbs ∈ (rxModReject cfg st m.pti r).2.2) := by
  constructor <;> intro h <;> simp [rxModReject, hm, hc, h]

/-- The release procedure is never refused because of a back-off timer or the LADN service
area: the handler does not read the table (clause 6.4.3.1). -/
@[req "REQ-24501-6.4.3.1-001"]
theorem startRel_ignores_table (cfg : Config) (st : UeSt) (t : Table) (c : Option Nat)
    (m o : Bool) :
    (startRel cfg { st with table := t } c m o).2 = (startRel cfg st c m o).2 := by
  unfold startRel
  split <;> simp_all <;> split <;> simp_all

/-- A release that has to carry a cause but has none is not started. -/
@[req "REQ-24501-6.4.3.2-005"]
theorem startRel_mandatory (cfg : Config) (st : UeSt) (o : Bool) :
    startRel cfg st none true o = (st, [], [.refused]) := by
  simp [startRel]

/-- The release request is sent with the PDU session ID, a fresh PTI, and T3582 is started. -/
@[req "REQ-24501-6.4.3.2-003" "REQ-24501-6.4.3.2-004"]
theorem startRel_sends (cfg : Config) (st : UeSt) (c : Option Nat) (m o : Bool) (pti : Pti)
    (hpti : allocPti st.used = some pti) (hr : st.rel = none)
    (hs : st.sess ≠ .pduSessionInactive ∧ st.sess ≠ .pduSessionInactivePending)
    (hc : ¬ (m = true ∧ c = none)) :
    (startRel cfg st c m o).2 = ([.start .t3582 (cfg.timers .t3582)],
      [.sendRel st.info.psi pti c false]) ∧ pti ∉ st.used := by
  refine ⟨?_, allocPti_fresh hpti⟩
  have hc' : ¬ (m && c.isNone) = true := by
    cases m <;> cases c <;> simp_all
  simp [startRel, hpti, hr, hs.1, hs.2, hc']

/-- A PDU SESSION RELEASE REJECT for the PTI: T3582 stopped, PTI released, local release and
local leave of the MBS sessions. -/
@[req "REQ-24501-6.4.3.4-004" "REQ-24501-6.4.3.4-005"]
theorem rxRelReject_local (cfg : Config) (st : UeSt) (r : RelCtx) (hr : st.rel = some r) :
    (rxRelReject cfg st r.pti).2.1 = [.stop .t3582] ∧ (rxRelReject cfg st r.pti).1.rel = none ∧
      (rxRelReject cfg st r.pti).1.sess = .pduSessionInactive ∧
      Out.releasePti r.pti ∈ (rxRelReject cfg st r.pti).2.2 ∧
      Out.localRelease ∈ (rxRelReject cfg st r.pti).2.2 ∧
      (st.info.hasMbs = true → Out.leaveMbs ∈ (rxRelReject cfg st r.pti).2.2) := by
  simp [rxRelReject, hr, abortRel, localReleaseOuts]

/-- The fifth expiry of T3582 releases locally and registers with the PDU session status. -/
@[req "REQ-24501-6.4.3.5-002"]
theorem relExpiry_abort (cfg : Config) (st : UeSt) (r : RelCtx) (hr : st.rel = some r)
    (h : ¬ r.retx < maxRetransmissions) :
    (relExpiry cfg st).1.rel = none ∧ Out.releasePti r.pti ∈ (relExpiry cfg st).2.2 ∧
      Out.localRelease ∈ (relExpiry cfg st).2.2 ∧
      Out.register (regAccesses st.info) ∈ (relExpiry cfg st).2.2 := by
  simp [relExpiry, hr, h, abortRel, localReleaseOuts]

/-- The first four expiries of T3582 retransmit. -/
@[req "REQ-24501-6.4.3.5-001"]
theorem relExpiry_retransmit (cfg : Config) (st : UeSt) (r : RelCtx) (hr : st.rel = some r)
    (h : r.retx < maxRetransmissions) :
    (relExpiry cfg st).2.1 = [.start .t3582 (cfg.timers .t3582)] ∧
      (relExpiry cfg st).2.2 = [.sendRel st.info.psi r.pti r.cause true] := by
  simp [relExpiry, hr, h]

/-- A PDU SESSION MODIFICATION COMMAND for the session being released is ignored. -/
@[req "REQ-24501-6.4.3.5-004"]
theorem modCommand_ignored (st : UeSt) (r : RelCtx) (hr : st.rel = some r) :
    modCommandDuringRel st st.info.psi = (st, [], [.ignoreMsg]) := by
  simp [modCommandDuringRel, hr]

/-- A PDU SESSION RELEASE COMMAND without PTI during the release aborts it and stops T3582
unless an MA PDU session keeps user-plane resources on another access. -/
@[req "REQ-24501-6.4.3.5-006"]
theorem relCommand_abort (cfg : Config) (st : UeSt) (r : RelCtx) (acc : Option Access)
    (hr : st.rel = some r) (hb : bothProcedures st acc = false) :
    (relCommand cfg st st.info.psi 0 acc).2.1 = [.stop .t3582] ∧
      (relCommand cfg st st.info.psi 0 acc).1.rel = none ∧
      Out.proceedNetRelease ∈ (relCommand cfg st st.info.psi 0 acc).2.2 := by
  simp [relCommand, hr, hb, abortRel]

@[req "REQ-24501-6.4.3.5-005"]
theorem relCommand_both (cfg : Config) (st : UeSt) (r : RelCtx) (acc : Option Access)
    (hr : st.rel = some r) (hb : bothProcedures st acc = true) :
    relCommand cfg st st.info.psi 0 acc = (st, [], [.proceedNetRelease]) := by
  simp [relCommand, hr, hb]

/-- A routing failure indication ends the release with a registration (clause 6.4.3.5 d)). -/
@[req "REQ-24501-6.4.3.5-007"]
theorem relNotFwd_routing (cfg : Config) (st : UeSt) (r : RelCtx) (hr : st.rel = some r) :
    (relNotFwd cfg st .routing).2.1 = [.stop .t3582] ∧ (relNotFwd cfg st .routing).1.rel = none ∧
      Out.register (regAccesses st.info) ∈ (relNotFwd cfg st .routing).2.2 := by
  simp [relNotFwd, hr, abortRel]

/-- An indication that the message was not forwarded stops T3581 and aborts the modification. -/
@[req "REQ-24501-6.4.2.5-007"]
theorem modNotFwd_abort (cfg : Config) (st : UeSt) (m : ModCtx) (w : NotFwd) (hm : st.mod = some m) :
    (modNotFwd cfg st w).2.1 = [.stop .t3581] ∧ (modNotFwd cfg st w).1.mod = none := by
  simp [modNotFwd, hm, abortMod]

/-- The UE ignores the RQI after revoking reflective QoS. -/
@[req "REQ-24501-6.4.2.5-005"]
theorem rqiAction_revoked (st : UeSt) (h : st.rqosRevoked = true) (ht : st.info.pduType.rqosCapable = true) :
    rqiAction st = some .rqiIgnored := by
  simp [rqiAction, h, ht]

/-- A release command for the session being modified aborts the modification and the UE
proceeds with the network-requested release. -/
@[req "REQ-24501-6.4.2.5-004"]
theorem modRelCommand_abort (cfg : Config) (st : UeSt) (m : ModCtx) (hm : st.mod = some m) :
    (modRelCommand cfg st st.info.psi).1.mod = none ∧
      Out.proceedNetRelease ∈ (modRelCommand cfg st st.info.psi).2.2 := by
  simp [modRelCommand, hm, abortMod]

end FiveGLean.TS24501.SM.ModRel
