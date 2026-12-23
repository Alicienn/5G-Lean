/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.E2E.Scenarios

/-!
# End-to-end theorems, over every schedule

For each scenario a `*_check` theorem explores all interleavings of the links with
`Choreo.check`. From it:

* `*_sound`: in every reachable state `safe` holds, every deliverable message is expected by its
  receiver, a state with no message in flight satisfies the goal (no node is left waiting), and
  schedules are bounded;
* `*_completes`: from the start some schedule reaches the goal, so the goal is not vacuous;
* `*_agreement`: what the goal says about the UE and the core network.
-/

namespace FiveGLean.E2E

open FiveGLean.TS23501 FiveGLean.TS24501 FiveGLean.TS24501.SM

/-! ## The goals -/

/-- The goal of the initial registration: every schedule ends in the state `registered`, where the
next scenario starts. -/
def registrationGoal (s : Nodes) : Bool := decide (s = registered) && mobilityConsistent s .sran

/-- The goal of the PDU session establishment. -/
def sessionGoal (s : Nodes) : Bool :=
  decide (s = established) && mobilityConsistent s .sran && sessionConsistent s .sran

/-- The goal of a handover: UE, AMF, SMF and UPF have moved to the target and the source holds
nothing. -/
def handoverGoal (s : Nodes) : Bool :=
  mobilityConsistent s .tran && sessionConsistent s .tran && decide (s.sran = {})

/-! ## Initial registration -/

theorem registration_check : net.check safe registrationGoal 24 registrationStart = true := by
  decide

@[req "REQ-24501-5.5.1.2.4-054" "REQ-24501-5.5.1.2.4-099" "REQ-24501-5.5.1.2.4-111"]
theorem registration_sound {k : Nat} {t : Config} (h : net.Steps registrationStart k t) :
    safe t.1 = true ∧ none ∉ net.succ t ∧ (t.2 = [] → registrationGoal t.1 = true) ∧ k < 24 :=
  Choreo.check_sound registration_check h

theorem registration_completes :
    ∃ k t, net.Steps registrationStart k t ∧ t.2 = [] ∧ registrationGoal t.1 = true :=
  Choreo.check_completes registration_check

/-- Whatever the schedule, the registration ends in the same state. -/
theorem registration_confluent {k : Nat} {t : Config} (h : net.Steps registrationStart k t)
    (hq : t.2 = []) : t.1 = registered := by
  have := (registration_sound h).2.2.1 hq
  simp only [registrationGoal, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

@[req "REQ-23501-5.3.2.2.3-004" "REQ-24501-5.5.1.2.4-099"]
theorem registration_agreement {k : Nat} {t : Config} (h : net.Steps registrationStart k t)
    (hq : t.2 = []) :
    t.1.ue.rm = .registered ∧ t.1.amf.rm.state = .registered ∧ t.1.amf.reg.st = .registered ∧
      t.1.ue.cm = .connected ∧ t.1.amf.cm = .connected := by
  rw [registration_confluent h hq]
  decide

/-! ## PDU session establishment -/

theorem session_check : net.check safe sessionGoal 24 sessionStart = true := by decide

@[req "REQ-23502-4.3.2.2.1-086" "REQ-23502-4.3.2.2.1-111" "REQ-24501-6.4.1.3-062"
  "REQ-24501-6.4.1.3-063"]
theorem session_sound {k : Nat} {t : Config} (h : net.Steps sessionStart k t) :
    safe t.1 = true ∧ none ∉ net.succ t ∧ (t.2 = [] → sessionGoal t.1 = true) ∧ k < 24 :=
  Choreo.check_sound session_check h

theorem session_completes :
    ∃ k t, net.Steps sessionStart k t ∧ t.2 = [] ∧ sessionGoal t.1 = true :=
  Choreo.check_completes session_check

theorem session_confluent {k : Nat} {t : Config} (h : net.Steps sessionStart k t)
    (hq : t.2 = []) : t.1 = established := by
  have := (session_sound h).2.2.1 hq
  simp only [sessionGoal, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

@[req "REQ-23502-4.3.2.2.1-086" "REQ-24501-6.4.1.3-063"]
theorem session_agreement {k : Nat} {t : Config} (h : net.Steps sessionStart k t) (hq : t.2 = []) :
    t.1.ue.sm.state = .pduSessionActive ∧ t.1.smf.session.isSome = true ∧
      t.1.upf.dl = some (.sran, ranTeid .sran) ∧ t.1.sran.dl = some (ranTeid .sran) := by
  rw [session_confluent h hq]
  decide

/-- After the establishment, the NGAP machines of TS 38.413 agree with the rest of the network:
neither side waits for an NGAP answer, and the NG-RAN node holds the session with the uplink tunnel
of the UPF. -/
@[req "REQ-38413-8.2.1.2-001" "REQ-38413-8.2.1.2-002"]
theorem session_ngap {k : Nat} {t : Config} (h : net.Steps sessionStart k t) (hq : t.2 = []) :
    t.1.amf.ngap.setups = [] ∧ t.1.sran.ngap.setups = [] ∧ t.1.sran.response = none ∧
      t.1.sran.ngap.sessions.map (fun s => (s.id, s.ulTnl)) = [(Ngap.psId, upfTeid)] := by
  rw [session_confluent h hq]
  decide

/-! ## Handover -/

theorem xnHandover_check : net.check safe handoverGoal 24 xnHandoverStart = true := by decide

@[req "REQ-23502-4.9.1.3.3-009" "REQ-23502-4.9.1.3.3-011"]
theorem xnHandover_sound {k : Nat} {t : Config} (h : net.Steps xnHandoverStart k t) :
    safe t.1 = true ∧ none ∉ net.succ t ∧ (t.2 = [] → handoverGoal t.1 = true) ∧ k < 24 :=
  Choreo.check_sound xnHandover_check h

theorem xnHandover_completes :
    ∃ k t, net.Steps xnHandoverStart k t ∧ t.2 = [] ∧ handoverGoal t.1 = true :=
  Choreo.check_completes xnHandover_check

theorem n2Handover_check : net.check safe handoverGoal 30 n2HandoverStart = true := by decide

@[req "REQ-23502-4.9.1.3.3-009" "REQ-23502-4.9.1.3.3-011"]
theorem n2Handover_sound {k : Nat} {t : Config} (h : net.Steps n2HandoverStart k t) :
    safe t.1 = true ∧ none ∉ net.succ t ∧ (t.2 = [] → handoverGoal t.1 = true) ∧ k < 30 :=
  Choreo.check_sound n2Handover_check h

theorem n2Handover_completes :
    ∃ k t, net.Steps n2HandoverStart k t ∧ t.2 = [] ∧ handoverGoal t.1 = true :=
  Choreo.check_completes n2Handover_check

/-- What the goal of a handover says. -/
theorem handoverGoal_agreement {s : Nodes} (h : handoverGoal s = true) :
    s.ue.cell = .tran ∧ s.amf.ran = .tran ∧ s.upf.dl = some (.tran, ranTeid .tran) ∧
      s.sran = {} := by
  simp only [handoverGoal, mobilityConsistent, sessionConsistent, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hs⟩, hsrc⟩ := h
  exact ⟨hm.1.1.2, hm.1.2, hs.1.1.1.2, hsrc⟩

/-! ## The NGAP machines after a handover -/

/-- After a path switch, the NG-RAN node machine of the target and the AMF machine agree that the
switch is done, with the same identifiers. -/
def pathSwitchDone (s : Nodes) : Bool :=
  decide (s.tran.mob.ps = .done Ngap.pathAmfId Ngap.targetRanId ∧
    s.amf.mobTarget.ps = .done Ngap.pathAmfId Ngap.targetRanId)

/-- After an N2 handover, the machine of the target node and the AMF agree that the UE arrived, and
the AMF has sent the command to the source. -/
def handoverNotified (s : Nodes) : Bool :=
  decide (s.tran.mob.tgt = .notified Ngap.targetAmfId Ngap.targetRanId false ∧
    s.amf.mobTarget.tgt = .notified Ngap.targetAmfId Ngap.targetRanId ∧
    s.amf.mobSource.src = .commanded)

theorem pathSwitch_check : net.check safe pathSwitchDone 24 xnHandoverStart = true := by decide

@[req "REQ-38413-8.4.4.2-001" "REQ-38413-8.4.4.2-010"]
theorem xnHandover_ngap {k : Nat} {t : Config} (h : net.Steps xnHandoverStart k t)
    (hq : t.2 = []) : pathSwitchDone t.1 = true :=
  (Choreo.check_sound pathSwitch_check h).2.2.1 hq

/-- After an Xn handover, the XnAP machine of the target holds the admitted session. -/
def xnAdmitted (s : Nodes) : Bool :=
  decide (s.tran.xnTarget.ctxs.map (·.admitted) = [[Ngap.psId]])

theorem xnAdmitted_check : net.check safe xnAdmitted 24 xnHandoverStart = true := by decide

@[req "REQ-38423-8.2.1.2-010" "REQ-38423-8.2.7.2-001"]
theorem xnHandover_xnap {k : Nat} {t : Config} (h : net.Steps xnHandoverStart k t)
    (hq : t.2 = []) : xnAdmitted t.1 = true :=
  (Choreo.check_sound xnAdmitted_check h).2.2.1 hq

theorem handoverNotify_check : net.check safe handoverNotified 30 n2HandoverStart = true := by
  decide

@[req "REQ-38413-8.4.3.2-001"]
theorem n2Handover_ngap {k : Nat} {t : Config} (h : net.Steps n2HandoverStart k t)
    (hq : t.2 = []) : handoverNotified t.1 = true :=
  (Choreo.check_sound handoverNotify_check h).2.2.1 hq

/-! ## The order of the release and the end marker -/

/-! The source NG-RAN node has to forward the end marker to the target, but it also releases the UE
context on a message of another link (from the target over Xn, from the AMF over N2). Message order
alone does not prevent the release from arriving first: a real network relies on a timer for this
(clause 4.9.1.3.3 supervises the release over N2 with a timer). -/

@[req "REQ-23502-4.9.1.3.3-011"]
theorem xnHandover_endMarker_may_be_late :
    ∃ k t, net.Steps xnHandoverStart k t ∧ lateEndMarker t = true :=
  Choreo.somewhere_sound (fuel := 14) (by decide)

@[req "REQ-23502-4.9.1.3.3-007" "REQ-23502-4.9.1.3.3-011"]
theorem n2Handover_endMarker_needs_timer :
    ∃ k t, net.Steps n2HandoverStart k t ∧ lateEndMarker t = true :=
  Choreo.somewhere_sound (fuel := 22) (by decide)

end FiveGLean.E2E
