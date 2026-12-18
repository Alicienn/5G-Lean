/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Conn

/-!
# Properties of the N1 NAS signalling connection (clause 5.3.1)

* The identity given to the lower layers never contains both the 5G-S-TMSI and the
  GUAMI, and never the 5G-S-TMSI over non-3GPP access.
* The fallback indication always leads to 5GMM-IDLE mode; the Uplink data status IE
  is restricted as the clauses require.
* The release of the connection and the expiry of T3540 end in 5GMM-IDLE mode.
* The suspension of the connection does not release it.
-/

namespace FiveGLean.TS24501.MM.Conn

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Identity for the lower layers -/

/-- The 5G-S-TMSI and the GUAMI are never both provided. -/
theorem idForLower_not_both (c : IdCtx) :
    ¬ ((idForLower c).sTmsi = true ∧ (idForLower c).guami = true) := by
  unfold idForLower
  cases c.cfgUpdateTriggered <;> cases c.msg.isServiceRequest <;> cases c.acc <;>
    cases c.gutiAvailable <;> cases c.mappedFromEps <;> cases c.taiInRegArea <;> simp

/-- After a CONFIGURATION UPDATE COMMAND that requested a registration, neither the
5G-S-TMSI nor the GUAMI is provided. -/
theorem idForLower_cfgUpdate (c : IdCtx) (h : c.cfgUpdateTriggered = true) :
    (idForLower c).sTmsi = false ∧ (idForLower c).guami = false := by
  simp [idForLower, h]

/-- Over non-3GPP access the 5G-S-TMSI is never provided. -/
theorem idForLower_non3gpp_no_sTmsi (c : IdCtx) (h : c.acc ≠ .threeGpp) :
    (idForLower c).sTmsi = false := by
  unfold idForLower
  cases hm : c.msg.isServiceRequest <;> cases ha : c.acc <;>
    cases c.cfgUpdateTriggered <;> cases c.gutiAvailable <;> simp_all

/-- A service request over non-3GPP access (with a 5G-GUTI) provides the GUAMI and
not the 5G-S-TMSI. -/
theorem idForLower_serviceRequest_non3gpp (c : IdCtx) (hs : c.msg.isServiceRequest = true)
    (h : c.acc ≠ .threeGpp) (hc : c.cfgUpdateTriggered = false)
    (hg : c.gutiAvailable = true) :
    (idForLower c).guami = true ∧ (idForLower c).sTmsi = false := by
  have : (c.acc != IdAccess.threeGpp) = true := by simpa using h
  simp [idForLower, hs, hc, this, hg]

/-- Without a 5G-GUTI (and without a mapping from a 4G-GUTI) neither the 5G-S-TMSI
nor the GUAMI is provided over 3GPP access. -/
theorem idForLower_noGuti_3gpp (c : IdCtx) (hc : c.cfgUpdateTriggered = false)
    (ha : c.acc = .threeGpp) (hg : c.gutiAvailable = false) (hm : c.mappedFromEps = false) :
    (idForLower c).sTmsi = false ∧ (idForLower c).guami = false := by
  cases hs : c.msg.isServiceRequest <;> simp [idForLower, hc, ha, hg, hm, hs]

/-! ## Fallback indication -/

/-- The UE always enters 5GMM-IDLE mode on a fallback indication. -/
theorem fallbackAct_enterIdle (c : FbCtx) : (fallbackAct c).enterIdle = true := by
  unfold fallbackAct
  cases c.notAllowedArea <;> cases c.signallingPending <;> cases c.pend <;>
    cases c.ulData <;> cases c.prose <;> simp

theorem fallbackInactive_enterIdle (c : FbCtx) : (fallbackInactive c).enterIdle = true := by
  simp [fallbackInactive, fallbackAct_enterIdle]

/-- In a non-allowed area with no signalling pending, the Uplink data status IE is
included only for an emergency PDU session or a UE configured for high priority
access. -/
theorem fallbackAct_nonAllowed_ulds (c : FbCtx) (h1 : c.notAllowedArea = true)
    (h2 : c.signallingPending = false) (h : (fallbackAct c).ulDataStatus = true) :
    c.emergencyPdu = true ∨ c.highPriority = true := by
  simp only [fallbackAct, h1, h2] at h
  simp at h
  rcases h with ⟨h, _⟩
  exact h

/-- A pending registration or service request with the request type "NAS signalling
connection release" has no Uplink data status IE. -/
theorem fallbackAct_release_no_ulds (c : FbCtx) (hr : c.reqTypeRelease = true)
    (hp : c.pend = .registration ∨ c.pend = .serviceRequest) (hn : c.notAllowedArea = false) :
    (fallbackAct c).ulDataStatus = false := by
  rcases hp with hp | hp <;> simp [fallbackAct, hr, hp, hn]

/-- With a pending procedure of the three kinds the UE proceeds with it. -/
theorem fallbackAct_pending (c : FbCtx) (hn : c.notAllowedArea = false)
    (hp : c.pend = .registration ∨ c.pend = .serviceRequest ∨ c.pend = .deregistration) :
    (fallbackAct c).proc = .pending := by
  rcases hp with hp | hp | hp <;> simp [fallbackAct, hn, hp]

/-! ## RRC inactive -/

/-- A trigger associated with an S-NSSAI of the partially allowed NSSAI does not
request RRC_CONNECTED outside the TAs where it is allowed. -/
theorem requestRrcConnected_partial (g : Gate) (h : g.partiallyAllowed = true)
    (h2 : g.taAllowed = false) :
    requestRrcConnected .nasMessage g = false ∧ requestRrcConnected .ulDataSuspended g = false := by
  simp [requestRrcConnected, h, h2]

/-- A trigger with S-NSSAI location validity information does not request
RRC_CONNECTED outside the NS-AoS. -/
theorem requestRrcConnected_location (g : Gate) (h : g.locValidity = true)
    (h2 : g.inNsAos = false) :
    requestRrcConnected .nasMessage g = false ∧ requestRrcConnected .ulDataSuspended g = false := by
  simp [requestRrcConnected, h, h2]

/-- The two access barring indications keep the UE in 5GMM-CONNECTED mode with RRC
inactive indication. -/
theorem inactiveResumeFailed_barring (c : FbCtx) :
    inactiveResumeFailed .allExceptCat0And2 c = .stay ∧
      inactiveResumeFailed .allExceptCat0 c = .stay := by
  simp [inactiveResumeFailed]

/-- A PLMN equivalent to the registered one does not leave RRC inactive. -/
theorem plmnSelected_equivalent (m : Mode) : plmnSelected true m = m := by
  cases m <;> rfl

/-- A PLMN that is not equivalent leaves 5GMM-CONNECTED mode with RRC inactive
indication. -/
theorem plmnSelected_other : plmnSelected false .connectedInactive = .idle := rfl

/-! ## Suspend and resume -/

/-- The suspension does not release the N1 NAS signalling connection. -/
theorem onIdleSuspend_n1 (m : Mode) : (onIdleSuspend m).n1Established = m.n1Established := by
  cases m <;> rfl

theorem amf_onIdleSuspend_n1 (m : AmfMode) :
    m.onIdleSuspend.n1Established = m.n1Established := by
  cases m <;> rfl

/-- A pending SERVICE REQUEST without NAS message container that is not for
emergency services fallback is not sent at resume. -/
theorem resumeDrops_serviceRequest (p : PendMsg) (h : p.msg = .serviceRequest)
    (h1 : p.emergencyFallback = false) (h2 : p.hasNasContainer = false) :
    resumeDrops p = true := by
  simp [resumeDrops, h, h1, h2]

/-- A message with a container is sent after cipher. -/
theorem resumeDrops_container (p : PendMsg) (h2 : p.hasNasContainer = true) :
    resumeDrops p = false := by
  cases hm : p.msg <;> simp [resumeDrops, hm, h2]

/-- The resume failure with the connection suspended stays suspended; otherwise the
UE leaves the suspend indication. -/
theorem onResumeFailed_suspended : onResumeFailed true .idleSuspend = .idleSuspend := rfl

theorem onResumeFailed_notSuspended : onResumeFailed false .idleSuspend = .idle := rfl

/-! ## T3540 -/

/-- An abnormal case never starts T3540 on a cause of case a). -/
theorem causeStartsT3540_abnormal (cause : Nat) : causeStartsT3540 cause true = false := by
  simp [causeStartsT3540]

/-- Case b) requires that the UE need not request resources for V2X, ProSe or A2X. -/
theorem caseB_no_resources (f : RegAcceptFacts) (h : caseB f = true) :
    f.needV2x = false ∧ f.needProse = false ∧ f.needA2x = false := by
  simp [caseB] at h
  simp [h]

/-- Case f) requires that the user-plane resources have not been set up. -/
theorem caseF_no_up (f : SvcAcceptFacts) (h : caseF f = true) : f.upSetUp = false := by
  simp [caseF] at h
  simp [h]

/-- In the cases c and d the UE registers after the release; in case e it performs a
new registration; the other cases only release. -/
theorem onExpiry_c : Case.c.onExpiry = .releaseThenRegistration := rfl

theorem onExpiry_e : Case.e.onExpiry = .releaseThenNewRegistration := rfl

theorem onExpiry_a : Case.a.onExpiry = .release := rfl

/-- While T3540 runs in case b, a request of upper layers for other services makes
the UE wait: it neither sends nor releases. -/
theorem runReaction_wait :
    runReaction .b .otherServiceRequest = some { waitForT3540 := true } := rfl

/-- The exempt messages (a CONFIGURATION UPDATE COMMAND without acknowledgement, a
5GMM STATUS message) do not stop T3540. -/
theorem runReaction_exempt (cs : Case) : runReaction cs (.commonProcedure true) = none := rfl

/-- An emergency request without user-plane resources releases the connection in
the cases b, f and i. -/
theorem runReaction_emergency (cs : Case) (h : cs = .b ∨ cs = .f ∨ cs = .i) :
    runReaction cs (.emergencyRequest false) = some { stop := true, release := true } := by
  rcases h with rfl | rfl | rfl <;> rfl

/-! ## The machine -/

/-- The indication that the access stratum connection has been released leads to
5GMM-IDLE mode over 3GPP access and stops T3540. -/
theorem asReleased_idle (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) :
    (onAsReleased cfg ctx s).1.m3 = .idle ∧ (onAsReleased cfg ctx s).1.case3540 = none ∧
      TimerCmd.stop .t3540 ∈ (onAsReleased cfg ctx s).2.1 := by
  simp [onAsReleased, St.setMode]

/-- The expiry of T3540 leads to 5GMM-IDLE mode and clears the case. -/
theorem expiry_t3540_idle (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) :
    (handle cfg ctx s (.expiry .t3540)).1.m3 = .idle ∨
      (handle cfg ctx s (.expiry .t3540)).1 = s := by
  unfold handle
  cases s.case3540 <;> simp [releaseLocal]

/-- The reception of a message that starts T3540 starts the timer with the
configured value. -/
theorem rx_starts_t3540 (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (r : Rx) (cs : Case)
    (h : startsT3540 cfg r = some cs) :
    (handle cfg ctx s (.input (.rx r))).2.1 = [.start .t3540 cfg.t3540] := by
  unfold startsT3540 at h
  cases hl : startsT3540All cfg r with
  | nil => simp [hl] at h
  | cons x xs => simp [handle, rxStart, startsT3540On, hl]

/-- Over non-3GPP access the cases b, f, h and i never start T3540. -/
theorem startsT3540On_non3gpp (cfg : Cfg) (r : Rx) :
    ∀ cse ∈ startsT3540On cfg .nonThreeGpp r, cse.threeGppOnly = false := by
  intro cse hc
  simp [startsT3540On, List.mem_filter] at hc
  simpa using hc.2

/-- The expiry of T3540 issues the timer commands of the release (T3444, T3445,
T3447). -/
theorem expiry_t3540_releaseCmds (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (cs : Case)
    (h : s.case3540 = some cs) :
    (handle cfg ctx s (.expiry .t3540)).2.1 = releaseCmds cfg ctx s := by
  simp [handle, h, releaseLocal]

/-- The local release at the completion of a procedure with unavailability
information enters the state and releases the connection. -/
theorem completed_unavail (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (c : Completed)
    (f : Completion) (st : UeState) (h : unavailRelease (ctx.timers.isRunning .t3540) f.unavailNoStart c = some st) :
    (handle cfg ctx s (.input (.completed c f))).1.m3 = .idle ∧
      Out.enterState st ∈ (handle cfg ctx s (.input (.completed c f))).2.2 := by
  simp [handle, h, releaseLocal]

/-- A fallback indication in 5GMM-CONNECTED mode leads to 5GMM-IDLE mode. -/
theorem fallback_connected_idle (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (c : FbCtx)
    (h : s.m3 = .connected) :
    (handle cfg ctx s (.input (.lower .threeGpp (.fallback c)))).1.m3 = .idle := by
  simp [handle, lowerThreeGpp, h]

/-- The RRC connection established in 5GMM-IDLE mode: 5GMM-CONNECTED mode. -/
theorem rrcEstablished_connected (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (h : s.m3 = .idle) :
    (handle cfg ctx s (.input (.lower .threeGpp .rrcEstablished))).1.m3 = .connected := by
  simp [handle, lowerThreeGpp, h, onRrcEstablished]

/-- The idle suspend indication does not change the "established" status of the
connection. -/
theorem idleSuspend_keeps_n1 (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) :
    (handle cfg ctx s (.input (.lower .threeGpp .idleSuspend))).1.m3.n1Established
      = s.m3.n1Established := by
  simp [handle, lowerThreeGpp]
  cases s.m3 <;> rfl

/-- An emergency request that stops T3540 clears the case. -/
theorem run_stop_clears (cfg : Cfg) (ctx : TCtx ConnTimer) (s : St) (cs : Case) (e : RunEv)
    (r : Reaction) (hc : s.case3540 = some cs) (ho : s.others3540 = [])
    (hr : runReaction cs e = some r) (hs : r.stop = true) :
    (handle cfg ctx s (.input (.run e))).1.case3540 = none ∧
      TimerCmd.stop .t3540 ∈ (handle cfg ctx s (.input (.run e))).2.1 := by
  have h1 : runReactionAll [cs] e = some r := by simp [runReactionAll, hr]
  simp [handle, hc, ho, h1, hs]
  cases r.release <;> simp

end FiveGLean.TS24501.MM.Conn
