/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.TimerInvariant
import FiveGLean.TS38331.Invariants

/-!
# The sentences of clause 5.3 as properties of the UE handler

One theorem per sentence, or per small group of sentences, of the RRC
connection control procedures, stated on the handlers of
`FiveGLean.TS38331.UE`. `runsAfter V cmds` is the set of running timers after
the commands `cmds` when `V` was running before (`FiveGLean.Core.TimerInvariant`).

Actions of other layers (MAC reset, RLC and PDCP handling, key derivation) are
not part of the model and have no theorem here.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core

/-! ## Going to `RRC_IDLE` (5.3.11, 5.3.14.4) -/

/-- The UE Inactive AS context, the AS keys and all radio resources are gone: the
state is the one after power-on. -/
@[req "REQ-38331-5.3.11-004" "REQ-38331-5.3.11-016" "REQ-38331-5.3.11-017"
  "REQ-38331-5.3.11-025"]
theorem goIdle_releases_all (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16)) :
    (goIdle ctx c w).1 = ({} : UE) := by
  unfold goIdle
  split
  · rfl
  · split <;> rfl

/-- Every timer except T302 is stopped, T319a of small data transmission
included. -/
@[req "REQ-38331-5.3.11-013" "REQ-38331-5.3.11-014" "REQ-38331-5.3.11-015"]
theorem goIdle_stops_timers (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16))
    (V : T → Bool) (t : T) (h : t ≠ .t302) : runsAfter V (goIdle ctx c w).2.1 t = false := by
  unfold goIdle
  split
  · cases t <;> simp [stopAllExceptT302, TimerCmd.starts, TimerCmd.timer] at h ⊢
  · split <;> cases t <;> simp [stopAllExceptT302, TimerCmd.starts, TimerCmd.timer] at h ⊢

/-- With `waitTime`: T302 is restarted with it and upper layers are told that
access barring applies. -/
@[req "REQ-38331-5.3.11-005" "REQ-38331-5.3.11-006" "REQ-38331-5.3.11-007"]
theorem goIdle_waitTime (ctx : TCtx T) (c : ReleaseCause) (w : Fin 16) (V : T → Bool) :
    runsAfter V (goIdle ctx c (some w)).2.1 .t302 = true ∧
      TimerCmd.start T.t302 (msOfWaitTime w) ∈ (goIdle ctx c (some w)).2.1 ∧
      .upper .accessBarred ∈ (goIdle ctx c (some w)).2.2 := by
  simp [goIdle, stopAllExceptT302, TimerCmd.starts, TimerCmd.timer]

/-- Without `waitTime` while T302 runs: T302 is stopped and the barring is
alleviated. -/
@[req "REQ-38331-5.3.11-008" "REQ-38331-5.3.11-009"]
theorem goIdle_alleviates (ctx : TCtx T) (c : ReleaseCause) (V : T → Bool)
    (h : ctx.timers.isRunning .t302 = true) :
    runsAfter V (goIdle ctx c none).2.1 .t302 = false ∧
      .upper .barringAlleviated ∈ (goIdle ctx c none).2.2 := by
  simp [goIdle, h, stopAllExceptT302, TimerCmd.starts, TimerCmd.timer]

/-- Upper layers are told that the connection was released, with its cause. -/
@[req "REQ-38331-5.3.11-033"]
theorem goIdle_indicates_cause (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16)) :
    .upper (.released c) ∈ (goIdle ctx c w).2.2 := by
  unfold goIdle
  split
  · simp
  · split <;> simp

/-! ## Establishment (5.3.3) -/

/-- In `RRC_IDLE` a barred access attempt only informs upper layers; an allowed
one starts T300 and sends `RRCSetupRequest`. -/
@[req "REQ-38331-5.3.3.2-002" "REQ-38331-5.3.3.2-003" "REQ-38331-5.3.3.3-004"]
theorem establish_result (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64) (cause : Fin 16)
    (u : Bool) (hc : s.rrc = .idle) (hp : s.proc = .none) :
    onInput cfg ctx s (.upper (.establish cat cause u)) =
      if accessBarred ctx cat u then (s, [], [.upper .accessBarred])
      else ({ s with proc := .establishing }, [.start .t300 (msOfT300 cfg.tc.t300)],
        [.ul (.rrcSetupRequest cause)]) := by
  simp [onInput, hc, hp]

/-- T300 expiry ends the establishment and informs upper layers. -/
@[req "REQ-38331-5.3.3.7-001" "REQ-38331-5.3.3.7-014"]
theorem t300_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.proc = .establishing) :
    onExpiry cfg ctx s .t300 =
      ({ s with proc := .none }, [], [.upper .establishmentFailure]) := by
  simp [onExpiry, h]

/-- An abortion by upper layers ends the establishment and stops T300. -/
@[req "REQ-38331-5.3.3.8-001" "REQ-38331-5.3.3.8-002"]
theorem abort_establishment (cfg : Config) (ctx : TCtx T) (s : UE)
    (h : s.proc = .establishing) :
    onInput cfg ctx s (.upper .abortEstablishment) =
      ({ s with proc := .none }, [.stop .t300], []) := by
  simp [onInput, h]

/-- The stored UE Inactive AS context, the AS security context and the radio
bearers other than those of `radioBearerConfig` are released. -/
@[req "REQ-38331-5.3.3.4-008" "REQ-38331-5.3.3.4-009" "REQ-38331-5.3.3.4-010"]
theorem rrcSetup_discards (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) :
    (onRrcSetup ctx s rb).1.inactive = none ∧ (onRrcSetup ctx s rb).1.security = false ∧
      (onRrcSetup ctx s rb).1.bearers = ({ srb1 := true } : Bearers).apply rb :=
  ⟨rfl, rfl, rfl⟩

/-- `RRCSetup` in response to a resume or re-establishment request: fallback is
indicated and T380 stopped. -/
@[req "REQ-38331-5.3.3.4-012" "REQ-38331-5.3.3.4-017"]
theorem rrcSetup_fallback (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) (V : T → Bool)
    (h : s.proc ≠ .establishing) :
    .upper .fallback ∈ (onRrcSetup ctx s rb).2.2 ∧
      runsAfter V (onRrcSetup ctx s rb).2.1 .t380 = false := by
  cases h2 : ctx.timers.isRunning .t302 <;>
    simp [onRrcSetup, stopT302, h, h2, TimerCmd.starts, TimerCmd.timer]

/-- `RRCSetup` stops T300, T301 and T319. -/
@[req "REQ-38331-5.3.3.4-020"]
theorem rrcSetup_stops (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) (V : T → Bool) :
    runsAfter V (onRrcSetup ctx s rb).2.1 .t300 = false ∧
      runsAfter V (onRrcSetup ctx s rb).2.1 .t301 = false ∧
      runsAfter V (onRrcSetup ctx s rb).2.1 .t319 = false := by
  cases h1 : decide (s.proc = .establishing) <;> cases h2 : ctx.timers.isRunning .t302 <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 <;>
    simp [onRrcSetup, stopT302, h1, h2, TimerCmd.starts, TimerCmd.timer]

/-- `RRCSetup` configures SRB1 and enters `RRC_CONNECTED`. -/
@[req "REQ-38331-5.3.3.4-019" "REQ-38331-5.3.3.4-030"]
theorem rrcSetup_connects (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) :
    (onRrcSetup ctx s rb).1.rrc = .connected ∧ (onRrcSetup ctx s rb).1.proc = .none ∧
      (onRrcSetup ctx s rb).1.bearers.srb1 = true :=
  ⟨rfl, rfl, rfl⟩

/-- In `RRC_CONNECTED`, cell reselection is stopped: an indication of it changes
nothing. -/
@[req "REQ-38331-5.3.3.4-031"]
theorem connected_ignores_reselection (cfg : Config) (ctx : TCtx T) (s : UE)
    (h : s.rrc = .connected) : onInput cfg ctx s (.lower .cellReselected) = (s, [], []) := by
  simp [onInput, h]

/-- `RRCSetup` as the answer to `RRCResumeRequest` is handled by 5.3.3.4. -/
@[req "REQ-38331-5.3.13.7-001" "REQ-38331-5.3.13.7-002"]
theorem resume_answered_by_setup (cfg : Config) (ctx : TCtx T) (s : UE)
    (rb : RadioBearerConfig) (prot ok : Bool) (h : s.proc = .resuming) :
    onInput cfg ctx s (.dl ⟨.rrcSetup rb, prot⟩ ok) = onRrcSetup ctx s rb := by
  simp [onInput, h]

/-- `RRCSetup` as the answer to `RRCReestablishmentRequest` is handled by
5.3.3.4. -/
@[req "REQ-38331-5.3.7.8-002"]
theorem reestablishment_answered_by_setup (cfg : Config) (ctx : TCtx T) (s : UE)
    (rb : RadioBearerConfig) (prot ok : Bool) (h : s.proc = .reestWaiting) :
    onInput cfg ctx s (.dl ⟨.rrcSetup rb, prot⟩ ok) = onRrcSetup ctx s rb := by
  simp [onInput, h]

/-! ## `RRCReject` (5.3.15) -/

/-- `RRCReject` during an establishment is handled by 5.3.15. -/
@[req "REQ-38331-5.3.3.5-001" "REQ-38331-5.3.3.5-002"]
theorem reject_while_establishing (cfg : Config) (ctx : TCtx T) (s : UE) (w : Option (Fin 16))
    (prot ok : Bool) (h : s.proc = .establishing) :
    onInput cfg ctx s (.dl ⟨.rrcReject w, prot⟩ ok) = onRrcReject ctx s w := by
  simp [onInput, h]

/-- `RRCReject` during a resume is handled by 5.3.15. -/
@[req "REQ-38331-5.3.13.10-001" "REQ-38331-5.3.13.10-002"]
theorem reject_while_resuming (cfg : Config) (ctx : TCtx T) (s : UE) (w : Option (Fin 16))
    (prot ok : Bool) (h : s.proc = .resuming) :
    onInput cfg ctx s (.dl ⟨.rrcReject w, prot⟩ ok) = onRrcReject ctx s w := by
  simp [onInput, h]

/-- `RRCReject` stops T300, T319, T319a and, without a new `waitTime`, T302. -/
@[req "REQ-38331-5.3.15.2-002" "REQ-38331-5.3.15.2-003" "REQ-38331-5.3.15.2-004"
  "REQ-38331-5.3.15.2-005"]
theorem reject_stops (ctx : TCtx T) (s : UE) (w : Option (Fin 16)) (V : T → Bool) :
    runsAfter V (onRrcReject ctx s w).2.1 .t300 = false ∧
      runsAfter V (onRrcReject ctx s w).2.1 .t319 = false ∧
      runsAfter V (onRrcReject ctx s w).2.1 .t319a = false ∧
      (w = none → runsAfter V (onRrcReject ctx s w).2.1 .t302 = false) := by
  cases w <;> simp [onRrcReject, TimerCmd.starts, TimerCmd.timer]

/-- With a `waitTime`, T302 is started with it, and upper layers that asked for
the connection are told that access barring applies. -/
@[req "REQ-38331-5.3.15.2-007" "REQ-38331-5.3.15.2-008"]
theorem reject_waitTime (ctx : TCtx T) (s : UE) (w : Fin 16)
    (h : s.proc = .establishing ∨ s.resumeByUpper = true) :
    TimerCmd.start T.t302 (msOfWaitTime w) ∈ (onRrcReject ctx s (some w)).2.1 ∧
      .upper .accessBarred ∈ (onRrcReject ctx s (some w)).2.2 := by
  rcases h with h | h <;> simp [onRrcReject, h]

/-- Upper layers are informed of the failure to set up, or to resume, the
connection that they asked for. -/
@[req "REQ-38331-5.3.15.2-009" "REQ-38331-5.3.15.2-010"]
theorem reject_failure (ctx : TCtx T) (s : UE) (w : Option (Fin 16)) :
    (s.proc = .establishing → .upper .establishmentFailure ∈ (onRrcReject ctx s w).2.2) ∧
      (s.proc ≠ .establishing → s.resumeByUpper = true →
        .upper .resumeFailure ∈ (onRrcReject ctx s w).2.2) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · simp [onRrcReject, h]
  · simp [onRrcReject, h, h']

/-- A rejected RNA update leaves `pendingRNA-Update` set. -/
@[req "REQ-38331-5.3.15.2-011"]
theorem reject_rnaUpdate (ctx : TCtx T) (s : UE) (w : Option (Fin 16)) (hp : s.proc = .resuming)
    (hu : s.resumeByUpper = false) (hg : s.resumeByPaging = false) :
    (onRrcReject ctx s w).1.pendingRnaUpdate = true := by
  simp [onRrcReject, hp, hu, hg]

/-- The procedure ends, and no AS key derived for a rejected resume is left in
use. -/
@[req "REQ-38331-5.3.15.2-012" "REQ-38331-5.3.15.2-018"]
theorem reject_ends (ctx : TCtx T) (s : UE) (w : Option (Fin 16)) (h : StInv s)
    (hp : s.proc = .resuming) :
    (onRrcReject ctx s w).1.proc = .none ∧ (onRrcReject ctx s w).1.security = false := by
  refine ⟨rfl, ?_⟩
  show s.security = false
  obtain ⟨hok, hr⟩ := h
  rw [hp] at hok
  cases hc : s.rrc <;> simp [hc, ProcOk] at hok
  rw [hc] at hr
  exact hr.1

/-! ## Initial AS security activation (5.3.4.3) -/

/-- AS security is activated exactly when lower layers verify the integrity of
`SecurityModeCommand`. -/
@[req "REQ-38331-5.3.4.3-004"]
theorem smc_security_iff (s : UE) (ok : Bool) (h : s.security = false) :
    (onSecurityModeCommand s ok).1.security = true ↔ ok = true := by
  cases ok <;> simp [onSecurityModeCommand, h]

/-- On success AS security is activated and `SecurityModeComplete` sent. -/
@[req "REQ-38331-5.3.4.3-009" "REQ-38331-5.3.4.3-010"]
theorem smc_success (s : UE) :
    onSecurityModeCommand s true =
      ({ s with security := true }, [], [.ul .securityModeComplete]) :=
  rfl

/-- On failure the previous configuration stays and `SecurityModeFailure` is
sent. -/
@[req "REQ-38331-5.3.4.3-011" "REQ-38331-5.3.4.3-012"]
theorem smc_failure (s : UE) :
    onSecurityModeCommand s false = (s, [], [.ul .securityModeFailure]) :=
  rfl

/-- Once AS security is activated, integrity protection applies to what follows:
an unprotected reconfiguration is handled as an integrity check failure. -/
@[req "REQ-38331-5.3.4.3-007"]
theorem unprotected_after_activation (cfg : Config) (ctx : TCtx T) (s : UE)
    (rb : RadioBearerConfig) (sync : Option (Fin 8)) (ok : Bool) (hc : s.rrc = .connected)
    (hp : s.proc = .none) (hs : s.security = true) :
    onInput cfg ctx s (.dl ⟨.rrcReconfiguration rb sync, false⟩ ok) =
      onIntegrityFailure cfg ctx s := by
  simp [onInput, withProtection, hc, hp, hs]

/-! ## Reconfiguration with sync failure (5.3.5.8.3) -/

/-- T304 expiry: the UE reverts to the radio bearers of the source cell and
re-establishes with cause `handoverFailure`. -/
@[req "REQ-38331-5.3.5.8.3-001" "REQ-38331-5.3.5.8.3-020" "REQ-38331-5.3.5.8.3-022"]
theorem t304_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (b : Bearers)
    (hc : s.rrc = .connected) (hp : s.proc = .none) (hs : s.security = true)
    (hb : s.sourceBearers = some b) (h2 : b.srb2 = true) (hd : b.drbs ≠ []) :
    (onExpiry cfg ctx s .t304).1.proc = .reestSelecting .handoverFailure ∧
      (onExpiry cfg ctx s .t304).1.bearers = { b with srb1 := true, suspended := true } := by
  simp [onExpiry, mcgFailure, initiateReestablishment, hc, hp, hs, hb, h2,
    List.isEmpty_iff, hd]

/-! ## Radio link monitoring (5.3.10, 5.5.4.1, 5.7.3b) -/

/-- The `N310`-th consecutive out-of-sync indication starts T310. -/
@[req "REQ-38331-5.3.10.1-003"]
theorem n310_starts_t310 (cfg : Config) (ctx : TCtx T) (s : UE) (hc : s.rrc = .connected)
    (hp : s.proc = .none) (h4 : ctx.timers.isRunning .t304 = false)
    (h0 : ctx.timers.isRunning .t310 = false) (h6 : ctx.timers.isRunning .t316 = false)
    (hn : s.outOfSync + 1 ≥ countOfN310 cfg.tc.n310) :
    (onInput cfg ctx s (.lower .outOfSync)).2.1 = [.start .t310 (msOfT310 cfg.tc.t310)] := by
  simp [onInput, hc, hp, h4, h0, h6, hn]

/-- The `N311`-th consecutive in-sync indication while T310 runs stops T310 and
T312. -/
@[req "REQ-38331-5.3.10.2-001" "REQ-38331-5.3.10.2-002" "REQ-38331-5.3.10.2-003"]
theorem n311_stops_t310 (cfg : Config) (ctx : TCtx T) (s : UE)
    (h : ctx.timers.isRunning .t310 = true) (hn : s.inSync + 1 ≥ countOfN311 cfg.tc.n311) :
    (onInput cfg ctx s (.lower .inSync)).2.1 = [.stop .t310, .stop .t312] := by
  simp [onInput, h, hn]

/-- A measurement report with `useT312` while T310 runs starts T312. -/
@[req "REQ-38331-5.5.4.1-022"]
theorem t312_starts (cfg : Config) (ctx : TCtx T) (s : UE) (v : Fin 8) (hs : s.security = true)
    (h : ctx.timers.isRunning .t310 = true) (h' : ctx.timers.isRunning .t312 = false) :
    (onInput cfg ctx s (.lower (.t312Report v))).2.1 = [.start .t312 (msOfT312 v)] := by
  simp [onInput, hs, h, h']

/-- Without activated AS security no measurement report starts T312. -/
@[req "REQ-38331-5.5.4.1-001"]
theorem no_t312_without_security (cfg : Config) (ctx : TCtx T) (s : UE) (v : Fin 8)
    (hs : s.security = false) : (onInput cfg ctx s (.lower (.t312Report v))).2.1 = [] := by
  simp [onInput, hs]

/-- Radio link failure with fast MCG link recovery: T310 and T312 stop, T316
starts and `MCGFailureInformation` is sent. -/
@[req "REQ-38331-5.7.3.5-035" "REQ-38331-5.7.3.5-036" "REQ-38331-5.7.3.5-066"]
theorem fast_recovery (cfg : Config) (ctx : TCtx T) (s : UE) (v : Fin 10)
    (h : ctx.timers.isRunning .t316 = false) (hf : s.fastRecovery = some v)
    (hs : s.security = true) (h2 : s.bearers.srb2 = true) (hd : s.bearers.drbs ≠ []) :
    (radioLinkFailure cfg ctx s).2.1 =
        [.stop .t310, .stop .t312, .start .t316 (msOfT316 v)] ∧
      (radioLinkFailure cfg ctx s).2.2 = [.ul .mcgFailureInformation] := by
  simp [radioLinkFailure, h, hf, hs, h2, hd]

/-- T316 expiry: the connection re-establishment procedure is initiated, subject
to the conditions of 5.3.7.1. -/
@[req "REQ-38331-5.7.3.5-072"]
theorem t316_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (hc : s.rrc = .connected)
    (hp : s.proc = .none) :
    onExpiry cfg ctx s .t316 = mcgFailure cfg ctx s .otherFailure := by
  simp [onExpiry, hc, hp]

/-! ## Re-establishment (5.3.7.2, 5.3.7.5) -/

/-- Initiating the re-establishment suspends the radio bearers. -/
theorem reestablishment_suspends (cfg : Config) (s : UE) (c : ReestablishmentCause) :
    (initiateReestablishment cfg s c).1.bearers.suspended = true :=
  rfl

/-- The initiation stops T316. -/
@[req "REQ-38331-5.3.7.2-006"]
theorem reestablishment_stops_t316 (cfg : Config) (s : UE) (c : ReestablishmentCause)
    (V : T → Bool) :
    runsAfter V (initiateReestablishment cfg s c).2.1 .t316 = false := by
  simp [initiateReestablishment, TimerCmd.starts, TimerCmd.timer]

/-- On a suitable cell T311 stops and T301 starts. -/
@[req "REQ-38331-5.3.7.3-003" "REQ-38331-5.3.7.3-078"]
theorem reestablishment_cell_selected (cfg : Config) (ctx : TCtx T) (s : UE)
    (c : ReestablishmentCause) (h : s.proc = .reestSelecting c) (V : T → Bool) :
    runsAfter V (onInput cfg ctx s (.lower (.cellSelected true))).2.1 .t311 = false ∧
      runsAfter V (onInput cfg ctx s (.lower (.cellSelected true))).2.1 .t301 = true := by
  simp [onInput, h, TimerCmd.starts, TimerCmd.timer]

/-- On T311 expiry the UE goes to `RRC_IDLE` with 'RRC connection failure'. -/
@[req "REQ-38331-5.3.7.6-001" "REQ-38331-5.3.7.6-003"]
theorem t311_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause)
    (h : s.proc = .reestSelecting c) :
    onExpiry cfg ctx s .t311 = goIdle ctx .rrcConnectionFailure none := by
  simp [onExpiry, h]

/-- So on T301 expiry. -/
@[req "REQ-38331-5.3.7.7-001" "REQ-38331-5.3.7.7-002"]
theorem t301_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.proc = .reestWaiting) :
    onExpiry cfg ctx s .t301 = goIdle ctx .rrcConnectionFailure none := by
  simp [onExpiry, h]

/-- `RRCReestablishment` stops T301 and stores `nextHopChainingCount`. -/
@[req "REQ-38331-5.3.7.5-002" "REQ-38331-5.3.7.5-005"]
theorem reestablishment_accepted (ctx : TCtx T) (s : UE) (ncc : Fin 8) (V : T → Bool) :
    runsAfter V (onRrcReestablishment ctx s ncc true).2.1 .t301 = false ∧
      (onRrcReestablishment ctx s ncc true).1.nextHopChainingCount = ncc := by
  simp [onRrcReestablishment, TimerCmd.starts, TimerCmd.timer]

/-- A failed integrity check of `RRCReestablishment` sends the UE to
`RRC_IDLE` with 'RRC connection failure'. -/
@[req "REQ-38331-5.3.7.5-009"]
theorem reestablishment_integrity_failure (ctx : TCtx T) (s : UE) (ncc : Fin 8) :
    onRrcReestablishment ctx s ncc false = goIdle ctx .rrcConnectionFailure none :=
  rfl

/-- AS security stays active on SRB1 after the re-establishment. -/
theorem reestablishment_keeps_security (ctx : TCtx T) (s : UE) (ncc : Fin 8) :
    (onRrcReestablishment ctx s ncc true).1.security = s.security :=
  rfl

/-! ## Release (5.3.8, 5.3.9, 5.3.13.12) -/

/-- Without AS security, only `waitTime` of `RRCRelease` is used and the UE goes
to `RRC_IDLE` with release cause 'other'. -/
@[req "REQ-38331-5.3.8.3-012" "REQ-38331-5.3.8.3-013"]
theorem release_without_security (ctx : TCtx T) (s : UE) (sc : Option SuspendConfig)
    (w : Option (Fin 16)) (hs : s.security = false) (hp : s.proc ≠ .resuming) :
    onRrcRelease ctx s sc w = goIdle ctx .other w := by
  simp [onRrcRelease, hs, hp]

/-- Suspension stops T316 and T319, and T380 unless it is restarted. -/
@[req "REQ-38331-5.3.8.3-003" "REQ-38331-5.3.8.3-005" "REQ-38331-5.3.8.3-057"]
theorem suspend_stops (ctx : TCtx T) (s : UE) (sc : SuspendConfig) (w : Option (Fin 16))
    (V : T → Bool) (hs : s.security = true) :
    runsAfter V (onRrcRelease ctx s (some sc) w).2.1 .t316 = false ∧
      runsAfter V (onRrcRelease ctx s (some sc) w).2.1 .t319 = false ∧
      runsAfter V (onRrcRelease ctx s (some sc) w).2.1 .t380 = sc.t380.isSome := by
  cases h : sc.t380 <;> cases w <;>
    simp [onRrcRelease, hs, h, TimerCmd.starts, TimerCmd.timer]

/-- A release requested by upper layers sends the UE to `RRC_IDLE` with release
cause 'other'. -/
@[req "REQ-38331-5.3.9.2-004"]
theorem release_by_upper (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc ≠ .idle) :
    onInput cfg ctx s (.upper .release) = goIdle ctx .other none := by
  simp [onInput, h]

/-- `DataInactivityTimer` expiry in `RRC_CONNECTED`. -/
@[req "REQ-38331-5.3.8.5-001" "REQ-38331-5.3.8.5-002"]
theorem data_inactivity (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .connected) :
    onInput cfg ctx s (.lower .dataInactivityExpiry) =
      goIdle ctx .rrcConnectionFailure none := by
  simp [onInput, h]

/-- No answer to a request to leave `RRC_CONNECTED` within T346g. -/
@[req "REQ-38331-5.3.8.6-002"]
theorem leave_wait_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .connected) :
    onInput cfg ctx s (.lower .leaveWaitExpiry) = goIdle ctx .other none := by
  simp [onInput, h]

/-- No suitable cell in `RRC_INACTIVE`, camping on an acceptable one. -/
@[req "REQ-38331-5.3.13.8-004" "REQ-38331-5.3.13.8-005"]
theorem inactive_acceptableCellOnly (cfg : Config) (ctx : TCtx T) (s : UE)
    (h : s.rrc = .inactive) :
    onInput cfg ctx s (.lower .acceptableCellOnly) = goIdle ctx .other none := by
  simp [onInput, h]

/-- A `RRCResume` the UE cannot comply with fails the resume. -/
@[req "REQ-38331-5.3.13.11-001" "REQ-38331-5.3.13.11-002"]
theorem resume_not_complied (cfg : Config) (ctx : TCtx T) (s : UE) (c : InactiveCtx)
    (rb : RadioBearerConfig) (h : s.proc = .resuming) (hc : s.inactive = some c) :
    onInput cfg ctx s (.dl ⟨.rrcResume rb, true⟩ false) =
      goIdle ctx .rrcResumeFailure none := by
  simp [onInput, withProtection, onIntegrityFailure, h, hc]

/-- Selecting an inter-RAT cell during re-establishment abandons it. -/
@[req "REQ-38331-5.3.7.3-008" "REQ-38331-5.3.7.3-009"]
theorem reestablishment_interRat (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause)
    (h : s.proc = .reestSelecting c) :
    onInput cfg ctx s (.lower .interRatCell) = goIdle ctx .rrcConnectionFailure none := by
  simp [onInput, h]

/-- Reselection of an inter-RAT cell in `RRC_INACTIVE`. -/
@[req "REQ-38331-5.3.13.12-001" "REQ-38331-5.3.13.12-002"]
theorem inactive_interRat (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .inactive)
    (hp : ∀ c, s.proc ≠ .reestSelecting c) :
    onInput cfg ctx s (.lower .interRatCell) = goIdle ctx .other none := by
  cases hr : s.proc <;> simp_all [onInput]

/-! ## Cell reselection while a request is pending (5.3.3.6, 5.3.13.6) -/

/-- In `RRC_IDLE`, a cell reselection while T300 or T302 runs ends with 'RRC
connection failure'. -/
@[req "REQ-38331-5.3.3.3-006" "REQ-38331-5.3.3.6-002"]
theorem idle_reselection (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .idle)
    (ht : ctx.timers.isRunning .t300 = true ∨ ctx.timers.isRunning .t302 = true) :
    onInput cfg ctx s (.lower .cellReselected) = goIdle ctx .rrcConnectionFailure none := by
  rcases ht with ht | ht <;> simp [onInput, h, ht]

/-- In `RRC_INACTIVE`, a cell reselection while T319 or T302 runs ends with 'RRC
Resume failure'. -/
@[req "REQ-38331-5.3.13.3-017" "REQ-38331-5.3.13.6-002"]
theorem inactive_reselection (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .inactive)
    (ht : ctx.timers.isRunning .t319 = true ∨ ctx.timers.isRunning .t302 = true) :
    onInput cfg ctx s (.lower .cellReselected) = goIdle ctx .rrcResumeFailure none := by
  rcases ht with ht | ht <;> simp [onInput, h, ht]

/-! ## Paging (5.3.2.3) -/

/-- In `RRC_IDLE`, a matching upper layer identity is forwarded to upper
layers. -/
@[req "REQ-38331-5.3.2.3-001" "REQ-38331-5.3.2.3-003"]
theorem idle_paging (cfg : Config) (ctx : TCtx T) (s : UE) (rnti : Bool) (h : s.rrc = .idle) :
    onInput cfg ctx s (.lower (.paging rnti true)) = (s, [], [.upper .paged]) := by
  simp [onInput, h]

/-- In `RRC_INACTIVE`, a matching full I-RNTI resumes the connection with cause
`mt-Access`. -/
@[req "REQ-38331-5.3.2.3-009"]
theorem ran_paging (cfg : Config) (ctx : TCtx T) (s : UE) (cn : Bool) (h : s.rrc = .inactive)
    (hp : s.proc = .none) :
    onInput cfg ctx s (.lower (.paging true cn)) =
      initiateResume cfg ctx s 0 resumeCauseMtAccess true .ranPaging := by
  simp [onInput, h, hp]

/-- In `RRC_INACTIVE`, a matching upper layer identity is forwarded to upper
layers and the UE goes to `RRC_IDLE` with release cause 'other'. -/
@[req "REQ-38331-5.3.2.3-011" "REQ-38331-5.3.2.3-012"]
theorem inactive_cn_paging (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .inactive) :
    (onInput cfg ctx s (.lower (.paging false true))).1 = ({} : UE) ∧
      (onInput cfg ctx s (.lower (.paging false true))).2.2 =
        .upper .paged :: (goIdle ctx .other none).2.2 := by
  simp [onInput, h, goIdle_releases_all]

/-! ## Resume (5.3.13) -/

/-- `RRCResume` stops T319 and T380. -/
@[req "REQ-38331-5.3.13.4-002" "REQ-38331-5.3.13.4-004"]
theorem resume_stops (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig) (V : T → Bool) :
    runsAfter V (onRrcResume ctx c rb).2.1 .t319 = false ∧
      runsAfter V (onRrcResume ctx c rb).2.1 .t380 = false := by
  cases h : ctx.timers.isRunning .t302 <;>
    simp [onRrcResume, stopT302, h, TimerCmd.starts, TimerCmd.timer]

/-- The radio bearers come back from the UE Inactive AS context, with
`radioBearerConfig` applied on top. -/
@[req "REQ-38331-5.3.13.4-010" "REQ-38331-5.3.13.4-025"]
theorem resume_restores (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig) :
    (onRrcResume ctx c rb).1.bearers =
      ({ c.bearers with srb1 := true, suspended := false }).apply rb :=
  rfl

/-- The context and `suspendConfig` are discarded, and the used
`nextHopChainingCount` stored. -/
@[req "REQ-38331-5.3.13.4-012" "REQ-38331-5.3.13.4-013" "REQ-38331-5.3.13.4-019"]
theorem resume_discards_context (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig) :
    (onRrcResume ctx c rb).1.inactive = none ∧
      (onRrcResume ctx c rb).1.nextHopChainingCount = c.nextHopChainingCount :=
  ⟨rfl, rfl⟩

/-- SRB2 and the DRBs are resumed. -/
@[req "REQ-38331-5.3.13.4-044"]
theorem resume_unsuspends (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig) :
    (onRrcResume ctx c rb).1.bearers.suspended = false :=
  rfl

/-- An allowed resume starts T319, or T319a for small data transmission. -/
@[req "REQ-38331-5.3.13.2-084" "REQ-38331-5.3.13.2-086"]
theorem resume_starts_timer (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64)
    (cause : Fin 16) (allowed : Bool) (tr : ResumeTrigger) (sdt : Option (Fin 9))
    (h : accessBarred ctx cat allowed = false) :
    (initiateResume cfg ctx s cat cause allowed tr sdt).2.1 =
      [match sdt with
        | none => .start .t319 (msOfT300 cfg.tc.t319)
        | some v => .start .t319a (msOfT319a v)] := by
  cases sdt <;> simp [initiateResume, h]

/-- The resume ends in `RRC_CONNECTED`, announced to upper layers, with a
running T302 stopped. -/
@[req "REQ-38331-5.3.13.4-054" "REQ-38331-5.3.13.4-055"]
theorem resume_connects (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig) :
    (onRrcResume ctx c rb).1.rrc = .connected ∧
      .upper .resumed ∈ (onRrcResume ctx c rb).2.2 := by
  simp [onRrcResume]

@[req "REQ-38331-5.3.13.4-052" "REQ-38331-5.3.13.4-053"]
theorem resume_stops_t302 (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig)
    (h : ctx.timers.isRunning .t302 = true) :
    .stop .t302 ∈ (onRrcResume ctx c rb).2.1 ∧
      (stopT302 ctx).2 ⊆ (onRrcResume ctx c rb).2.2 := by
  refine ⟨by simp [onRrcResume, stopT302, h], fun x hx => ?_⟩
  simp [onRrcResume, hx]

/-- A UE that cannot comply with `RRCResume`, or fails its integrity check, ends
the resume with 'RRC Resume failure'. -/
@[req "REQ-38331-5.3.13.11-002"]
theorem resume_cannot_comply (cfg : Config) (ctx : TCtx T) (s : UE) (c : InactiveCtx)
    (rb : RadioBearerConfig) (hr : s.rrc = .inactive) (hp : s.proc = .resuming)
    (hi : s.inactive = some c) :
    onInput cfg ctx s (.dl ⟨.rrcResume rb, true⟩ false) = goIdle ctx .rrcResumeFailure none := by
  simp [onInput, withProtection, onIntegrityFailure, hr, hp, hi]

/-- T319 expiry: 'RRC Resume failure'. -/
@[req "REQ-38331-5.3.13.5-012"]
theorem t319_expiry (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.proc = .resuming) :
    onExpiry cfg ctx s .t319 = goIdle ctx .rrcResumeFailure none := by
  simp [onExpiry, h]

/-- During small data transmission, T319a expiry and the RLC and random access
failures end with 'RRC Resume failure'. -/
@[req "REQ-38331-5.3.13.5-015"]
theorem sdt_failure (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.proc = .resuming)
    (ht : ctx.timers.isRunning .t319a = true) :
    onExpiry cfg ctx s .t319a = goIdle ctx .rrcResumeFailure none ∧
      onInput cfg ctx s (.lower .rlcMaxRetx) = goIdle ctx .rrcResumeFailure none ∧
      onInput cfg ctx s (.lower .randomAccessProblem) = goIdle ctx .rrcResumeFailure none := by
  simp [onExpiry, onInput, h, ht]

/-- An RNA update, triggered periodically by T380 or at the reception of SIB1,
resumes the connection with cause `rna-Update`. -/
@[req "REQ-38331-5.3.13.8-001" "REQ-38331-5.3.13.8-002" "REQ-38331-5.3.13.8-003"]
theorem rna_update (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .inactive)
    (hp : s.proc = .none) :
    onExpiry cfg ctx s .t380 = initiateResume cfg ctx s 8 resumeCauseRnaUpdate
        (cfg.asAccessAllowed ctx.now) .rnaUpdate ∧
      onInput cfg ctx s (.lower .rnaUpdateTrigger) = initiateResume cfg ctx s 8
        resumeCauseRnaUpdate (cfg.asAccessAllowed ctx.now) .rnaUpdate := by
  simp [onExpiry, onInput, h, hp]

/-- T302 expiry alleviates the barring and performs a pending RNA update. -/
@[req "REQ-38331-5.3.14.4-006"]
theorem t302_expiry_rnaUpdate (cfg : Config) (ctx : TCtx T) (s : UE) (h : s.rrc = .inactive)
    (hp : s.proc = .none) (hq : s.pendingRnaUpdate = true) :
    (onExpiry cfg ctx s .t302).2.2 = .upper .barringAlleviated ::
      (initiateResume cfg ctx s 8 resumeCauseRnaUpdate (cfg.asAccessAllowed ctx.now)
        .rnaUpdate).2.2 := by
  simp [onExpiry, h, hp, hq]

end FiveGLean.TS38331
