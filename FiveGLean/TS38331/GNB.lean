/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.LTS
import FiveGLean.TS38331.UE

/-!
# TS 38.331 clause 5.3.1: the network side of RRC connection control

A model of the RRC entity of the gNB for one UE, as the peer of the UE state
machine of `FiveGLean.TS38331.UE`. Clause 5.3 specifies the UE; the network
behaviour is constrained only by clause 5.3.1.1 and by the messages the UE
accepts. This model is one network that follows those constraints:

* it answers `RRCSetupRequest` with `RRCSetup` (SRB1 only), and
  `RRCReestablishmentRequest`, or `RRCResumeRequest` without a stored context,
  with `RRCSetup` (fallback, clauses 5.3.7.8 and 5.3.13.7);
* it activates AS security with `SecurityModeCommand` once the UE context is
  available from the 5GC (an input), and releases the connection if the
  activation fails (REQ-38331-5.3.1.1-003);
* it may establish SRB2 and DRBs as soon as it has initiated the security
  activation, before the confirmation (REQ-38331-5.3.1.1-002), always with
  ciphering and integrity protection;
* it configures SRB2 together with at least one DRB and never releases all
  DRBs without releasing the connection (clause 5.3.1.1);
* it suspends the connection only with AS security (`RRCRelease` with
  `suspendConfig` is integrity protected and ciphered) and resumes it from the
  stored context.

The view `view` is the radio bearer configuration of the UE as known by the
network: a reconfiguration is applied to it when `RRCReconfigurationComplete`
is received. Timers of the network and the choice of the cell are not
modelled; the decisions of the network (when to activate security, which
bearers to add, when to release) are inputs from its environment.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core FiveGLean.Spec

/-- Phase of the RRC connection of the UE, as seen by the gNB. -/
inductive GPhase where
  | idle
  /-- `RRCSetup` sent, waiting for `RRCSetupComplete`. -/
  | setupSent
  /-- Connected, AS security not activated. -/
  | connected
  /-- `SecurityModeCommand` sent, waiting for the response. -/
  | smcSent
  /-- Connected with AS security activated. -/
  | secure
  /-- `RRCResume` sent, waiting for `RRCResumeComplete`. -/
  | resumeSent
  /-- Connection suspended, UE Inactive AS context stored. -/
  | inactive
  deriving Repr, DecidableEq

/-- The state of the gNB RRC entity for one UE. -/
structure GNB where
  phase : GPhase := .idle
  /-- The radio bearer configuration of the UE as known by the network. -/
  view : Bearers := {}
  /-- The radio bearer configuration of a reconfiguration in progress. -/
  pending : Option RadioBearerConfig := none
  /-- The radio bearers of the stored UE Inactive AS context. -/
  stored : Option Bearers := none
  deriving Repr, DecidableEq

/-- Decisions of the network, from its environment (the 5GC over NG, radio
resource management). -/
inductive GEnv where
  /-- The UE context, including the security context, is available from the
  5GC (initial context setup). -/
  | ueContextReady
  /-- Reconfigure the radio bearers, with or without reconfiguration with sync
  (value of `t304`). -/
  | reconfigure (rb : RadioBearerConfig) (withSync : Option (Fin 8))
  /-- A reconfiguration that establishes radio bearers was not completed. -/
  | reconfigurationFailed
  /-- Release the connection, or suspend it with `suspendConfig`. -/
  | release (suspend : Option SuspendConfig)
  deriving Repr, DecidableEq

/-- Indications of the gNB RRC entity to its environment. -/
inductive GOut where
  | setupComplete
  | securityActivated
  | securityFailure
  | reconfigurationComplete
  | resumeComplete
  deriving Repr, DecidableEq

/-- Radio bearer configurations the network may give (clause 5.3.1.1): SRB2
is configured if and only if at least one DRB is ("SRB2 and at least one DRB
must be configured in the same RRC Reconfiguration message, and it is not
allowed to release all the DRBs without releasing the RRC Connection"). -/
def configOk (b : Bearers) : Bool := b.srb2 == !b.drbs.isEmpty

/-- Answer with `RRCSetup` (SRB1 only), sent on SRB0 without AS protection:
a new connection, or the fallback of clauses 5.3.7.8 and 5.3.13.7. Any stored
context is discarded. -/
def GNB.setup : GNB × List (DlPdu ⊕ GOut) :=
  ({ phase := .setupSent, view := { srb1 := true } }, [.inl ⟨.rrcSetup {}, false⟩])

-- see AMB-0125
/-- The gNB handler. -/
@[req "REQ-38331-5.3.1.1-002" "REQ-38331-5.3.1.1-003"]
def gnbStep (g : GNB) : UlMsg ⊕ GEnv → GNB × List (DlPdu ⊕ GOut)
  | .inl (.rrcSetupRequest _) => GNB.setup
  | .inl .rrcSetupComplete =>
    if g.phase = .setupSent then ({ g with phase := .connected }, [.inr .setupComplete])
    else (g, [])
  | .inl .securityModeComplete =>
    if g.phase = .smcSent then ({ g with phase := .secure }, [.inr .securityActivated])
    else (g, [])
  -- REQ-38331-5.3.1.1-003: release when the AS security activation fails. The
  -- UE continues without AS security, so the release is not protected.
  | .inl .securityModeFailure =>
    if g.phase = .smcSent then ({}, [.inl ⟨.rrcRelease none none, false⟩, .inr .securityFailure])
    else (g, [])
  | .inl .rrcReconfigurationComplete =>
    match g.pending with
    | some rb =>
      ({ g with view := g.view.apply rb, pending := none }, [.inr .reconfigurationComplete])
    | none => (g, [])
  -- REQ-38331-5.3.1.1-005: resume from the stored context, or fall back to
  -- RRCSetup when there is none.
  | .inl (.rrcResumeRequest _) =>
    match g.phase, g.stored with
    | .inactive, some b =>
      ({ phase := .resumeSent, view := { b with srb1 := true, suspended := false } },
        [.inl ⟨.rrcResume {}, true⟩])
    | _, _ => GNB.setup
  | .inl .rrcResumeComplete =>
    if g.phase = .resumeSent then ({ g with phase := .secure }, [.inr .resumeComplete])
    else (g, [])
  | .inl (.rrcReestablishmentRequest _) => GNB.setup
  | .inl .rrcReestablishmentComplete => (g, [])
  -- The MCG failure information is answered by a decision of the environment
  -- (a reconfiguration or a release).
  | .inl .mcgFailureInformation => (g, [])
  -- Initial AS security activation (clause 5.3.4.2). The command is integrity
  -- protected (not ciphered) with the new keys; the UE checks it with the keys
  -- it derives from it (clause 5.3.4.3) and does not read the flag.
  | .inr .ueContextReady =>
    if g.phase = .connected then ({ g with phase := .smcSent }, [.inl ⟨.securityModeCommand, true⟩])
    else (g, [])
  -- REQ-38331-5.3.1.1-002: SRB2 and DRBs are established after the security
  -- activation has been initiated, with ciphering and integrity protection.
  -- Before it, only reconfigurations that establish no radio bearer are sent.
  | .inr (.reconfigure rb sync) =>
    if g.pending = none && configOk (g.view.apply rb) then
      if g.phase = .smcSent || g.phase = .secure then
        ({ g with pending := some rb }, [.inl ⟨.rrcReconfiguration rb sync, true⟩])
      else if g.phase = .connected && !rb.srb2Add && rb.drbToAdd.isEmpty && sync.isNone then
        ({ g with pending := some rb }, [.inl ⟨.rrcReconfiguration rb sync, false⟩])
      else (g, [])
    else (g, [])
  -- REQ-38331-5.3.1.1-003: release when the radio bearer establishment fails.
  | .inr .reconfigurationFailed =>
    if g.pending.isSome && (g.phase = .smcSent || g.phase = .secure) then
      ({}, [.inl ⟨.rrcRelease none none, decide (g.phase = .secure)⟩])
    else (g, [])
  -- Release and suspension (clause 5.3.8.2), also in answer to a resume
  -- request (REQ-38331-5.3.1.1-005) and when the security activation or a
  -- reconfiguration does not complete (REQ-38331-5.3.1.1-003; the network
  -- supervision timers are not modelled, the decision is an input).
  -- Suspension needs AS security and no reconfiguration in progress, so that
  -- the stored context is the configuration of the UE.
  | .inr (.release suspend) =>
    if g.phase = .secure || g.phase = .resumeSent then
      match suspend with
      | some sc =>
        if g.pending = none then
          ({ phase := .inactive, stored := some g.view },
            [.inl ⟨.rrcRelease (some sc) none, true⟩])
        else (g, [])
      | none => ({}, [.inl ⟨.rrcRelease none none, true⟩])
    else if g.phase = .connected || g.phase = .smcSent then
      ({}, [.inl ⟨.rrcRelease none none, false⟩])
    else (g, [])

/-- The gNB RRC entity as a peer: it receives uplink messages (`.inl`) and
decisions of its environment (`.inr`), and emits downlink PDUs (`.inl`) and
indications (`.inr`). -/
def gnbPeer : Machine GNB (UlMsg ⊕ GEnv) (DlPdu ⊕ GOut) where
  init := {}
  step := gnbStep

end FiveGLean.TS38331
