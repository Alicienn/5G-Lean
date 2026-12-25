/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.9.1: PC5-RRC reconfiguration

The exchange of `RRCReconfigurationSidelink`, seen from both ends: when it is
initiated, what it contains, how the peer applies or rejects it, and what the
initiator does with the answer while T400 runs.

The central property is atomicity: a configuration is applied by both ends
after `RRCReconfigurationCompleteSidelink`, and by neither after
`RRCReconfigurationFailureSidelink`.
-/

namespace FiveGLean.TS38331.SlRrc

open FiveGLean.Spec

/-! ## Initiation (5.8.9.1.1) -/

/-- What changed on the initiating side. -/
inductive Change where
  | drbRelease
  | drbSetup
  | drbModify
  | rlcBearerRelease
  | rlcBearerSetup
  | rlcBearerModify
  | relayChannelRelease
  | relayChannelSetup
  | relayChannelModify
  | carrierRelease
  | carrierAdd
  | measurement
  | csiRs
  | drx
  | iucLatencyBound
  | u2uLocalIdPair
  | sfnDfnRequested
  | sfnDfnChanged
  deriving Repr, DecidableEq

/-- The UE may initiate the procedure for any of these changes, on an
established PC5-RRC connection. -/
@[req "REQ-38331-5.8.9.1.1-001"]
def mayInitiate (connected : Bool) (changes : List Change) : Bool := connected && !changes.isEmpty

/-! ## Message contents (5.8.9.1.2) -/

/-- Where the sidelink measurement configuration comes from. -/
inductive MeasSource where
  | storedForDestination
  | sib12
  | preconfigured
  deriving Repr, DecidableEq

/-- The initiator's situation. -/
structure TxCtx where
  /-- The NR sidelink frequency is one of those of `sl-ConfigDedicatedNR` or
  SIB12. -/
  frequencyServed : Bool
  connected : Bool
  deriving Repr

def measSource (c : TxCtx) : MeasSource :=
  if c.frequencyServed then (if c.connected then .storedForDestination else .sib12)
  else .preconfigured

/-- The fields filled in `RRCReconfigurationSidelink`. -/
inductive Field where
  | drbRelease (index : Nat)
  | drbAddMod (index : Nat) (newIdentity : Option Nat)
  | rlcBearerRelease (index : Nat)
  | rlcBearerAddMod (index : Nat) (newIdentity : Option Nat)
  | carrierRelease (id : Nat)
  | carrierAdd (id : Nat)
  | measConfig (source : MeasSource)
  | iucLatencyBound
  | csiRsConfig
  | csiLatencyBound
  | resetConfig
  deriving Repr, DecidableEq

/-- `sl-MeasConfig` of the message. -/
@[req "REQ-38331-5.8.9.1.2-011" "REQ-38331-5.8.9.1.2-012" "REQ-38331-5.8.9.1.2-013"]
def measConfigField (c : TxCtx) : Field := .measConfig (measSource c)

/-- A configured sidelink DRB to establish or modify. -/
structure DrbChange where
  index : Nat
  isNew : Bool
  /-- End-to-end through a L2 U2U Relay: no RLC or MAC fields. -/
  endToEnd : Bool := false
  deriving Repr

@[req "REQ-38331-5.8.9.1.2-002"]
def releaseFields (drbs : List Nat) : List Field := drbs.map .drbRelease

/-- A logical channel identity above all those in use. -/
def freshIdentity (used : List Nat) : Nat := used.foldr max 0 + 1

theorem lt_freshIdentity (used : List Nat) : ∀ x ∈ used, x < freshIdentity used := by
  intro x hx
  have : x ≤ used.foldr max 0 := by
    induction used with
    | nil => cases hx
    | cons a t ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · have := ih h; omega
  unfold freshIdentity
  omega

/-- Give each bearer marked as needing one an identity not yet in use. -/
def assignIdentities (used : List Nat) : List (Nat × Bool) → List (Nat × Option Nat)
  | [] => []
  | (i, true) :: t =>
    (i, some (freshIdentity used)) :: assignIdentities (freshIdentity used :: used) t
  | (i, false) :: t => (i, none) :: assignIdentities used t

/-- An assigned identity was not in use. -/
theorem assigned_not_used (used : List Nat) (l : List (Nat × Bool)) :
    ∀ p ∈ assignIdentities used l, ∀ n, p.2 = some n → n ∉ used := by
  induction l generalizing used with
  | nil => simp [assignIdentities]
  | cons a t ih =>
    obtain ⟨i, b⟩ := a
    intro p hp n hn hu
    cases b with
    | false =>
      simp only [assignIdentities, List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hn
      · exact ih used p hp n hn hu
    | true =>
      simp only [assignIdentities, List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hn
        exact Nat.lt_irrefl _ (lt_freshIdentity used _ hu)
      · exact ih _ p hp n hn (List.mem_cons_of_mem _ hu)

/-- A new per-hop DRB also gets a new logical channel identity. -/
@[req "REQ-38331-5.8.9.1.2-003"]
def drbFields (used : List Nat) (drbs : List DrbChange) : List Field :=
  (assignIdentities used (drbs.map fun d => (d.index, d.isNew && !d.endToEnd))).map
    fun p => .drbAddMod p.1 p.2

/-- A configured additional sidelink RLC bearer to establish or modify. -/
structure RlcBearerChange where
  index : Nat
  toEstablish : Bool
  deriving Repr

/-- Additional RLC bearers: releases, then additions and modifications, each
one to establish with a new logical channel identity. -/
@[req "REQ-38331-5.8.9.1.2-006" "REQ-38331-5.8.9.1.2-007"]
def rlcBearerFields (used release : List Nat) (addMod : List RlcBearerChange) : List Field :=
  release.map .rlcBearerRelease ++
    (assignIdentities used (addMod.map fun b => (b.index, b.toEstablish))).map
      fun p => .rlcBearerAddMod p.1 p.2

@[req "REQ-38331-5.8.9.1.2-009" "REQ-38331-5.8.9.1.2-010"]
def carrierFields (release add : List Nat) : List Field :=
  release.map .carrierRelease ++ add.map .carrierAdd

@[req "REQ-38331-5.8.9.1.2-014" "REQ-38331-5.8.9.1.2-016" "REQ-38331-5.8.9.1.2-017"]
def controlFields (reset : Bool) : List Field :=
  [.iucLatencyBound, .csiRsConfig, .csiLatencyBound] ++ if reset then [.resetConfig] else []

/-- The initiator's state: the configuration in use, and the one sent and not
yet answered, during which T400 runs. -/
structure Initiator (κ : Type) where
  current : κ
  pending : Option κ := none

/-- T400 runs while a reconfiguration is unanswered. -/
def Initiator.t400Running {κ : Type} (s : Initiator κ) : Bool := s.pending.isSome

/-- Send a reconfiguration: submit it and start T400. -/
def send {κ : Type} (s : Initiator κ) (new : κ) : Initiator κ := { s with pending := some new }

/-! ## Answers (5.8.9.1.8, 5.8.9.1.9) -/

/-- On failure, T400 stops and the old configuration stays; a connected UE then
reports sidelink UE information. -/
@[req "REQ-38331-5.8.9.1.8-003"]
def onFailure {κ : Type} (s : Initiator κ) (connected : Bool) : Initiator κ × Bool :=
  ({ s with pending := none }, connected)

/-- On completion, T400 stops and the sent configuration applies. -/
@[req "REQ-38331-5.8.9.1.9-003"]
def onComplete {κ : Type} (s : Initiator κ) : Initiator κ :=
  { current := s.pending.getD s.current, pending := none }

/-- A rejected sidelink DRX configuration means no sidelink DRX for this
link. -/
@[req "REQ-38331-5.8.9.1.9-004"]
def drxApplied (rejected : Bool) (configured : Option Nat) : Option Nat :=
  if rejected then none else configured

/-! ## Reception (5.8.9.1.3) -/

/-- The parts of a received `RRCReconfigurationSidelink`. -/
inductive Part where
  | resetConfig
  | drbRelease
  | drbAdd
  | drbModify
  | rlcBearerRelease
  | rlcBearerAdd
  | rlcBearerModify
  | carrierRelease
  | carrierAdd
  | measConfig
  | csiRsConfig
  | csiLatencyBound
  | relayChannelRelease
  | relayChannelAdd
  | relayChannelModify
  | drxConfig
  | iucLatencyBound
  | localIdPair
  | sfnDfnSetup
  | sfnDfnRelease
  deriving Repr, DecidableEq

/-- The order in which the parts are applied. -/
def order : List Part :=
  [.resetConfig, .drbRelease, .drbAdd, .drbModify, .rlcBearerRelease, .rlcBearerAdd,
    .rlcBearerModify, .carrierRelease, .carrierAdd, .measConfig, .csiRsConfig, .csiLatencyBound,
    .relayChannelRelease, .relayChannelAdd, .relayChannelModify, .drxConfig, .iucLatencyBound,
    .localIdPair, .sfnDfnSetup, .sfnDfnRelease]

def steps (included : Part → Bool) : List Part := order.filter included

/-- The reset comes before anything else is configured. -/
theorem reset_first (included : Part → Bool) (h : included .resetConfig = true) :
    (steps included).head? = some .resetConfig := by
  simp [steps, order, List.filter_cons, h]

/-- The mapped QoS flows of a received DRB entry. -/
@[req "REQ-38331-5.8.9.1.3-004" "REQ-38331-5.8.9.1.3-006" "REQ-38331-5.8.9.1.3-007"]
def mappedFlows (flows add release : List Nat) : List Nat :=
  (flows ++ add.filter fun f => !flows.contains f).filter fun f => !release.contains f

theorem released_flows_gone (flows add release : List Nat) :
    ∀ f ∈ mappedFlows flows add release, f ∉ release := by
  intro f hf
  simpa using (List.mem_filter.mp hf).2

/-- What happens to an existing DRB after its flows are updated. -/
inductive DrbDecision where
  | release
  | modify
  | keep
  deriving Repr, DecidableEq

def decideDrb (releaseConditions modificationConditions : Bool) : DrbDecision :=
  if releaseConditions then .release else if modificationConditions then .modify else .keep

/-- The procedure run for the listed entries of bearers, carriers and relay
channels. -/
def entryProcedure (configured : List Nat) (id : Nat) (isRelease : Bool) : Option Part :=
  if isRelease then (if configured.contains id then some .rlcBearerRelease else none)
  else some (if configured.contains id then .rlcBearerModify else .rlcBearerAdd)

def carrierEntry (configured : List Nat) (id : Nat) (isRelease : Bool) : Option Part :=
  if isRelease then (if configured.contains id then some .carrierRelease else none)
  else if configured.contains id then none else some .carrierAdd

def relayChannelEntry (configured : List Nat) (id : Nat) (isRelease : Bool) : Option Part :=
  if isRelease then (if configured.contains id then some .relayChannelRelease else none)
  else some (if configured.contains id then .relayChannelModify else .relayChannelAdd)

/-- A field that sets up or releases a value. -/
inductive SetupRelease where
  | setup (value : Nat)
  | release
  deriving Repr, DecidableEq

/-- The settings of one direction of a PC5-RRC connection, with configurations
as abstract numbers. -/
structure LinkSettings where
  meas : Option Nat := none
  csiRs : Option Nat := none
  csiLatencyBound : Option Nat := none
  iucLatencyBound : Option Nat := none
  drx : Option Nat := none
  localIdPair : Option Nat := none
  sfnDfnOffset : Option Nat := none
  deriving Repr, DecidableEq

/-- The settings carried by a received message. -/
structure ReceivedSettings where
  meas : Option Nat := none
  csiRs : Option Nat := none
  csiLatencyBound : Option Nat := none
  iucLatencyBound : Option Nat := none
  drx : Option Nat := none
  localIdPair : Option Nat := none
  sfnDfnOffset : Option SetupRelease := none

/-- Apply each setting that is present; a DRX configuration only when the UE
accepts it. -/
@[req "REQ-38331-5.8.9.1.3-016" "REQ-38331-5.8.9.1.3-017" "REQ-38331-5.8.9.1.3-022"]
def applySettings (c : LinkSettings) (r : ReceivedSettings) (drxAccepted : Bool) : LinkSettings :=
  { meas := r.meas <|> c.meas,
    csiRs := r.csiRs <|> c.csiRs,
    csiLatencyBound := r.csiLatencyBound <|> c.csiLatencyBound,
    iucLatencyBound := r.iucLatencyBound <|> c.iucLatencyBound,
    drx := appliedDrx c.drx r.drx drxAccepted,
    localIdPair := r.localIdPair <|> c.localIdPair,
    sfnDfnOffset := appliedOffset c.sfnDfnOffset r.sfnDfnOffset }
where
  appliedDrx (old received : Option Nat) (accepted : Bool) : Option Nat :=
    match received with
    | none => old
    | some d => if accepted then some d else none
  appliedOffset (old : Option Nat) : Option SetupRelease → Option Nat
    | none => old
    | some (.setup v) => some v
    | some .release => none

/-- A message without settings changes none. -/
theorem applySettings_empty (c : LinkSettings) (a : Bool) : applySettings c {} a = c := by
  simp [applySettings, applySettings.appliedDrx, applySettings.appliedOffset]

/-- A released SFN-DFN offset is gone, a set up one is in use. -/
@[req "REQ-38331-5.8.9.1.3-027" "REQ-38331-5.8.9.1.3-028"]
theorem sfnDfn_offset_follows (c : LinkSettings) (r : ReceivedSettings) (a : Bool) (v : Nat) :
    (applySettings c { r with sfnDfnOffset := some (.setup v) } a).sfnDfnOffset = some v ∧
      (applySettings c { r with sfnDfnOffset := some .release } a).sfnDfnOffset = none :=
  ⟨rfl, rfl⟩

/-- A received local identity pair is stored. -/
theorem local_ids_configured (c : LinkSettings) (r : ReceivedSettings) (p : Nat) (a : Bool)
    (h : r.localIdPair = some p) : (applySettings c r a).localIdPair = some p := by
  simp [applySettings, h]

/-- The SRAP entity (TS 38.351) of the end-to-end PC5 connection with a peer
L2 U2U Remote UE. -/
structure SrapEntity where
  localIdPair : Option Nat := none
  deriving Repr, DecidableEq

/-- A received `sl-LocalID-PairList` configures the SRAP entity. -/
@[req "REQ-38331-5.8.9.1.3-023"]
def configureSrap (e : SrapEntity) (received : ReceivedSettings) : SrapEntity :=
  { localIdPair := received.localIdPair <|> e.localIdPair }

#guard configureSrap {} { localIdPair := some 3 } = ⟨some 3⟩

/-- A DRX configuration is in use only if received and accepted. -/
@[req "REQ-38331-5.8.9.1.3-021"]
theorem drx_needs_acceptance (c : LinkSettings) (r : ReceivedSettings) (d : Nat)
    (h : r.drx = some d) :
    (applySettings c r true).drx = some d ∧ (applySettings c r false).drx = none := by
  simp [applySettings, applySettings.appliedDrx, h]

/-- The answer to a reconfiguration. -/
inductive Reply where
  | failure
  | complete (drxRejected : Bool)
  deriving Repr, DecidableEq

/-- The peer applies the whole configuration or none of it. -/
@[req "REQ-38331-5.8.9.1.3-024" "REQ-38331-5.8.9.1.3-025" "REQ-38331-5.8.9.1.3-026"]
def receive {κ : Type} (current new : κ) (canComply : Bool) (drxRejected : Bool) : κ × Reply :=
  if canComply then (new, .complete drxRejected) else (current, .failure)

/-- A rejected sidelink DRX configuration is reported and not applied. -/
def completeContents (drxRejected : Bool) : Reply × Bool := (.complete drxRejected, !drxRejected)

/-- One full exchange. -/
def exchange {κ : Type} (s : Initiator κ) (peer new : κ) (canComply : Bool) : Initiator κ × κ :=
  match receive peer new canComply false with
  | (p, .complete _) => (onComplete (send s new), p)
  | (p, .failure) => ((onFailure (send s new) true).1, p)

/-- Two ends that agreed before an exchange agree after it, whether the peer
complies or not. -/
theorem exchange_keeps_agreement {κ : Type} (s : Initiator κ) (peer new : κ) (c : Bool)
    (h : s.current = peer) : (exchange s peer new c).1.current = (exchange s peer new c).2 := by
  cases c <;> simp [exchange, receive, send, onComplete, onFailure, h]

/-- T400 does not run after an answer. -/
theorem t400_stopped {κ : Type} (s : Initiator κ) (peer new : κ) (c : Bool) :
    (exchange s peer new c).1.t400Running = false := by
  cases c <;> simp [exchange, receive, send, onComplete, onFailure, Initiator.t400Running]

end FiveGLean.TS38331.SlRrc
