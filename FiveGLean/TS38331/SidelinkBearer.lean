/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.9.1a: sidelink bearers and carriers

Sidelink DRBs with their SDAP, PDCP, RLC and logical channel, the sidelink
SRBs of a PC5-RRC connection, additional RLC bearers and sidelink carriers
(the converted text files these clauses under 5.8.9.1.10).

The central rule is *when* a change takes effect: at once for groupcast and
broadcast, and for a unicast change asked by the peer; only after
`RRCReconfigurationCompleteSidelink` for a unicast change that comes from the
UE's own configuration.
-/

namespace FiveGLean.TS38331.SlBearer

open FiveGLean.Spec

/-! ## When a change applies -/

inductive Cast where
  | unicast
  | groupcast
  | broadcast
  deriving Repr, DecidableEq

/-- Where a change comes from. -/
inductive Origin where
  /-- A received `RRCReconfigurationSidelink`. -/
  | peer
  /-- `sl-ConfigDedicatedNR`, SIB12, preconfiguration or upper layers. -/
  | own
  deriving Repr, DecidableEq

/-- Whether the UE performs a release, addition or modification now. -/
def appliesNow (cast : Cast) (origin : Origin) (completeReceived : Bool) : Bool :=
  match cast with
  | .unicast => origin == .peer || completeReceived
  | _ => true

/-- A unicast change of the UE's own waits for the peer. -/
theorem own_unicast_waits (c : Bool) (h : appliesNow .unicast .own c = true) : c = true := by
  simpa [appliesNow] using h

/-! ## Sidelink DRBs -/

/-- The configurations of the entities of a DRB, as abstract numbers. -/
structure DrbConfig where
  sdap : Nat := 0
  pdcp : Nat := 0
  rlc : Nat := 0
  logicalChannel : Nat := 0
  deriving Repr, DecidableEq

structure SlDrb where
  index : Nat
  destination : Nat
  cast : Cast
  /-- A direct link, not an end-to-end DRB through a L2 U2U Relay. -/
  perHop : Bool := true
  config : DrbConfig := {}
  deriving Repr, DecidableEq

/-- The DRBs and the SDAP entities, one per destination and cast type. -/
structure Bearers where
  drbs : List SlDrb := []
  sdap : List (Nat × Cast) := []
  deriving Repr

def SlDrb.key (d : SlDrb) : Nat × Cast := (d.destination, d.cast)

/-- Every DRB has its SDAP entity and no SDAP entity is left without a DRB. -/
structure Bearers.Wf (s : Bearers) : Prop where
  served : ∀ d ∈ s.drbs, d.key ∈ s.sdap
  used : ∀ k ∈ s.sdap, ∃ d ∈ s.drbs, d.key = k

theorem wf_empty : ({} : Bearers).Wf := ⟨by simp, by simp⟩

/-- Entities released with a DRB. -/
inductive Entity where
  | pdcp
  | sdapIndication
  | unusedSdap
  | rlcAndLogicalChannel
  | ueInformation
  /-- The sidelink UE information transfer procedure (5.8.9.11.2). -/
  | ueInformationTransfer
  deriving Repr, DecidableEq

def releaseSteps (sdapConfigured : Bool) : List Entity :=
  .pdcp :: (if sdapConfigured then [.sdapIndication] else []) ++ [.unusedSdap]

/-- A per-hop unicast DRB also loses its RLC entity and logical channel. -/
def perHopReleaseSteps (d : SlDrb) : List Entity :=
  if d.perHop && d.cast == .unicast then [.rlcAndLogicalChannel, .ueInformation] else []

/-- On sidelink radio link failure everything of the destination goes. -/
def releaseDestination (s : Bearers) (destination : Nat) : Bearers :=
  { drbs := s.drbs.filter (·.destination != destination),
    sdap := s.sdap.filter (·.1 != destination) }

/-- Release a DRB, and the SDAP entity that no DRB uses any more. -/
def releaseDrb (s : Bearers) (index : Nat) : Bearers :=
  let drbs := s.drbs.filter (·.index != index)
  { drbs, sdap := s.sdap.filter fun k => drbs.any fun d => d.key == k }

theorem wf_releaseDrb (s : Bearers) (i : Nat) (h : s.Wf) : (releaseDrb s i).Wf := by
  refine ⟨fun d hd => ?_, fun k hk => ?_⟩
  · refine List.mem_filter.mpr ⟨h.served d (List.mem_filter.mp hd).1, ?_⟩
    exact List.any_eq_true.mpr ⟨d, hd, by simp⟩
  · have := (List.mem_filter.mp hk).2
    obtain ⟨d, hd, he⟩ := List.any_eq_true.mp this
    exact ⟨d, hd, by simpa using he⟩

/-- A released DRB is gone. -/
theorem released_drb_gone (s : Bearers) (i : Nat) : ∀ d ∈ (releaseDrb s i).drbs, d.index ≠ i := by
  intro d hd
  simpa using (List.mem_filter.mp hd).2

theorem wf_releaseDestination (s : Bearers) (dest : Nat) (h : s.Wf) :
    (releaseDestination s dest).Wf := by
  refine ⟨fun d hd => ?_, fun k hk => ?_⟩
  · obtain ⟨hd, hne⟩ := List.mem_filter.mp hd
    exact List.mem_filter.mpr ⟨h.served d hd, hne⟩
  · obtain ⟨hk, hne⟩ := List.mem_filter.mp hk
    obtain ⟨d, hd, he⟩ := h.used k hk
    refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, he⟩
    subst he
    exact hne

/-- A detected sidelink radio link failure releases the sidelink DRBs of the
destination it was detected for. -/
@[req "REQ-38331-5.8.9.1.10-013"]
def releaseOnRadioLinkFailure (s : Bearers) (radioLinkFailureDetectedFor : Option Nat) : Bearers :=
  match radioLinkFailureDetectedFor with
  | some destination => releaseDestination s destination
  | none => s

/-- Establish the SDAP entity if the destination has none for this cast type,
and the DRB. -/
def addDrb (s : Bearers) (d : SlDrb) : Bearers :=
  { drbs := d :: s.drbs, sdap := if s.sdap.contains d.key then s.sdap else d.key :: s.sdap }

theorem wf_addDrb (s : Bearers) (d : SlDrb) (h : s.Wf) : (addDrb s d).Wf := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · unfold addDrb
    dsimp only
    split
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa using ‹s.sdap.contains x.key = true›
      · exact h.served x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.served x hx)
  · unfold addDrb at hk
    dsimp only at hk
    have old : k ∈ s.sdap → ∃ x ∈ (addDrb s d).drbs, x.key = k := by
      intro hk
      obtain ⟨x, hx, he⟩ := h.used k hk
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
    split at hk
    · exact old hk
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨d, List.mem_cons_self, rfl⟩
      · exact old hk

/-- Which message's `sl-MAC-LogicalChannelConfig` configures the logical
channel. -/
inductive LcSource where
  | peerReconfiguration
  | ownAfterComplete
  | ownForGroupOrBroadcast
  deriving Repr, DecidableEq

def logicalChannelSource (cast : Cast) (origin : Origin) : LcSource :=
  match cast, origin with
  | .unicast, .peer => .peerReconfiguration
  | .unicast, .own => .ownAfterComplete
  | _, _ => .ownForGroupOrBroadcast

/-- An end-to-end DRB released, added or modified by a L2 U2U Remote UE is
reported to the relay. -/
def reportsEndToEnd (d : SlDrb) (u2uRemote : Bool) : List Entity :=
  if !d.perHop && u2uRemote then [.ueInformationTransfer] else []

/-- The configurations included in a modification. -/
structure DrbUpdate where
  sdap : Option Nat := none
  pdcp : Option Nat := none
  rlc : Option Nat := none
  logicalChannel : Option Nat := none

/-- Reconfigure the entities whose configuration is included. -/
def DrbConfig.reconfigure (c : DrbConfig) (u : DrbUpdate) : DrbConfig :=
  { sdap := u.sdap.getD c.sdap, pdcp := u.pdcp.getD c.pdcp, rlc := u.rlc.getD c.rlc,
    logicalChannel := u.logicalChannel.getD c.logicalChannel }

def modifyDrb (s : Bearers) (index : Nat) (u : DrbUpdate) : Bearers :=
  { s with drbs := s.drbs.map fun d =>
      if d.index = index then { d with config := d.config.reconfigure u } else d }

theorem wf_modifyDrb (s : Bearers) (i : Nat) (u : DrbUpdate) (h : s.Wf) :
    (modifyDrb s i u).Wf := by
  have key : ∀ d : SlDrb,
      (if d.index = i then { d with config := d.config.reconfigure u } else d).key = d.key := by
    intro d
    split <;> rfl
  constructor
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    rw [key]
    exact h.served e he
  · intro k hk
    obtain ⟨d, hd, hk'⟩ := h.used k hk
    exact ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, (key d).trans hk'⟩

/-- An empty modification changes nothing. -/
theorem reconfigure_nothing (c : DrbConfig) : c.reconfigure {} = c := rfl

/-! ## Sidelink SRBs of a destination -/

/-- The sidelink SRBs: PC5-S, PC5-RRC and discovery. -/
inductive Srb where
  | pc5Signalling
  | pc5Rrc
  | discovery
  deriving Repr, DecidableEq

structure Link where
  srbs : List Srb := []
  connected : Bool := false
  deriving Repr, DecidableEq

private def establish (l : Link) (s : Srb) : Link :=
  if l.srbs.contains s then l else { l with srbs := s :: l.srbs }

def establishSignallingSrb (l : Link) : Link := establish l .pc5Signalling

/-- Before the first `RRCReconfigurationCompleteSidelink` confirms the
carriers, the allowed carrier is the one of the frequency in use. -/
def initialAllowedCarrier (inCoverage : Bool) (fromSib12 preconfigured : Nat) : Nat :=
  if inCoverage then fromSib12 else preconfigured

def establishDiscoverySrb (l : Link) : Link := establish l .discovery

def establishPc5Rrc (l : Link) : Link := { establish l .pc5Rrc with connected := true }

def releasePc5Rrc (l : Link) : Link :=
  { srbs := l.srbs.filter (· != .pc5Rrc), connected := false }

/-- A release requested by upper layers or the AS layer, or a sidelink radio link
failure detected for the destination, releases the PC5-RRC connection. -/
@[req "REQ-38331-5.8.9.1.10-032" "REQ-38331-5.8.9.1.10-033"]
def releasePc5RrcOnTrigger (releaseRequestedByUpperOrAsLayer radioLinkFailureDetected : Bool)
    (l : Link) : Link :=
  if releaseRequestedByUpperOrAsLayer || radioLinkFailureDetected then releasePc5Rrc l else l

#guard releasePc5RrcOnTrigger false false ⟨[.pc5Rrc], true⟩ = ⟨[.pc5Rrc], true⟩
#guard releasePc5RrcOnTrigger false true ⟨[.pc5Rrc, .discovery], true⟩ = ⟨[.discovery], false⟩

@[req "REQ-38331-5.8.9.1.10-034"]
def terminateSignalling (l : Link) : Link :=
  { l with srbs := l.srbs.filter (· != .pc5Signalling) }

@[req "REQ-38331-5.8.9.1.10-035"]
def terminateDiscovery (l : Link) : Link := { l with srbs := l.srbs.filter (· != .discovery) }

/-- Each request of upper layers establishes the SRB it is about, if it is not
there yet; an indicated PC5-RRC connection establishment also makes the
connection established. -/
@[req "REQ-38331-5.8.9.1.10-039" "REQ-38331-5.8.9.1.10-042" "REQ-38331-5.8.9.1.10-043"
  "REQ-38331-5.8.9.1.10-044"]
def onUpperLayerRequest
    (pc5SignallingTransmissionRequested discoveryTransmissionRequested
      pc5RrcEstablishmentIndicated : Bool) (l : Link) : Link :=
  let l := if pc5SignallingTransmissionRequested then establishSignallingSrb l else l
  let l := if discoveryTransmissionRequested then establishDiscoverySrb l else l
  if pc5RrcEstablishmentIndicated then establishPc5Rrc l else l

#guard onUpperLayerRequest false false false {} = {}
#guard onUpperLayerRequest true false true {} = ⟨[.pc5Rrc, .pc5Signalling], true⟩

/-- After the release, neither the SRB nor the connection is there. -/
theorem released_pc5_rrc (l : Link) :
    Srb.pc5Rrc ∉ (releasePc5Rrc l).srbs ∧ (releasePc5Rrc l).connected = false := by
  simp [releasePc5Rrc]

theorem established_pc5_rrc (l : Link) :
    Srb.pc5Rrc ∈ (establishPc5Rrc l).srbs ∧ (establishPc5Rrc l).connected = true := by
  unfold establishPc5Rrc establish
  split <;> simp_all

/-- End-to-end SRBs of a L2 U2U connection. -/
inductive E2eStep where
  | releasePdcp
  | dissociateFromRlcChannel
  | useSlU2uRlc
  | associateWithRlcChannel
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.1.10-036"]
def e2eRelease (remoteUe : Bool) : List E2eStep :=
  (if remoteUe then [.releasePdcp] else []) ++ [.dissociateFromRlcChannel]

@[req "REQ-38331-5.8.9.1.10-047"]
def e2eEstablish (remoteUe : Bool) : List E2eStep :=
  if remoteUe then [.useSlU2uRlc, .associateWithRlcChannel] else []

/-! ## Additional sidelink RLC bearers (5.8.9.1a.5, 5.8.9.1a.6) -/

/-- Release the listed bearers that are configured. -/
def releaseRlcBearers (configured toRelease : List Nat) : List Nat :=
  configured.filter fun i => !toRelease.contains i

/-- Which list names the bearers: the received message for a peer change, the
transmitted one after the complete message for an own change. -/
def releaseListUsed (origin : Origin) (received transmitted : List Nat) : List Nat :=
  match origin with
  | .peer => received
  | .own => transmitted

theorem releaseRlcBearers_gone (c r : List Nat) : ∀ i ∈ releaseRlcBearers c r, i ∉ r := by
  intro i hi
  simpa using (List.mem_filter.mp hi).2

def addRlcBearer (configured : List Nat) (i : Nat) : List Nat := i :: configured

def rlcLogicalChannelSource := logicalChannelSource

/-- The UE's own split of carriers between the two RLC bearers of a duplicated
bearer. -/
def splitCarriers (carriers : List Nat) (toFirst : Nat → Bool) : List Nat × List Nat :=
  (carriers.filter toFirst, carriers.filter fun c => !toFirst c)

/-- The two RLC bearers never share a carrier that the UE chose. -/
theorem split_disjoint (carriers : List Nat) (toFirst : Nat → Bool) :
    ∀ c ∈ (splitCarriers carriers toFirst).1, c ∉ (splitCarriers carriers toFirst).2 := by
  intro c h k
  simp only [splitCarriers, List.mem_filter] at h k
  simp [h.2] at k

/-- DRB: the configured carriers when connected; else the UE splits those of
its QoS flows, and the carrier of `sl-FreqInfoList` is used when a flow is
backwards compatible. -/
@[req "REQ-38331-5.8.9.1.10-058" "REQ-38331-5.8.9.1.10-059"]
def drbDuplicationCarriers (connected : Bool) (configured : List Nat × List Nat)
    (flowCarriers : List Nat) (toFirst : Nat → Bool) (listed : Nat) (backwardsCompatible : Bool) :
    List Nat × List Nat :=
  if connected then configured
  else
    let split :=
      splitCarriers flowCarriers fun c => toFirst c || (backwardsCompatible && c == listed)
    if backwardsCompatible && !flowCarriers.contains listed then (listed :: split.1, split.2)
    else split

/-- SRB: the two configured frequency sets when connected and configured; else
the UE splits the allowed carriers. -/
@[req "REQ-38331-5.8.9.1.10-061" "REQ-38331-5.8.9.1.10-062"]
def srbDuplicationCarriers (connected : Bool) (freqSets : Option (List Nat × List Nat))
    (allowed : List Nat) (toFirst : Nat → Bool) : List Nat × List Nat :=
  match connected, freqSets with
  | true, some sets => sets
  | _, _ => splitCarriers allowed toFirst

/-- Modifying an additional RLC bearer touches its RLC entity and logical
channel only. -/
def modifyRlcBearer (c : DrbConfig) (u : DrbUpdate) : DrbConfig :=
  c.reconfigure { rlc := u.rlc, logicalChannel := u.logicalChannel }

theorem modifyRlcBearer_keeps_upper (c : DrbConfig) (u : DrbUpdate) :
    (modifyRlcBearer c u).sdap = c.sdap ∧ (modifyRlcBearer c u).pdcp = c.pdcp := ⟨rfl, rfl⟩

/-! ## Sidelink carriers (5.8.9.1b) -/

/-- The carriers used for reception and for transmission, and those allowed to
the RLC bearers. -/
structure Carriers where
  rx : List Nat := []
  tx : List Nat := []
  allowed : List Nat := []
  deriving Repr, DecidableEq

/-- A release asked by the peer stops reception. -/
def releaseForReception (c : Carriers) (ids : List Nat) : Carriers :=
  { c with rx := c.rx.filter fun i => !ids.contains i }

/-- A release of our own, after the complete message, stops transmission and
removes the carrier from the allowed ones. -/
def releaseForTransmission (c : Carriers) (ids : List Nat) : Carriers :=
  { c with tx := c.tx.filter (fun i => !ids.contains i),
           allowed := c.allowed.filter (fun i => !ids.contains i) }

def addForReception (c : Carriers) (id : Nat) : Carriers :=
  if c.rx.contains id then c else { c with rx := id :: c.rx }

def addForTransmission (c : Carriers) (id : Nat) : Carriers :=
  if c.tx.contains id then c else { c with tx := id :: c.tx, allowed := id :: c.allowed }

/-- A DRB may use an allowed carrier only if its QoS flows are mapped to it. -/
def allowedForDrb (c : Carriers) (mapped : List Nat) : List Nat := c.allowed.filter mapped.contains

theorem allowedForDrb_mapped (c : Carriers) (mapped : List Nat) :
    ∀ i ∈ allowedForDrb c mapped, i ∈ mapped ∧ i ∈ c.allowed := by
  intro i hi
  have h := List.mem_filter.mp hi
  exact ⟨by simpa using h.2, h.1⟩

/-- A released carrier is no longer allowed to any bearer. -/
theorem released_not_allowed (c : Carriers) (ids : List Nat) :
    ∀ i ∈ (releaseForTransmission c ids).allowed, i ∉ ids := by
  intro i hi
  simpa [releaseForTransmission] using (List.mem_filter.mp hi).2

/-- The allowed carriers stay among the transmission carriers. -/
def Carriers.Sound (c : Carriers) : Prop := ∀ i ∈ c.allowed, i ∈ c.tx

theorem sound_release (c : Carriers) (ids : List Nat) (h : c.Sound) :
    (releaseForTransmission c ids).Sound := by
  intro i hi
  obtain ⟨hi, hk⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨h i hi, hk⟩

theorem sound_add (c : Carriers) (id : Nat) (h : c.Sound) : (addForTransmission c id).Sound := by
  unfold addForTransmission
  split
  · exact h
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h i hi)

/-! ## Examples -/

#guard !appliesNow .unicast .own false
#guard appliesNow .groupcast .own false
#guard (releaseDrb (addDrb (addDrb {} ⟨1, 9, .unicast, true, {}⟩) ⟨2, 9, .unicast, true, {}⟩) 1).sdap
  = [(9, .unicast)]
#guard (releaseDrb (addDrb {} ⟨1, 9, .unicast, true, {}⟩) 1).sdap = []

end FiveGLean.TS38331.SlBearer
