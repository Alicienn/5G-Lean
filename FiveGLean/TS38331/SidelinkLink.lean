/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Pc5RelayContent
import FiveGLean.TS38331.SidelinkBearer

/-!
# TS 38.331 clauses 5.8.9.2 to 5.8.9.6: the life of a PC5-RRC connection

Capability transfer, sidelink radio link failure, the sidelink
MasterInformationBlock, the release of a connection and the sidelink DRX
assistance information.

Radio link failure and release are modelled as functions from the role of the
UE to the list of actions; the theorems state what every case has in common and
which recoveries exclude each other.
-/

namespace FiveGLean.TS38331.SlLink

open FiveGLean.Spec

/-! ## Sidelink UE capability transfer (5.8.9.2) -/

@[req "REQ-38331-5.8.9.2.2-001"]
def mayEnquire (upperLayersAsk needsCapabilities : Bool) : Bool :=
  upperLayersAsk && needsCapabilities

structure Capabilities where
  /-- Supported band combinations, each a list of bands. -/
  combinations : List (List Nat)

structure Information where
  combinations : List (List Nat)
  appliedFilter : List Nat
  deriving Repr, DecidableEq

structure Enquiry where
  own : Option Capabilities
  filter : List Nat

/-- The enquirer adds its own capabilities only when needed, and asks only for
the bands it is interested in. -/
@[req "REQ-38331-5.8.9.2.3-002" "REQ-38331-5.8.9.2.3-003"]
def enquiry (needed : Bool) (own : Capabilities) (bandsOfInterest : List Nat) : Enquiry :=
  ⟨if needed then some own else none, bandsOfInterest⟩

/-- The candidate combinations use only requested bands. Those with the first
band of the filter come first, then those with the second one, and so on. -/
def candidates (all : List (List Nat)) (filter : List Nat) : List (List Nat) :=
  (filter.flatMap fun band => all.filter fun c => c.contains band && c.all filter.contains).eraseDups

/-- The answer: as many candidates as fit, from the first one, and the filter
that was applied. -/
@[req "REQ-38331-5.8.9.2.4-002" "REQ-38331-5.8.9.2.4-004" "REQ-38331-5.8.9.2.4-005"]
def information (own : Capabilities) (filter : List Nat) (room : Nat) : Information :=
  ⟨(candidates own.combinations filter).take room, filter⟩

/-- No reported combination uses a band that was not asked for. -/
theorem reported_within_filter (own : Capabilities) (filter : List Nat) (room : Nat) :
    ∀ c ∈ (information own filter room).combinations, ∀ b ∈ c, b ∈ filter := by
  intro c hc b hb
  have k := List.mem_eraseDups.mp (List.mem_of_mem_take hc)
  obtain ⟨_, _, k⟩ := List.mem_flatMap.mp k
  have := (List.mem_filter.mp k).2
  simp only [Bool.and_eq_true] at this
  simpa using List.all_eq_true.mp this.2 b hb

/-! ## Sidelink radio link failure (5.8.9.3) -/

inductive RlfCause where
  | rlcMaxRetransmissions
  | t400Expiry
  | harqRlf
  | integrityCheckFailure
  | consistentLbtFailure
  deriving Repr, DecidableEq

inductive Action where
  | releaseDrbs
  | releaseSrbs
  | releaseRelayChannels
  | discardConfiguration
  | resetMac
  | releaseConnection
  | indicateUpperLayers
  | indirectPathFailure
  | reestablishment
  | sidelinkUeInformation
  | remoteUeInformation
  | endToEndFailureAsRelay
  | endToEndFailureAsRemote
  | notifyRemoteUe
  deriving Repr, DecidableEq

/-- The UE's situation when the link to a destination fails or is released. -/
structure Role where
  connected : Bool
  /-- L2 U2N Remote UE served by this destination. -/
  u2nRemoteOfDestination : Bool := false
  multiPath : Bool := false
  /-- MCG or indirect path transmission is suspended. -/
  pathSuspended : Bool := false
  /-- L2 intermediate U2N Relay UE and the destination is a child. -/
  parentOfDestination : Bool := false
  u2uRelay : Bool := false
  u2uRemote : Bool := false
  /-- L2 U2U end-to-end connection, whose MAC is shared. -/
  endToEnd : Bool := false
  t301Running : Bool := false
  deriving Repr

/-- The local release of everything of a destination. -/
private def localRelease (r : Role) : List Action :=
  [.releaseDrbs, .releaseSrbs, .releaseRelayChannels, .discardConfiguration]
    ++ (if r.endToEnd then [] else [.resetMac])
    ++ [.releaseConnection]

/-- What a connected UE does to recover, or to tell the network. -/
private def connectedRecovery (r : Role) : List Action :=
  if r.u2nRemoteOfDestination then
    if r.multiPath && !r.pathSuspended then [.indirectPathFailure] else [.reestablishment]
  else [.sidelinkUeInformation]

@[req "REQ-38331-5.8.9.3-006"]
def releaseOnFailure (r : Role) : List Action := localRelease r ++ [.indicateUpperLayers]

/-- What the UE holds of a destination. -/
structure Destination where
  bearers : SlBearer.Bearers
  link : SlBearer.Link
  relayChannels : List Pc5Relay.Channel := []

/-- Release of the DRBs (5.8.9.1a.1), the PC5-RRC SRB (5.8.9.1a.3) and the PC5
Relay RLC channels (5.8.9.7.1) of a destination. -/
def releaseBearers (destination : Nat) (releaseRequested radioLinkFailure : Bool)
    (s : Destination) : Destination :=
  { bearers := SlBearer.releaseDestination s.bearers destination,
    link := SlBearer.releasePc5RrcOnTrigger releaseRequested radioLinkFailure s.link,
    relayChannels :=
      (Pc5Relay.releaseChannels s.relayChannels (s.relayChannels.map (·.id))).remaining }

/-- A radio link failure of the destination, whatever its cause, releases its
bearers and relay channels. -/
@[req "REQ-38331-5.8.9.3-003" "REQ-38331-5.8.9.3-004" "REQ-38331-5.8.9.3-005"]
def releaseOnRadioLinkFailure (destination : Nat) (detected : Option RlfCause)
    (s : Destination) : Destination :=
  match detected with
  | none => s
  | some _ => releaseBearers destination false true s

/-- So does a release of the connection requested by upper layers. -/
@[req "REQ-38331-5.8.9.5-004" "REQ-38331-5.8.9.5-005" "REQ-38331-5.8.9.5-006"]
def releaseOnUpperLayerRequest (destination : Nat) (requested : Bool) (s : Destination) :
    Destination :=
  if requested then releaseBearers destination true false s else s

/-- An end-to-end PC5 connection and the per-hop PC5 link it goes over. -/
structure E2eConnection where
  endToEndDestination : Nat
  perHopDestination : Nat
  deriving Repr, DecidableEq

/-- The end-to-end connections that fail when the per-hop link with a
destination fails or is released, for a UE acting as L2 U2U Relay UE or Remote
UE towards it. -/
@[req "REQ-38331-5.8.9.3-014" "REQ-38331-5.8.9.3-017" "REQ-38331-5.8.9.5-011"
  "REQ-38331-5.8.9.5-013"]
def endToEndFailedByLinkLoss (r : Role) (perHopDestination : Nat)
    (connections : List E2eConnection) : List E2eConnection :=
  if r.u2uRelay || r.u2uRemote then
    connections.filter (·.perHopDestination == perHopDestination)
  else []

def recoverAfterFailure (r : Role) : List Action :=
  if r.connected then connectedRecovery r
  else if r.parentOfDestination then [.remoteUeInformation] else []

/-- The U2U roles add the end-to-end consequences. -/
def u2uConsequences (r : Role) : List Action :=
  (if r.u2uRelay then [.notifyRemoteUe, .endToEndFailureAsRelay] else [])
    ++ (if r.u2uRemote then [.endToEndFailureAsRemote] else [])

@[req "REQ-38331-5.8.9.3-007" "REQ-38331-5.8.9.3-008" "REQ-38331-5.8.9.3-009"]
def onRadioLinkFailure (r : Role) : List Action :=
  releaseOnFailure r ++ recoverAfterFailure r ++ u2uConsequences r

/-- Whatever the cause and role, the destination's bearers and connection
are released. -/
theorem failure_releases (r : Role) :
    .releaseDrbs ∈ onRadioLinkFailure r ∧ .releaseSrbs ∈ onRadioLinkFailure r ∧
      .releaseConnection ∈ onRadioLinkFailure r := by
  simp [onRadioLinkFailure, releaseOnFailure, localRelease]

/-- A UE never both reports an indirect path failure and re-establishes. -/
theorem one_recovery (r : Role) :
    ¬(.indirectPathFailure ∈ onRadioLinkFailure r ∧
      .reestablishment ∈ onRadioLinkFailure r) := by
  obtain ⟨c, rem, mp, sus, par, rel, rm, e2e, t⟩ := r
  cases c <;> cases rem <;> cases mp <;> cases sus <;> cases par <;> cases rel <;> cases rm <;>
    cases e2e <;> cases t <;> decide

/-- Outside RRC_CONNECTED nothing is sent to the network. -/
theorem idle_stays_silent (r : Role) (h : r.connected = false) :
    .reestablishment ∉ onRadioLinkFailure r ∧ .indirectPathFailure ∉ onRadioLinkFailure r ∧
      .sidelinkUeInformation ∉ onRadioLinkFailure r := by
  obtain ⟨c, rem, mp, sus, par, rel, rm, e2e, t⟩ := r
  subst h
  cases rem <;> cases mp <;> cases sus <;> cases par <;> cases rel <;> cases rm <;> cases e2e <;>
    cases t <;> decide

/-! ## End-to-end connection failure (5.8.9.3a, 5.8.9.3b) -/

inductive E2eCause where
  | perHopFailure
  | perHopRelease
  | t400Expiry
  | integrityCheckFailure
  | notification
  deriving Repr, DecidableEq

inductive E2eAction where
  | releaseDrbs
  | releaseSrbs
  | discardConfiguration
  | releaseConnection
  | indicateUpperLayers
  | sendRemoteUeInformation
  | deriveRelayChannels
  | sidelinkUeInformation
  deriving Repr, DecidableEq

/-- The L2 U2U Remote UE. The relay is told only when the failure was seen by
this UE itself on the end-to-end SRBs. -/
@[req "REQ-38331-5.8.9.3-022"]
def remoteUeE2eFailure (cause : E2eCause) : List E2eAction :=
  [.releaseDrbs, .releaseSrbs, .discardConfiguration, .releaseConnection, .indicateUpperLayers]
    ++ if cause = .t400Expiry ∨ cause = .integrityCheckFailure then [.sendRemoteUeInformation]
       else []

/-- Whatever the cause, the end-to-end connection is released and upper layers
are told. -/
@[req "REQ-38331-5.8.9.3-023" "REQ-38331-5.8.9.3-024"]
theorem e2e_failure_releases (c : E2eCause) :
    .releaseConnection ∈ remoteUeE2eFailure c ∧ .indicateUpperLayers ∈ remoteUeE2eFailure c := by
  simp [remoteUeE2eFailure]

/-- The end-to-end bearers of one end-to-end connection of a L2 U2U Remote UE:
its DRBs (5.8.9.1a.1), if any, and its SRBs (5.8.9.1a.3). -/
def releaseEndToEndBearers (destination : Nat) (s : SlBearer.Bearers) :
    SlBearer.Bearers × List SlBearer.E2eStep :=
  (SlBearer.releaseDestination s destination, SlBearer.e2eRelease true)

@[req "REQ-38331-5.8.9.3-020" "REQ-38331-5.8.9.3-021"]
def releaseOnEndToEndFailure (destination : Nat) (detected : Option E2eCause)
    (s : SlBearer.Bearers) : SlBearer.Bearers × List SlBearer.E2eStep :=
  match detected with
  | none => (s, [])
  | some _ => releaseEndToEndBearers destination s

@[req "REQ-38331-5.8.9.5-017" "REQ-38331-5.8.9.5-018"]
def releaseOnEndToEndReleaseRequest (destination : Nat) (requestedByUpperLayers : Bool)
    (s : SlBearer.Bearers) : SlBearer.Bearers × List SlBearer.E2eStep :=
  if requestedByUpperLayers then releaseEndToEndBearers destination s else (s, [])

/-- A per-hop link no longer needed for relaying but not released. -/
def spareLink (connected : Bool) : List E2eAction :=
  if connected then [] else [.deriveRelayChannels]

@[req "REQ-38331-5.8.9.3-028"]
def relayUeE2eFailure (otherLinkAvailable connected : Bool) : List E2eAction :=
  .discardConfiguration ::
    if otherLinkAvailable then
      (if connected then [.sidelinkUeInformation] else [.deriveRelayChannels])
    else []

theorem remote_informs_only_own_detection (c : E2eCause) :
    .sendRemoteUeInformation ∈ remoteUeE2eFailure c ↔
      c = .t400Expiry ∨ c = .integrityCheckFailure := by
  cases c <;> decide

/-! ## The sidelink MasterInformationBlock (5.8.9.4) -/

/-- Where the UE stands for synchronisation on the sidelink frequency. -/
inductive SyncState where
  | inCoverage
  /-- Out of coverage, the frequency is in the dedicated or SIB12 list. -/
  | listedFrequency
  /-- Out of coverage, synchronised to GNSS with the preconfigured resources. -/
  | gnss
  | syncRefUe
  | alone
  deriving Repr, DecidableEq

/-- What decides the synchronisation state of the UE on the frequency. -/
structure SyncSituation where
  inCoverage : Bool
  listedFrequency : Bool
  gnssSelected : Bool
  /-- `sl-SSB-TimeAllocation3` is configured for the frequency in
  `SidelinkPreconfigNR`. -/
  ssbTimeAllocation3Configured : Bool
  syncRefSelected : Bool

def syncState (s : SyncSituation) : SyncState :=
  if s.inCoverage then .inCoverage
  else if s.listedFrequency then .listedFrequency
  else if s.gnssSelected && !s.ssbTimeAllocation3Configured then .gnss
  else if s.syncRefSelected then .syncRefUe
  else .alone

structure Mib (α : Type) where
  inCoverage : Bool
  tddConfig : α
  reservedBits : α

/-- The sources of the values. -/
structure MibSources (α : Type) where
  /-- From `tdd-UL-DL-ConfigurationCommon` of SIB1, when included. -/
  fromSib1 : Option α
  /-- The value of TS 38.213 used without it. -/
  defaultTdd : α
  /-- `syncInfoReserved` of SIB12, when included. -/
  reservedFromSib12 : Option α
  zeros : α
  preconfigured : α
  /-- The fields of the SyncRef UE's own MIB. -/
  refTdd : α
  refReserved : α

/-- The `inCoverage` bit of the block. -/
@[req "REQ-38331-5.8.9.4.3-002" "REQ-38331-5.8.9.4.3-007" "REQ-38331-5.8.9.4.3-013"]
def inCoverageBit : SyncState → Bool
  | .inCoverage | .listedFrequency | .gnss => true
  | .syncRefUe | .alone => false

@[req "REQ-38331-5.8.9.4.3-003" "REQ-38331-5.8.9.4.3-004" "REQ-38331-5.8.9.4.3-009"]
def tddConfig {α : Type} (s : SyncState) (v : MibSources α) : α :=
  match s with
  | .inCoverage => v.fromSib1.getD v.defaultTdd
  | .listedFrequency | .gnss | .alone => v.preconfigured
  | .syncRefUe => v.refTdd

@[req "REQ-38331-5.8.9.4.3-005" "REQ-38331-5.8.9.4.3-006" "REQ-38331-5.8.9.4.3-008"]
def reservedBits {α : Type} (s : SyncState) (v : MibSources α) : α :=
  match s with
  | .inCoverage => v.reservedFromSib12.getD v.zeros
  | .listedFrequency | .gnss | .alone => v.preconfigured
  | .syncRefUe => v.refReserved

@[req "REQ-38331-5.8.9.4.3-014" "REQ-38331-5.8.9.4.3-015"]
def mib {α : Type} (s : SyncState) (v : MibSources α) : Mib α :=
  ⟨inCoverageBit s, tddConfig s v, reservedBits s v⟩

/-- Out of coverage, on an unlisted frequency, a UE synchronised to GNSS claims
coverage and sends the preconfigured values when `sl-SSB-TimeAllocation3` is
not configured. -/
@[req "REQ-38331-5.8.9.4.3-010" "REQ-38331-5.8.9.4.3-011" "REQ-38331-5.8.9.4.3-012"]
theorem gnss_without_time_allocation3 {α : Type} (s : SyncSituation) (v : MibSources α)
    (hc : s.inCoverage = false) (hl : s.listedFrequency = false) (hg : s.gnssSelected = true)
    (ht : s.ssbTimeAllocation3Configured = false) :
    (mib (syncState s) v).inCoverage = true ∧ (mib (syncState s) v).reservedBits = v.preconfigured
      ∧ (mib (syncState s) v).tddConfig = v.preconfigured := by
  simp [syncState, hc, hl, hg, ht, mib, inCoverageBit, tddConfig, reservedBits]

/-- Without coverage and without a reference, the preconfigured values are
sent. -/
@[req "REQ-38331-5.8.9.4.3-016" "REQ-38331-5.8.9.4.3-017"]
theorem alone_uses_preconfiguration {α : Type} (v : MibSources α) :
    (mib .alone v).reservedBits = v.preconfigured ∧ (mib .alone v).tddConfig = v.preconfigured :=
  ⟨rfl, rfl⟩

/-- The block with the frame and slot numbers of the slot that carries the
SLSS. -/
@[req "REQ-38331-5.8.9.4.3-018"]
def transmitted {α : Type} (s : SyncState) (v : MibSources α) (slotsPerFrame slot : Nat) :
    Mib α × Nat × Nat :=
  (mib s v, slot / slotsPerFrame % 1024, slot % slotsPerFrame)

theorem transmitted_in_range {α : Type} (s : SyncState) (v : MibSources α) (n slot : Nat)
    (h : 0 < n) : (transmitted s v n slot).2.1 < 1024 ∧ (transmitted s v n slot).2.2 < n :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ h⟩

/-- A UE that relies on a SyncRef UE passes its configuration on unchanged and
does not claim coverage. -/
theorem relayed_sync (α : Type) (v : MibSources α) :
    (mib .syncRefUe v).inCoverage = false ∧ (mib .syncRefUe v).tddConfig = v.refTdd ∧
      (mib .syncRefUe v).reservedBits = v.refReserved := by
  simp [mib, inCoverageBit, tddConfig, reservedBits]

/-- A UE with a SyncRef UE keeps a valid copy of its block and applies it. -/
def applyReceived {α : Type} (_stored : Option (Mib α)) (received : Mib α) : Option (Mib α) :=
  some received

/-! ## Release of a PC5-RRC connection (5.8.9.5) -/

inductive ReleaseRequest where
  | upperLayers
  /-- Not a reason to release. -/
  | powerSaving
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.5-001"]
def initiatesRelease : ReleaseRequest → Bool
  | .upperLayers => true
  | .powerSaving => false

@[req "REQ-38331-5.8.9.5-003"]
def releaseLocally (r : Role) : List Action := localRelease r

/-- The relay channels and the connection go; the MAC is reset unless it is
shared with an end-to-end connection. -/
@[req "REQ-38331-5.8.9.5-007" "REQ-38331-5.8.9.5-008"]
theorem local_release_complete (r : Role) :
    .releaseRelayChannels ∈ releaseLocally r ∧ .releaseConnection ∈ releaseLocally r ∧
      (.resetMac ∈ releaseLocally r ↔ r.endToEnd = false) := by
  cases h : r.endToEnd <;> simp [releaseLocally, localRelease, h]

/-- A multi-path remote UE reports the loss of the indirect path, or
re-establishes when the direct path is suspended. -/
def multiPathAfterRelease (r : Role) : List Action :=
  if r.u2nRemoteOfDestination && r.multiPath then
    if !r.pathSuspended then [.indirectPathFailure]
    else if !r.t301Running then [.reestablishment] else []
  else []

def onRelease (r : Role) : List Action :=
  releaseLocally r ++ multiPathAfterRelease r ++ u2uConsequences r

def endToEndReleaseRemote : List E2eAction :=
  [.releaseDrbs, .releaseSrbs, .discardConfiguration]

@[req "REQ-38331-5.8.9.5-019" "REQ-38331-5.8.9.5-020"]
def endToEndRelease : List E2eAction :=
  endToEndReleaseRemote ++ [.releaseConnection, .sendRemoteUeInformation]

/-- A U2U Relay UE tells the peer and takes the relay-side actions. -/
theorem relay_release_notifies (r : Role) (h : r.u2uRelay = true) :
    .notifyRemoteUe ∈ onRelease r ∧ .endToEndFailureAsRelay ∈ onRelease r := by
  simp [onRelease, u2uConsequences, h]

/-- A release asked by upper layers tells them nothing back. -/
theorem release_does_not_indicate (r : Role) : .indicateUpperLayers ∉ onRelease r := by
  obtain ⟨c, rem, mp, sus, par, rel, rm, e2e, t⟩ := r
  cases c <;> cases rem <;> cases mp <;> cases sus <;> cases par <;> cases rel <;> cases rm <;>
    cases e2e <;> cases t <;> decide

/-! ## Sidelink DRX assistance information (5.8.9.6) -/

/-- Only a unicast pair that both support sidelink DRX exchange the
assistance information. -/
@[req "REQ-38331-5.8.9.6.2-001"]
def maySendAssistance (unicast rxCapable txCapable interested sentBefore changed : Bool) :
    Bool :=
  unicast && rxCapable && txCapable && interested && (!sentBefore || changed)

/-- A connected UE in mode 1 may report it to the network. -/
def mayReportAssistance (connected mode1 : Bool) : Bool := connected && mode1

/-- In mode 2, or outside `RRC_CONNECTED`, the UE may itself determine the DRX
configuration of its peer. -/
def mayDeterminePeerDrx (connected mode2 : Bool) : Bool := !connected || mode2

/-! ## Examples -/

#guard candidates [[1, 2], [3], [2]] [1, 2] = [[1, 2], [2]]
#guard candidates [[2], [1]] [1, 2] = [[1], [2]]
#guard (onRadioLinkFailure { connected := true, u2nRemoteOfDestination := true }).contains
  .reestablishment
#guard (onRadioLinkFailure
  { connected := true, u2nRemoteOfDestination := true, multiPath := true }).contains
  .indirectPathFailure
#guard !initiatesRelease .powerSaving

end FiveGLean.TS38331.SlLink
