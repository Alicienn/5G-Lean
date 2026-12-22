/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Services

/-!
# TS 23.501: TSN and time synchronization annexes (annexes H.4, I.1, K.2, M.1)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Annex H.4 and K.2.1: PTP capabilities and delay mechanisms -/

inductive PtpInstance where
  | boundaryClock
  | p2pTransparentClock
  | e2eTransparentClock
  | timeAwareSystem
  deriving DecidableEq, Repr

inductive DelayMechanism where
  | requestResponse
  | peerToPeer
  | commonMeanLink
  deriving DecidableEq, Repr

/-- The delay mechanisms each instance type may use (H.4). -/
@[req "REQ-23501-H.4-002" "REQ-23501-H.4-003" "REQ-23501-H.4-004" "REQ-23501-H.4-005"]
def allowedMechanisms : PtpInstance → List DelayMechanism
  | .boundaryClock => [.requestResponse, .peerToPeer, .commonMeanLink]
  | .timeAwareSystem => [.peerToPeer, .commonMeanLink]
  | .p2pTransparentClock => [.peerToPeer]
  | .e2eTransparentClock => []

@[req "REQ-23501-H.4-006" "REQ-23501-H.4-007" "REQ-23501-H.4-008" "REQ-23501-H.4-009"]
theorem transparent_clock_mechanisms :
    allowedMechanisms .p2pTransparentClock = [.peerToPeer] ∧
      allowedMechanisms .e2eTransparentClock = [] := ⟨rfl, rfl⟩

/-- What the TSN AF or TSCTSF reads from PMIC or UMIC, including the 802.1AS
profile for relay instances. -/
@[req "REQ-23501-K.2.1-001" "REQ-23501-K.2.1-002" "REQ-23501-K.2.1-003" "REQ-23501-K.2.1-004"]
structure PtpCapabilities where
  instanceTypes : List PtpInstance
  transports : List String
  delayMechanisms : List DelayMechanism
  grandmaster : Bool
  profiles : List String
  instances : Nat
  relayHasAs : .timeAwareSystem ∈ instanceTypes → "802.1AS" ∈ profiles

@[req "REQ-23501-K.2.1-005" "REQ-23501-K.2.1-006" "REQ-23501-K.2.1-007" "REQ-23501-K.2.1-008"]
theorem relay_profile (c : PtpCapabilities) (h : PtpInstance.timeAwareSystem ∈ c.instanceTypes) :
    "802.1AS" ∈ c.profiles := c.relayHasAs h

@[req "REQ-23501-K.2.1-009" "REQ-23501-H.4-001"]
def supportsInstance (c : PtpCapabilities) (t : PtpInstance) : Bool := c.instanceTypes.contains t

/-! ## Annex K.2.2: configuring PTP instances -/

/-- Which container configures which data sets, per side. -/
inductive PtpTarget where
  | dsttCommon
  | dsttPort
  | nwttCommon
  | nwttPort
  | dsttPortInNwtt
  deriving DecidableEq, Repr

@[req "REQ-23501-K.2.2.1-002" "REQ-23501-K.2.2.1-003" "REQ-23501-K.2.2.1-004"
  "REQ-23501-K.2.2.1-005"]
def container : PtpTarget → String
  | .dsttCommon | .dsttPort | .nwttPort => "PMIC"
  | .nwttCommon | .dsttPortInNwtt => "UMIC"

/-- A PTP instance has one ID in every container, may be given by parameters or a
profile, for relay operation set to 802.1AS; before configuration the DS-TT may
relay the N6 grandmaster; unused instances are deleted. -/
@[req "REQ-23501-K.2.2.1-001" "REQ-23501-K.2.2.1-006" "REQ-23501-K.2.2.1-007"
  "REQ-23501-K.2.2.1-008"]
structure PtpConfig where
  instanceId : Nat
  profile : Option String
  relay : Bool
  grandmasterInNwtt : Bool
  relayUses8021AS : relay = true → profile = some "802.1AS"

@[req "REQ-23501-K.2.2.1-009" "REQ-23501-K.2.2.1-010" "REQ-23501-K.2.2.1-011"]
def relaysByDefault (configured : List Nat) : Bool := configured.isEmpty

/-- NW-TT detects Announce and Sync timeouts per configured port; port states by
BMCA or local configuration. -/
@[req "REQ-23501-K.2.2.2-001" "REQ-23501-K.2.2.2-002" "REQ-23501-K.2.2.3-001"]
def syncTimedOut (now last timeout : Nat) : Bool := last + timeout < now

@[req "REQ-23501-K.2.2.3-002" "REQ-23501-K.2.2.3-003"]
inductive PortStateMethod where
  | bmca
  | localConfig
  deriving DecidableEq, Repr

/-- Who generates Sync, Follow_Up and Announce on the Leader ports of DS-TT: the
NW-TT on its behalf (option a) or the DS-TT itself (option b). -/
inductive Grandmaster where
  | nwttOnBehalf
  | dstt
  deriving DecidableEq, Repr

structure GrandmasterElements where
  onBehalfEnabled : Bool
  grandmasterEnabled : Bool
  candidateEnabled : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-K.2.2.4-001" "REQ-23501-K.2.2.4-002" "REQ-23501-K.2.2.4-003"
  "REQ-23501-K.2.2.4-004"]
def elementsFor : Grandmaster → GrandmasterElements
  | .nwttOnBehalf => ⟨true, false, true⟩
  | .dstt => ⟨false, true, true⟩

@[req "REQ-23501-K.2.2.4-006" "REQ-23501-K.2.2.4-007" "REQ-23501-K.2.2.4-008"
  "REQ-23501-K.2.2.4-005"]
theorem exactly_one_generator (g : Grandmaster) :
    ((elementsFor g).onBehalfEnabled != (elementsFor g).grandmasterEnabled) = true := by
  cases g <;> rfl

/-- With option b all ports of an instance announce the same grandmaster values. -/
@[req "REQ-23501-K.2.2.4-009"]
def consistentAnnounce (values : List (Nat × Nat × Nat)) : Bool := values.all (some · == values.head?)

/-- Supported transports are read per DS-TT and NW-TT and each instance uses one
of Ethernet, UDP/IPv4 or UDP/IPv6. -/
@[req "REQ-23501-K.2.2.6-001" "REQ-23501-K.2.2.6-002" "REQ-23501-K.2.2.6-003"
  "REQ-23501-K.2.2.6-004"]
inductive PtpTransport where
  | ethernet
  | udpIpv4
  | udpIpv6
  deriving DecidableEq, Repr

@[req "REQ-23501-K.2.2.6-005" "REQ-23501-K.2.2.6-006" "REQ-23501-K.2.2.6-009"
  "REQ-23501-K.2.2.6-010"]
def configureTransport (supported : List PtpTransport) (wanted : PtpTransport) :
    Option PtpTransport :=
  if wanted ∈ supported then some wanted else none

/-- Ethernet PTP uses the PTP Ethertype and multicast MAC address. -/
@[req "REQ-23501-K.2.2.6-007" "REQ-23501-K.2.2.6-008"]
def ptpEthertype : Nat := 0x88F7

/-! ## Annex I.1: burst arrival from a gate control list -/

/-- Burst arrival time: base time plus the closed intervals before the first open
one. -/
@[req "REQ-23501-I.1-001" "REQ-23501-I.1-002" "REQ-23501-I.1-003"]
def burstArrival (base : Nat) : List (Bool × Nat) → Nat
  | [] => base
  | (opened, len) :: rest => if opened then base else burstArrival (base + len) rest

theorem burstArrival_ge_base (l : List (Bool × Nat)) : ∀ b, b ≤ burstArrival b l := by
  induction l with
  | nil => exact fun b => Nat.le_refl b
  | cons x xs ih =>
    intro b
    obtain ⟨o, n⟩ := x
    cases o
    · exact Nat.le_trans (Nat.le_add_right b n) (ih (b + n))
    · exact Nat.le_refl b

/-! ## Annex M.1: stream configuration for transport networks -/

/-- The stream ID from SUPI, session and QFI, and the frame specification from
tunnel addresses, separate per TSC QoS flow, or mask-and-match on TEID and QFI,
passed to the access and core talkers and listeners. -/
@[req "REQ-23501-M.1-001" "REQ-23501-M.1-002" "REQ-23501-M.1-003" "REQ-23501-M.1-004"]
def uniqueId (supi session qfi : Nat) : Nat × Nat × Nat := (supi, session, qfi)

@[req "REQ-23501-M.1-005" "REQ-23501-M.1-006" "REQ-23501-M.1-015" "REQ-23501-M.1-016"]
structure StreamConfig where
  teid : Nat
  qfi : Nat
  destination : Nat
  sourceMac : Nat
  multicastMac : Nat
  vlan : Nat
  timeAwareOffset : Option Nat
  deriving DecidableEq, Repr

/-- Earliest transmit offset: the corrected burst arrival time, plus AN delay and
DS-TT residence time in uplink. -/
@[req "REQ-23501-M.1-007" "REQ-23501-M.1-008" "REQ-23501-M.1-009" "REQ-23501-M.1-010"]
def earliestOffset (uplink : Bool) (bat pdb residence : Nat) : Nat :=
  if uplink then bat + pdb + residence else bat

/-- Latest offset: leave room for a maximum frame, at least the earliest one, and
capped by the buffer capability after arrival. -/
@[req "REQ-23501-M.1-011" "REQ-23501-M.1-012" "REQ-23501-M.1-013"]
def latestOffset (wanted arrival buffer : Nat) : Nat :=
  max arrival (min wanted (arrival + buffer))

theorem latestOffset_bounds (w a b) : a ≤ latestOffset w a b ∧ latestOffset w a b ≤ a + b := by
  unfold latestOffset
  omega

/-- Downlink TSCAI burst arrival time with the accumulated latency and talker
buffering. -/
@[req "REQ-23501-M.1-014"]
def downlinkBat (tscacBat latency buffer : Nat) : Nat := tscacBat + latency + buffer

end FiveGLean.TS23501.Operations
