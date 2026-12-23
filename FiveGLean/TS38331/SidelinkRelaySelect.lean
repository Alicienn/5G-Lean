/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.11 to 5.8.19: zones, discovery, relay selection

The zone identity, the discovery and positioning pools, and the threshold
conditions under which a UE may act as, or look for, a relay.

Every threshold condition of clauses 5.8.14 to 5.8.19 is a hysteresis: an
entry condition used while it is not met and a leaving condition used while it
is met. It is modelled once (`Hysteresis`), and the theorems show that a
constant measurement never makes it oscillate when the two conditions exclude
each other.

Powers are integers in dBm.
-/

namespace FiveGLean.TS38331.SlRelaySel

open FiveGLean.Spec

/-! ## Zone identity (5.8.11) -/

/-- `x` and `y` are the distances in metres from the origin, `length` is
`sl-ZoneLength`. -/
@[req "REQ-38331-5.8.11-001"]
def zoneId (length x y : Nat) : Nat := (y / length % 64) * 64 + x / length % 64

theorem zoneId_lt (length x y : Nat) : zoneId length x y < 4096 := by
  unfold zoneId
  omega

/-! ## Discovery reception pools (5.8.13.2) -/

inductive Pool where
  | handoverDiscovery
  | handover
  | sib12Discovery
  | sib12
  | preconfiguredDiscovery
  | preconfigured
  deriving Repr, DecidableEq

structure DiscoveryRx where
  /-- The frequency is configured for discovery by the cell. -/
  served : Bool
  handoverDiscoveryPool : Bool := false
  handoverPool : Bool := false
  cellProvidesSib12 : Bool := false
  sib12DiscoveryPool : Bool := false
  sib12Pool : Bool := false
  outOfCoverage : Bool := false
  preconfiguredDiscovery : Bool := false

private def servedPool (c : DiscoveryRx) : Option Pool :=
  if c.handoverDiscoveryPool then some .handoverDiscovery
  else if c.handoverPool then some .handover
  else if c.cellProvidesSib12 then
    if c.sib12DiscoveryPool then some .sib12Discovery
    else if c.sib12Pool then some .sib12 else none
  else none

/-- A discovery pool is preferred to a communication pool at every level. -/
@[req "REQ-38331-5.8.13.2-002" "REQ-38331-5.8.13.2-003" "REQ-38331-5.8.13.2-004"]
def discoveryRxPoolServed (c : DiscoveryRx) : Option Pool := servedPool c

@[req "REQ-38331-5.8.13.2-005" "REQ-38331-5.8.13.2-006" "REQ-38331-5.8.13.2-007"]
def discoveryRxPool (c : DiscoveryRx) : Option Pool :=
  if c.served then discoveryRxPoolServed c
  else if c.outOfCoverage then
    some (if c.preconfiguredDiscovery then .preconfiguredDiscovery else .preconfigured)
  else none

/-- Out of coverage there is always a pool to listen on. -/
theorem out_of_coverage_has_pool (c : DiscoveryRx) (h : c.served = false)
    (ho : c.outOfCoverage = true) : (discoveryRxPool c).isSome := by
  simp [discoveryRxPool, h, ho]

/-- Which UEs may transmit discovery messages. -/
def mayTransmitDiscovery (nonRelayDiscovery relayThresholdsMet : Bool) : Bool :=
  nonRelayDiscovery || relayThresholdsMet

/-! ## Threshold conditions -/

/-- A condition with a separate entry and leaving test on a measurement. -/
structure Hysteresis (α : Type) where
  enter : α → Bool
  leave : α → Bool

/-- The next state: the entry test while not met, the leaving test while
met. -/
def Hysteresis.step {α : Type} (h : Hysteresis α) (met : Bool) (m : α) : Bool :=
  if met then !h.leave m else h.enter m

/-- The entry and leaving tests never both hold. -/
def Hysteresis.Exclusive {α : Type} (h : Hysteresis α) : Prop :=
  ∀ m, ¬(h.enter m = true ∧ h.leave m = true)

/-- With exclusive tests, a second evaluation of the same measurement does not
change the state: no oscillation. -/
theorem Hysteresis.stable {α : Type} (h : Hysteresis α) (hx : h.Exclusive) (met : Bool) (m : α) :
    h.step (h.step met m) m = h.step met m := by
  have := hx m
  unfold Hysteresis.step
  cases met <;> cases he : h.enter m <;> cases hl : h.leave m <;> simp_all

/-- A relay UE's condition on the PCell RSRP (5.8.14.2): between the two
configured thresholds, with hysteresis. -/
structure RelayThresholds where
  high : Option Int := none
  hystMax : Int := 0
  low : Option Int := none
  hystMin : Int := 0

@[req "REQ-38331-5.8.14.2-002"]
def relayEnter (t : RelayThresholds) (rsrp : Int) : Bool :=
  t.high.all (fun h => decide (rsrp < h - t.hystMax))
    && t.low.all (fun l => decide (rsrp > l + t.hystMin))

@[req "REQ-38331-5.8.14.2-003"]
def relayLeave (t : RelayThresholds) (rsrp : Int) : Bool :=
  t.high.any (fun h => decide (rsrp > h)) || t.low.any (fun l => decide (rsrp < l))

def relayCondition (t : RelayThresholds) : Hysteresis Int := ⟨relayEnter t, relayLeave t⟩

/-- With non-negative hysteresis values, the relay condition is exclusive. -/
theorem relay_exclusive (t : RelayThresholds) (h1 : 0 ≤ t.hystMax) (h2 : 0 ≤ t.hystMin) :
    (relayCondition t).Exclusive := by
  intro m ⟨he, hl⟩
  obtain ⟨high, hmax, low, hmin⟩ := t
  simp only [relayCondition, relayEnter, relayLeave, Bool.and_eq_true, Bool.or_eq_true] at he hl h1 h2
  cases high <;> cases low <;> simp_all <;> omega

/-- A remote UE's condition (5.8.15.2): with no serving cell it always
holds. -/
@[req "REQ-38331-5.8.15.2-002"]
def remoteEnter (high : Option Int) (hyst : Int) (rsrp : Option Int) : Bool :=
  match rsrp with
  | none => true
  | some r => high.all fun h => decide (r < h - hyst)

@[req "REQ-38331-5.8.15.2-003"]
def remoteLeave (high : Option Int) (rsrp : Option Int) : Bool :=
  match rsrp with
  | none => false
  | some r => high.any fun h => decide (r > h)

def remoteCondition (high : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨remoteEnter high hyst, remoteLeave high⟩

theorem remote_exclusive (high : Option Int) (hyst : Int) (h : 0 ≤ hyst) :
    (remoteCondition high hyst).Exclusive := by
  intro m ⟨he, hl⟩
  cases m <;> cases high <;> simp_all [remoteCondition, remoteEnter, remoteLeave]
  omega

/-- The U2U conditions on a sidelink or discovery RSRP, which may be
unavailable. A relay (5.8.16.2) requires the power to be above the threshold,
a remote UE looking for a relay (5.8.17.2) requires it below. -/
def aboveEnter (thresh : Option Int) (hyst : Int) (rsrp : Option Int) : Bool :=
  match thresh with
  | none => true
  | some t => rsrp.any fun r => decide (r > t + hyst)

def belowLeave (thresh : Option Int) (hyst : Int) (rsrp : Option Int) : Bool :=
  match thresh with
  | none => false
  | some t => rsrp.any fun r => decide (r < t - hyst)

@[req "REQ-38331-5.8.16.2-002" "REQ-38331-5.8.16.2-003" "REQ-38331-5.8.16.2-004"
  "REQ-38331-5.8.16.2-005"]
def u2uRelayDirect (thresh : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨aboveEnter thresh hyst, belowLeave thresh hyst⟩

theorem u2u_relay_exclusive (t : Option Int) (hyst : Int) (h : 0 ≤ hyst) :
    (u2uRelayDirect t hyst).Exclusive := by
  intro m ⟨he, hl⟩
  cases t <;> cases m <;> simp_all [u2uRelayDirect, aboveEnter, belowLeave]
  omega

/-- A candidate neighbour appears in a Model A discovery message when one of
its powers is above its threshold (5.8.16.3). -/
@[req "REQ-38331-5.8.16.3-002"]
def isNeighbour (slRsrp slThresh sdRsrp sdThresh : Option Int) : Bool :=
  (slRsrp.any fun r => slThresh.all fun t => decide (r > t))
    || (sdRsrp.any fun r => sdThresh.all fun t => decide (r > t))

/-- The remote UE: the peer is weak by the hysteresis, or unreachable. -/
@[req "REQ-38331-5.8.17.2-002" "REQ-38331-5.8.17.2-003"]
def u2uRemote (thresh : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨fun m => m.all fun r => thresh.all fun t => decide (r < t - hyst),
    fun m => m.any fun r => thresh.any fun t => decide (r > t)⟩

/-- Towards the relay, for the Model B response, the relay must be heard above
the threshold. -/
@[req "REQ-38331-5.8.17.2-004" "REQ-38331-5.8.17.2-005"]
def u2uRemoteResponse (thresh : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨aboveEnter thresh hyst, belowLeave thresh hyst⟩

theorem u2u_remote_exclusive (t : Option Int) (hyst : Int) (h : 0 ≤ hyst) :
    (u2uRemote t hyst).Exclusive := by
  intro m ⟨he, hl⟩
  cases m with
  | none => simp [u2uRemote] at hl
  | some r =>
    cases t with
    | none => simp [u2uRemote] at hl
    | some t =>
      simp only [u2uRemote, Option.all_some, Option.any_some, decide_eq_true_eq] at he hl
      omega

/-! ## Relay (re)selection (5.8.15.3, 5.8.17.3, 5.8.17.4) -/

structure Selected where
  /-- Power of the selected relay, when available. -/
  slRsrp : Option Int
  sdRsrp : Option Int
  usable : Bool := true
  linkFailed : Bool := false
  releaseRequested : Bool := false

/-- The sidelink power, else the discovery power, is below the threshold. -/
def Selected.weak (s : Selected) (thresh : Int) : Bool :=
  match s.slRsrp with
  | some r => decide (r < thresh)
  | none => s.sdRsrp.any fun r => decide (r < thresh)

/-- A remote UE searches for a relay when it has none or the one it has is no
longer good enough. -/
@[req "REQ-38331-5.8.15.3-001"]
def searches (cellWeak : Bool) (selected : Option Selected) (thresh : Int) : Bool :=
  cellWeak && match selected with
  | none => true
  | some s => s.weak thresh || !s.usable || s.linkFailed || s.releaseRequested

/-! ### Layer 3 filter coefficient -/

/-- Where a U2N Remote UE takes its filter coefficient from. -/
inductive Camping where
  | idleOrInactive
  | connected
  | outOfCoverage
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.15.3-002"]
def u2nFilterCoefficient (state : Camping) (sib12 dedicated preconfigured : Nat) : Nat :=
  match state with
  | .idleOrInactive => sib12
  | .connected => dedicated
  | .outOfCoverage => preconfigured

/-- The U2U coefficient, when the configuration provides one. A relay UE
evaluating a source Remote UE always takes the discovery (`sd-`) coefficient;
otherwise the coefficient follows the kind of measurement. -/
@[req "REQ-38331-5.8.16.2-006" "REQ-38331-5.8.16.3-003" "REQ-38331-5.8.17.2-006"
  "REQ-38331-5.8.17.3-001"]
def u2uFilterCoefficient (evaluatesSource sdRsrp : Bool) (sl sd : Option Nat) : Option Nat :=
  if evaluatesSource || sdRsrp then sd else sl

theorem source_evaluation_uses_discovery_coefficient (a b : Bool) (sl sd : Option Nat) :
    u2uFilterCoefficient true a sl sd = u2uFilterCoefficient true b sl sd := by
  simp [u2uFilterCoefficient]

/-- A candidate qualifies when its discovery power exceeds the threshold by
the hysteresis. -/
@[req "REQ-38331-5.8.15.3-003"]
def suitable (thresh hyst : Int) (candidates : List (Nat × Int)) : List (Nat × Int) :=
  candidates.filter fun c => decide (c.2 > thresh + hyst)

/-- A selected relay is one of the suitable ones; with none, nothing is
selected. -/
@[req "REQ-38331-5.8.15.3-004" "REQ-38331-5.8.15.3-005"]
def select (thresh hyst : Int) (candidates : List (Nat × Int)) : Option Nat :=
  (suitable thresh hyst candidates).head?.map (·.1)

theorem selected_is_suitable (thresh hyst : Int) (c : List (Nat × Int)) (i : Nat)
    (h : select thresh hyst c = some i) : ∃ p, (i, p) ∈ c ∧ thresh + hyst < p := by
  unfold select at h
  cases hs : suitable thresh hyst c with
  | nil => simp [hs] at h
  | cons x rest =>
    simp only [hs, List.head?_cons, Option.map_some, Option.some.injEq] at h
    have hx : x ∈ suitable thresh hyst c := hs ▸ List.mem_cons_self
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
    subst h
    exact ⟨x.2, hm, by simpa using hp⟩

def u2uReselects (selected : Option Selected) (upperAsk peerWeak : Bool) (thresh : Int) : Bool :=
  match selected with
  | none => upperAsk || peerWeak
  | some s => s.weak thresh || upperAsk || s.linkFailed

/-- The U2U search: discovery, or communication with integrated discovery. -/
@[req "REQ-38331-5.8.17.4-002" "REQ-38331-5.8.17.4-003"]
def u2uSuitable (thresh : Int) (candidates : List (Nat × Int)) : List (Nat × Int) :=
  candidates.filter fun c => decide (c.2 > thresh)

@[req "REQ-38331-5.8.17.4-004" "REQ-38331-5.8.17.4-005"]
def u2uSelect (thresh : Int) (candidates : List (Nat × Int)) : Option Nat :=
  (u2uSuitable thresh candidates).head?.map (·.1)

theorem no_candidate_no_selection (thresh : Int) : u2uSelect thresh [] = none := rfl

/-! ## Positioning pools (5.8.18.3) -/

inductive PosMode where
  /-- Scheme 1, scheduled by the gNB. -/
  | scheme1
  | scheme2Selection
  | scheme2Exceptional
  deriving Repr, DecidableEq

structure PosCtx where
  scheduledConfig : Bool
  linkProblem : Bool := false
  exceptionalPool : Bool := false
  sensingReady : Bool := false

@[req "REQ-38331-5.8.18.3-002" "REQ-38331-5.8.18.3-003" "REQ-38331-5.8.18.3-004"]
def positioningMode (c : PosCtx) : Option PosMode :=
  if c.scheduledConfig then
    if c.linkProblem && c.exceptionalPool then some .scheme2Exceptional else some .scheme1
  else if c.sensingReady then some .scheme2Selection
  else if c.exceptionalPool then some .scheme2Exceptional else none

/-- With the sensing result of a positioning or a communication pool, the UE
selects; else it draws at random from the exceptional pool. -/
@[req "REQ-38331-5.8.18.3-005" "REQ-38331-5.8.18.3-006" "REQ-38331-5.8.18.3-007"
  "REQ-38331-5.8.18.3-009"]
def cellPool (positioningSensing communicationSensing exceptional : Bool) : Option PosMode :=
  if positioningSensing || communicationSensing then some .scheme2Selection
  else if exceptional then some .scheme2Exceptional else none

@[req "REQ-38331-5.8.18.3-010"]
def outOfCoveragePool (preconfigured : Bool) : Option PosMode :=
  if preconfigured then some .scheme2Selection else none

/-! ## Multi-hop relay thresholds (5.8.19.2) -/

@[req "REQ-38331-5.8.19.2-002" "REQ-38331-5.8.19.2-003"]
def lastRelayMh (thresh : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨aboveEnter thresh hyst, belowLeave thresh hyst⟩

@[req "REQ-38331-5.8.19.2-005" "REQ-38331-5.8.19.2-006"]
def intermediateRelayUnconnected (thresh : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨aboveEnter thresh hyst, belowLeave thresh hyst⟩

@[req "REQ-38331-5.8.19.2-008" "REQ-38331-5.8.19.2-009"]
def intermediateRelayConnected (thresh : Option Int) (hyst : Int) : Hysteresis (Option Int) :=
  ⟨aboveEnter thresh hyst, belowLeave thresh hyst⟩

/-! ## Examples -/

#guard zoneId 50 120 260 = 322
#guard (relayCondition { high := some (-80), hystMax := 3 }).step false (-90)
#guard !(relayCondition { high := some (-80), hystMax := 3 }).step false (-81)
#guard (relayCondition { high := some (-80), hystMax := 3 }).step true (-81)
#guard select (-100) 3 [(1, -99), (2, -90)] = some 2

end FiveGLean.TS38331.SlRelaySel
