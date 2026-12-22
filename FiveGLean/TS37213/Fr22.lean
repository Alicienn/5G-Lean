/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.SemiStatic

/-!
# TS 37.213 clause 4.4: frequency range 2-2

Sensing with 5 µs slots, the fixed window Type 1 procedure (the same state
machine `lbtStep` with a one slot defer duration), the Type 2 and Type 3
procedures, access inside an initiated occupancy, the short control signalling
exemption and access on several channels or beams. Durations are in
microseconds.
-/

namespace FiveGLean.TS37213.Fr22

open FiveGLean.TS37213

/-- Sensing slot duration of clause 4.4. -/
@[req "REQ-37213-4.4-003"]
def tsl : Nat := 5

/-- A slot is idle when the detected energy after the antenna assembly is below
the threshold, otherwise busy. -/
@[req "REQ-37213-4.4-004" "REQ-37213-4.4-005"]
def slotIdle (energy threshold : MilliDb) : Bool := decide (energy < threshold)

/-- The procedures of this clause apply when regulations require sensing or when
`channelAccessMode2-r17` is configured. -/
@[req "REQ-37213-4.4-001"]
def usesFr22 (regulationRequires mode2Configured : Bool) : Bool :=
  regulationRequires || mode2Configured

/-- The sensed channel includes the active bandwidth parts of the transmissions,
given as resource block ranges `[first, stop)`. -/
@[req "REQ-37213-4.4-002"]
def sensingCovers (sensed : Nat × Nat) (bwps : List (Nat × Nat)) : Bool :=
  bwps.all (fun b => decide (sensed.1 ≤ b.1) && decide (b.2 ≤ sensed.2))

/-- Largest gap inside a burst, also the largest gap counted in the occupancy
time: 8 µs. -/
@[req "REQ-37213-4.4-006" "REQ-37213-4.4-007"]
def gapMax : Nat := 8

/-- Occupancy time with the FR2-2 gap rule. -/
def occupancy (txs : List Tx) : Nat := occupancyTime gapMax txs

/-! ## Beams -/

/-- The sensing beam(s) cover the transmission beams (given as sets of beam
indices). -/
@[req "REQ-37213-4.4-008"]
def sensingBeamsCover (sensing tx : List Nat) : Bool := tx.all sensing.contains

/-- With beam correspondence and the same sensing and transmission beam, the
sensing filter is that of the transmission (TS 38.214 clause 5.1.5). -/
@[req "REQ-37213-4.4-009"]
def correspondenceBeams (hasCorrespondence sameBeams : Bool) (tx chosen : List Nat) : List Nat :=
  if hasCorrespondence && sameBeams then tx else chosen

/-- The options for sensing before an occupancy with several transmission beams. -/
inductive BeamSensing
  /-- One sensing beam covering all transmission beams. -/
  | singleCovering
  /-- Simultaneous Type 1 per sensing beam. -/
  | perBeam
  /-- Per beam, with Type 2 before switching to another beam. -/
  | perBeamThenType2
  deriving DecidableEq, Repr

/-- Spatially multiplexed beams allow a covering beam or per beam sensing. -/
@[req "REQ-37213-4.4-010" "REQ-37213-4.4-011" "REQ-37213-4.4-012" "REQ-37213-4.4-013"]
def sdmOptions : List BeamSensing := [.singleCovering, .perBeam]

/-- Time multiplexed beams: the covering beam, or per beam sensing when the node
can sense simultaneously (followed by Type 3, or Type 2 before switching). -/
@[req "REQ-37213-4.4-015" "REQ-37213-4.4-016" "REQ-37213-4.4-018" "REQ-37213-4.4-020"]
def tdmOptions (simultaneousSensing : Bool) : List BeamSensing :=
  .singleCovering :: (if simultaneousSensing then [.perBeam, .perBeamThenType2] else [])

/-- After a successful access the transmissions of all beams of the occupancy
can happen. -/
@[req "REQ-37213-4.4-014" "REQ-37213-4.4-017" "REQ-37213-4.4-019" "REQ-37213-4.4-021"]
def beamsAllowed (accessed : Bool) (beams : List Nat) : List Nat := if accessed then beams else []

/-- With independent sensing per beam, the gNB uses those that succeeded, and the
occupancy starts at the same time on all of them. -/
@[req "REQ-37213-4.4-022"]
def usableBeams (results : List (Nat × Bool)) : List Nat :=
  (results.filter (·.2)).map (·.1)

/-! ## DCI for the UE -/

/-- The three FR2-2 access types. -/
inductive Kind | t1 | t2 | t3
  deriving DecidableEq, Repr

/-- The UE takes the access type from the DCI. -/
@[req "REQ-37213-4.4-023" "REQ-37213-4.4-024" "REQ-37213-4.4-025"]
def fromDci (dciType : Kind) : Kind := dciType

/-- Consecutive transmissions without gaps have one access type. -/
@[req "REQ-37213-4.4-026"]
def consistent : List Kind → Bool
  | [] => true
  | t :: ts => ts.all (· == t)

/-- After a failed access the next transmission of the set is tried with its
indicated type. -/
@[req "REQ-37213-4.4-027"]
def nextAttempt (indicatedForNext : Kind) : Kind := indicatedForNext

/-- After transmitting one of a set, the UE may continue. -/
@[req "REQ-37213-4.4-028"]
def mayContinue (sentOne noGaps : Bool) : Bool := sentOne && noGaps

/-! ## Type 1 (4.4.1) -/

/-- The fixed contention window. -/
@[req "REQ-37213-4.4.1-013"]
def cw : Nat := 3

/-- `T_d = 8 µs`, ending with a 5 µs sensing slot. -/
@[req "REQ-37213-4.4.1-014"]
def deferUs : Nat := 8

/-- One sensing slot in the defer duration. -/
def deferSlots : Nat := 1

/-- Type 1 applies to any transmission initiating an occupancy. -/
@[req "REQ-37213-4.4.1-001" "REQ-37213-4.4.1-002"]
def type1Required (initiatesCot : Bool) : Bool := initiatesCot

/-- The procedure: the common state machine with a one slot defer duration. -/
@[req "REQ-37213-4.4.1-003" "REQ-37213-4.4.1-004" "REQ-37213-4.4.1-007"]
def run (nInit : Nat) (os : List Obs) : LbtState := lbtRun deferSlots (lbtStart deferSlots nInit) os

/-- `N_init` is uniform in `0 .. CW`. -/
@[req "REQ-37213-4.4.1-005"]
def draw (random : Nat) : Nat := drawCounter cw random

/-- Steps 2, 4, 5 and 6 are those of the common machine. -/
@[req "REQ-37213-4.4.1-006" "REQ-37213-4.4.1-008" "REQ-37213-4.4.1-009" "REQ-37213-4.4.1-010"]
def step (s : LbtState) (o : Obs) : LbtState := lbtStep deferSlots s o

/-- The counter is at most 3. -/
theorem draw_le_three (r : Nat) : draw r ≤ 3 := drawCounter_le _ _

/-- After the back-off a node transmits only if the slot immediately before is
idle; otherwise it restarts after an idle defer duration. -/
@[req "REQ-37213-4.4.1-011" "REQ-37213-4.4.1-012"]
def readyAfterStop22 (slotBeforeIdle : Bool) : ReadyAction :=
  if slotBeforeIdle then .transmit else .restartAfterDefer

/-- The occupancy does not exceed 5 ms. -/
@[req "REQ-37213-4.4.1-015"]
def withinMaxCot (us : Nat) : Bool := decide (us ≤ 5000)

/-- A UE asked for Type 1 that cannot do it discards the UL transmission. -/
@[req "REQ-37213-4.4.1-016" "REQ-37213-4.4.1-017"]
def discardsUl (supportsType1 : Bool) : Bool := !supportsType1

/-! ## Type 2 and Type 3 (4.4.2, 4.4.3) -/

/-- Type 2: deterministic, transmit after `T_d` whose last 5 µs slot is idle. -/
@[req "REQ-37213-4.4.2-001" "REQ-37213-4.4.2-002"]
def type2Ready (lastSlotIdle : Bool) : Bool := lastSlotIdle

/-- A UE is not scheduled Type 2 before indicating the capability. -/
@[req "REQ-37213-4.4.2-003"]
def type2SchedulingValid (capabilityIndicated : Bool) : Bool := capabilityIndicated

/-- Type 3 transmits without sensing. -/
@[req "REQ-37213-4.4.3-001"]
def type3Senses : Bool := false

/-! ## Inside an initiated occupancy (4.4.4) -/

/-- The access types for a transmission of the other direction after a gap, with
the gNB threshold (at least 8 µs): Type 3 always, or Type 2 above the threshold. -/
@[req "REQ-37213-4.4.4-001" "REQ-37213-4.4.4-002" "REQ-37213-4.4.4-004" "REQ-37213-4.4.4-005"]
def reverseDirection (type3Always : Bool) (gap threshold : Nat) : Kind :=
  if type3Always then .t3 else if threshold < gap then .t2 else .t3

/-- The threshold is at least 8 µs. -/
@[req "REQ-37213-4.4.4-006"]
def validThreshold (t : Nat) : Bool := decide (8 ≤ t)

theorem reverse_short_gap_no_sensing (g t : Nat) (h : g ≤ t) :
    reverseDirection false g t = .t3 := by
  have : ¬ t < g := by omega
  simp [reverseDirection, this]

/-- The bandwidth of the reverse transmission is inside the initiating bandwidth
part. -/
@[req "REQ-37213-4.4.4-003"]
def withinInitiatingBwp (bwp tx : Nat × Nat) : Bool := decide (bwp.1 ≤ tx.1) && decide (tx.2 ≤ bwp.2)

/-- DL transmissions after the initiating DL: Type 3 whatever the gap, or Type 2
above the threshold. -/
@[req "REQ-37213-4.4.4-007" "REQ-37213-4.4.4-008" "REQ-37213-4.4.4-009" "REQ-37213-4.4.4-010"]
def laterDl (type3Always : Bool) (gap threshold : Nat) : Kind :=
  reverseDirection type3Always gap threshold

/-- A gNB sharing a UE occupancy transmits after a UL transmission or configured
PUSCH, with a transmission to the initiating UE and unicast user data only to
it. -/
@[req "REQ-37213-4.4.4-011" "REQ-37213-4.4.4-012"]
def sharedDlOk (initiator : Nat) (d : SharedDl) : Bool := sharedDlContentOk initiator d

/-- With `cg-COT-SharingList-r17`, the CG-UCI row gives slot `n + O` and duration
`D`; one row means sharing is not available. -/
@[req "REQ-37213-4.4.4-013" "REQ-37213-4.4.4-014" "REQ-37213-4.4.4-015" "REQ-37213-4.4.4-016"]
def cgSlots (t : CotSharingTable) (row n : Nat) : Option (Nat × Nat) := semiStaticCgSlots t row n

/-- The share starts at slot `n + O` for `D` slots. -/
@[req "REQ-37213-4.4.4-017"]
def cgShareInterval (n offset duration : Nat) : Nat × Nat := (n + offset, n + offset + duration)

/-! ## Exempted transmissions (4.4.5) -/

/-- Transmissions that may be exempted from sensing. -/
inductive Exempted
  | discoveryBurstGnb
  | msg1Ue (raChannelAccessConfigured : Bool)
  | other
  deriving DecidableEq, Repr

/-- Where regulation allows it, the discovery burst and, without
`ra-ChannelAccess-r17`, the first random access message need no sensing. -/
@[req "REQ-37213-4.4.5-001" "REQ-37213-4.4.5-002" "REQ-37213-4.4.5-003"]
def exempt (allowedByRegulation : Bool) : Exempted → Bool
  | .discoveryBurstGnb => allowedByRegulation
  | .msg1Ue configured => allowedByRegulation && !configured
  | .other => false

/-- Total exempted time in the 100 ms window ending at `t` (µs). -/
def exemptedIn (t : Nat) (txs : List Tx) : Nat :=
  (txs.map (fun x => min x.stop t - max x.start (t - 100000))).sum

/-- At most 10 ms of exempted transmission in any 100 ms interval: checked at the
end of every transmission, where the maximum is reached. -/
@[req "REQ-37213-4.4.5-004"]
def exemptionBudgetOk (txs : List Tx) : Bool :=
  txs.all (fun x => decide (exemptedIn x.stop txs ≤ 10000))

/-! ## Several channels or beams (4.4.6) -/

/-- Each channel or beam runs its own procedure with an independently drawn
counter. -/
@[req "REQ-37213-4.4.6-001" "REQ-37213-4.4.6-002" "REQ-37213-4.4.6-003"]
def independentCounters (randoms : List Nat) : List Nat := randoms.map draw

/-- Sensing on a channel or beam starts after the end of any earlier
transmission of the node on any channel or beam. -/
@[req "REQ-37213-4.4.6-004"]
def sensingStartOk (start : Nat) (earlier : List Tx) : Bool :=
  earlier.all (fun t => decide (t.stop ≤ start))

end FiveGLean.TS37213.Fr22
