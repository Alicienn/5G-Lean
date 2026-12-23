/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.BwpSwitching

/-!
# TS 38.133 clauses 8.10, 8.12 to 8.15: switching of TCI state, spatial relation, channel
bandwidth and pathloss reference signal

Slot numbers use numerology `µ` (`2 ^ µ` slots per ms). `T_HARQ` is in slots, the other times
in ms. `TO_k` / `TO_uk` say whether an SSB has to be awaited.
-/

namespace FiveGLean.TS38133.TciSwitching

/-- Slots in `ms` milliseconds. -/
def slots (mu ms : Nat) : Nat := ms * 2 ^ mu

/-- `T_SSB-proc`. -/
def ssbProcMs : Nat := 2

/-- The wait for the first SSB and its processing, if required. -/
def ssbWaitMs (required : Bool) (firstSsbMs : Nat) : Nat :=
  if required then firstSsbMs + ssbProcMs else 0

/-- `n + T_HARQ + 3 N_slot^subframe`: the end of the use of the old state. -/
def oldStateUntil (n tHarq mu : Nat) : Nat := n + tHarq + slots mu 3

/-- Known target: the new state is used from the first slot after this one. -/
def knownSwitchSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  oldStateUntil n tHarq mu + slots mu (ssbWaitMs toK firstSsbMs)

/-- Unknown target: the L1-RSRP time for beam refinement comes on top. -/
def unknownSwitchSlot (n tHarq mu l1RsrpMs firstSsbMs : Nat) (toUk : Bool) : Nat :=
  oldStateUntil n tHarq mu + slots mu (l1RsrpMs + ssbWaitMs toUk firstSsbMs)

theorem known_after_old (n t mu s : Nat) (k : Bool) :
    oldStateUntil n t mu ≤ knownSwitchSlot n t mu s k := by
  unfold knownSwitchSlot; omega

theorem unknown_not_faster (n t mu l s : Nat) (k : Bool) :
    knownSwitchSlot n t mu s k ≤ unknownSwitchSlot n t mu l s k := by
  unfold knownSwitchSlot unknownSwitchSlot slots
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _

/-- A source RS of the target state is QCL type A or type C with an SSB. -/
def ssbQclOk (typeAorC : Bool) : Bool := typeAorC

/-- A switch is complete if done within the delay of the clause. -/
def completedInTime (elapsedSlots delaySlots : Nat) : Bool := decide (elapsedSlots ≤ delaySlots)

/-! ## MAC CE based TCI switching (clauses 8.10, 8.10A, 8.10B) -/

@[req "REQ-38133-8.10.1-001" "REQ-38133-8.10A.1-001" "REQ-38133-8.10B.1-001"
  "REQ-38133-8.10C.1-001"]
def tciSwitchInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

@[req "REQ-38133-8.10D-001" "REQ-38133-8.10E.1-001" "REQ-38133-8.10F.1-001"]
def tciSwitchInTimeLater (elapsed delay : Nat) : Bool := completedInTime elapsed delay

@[req "REQ-38133-8.10.2A-001" "REQ-38133-8.10.3A-001" "REQ-38133-8.10B.3-001"
  "REQ-38133-8.10C.2-001"]
def macKnownSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.10D.2-001"]
def atgMacKnownSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.10.2A-004" "REQ-38133-8.10B.3-004"]
def macUnknownSlot (n tHarq mu l1RsrpMs firstSsbMs : Nat) (toUk : Bool) : Nat :=
  unknownSwitchSlot n tHarq mu l1RsrpMs firstSsbMs toUk

@[req "REQ-38133-8.10.2A-002" "REQ-38133-8.10.2A-005" "REQ-38133-8.10.3A-002"
  "REQ-38133-8.10B.3-002"]
def oldTciUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.10B.3-005" "REQ-38133-8.10C.2-002" "REQ-38133-8.10D.2-002"]
def oldTciUntilLater (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.10.2A-003" "REQ-38133-8.10.2A-006" "REQ-38133-8.10B.3-003"
  "REQ-38133-8.10B.3-006"]
def macSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

@[req "REQ-38133-8.10C.2-003" "REQ-38133-8.10D.2-003"]
def ntnMacSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

/-! ### CCA: some SSB occasions may be lost to downlink CCA failures -/

/-- With CCA the SSB wait is `T_first-SSB + T_SSB^LMAC`, where the second term adds occasions
lost to CCA failures. -/
def ccaSwitchSlot (n tHarq mu l1RsrpMs firstSsbMs lostOccasionsMs : Nat) (to_ : Bool) : Nat :=
  oldStateUntil n tHarq mu + slots mu (l1RsrpMs + if to_ then firstSsbMs + lostOccasionsMs else 0)

@[req "REQ-38133-8.10A.3-001" "REQ-38133-8.10A.3-005"]
def ccaMacSlot (n tHarq mu l1RsrpMs firstSsbMs lostMs : Nat) (to_ : Bool) : Nat :=
  ccaSwitchSlot n tHarq mu l1RsrpMs firstSsbMs lostMs to_

/-- The old state is received until the same slot the switch is due. -/
@[req "REQ-38133-8.10A.3-002" "REQ-38133-8.10A.3-006"]
def ccaOldUntil (n tHarq mu l1RsrpMs firstSsbMs lostMs : Nat) (to_ : Bool) : Nat :=
  ccaSwitchSlot n tHarq mu l1RsrpMs firstSsbMs lostMs to_

@[req "REQ-38133-8.10A.3-003"]
def firstSsbOccasion (available : List Nat) (decodeDone : Nat) : Option Nat :=
  available.find? fun t => decide (decodeDone < t)

@[req "REQ-38133-8.10A.3-004" "REQ-38133-8.10A.3-007"]
def ccaSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

/-! ## DCI and RRC based switching -/

/-- With `tci-PresentInDCI` the new state applies from the first DL slot after
`timeDurationForQCL`. -/
def dciTciSlot (n qclDuration : Nat) : Nat := n + qclDuration

@[req "REQ-38133-8.10.4-001" "REQ-38133-8.10A.4-001" "REQ-38133-8.10B.4-001"
  "REQ-38133-8.10C.4-001"]
def dciSwitchSlot (n qclDuration : Nat) : Nat := dciTciSlot n qclDuration

@[req "REQ-38133-8.10D.2-004"]
def atgDciSwitchSlot (n qclDuration : Nat) : Nat := dciTciSlot n qclDuration

/-- RRC based: `n + (T_RRC_processing + T_L1-RSRP + TO (T_first-SSB + T_SSB-proc))`. -/
def rrcTciSlot (n mu rrcMs l1RsrpMs firstSsbMs : Nat) (to_ : Bool) : Nat :=
  n + slots mu (rrcMs + l1RsrpMs + ssbWaitMs to_ firstSsbMs)

@[req "REQ-38133-8.10.5-001" "REQ-38133-8.10B.5-001" "REQ-38133-8.10C.5-001"
  "REQ-38133-8.10D.2-005"]
def rrcKnownSlot (n mu rrcMs firstSsbMs : Nat) (toK : Bool) : Nat :=
  rrcTciSlot n mu rrcMs 0 firstSsbMs toK

@[req "REQ-38133-8.10.5-003" "REQ-38133-8.10B.5-003"]
def rrcUnknownSlot (n mu rrcMs l1RsrpMs firstSsbMs : Nat) (toUk : Bool) : Nat :=
  rrcTciSlot n mu rrcMs l1RsrpMs firstSsbMs toUk

@[req "REQ-38133-8.10.5-002" "REQ-38133-8.10.5-004" "REQ-38133-8.10B.5-002"
  "REQ-38133-8.10B.5-004"]
def rrcSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

@[req "REQ-38133-8.10C.5-002" "REQ-38133-8.10D.2-006"]
def ntnRrcSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

@[req "REQ-38133-8.10A.5-001" "REQ-38133-8.10A.5-004"]
def ccaRrcSlot (n mu rrcMs l1RsrpMs firstSsbMs lostMs : Nat) (to_ : Bool) : Nat :=
  n + slots mu (rrcMs + l1RsrpMs + if to_ then firstSsbMs + lostMs else 0)

@[req "REQ-38133-8.10A.5-002" "REQ-38133-8.10A.5-005"]
def ccaRrcFirstSsb (available : List Nat) (rrcDone : Nat) : Option Nat :=
  firstSsbOccasion available rrcDone

@[req "REQ-38133-8.10A.5-003" "REQ-38133-8.10A.5-006"]
def ccaRrcSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

/-! ## TCI state list updates -/

@[req "REQ-38133-8.10.6-001" "REQ-38133-8.10A.6-001" "REQ-38133-8.10B.6-001"
  "REQ-38133-8.10C.6-001"]
def tciListUpdateSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.10D.6-001"]
def atgTciListUpdateSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

/-! ## Two CORESETs or CORESET pools, and dual TCI states (clause 8.10E) -/

@[req "REQ-38133-8.10E.3.1-001" "REQ-38133-8.10E.3.2-001"]
def coresetSwitchSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.10E.3.1-002" "REQ-38133-8.10E.3.2-002"]
def coresetOldUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.10E.3.1-003" "REQ-38133-8.10E.3.2-003"]
def coresetSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

/-- A second switch while the first runs: both are complete only when both are. -/
@[req "REQ-38133-8.10E.3.1-004" "REQ-38133-8.10E.3.2-004"]
def bothReady (doneP doneQ : Nat) : Nat := max doneP doneQ

@[req "REQ-38133-8.10E.4.1-001" "REQ-38133-8.10E.4.2-001" "REQ-38133-8.10E.4.2-003"]
def dualDciSlot (n qclDuration : Nat) : Nat := dciTciSlot n qclDuration

@[req "REQ-38133-8.10E.4.2-002"]
def dualDciSimultaneousSlot (n1 n2 qclDuration : Nat) : Nat := max n1 n2 + qclDuration

@[req "REQ-38133-8.10E.6.1-001" "REQ-38133-8.10E.6.2-001"]
def dualListUpdateSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.10F.2-001" "REQ-38133-8.10F.4-001" "REQ-38133-8.10F.5-001"
  "REQ-38133-8.10F.6-001"]
def redCapNtnClauses : List String := ["8.10C.2", "8.10C.4", "8.10C.5", "8.10C.6"]

/-! ## Uplink spatial relation (clauses 8.12 and 8.12A) -/

/-- Without uplink beam sweeping correspondence the switch takes `n + T_HARQ + 3 ms + 1`,
plus the beam refinement time for an unknown relation. -/
def spatialRelationSlot (n tHarq mu l1RsrpMs : Nat) : Nat :=
  oldStateUntil n tHarq mu + slots mu l1RsrpMs + 1

@[req "REQ-38133-8.12.1-001" "REQ-38133-8.12A.1-001"]
def spatialSwitchInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

@[req "REQ-38133-8.12.3-001" "REQ-38133-8.12A.3-001"]
def spatialKnownSlot (n tHarq mu : Nat) : Nat := spatialRelationSlot n tHarq mu 0

@[req "REQ-38133-8.12.3-002" "REQ-38133-8.12A.3-002"]
def spatialUnknownSlot (n tHarq mu l1RsrpMs : Nat) : Nat := spatialRelationSlot n tHarq mu l1RsrpMs

@[req "REQ-38133-8.12.3-003" "REQ-38133-8.12A.3-003"]
def oldSpatialUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

/-- Changing relation and pathloss RS together: the delay of clause 8.14.3 if both are
known, otherwise a longer one is allowed. -/
@[req "REQ-38133-8.12.3-004" "REQ-38133-8.12A.3-004"]
def jointSwitchClause (rsKnown plRsKnown : Bool) : Option String :=
  if rsKnown && plRsKnown then some "8.14.3" else none

@[req "REQ-38133-8.12.4-001" "REQ-38133-8.12A.4-001"]
def aperiodicSrsSlot (n srsOffset : Nat) : Nat := n + srsOffset

@[req "REQ-38133-8.12.5-001" "REQ-38133-8.12A.5-001"]
def periodicSrsKnownSlot (n mu rrcMs : Nat) : Nat := n + slots mu rrcMs

@[req "REQ-38133-8.12.5-002" "REQ-38133-8.12A.5-002"]
def periodicSrsUnknownSlot (n mu rrcMs l1RsrpMs : Nat) : Nat := n + slots mu (rrcMs + l1RsrpMs)

/-! ## UE-specific channel bandwidth change (clause 8.13) -/

/-- `T_CBWchangeDelayRRC`, in ms. -/
def cbwChangeMs : Nat := 6

@[req "REQ-38133-8.13.2-001" "REQ-38133-8.13A.2-001" "REQ-38133-8.13C.2-001"]
def cbwChangeSlot (n mu rrcMs : Nat) : Nat := n + slots mu (rrcMs + cbwChangeMs)

@[req "REQ-38133-8.13D.2-001"]
def atgCbwClauseApplies (fr1 standalone : Bool) : Bool := fr1 && standalone

@[req "REQ-38133-8.13E.2-001"]
def redCapNtnCbwClause : String := "8.13C.2"

/-! ## Pathloss reference signal (clause 8.14) -/

/-- `n + T_HARQ + 3 ms + NM ceil((5 T_PL-RS + 2 ms) / slot)`; `NM = 1` when the UE does not
maintain the target PL-RS. -/
def plRsSwitchSlot (n tHarq mu tPlRsMs : Nat) (maintained : Bool) : Nat :=
  oldStateUntil n tHarq mu + if maintained then 0 else slots mu (5 * tPlRsMs + 2)

theorem plRs_maintained_faster (n t mu p : Nat) :
    plRsSwitchSlot n t mu p true ≤ plRsSwitchSlot n t mu p false := by
  simp [plRsSwitchSlot]

@[req "REQ-38133-8.14.1-001" "REQ-38133-8.14C.1-001" "REQ-38133-8.14D.1-001"
  "REQ-38133-8.14E.1-001"]
def plRsSwitchInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

@[req "REQ-38133-8.14.3-001" "REQ-38133-8.14C.3-001"]
def plRsKnownSlot (n tHarq mu tPlRsMs : Nat) (maintained : Bool) : Nat :=
  plRsSwitchSlot n tHarq mu tPlRsMs maintained

/-- With low band switching the PCell waits for PL-RS occasions inside the PCell duration;
`K_p = N_total / N_available`, none if no occasion is available. -/
@[req "REQ-38133-8.14.3-002"]
def lowBandScaling (nTotal nAvailable : Nat) : Option (Nat × Nat) :=
  if nAvailable = 0 then none else some (nTotal, nAvailable)

/-- In FR2 with an SSB as target the requirements assume it is maintained. -/
@[req "REQ-38133-8.14.3-003"]
def fr2SsbRequirementsApply (maintained : Bool) : Bool := maintained

@[req "REQ-38133-8.14C.3-002"]
def oldPlRsUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.14D.3-001"]
def atgPlRsApplies (fr1 : Bool) : Bool := fr1

@[req "REQ-38133-8.14E.2-001" "REQ-38133-8.14E.3-001"]
def redCapNtnPlRsClauses : List String := ["8.14C.2", "8.14C.3"]

/-! ## Unified downlink TCI state (clauses 8.15 and 8.15D) -/

@[req "REQ-38133-8.15.1-001" "REQ-38133-8.15D.1-001"]
def unifiedSwitchInTime (elapsed delay : Nat) : Bool := completedInTime elapsed delay

/-- The framework with separate or joint TCI states. -/
@[req "REQ-38133-8.15.1-002" "REQ-38133-8.15D.2-001"]
def unifiedApplies (separate joint : Bool) : Bool := separate || joint

/-- A source RS of another PCI needs that cell to be known. -/
@[req "REQ-38133-8.15.1-003" "REQ-38133-8.15.1-004"]
def otherPciCovered (otherPci cellKnown : Bool) : Bool := !otherPci || cellKnown

@[req "REQ-38133-8.15.1-005" "REQ-38133-8.15D.2-002"]
def unifiedKnownSlot (n tHarq mu firstSsbMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbMs toK

@[req "REQ-38133-8.15.1-006" "REQ-38133-8.15.1-009" "REQ-38133-8.15D.2-003"]
def unifiedOldUntil (n tHarq mu : Nat) : Nat := oldStateUntil n tHarq mu

@[req "REQ-38133-8.15.1-007" "REQ-38133-8.15.1-010" "REQ-38133-8.15D.2-004"]
def unifiedSsbQclOk (typeAorC : Bool) : Bool := ssbQclOk typeAorC

@[req "REQ-38133-8.15.1-008"]
def unifiedUnknownSlot (n tHarq mu l1RsrpMs firstSsbMs : Nat) (toUk : Bool) : Nat :=
  unknownSwitchSlot n tHarq mu l1RsrpMs firstSsbMs toUk

/-- DCI based unified TCI: from the first slot at least `beamAppTime-r17` symbols after the
last symbol of the acknowledgement. -/
def beamAppSlot (ackLastSymbol beamAppSymbols symbolsPerSlot : Nat) : Nat :=
  (ackLastSymbol + beamAppSymbols) / symbolsPerSlot + 1

@[req "REQ-38133-8.15.4-001" "REQ-38133-8.15D.4-001"]
def unifiedDciSlot (ackLastSymbol beamAppSymbols symbolsPerSlot : Nat) : Nat :=
  beamAppSlot ackLastSymbol beamAppSymbols symbolsPerSlot

/-- `T_first-SSB_List` for a list that spans the serving cell and one other PCI. -/
def firstSsbList (twoCells overlapped fr2 : Bool) (sc cdp tSsbSc tSsbCdp : Nat) : Nat :=
  if twoCells && overlapped && fr2 then sc + min tSsbSc tSsbCdp
  else if twoCells && !overlapped then max sc cdp
  else sc

@[req "REQ-38133-8.15.5-001"]
def unifiedListKnownSlot (n tHarq mu firstSsbListMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbListMs toK

@[req "REQ-38133-8.15.5-002"]
def unifiedListMixedSlot (n tHarq mu l1ListMs firstSsbListMs : Nat) (toUk : Bool) : Nat :=
  unknownSwitchSlot n tHarq mu l1ListMs firstSsbListMs toUk

@[req "REQ-38133-8.15D.5-001"]
def atgUnifiedListSlot (n tHarq mu firstSsbListMs : Nat) (toK : Bool) : Nat :=
  knownSwitchSlot n tHarq mu firstSsbListMs toK

example : knownSwitchSlot 10 4 1 20 true = 64 := by decide
example : plRsSwitchSlot 0 4 0 20 false = 109 := by decide

end FiveGLean.TS38133.TciSwitching
