/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SidelinkPsfch

/-!
# TS 38.213 clause 16.3: PSFCH triggering, interlaces, occasions and conflict targets

The PSFCH resource indexing and cyclic shifts are in `SidelinkPsfch`.
-/

namespace FiveGLean.TS38213.PsfchRules

/-! ### What is sent -/

inductive Content | ackNack | nackOnly | conflict
  deriving Repr, DecidableEq

/-- A SCI format scheduling PSSCH can ask for HARQ-ACK (ACK/NACK or NACK only). Scheme 2
inter-UE coordination adds PSFCH with conflict information, on resources indicated by SCI 1-A. -/
@[req "REQ-38213-16.3.0-001" "REQ-38213-16.3.0-002" "REQ-38213-16.3.0-005" "REQ-38213-16.3.0-006"]
def contents (scheme2 : Bool) : List Content :=
  if scheme2 then [.ackNack, .nackOnly, .conflict] else [.ackNack, .nackOnly]

/-- A UE that finds a conflict on a reserved resource reports it in a PSFCH. -/
@[req "REQ-38213-16.3.0-007"]
def sendConflict (scheme2 conflictFound : Bool) : Bool := scheme2 && conflictFound

/-- HARQ feedback is sent when the SCI 2-A/2-B/2-C indicator is 1, unless higher layers say not
to send it. -/
@[req "REQ-38213-16.3.0-009" "REQ-38213-16.3.0-010"]
def sendHarqAck (feedbackIndicator blockedByMac : Bool) : Bool := feedbackIndicator && !blockedByMac

/-! ### Several occasions with shared spectrum access -/

/-- The UE tries the `n` candidate PSFCH slots in order and stops at the first one that the
channel access allows. -/
@[req "REQ-38213-16.3.0-012" "REQ-38213-16.3.0-013" "REQ-38213-16.3.0-108"]
def firstSuccess (slots : List Nat) (n : Nat) (access : Nat → Bool) : Option Nat :=
  (slots.take n).find? access

theorem firstSuccess_earliest (slots : List Nat) (n : Nat) (access : Nat → Bool) (s : Nat)
    (h : firstSuccess slots n access = some s) : access s = true ∧ s ∈ slots.take n :=
  ⟨List.find?_some h, List.mem_of_find?_eq_some h⟩

/-! ### PRB sets and interlaces -/

/-- HARQ-ACK uses `sl-PSFCH-RB-Set` and conflict information `sl-RB-SetPSFCH`; the two sets of
PRBs are expected to be different. -/
@[req "REQ-38213-16.3.0-014" "REQ-38213-16.3.0-015" "REQ-38213-16.3.0-016" "REQ-38213-16.3.0-020"]
def prbSetsDisjoint (harq conflict : List Nat) : Bool := harq.all fun p => !conflict.contains p

/-- With `dedicatedInterlace` one PSFCH takes all PRBs of an interlace of the RB set. -/
@[req "REQ-38213-16.3.0-023" "REQ-38213-16.3.0-024" "REQ-38213-16.3.0-028"]
def interlacePrbs (rbSet : List Nat) (inInterlace : Nat → Bool) : List Nat :=
  rbSet.filter inInterlace

/-- The interlaces used for conflict information and HARQ-ACK must differ. -/
@[req "REQ-38213-16.3.0-026"]
def interlacesDiffer (harq conflict : List Nat) : Bool := prbSetsDisjoint harq conflict

/-- The set of interlaces is indexed in ascending order of the interlace indexes. -/
@[req "REQ-38213-16.3.0-027"]
def orderInterlaces (l : List Nat) : List Nat := l.mergeSort

/-- With `commonInterlace` a subset of a first (common) interlace and a subset of
`N_PRB^PSFCH` PRBs of a second interlace are used; HARQ-ACK and conflict subsets differ. -/
@[req "REQ-38213-16.3.0-032" "REQ-38213-16.3.0-033" "REQ-38213-16.3.0-035"]
def commonInterlacePrbs (commonPart secondPart : List Nat) : List Nat := commonPart ++ secondPart

/-- With `sl-TransmissionStructureForPSFCH` resources are indexed by interlace or PRB subset
first, then RB set, then cyclic shift pair. -/
@[req "REQ-38213-16.3.0-052"]
def interlaceResourceIndex (nSets nRbSets interlace rbSet pair : Nat) : Nat :=
  interlace + nSets * rbSet + nSets * nRbSets * pair

theorem interlaceResourceIndex_lt (nSets nRbSets nPairs i r p : Nat) (hi : i < nSets)
    (hr : r < nRbSets) (hp : p < nPairs) :
    interlaceResourceIndex nSets nRbSets i r p < nSets * nRbSets * nPairs := by
  unfold interlaceResourceIndex
  have h1 : i + nSets * r < nSets * nRbSets := by
    have : nSets * (r + 1) ≤ nSets * nRbSets := Nat.mul_le_mul_left _ hr
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have h2 : nSets * nRbSets * (p + 1) ≤ nSets * nRbSets * nPairs := Nat.mul_le_mul_left _ hp
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

/-- The CP extension before the first PSFCH symbol follows `sl-CPE-StartingPositionPSFCH`. -/
@[req "REQ-38213-16.3.0-054"]
def cpExtensionIndex (configured : Nat) : Nat := configured

/-! ### Cyclic shift table selection -/

inductive Cast | broadcast | groupcast | unicast | groupNackOnly
  deriving Repr, DecidableEq

inductive Sci | a2 (cast : Cast) | b2 | c2
  deriving Repr, DecidableEq

/-- Table 16.3-2 for SCI 2-A with cast type `01` or `10` and for SCI 2-C; Table 16.3-3 for SCI
2-B and SCI 2-A with cast type `11`. -/
@[req "REQ-38213-16.3.0-069"]
def harqTable : Sci → Option Nat
  | .a2 .unicast | .a2 .groupcast | .c2 => some 2
  | .a2 .groupNackOnly | .b2 => some 3
  | .a2 .broadcast => none

/-- Conflict information uses Table 16.3-4; one shift of a cyclic shift pair is applied. -/
@[req "REQ-38213-16.3.0-070" "REQ-38213-16.3.0-071"]
def conflictTable : Nat := 4

/-- The captions of Tables 16.3-2 and 16.3-3 match the reporting kind. -/
@[req "REQ-38213-16.3.0-072" "REQ-38213-16.3.0-075"]
def tableOfContent : Content → Nat
  | .ackNack => 2
  | .nackOnly => 3
  | .conflict => 4

/-! ### Which UE gets the conflict information -/

structure ConflictContext where
  intendedReceiver : Bool
  halfDuplexOk : Bool
  occasionNotPassed : Bool
  receiverFlag : Bool
  indicationUeB : Bool

/-- A first UE informs a second one when it is an intended receiver that cannot receive in the
slot (half duplex), the PSFCH occasion is not passed, the flag in SCI 1-A is set if
`sl-IndicationUE-B` is enabled, and it decides to send. -/
@[req "REQ-38213-16.3.0-081" "REQ-38213-16.3.0-082" "REQ-38213-16.3.0-083" "REQ-38213-16.3.0-084"]
def halfDuplexTarget (c : ConflictContext) : Bool :=
  c.intendedReceiver && c.halfDuplexOk && c.occasionNotPassed &&
    (!c.indicationUeB || c.receiverFlag)

@[req "REQ-38213-16.3.0-085" "REQ-38213-16.3.0-086"]
def informs (c : ConflictContext) (decides : Bool) : Bool := halfDuplexTarget c && decides

/-- Condition on two reserved resources: the first UE was indicated both (at least one with
`sl-TypeUE-A`), the two overlap in time and frequency, and the occasions of both UEs are not
passed. -/
@[req "REQ-38213-16.3.0-087" "REQ-38213-16.3.0-088" "REQ-38213-16.3.0-089" "REQ-38213-16.3.0-091"]
def overlapCase (typeUeA first second overlap : Bool) : Bool :=
  (if typeUeA then first || second else first && second) && overlap

@[req "REQ-38213-16.3.0-092" "REQ-38213-16.3.0-093" "REQ-38213-16.3.0-094"]
def timely (notPassed flagOk : Bool × Bool) (receivedInTime : Bool × Bool) : Bool :=
  notPassed.1 && notPassed.2 && flagOk.1 && flagOk.2 && receivedInTime.1 && receivedInTime.2

inductive Condition | rsrpThreshold | rsrpDifference
  deriving Repr, DecidableEq

/-- `sl-OptionForCondition2-A-1` configures how a conflict of reserved resources is determined:
by an RSRP threshold or by an RSRP difference. -/
@[req "REQ-38213-16.3.0-097"]
def conflict (rule : Condition) (other intended bound : Int) : Bool :=
  match rule with
  | .rsrpThreshold => Sidelink.conflictByThreshold other bound
  | .rsrpDifference => Sidelink.conflictByDelta other intended bound

/-! ### Conflict PSFCH occasion -/

inductive Anchor | sciReception | reservedResource
  deriving Repr, DecidableEq

/-- The slot of a conflict PSFCH follows `sl-PSFCH-Occasion`: `0` counts from the PSCCH
reception, `1` from the slot of the reserved resource. -/
@[req "REQ-38213-16.3.0-046" "REQ-38213-16.3.0-051" "REQ-38213-16.3.0-104" "REQ-38213-16.3.0-105"]
def occasionAnchor (slOccasionOne : Bool) : Anchor :=
  if slOccasionOne then .reservedResource else .sciReception

/-- With `0`, a slot within the `N_occasion` candidates is used only when it is at least `T3`
slots before the resource. -/
@[req "REQ-38213-16.3.0-109"]
def usableFromSci (slot resource t3 : Nat) : Bool := Sidelink.conflictTimely slot resource t3

/-- With `1`, without shared spectrum the latest PSFCH slot that is at least `T3` slots before
the resource; with shared spectrum the latest `n` such slots, in ascending order. -/
@[req "REQ-38213-16.3.0-110" "REQ-38213-16.3.0-111" "REQ-38213-16.3.0-113"]
def latestSlots (slots : List Nat) (resource t3 n : Nat) : List Nat :=
  let ok := slots.filter fun s => Sidelink.conflictTimely s resource t3
  ok.drop (ok.length - n)

theorem latestSlots_length (slots : List Nat) (r t n : Nat) : (latestSlots slots r t n).length ≤ n := by
  simp only [latestSlots, List.length_drop]
  omega

theorem latestSlots_timely (slots : List Nat) (r t n s : Nat) (h : s ∈ latestSlots slots r t n) :
    s + t ≤ r := by
  have h' := List.mem_of_mem_drop h
  rw [List.mem_filter] at h'
  exact of_decide_eq_true h'.2

/-- A candidate slot is used only when it is at least `sl-MinTimeGapPSFCH` slots after the PSCCH
reception that carried SCI 1-A. -/
@[req "REQ-38213-16.3.0-114"]
def afterMinGap (slot pscchSlot gap : Nat) : Bool := decide (pscchSlot + gap ≤ slot)

end FiveGLean.TS38213.PsfchRules
