/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Contention

/-!
# TS 37.213 clause 4.2: uplink channel access

Which access type an UL transmission uses, the rules for consecutive
transmissions and for keeping or terminating an ongoing procedure, the
conditions under which the base station may indicate Type 2 access, and UL
access on several channels. Sensing results, DCI fields and higher layer
parameters are inputs.
-/

namespace FiveGLean.TS37213

/-! ## Scope (4.2) -/

/-- A UE uses the procedures of clause 4.2 unless access is semi-static. -/
@[req "REQ-37213-4.2-001" "REQ-37213-4.2-003"]
def usesUlProcedures (semiStatic : Bool) : Bool := !semiStatic

/-- What the physical layer reports to higher layers. -/
inductive L1Report | ok | channelAccessFailure
  deriving DecidableEq, Repr

/-- A UE that fails to access before an intended UL transmission reports a
channel access failure. -/
@[req "REQ-37213-4.2-004" "REQ-37213-4.3.1-003" "REQ-37213-4.5-009"]
def reportAccess (accessed : Bool) : L1Report := if accessed then .ok else .channelAccessFailure

/-! ## Choosing the access type (4.2.1) -/

/-- The UL access types. -/
inductive UlType | type1 | type2a | type2b | type2c
  deriving DecidableEq, Repr

/-- What a UE is about to transmit. -/
inductive UlKind
  /-- PUSCH scheduled by a UL grant. -/
  | grantPusch
  /-- Autonomous or configured grant PUSCH. -/
  | configuredPusch
  /-- SRS without PUSCH, triggered by a DL assignment without PUCCH. -/
  | srsOnly
  | pucch
  /-- PRACH or PUSCH without user data of random access that initiates an
  occupancy. -/
  | randomAccess
  deriving DecidableEq, Repr

/-- The access type: the indicated one when there is one (PUSCH grant, DL grant
or RAR), else Type 1. -/
@[req "REQ-37213-4.2.1-004" "REQ-37213-4.2.1-006" "REQ-37213-4.2.1-009" "REQ-37213-4.2.1-015"]
def ulAccessType (kind : UlKind) (indicated : Option UlType) : UlType :=
  match kind with
  | .grantPusch | .srsOnly | .pucch => indicated.getD .type1
  | .configuredPusch | .randomAccess => .type1

/-- Type 1 is the default: configured PUSCH, SRS without PUSCH, PUCCH and random
access related transmissions that initiate an occupancy. -/
@[req "REQ-37213-4.2.1-005" "REQ-37213-4.2.1-007" "REQ-37213-4.2.1-014" "REQ-37213-4.2.1-017"]
def defaultsToType1 (kind : UlKind) : Bool := ulAccessType kind none == .type1

theorem all_default_type1 (k : UlKind) : defaultsToType1 k = true := by cases k <;> rfl

/-- The two types of UL access procedure. -/
@[req "REQ-37213-4.2.1-001" "REQ-37213-4.2.1-002" "REQ-37213-4.2.1-003"]
def isType2 : UlType → Bool
  | .type1 => false
  | _ => true

/-- A UE indicated by an eNB to use Type 2 follows Type 2A. -/
@[req "REQ-37213-4.2.1.2-002" "REQ-37213-4.2.1.2.1-001" "REQ-37213-4.2.1.2.2-001"]
def enbUlType2 : UlType := .type2a

/-- The priority class when none is indicated or stated otherwise: class 1 for
SRS without PUSCH, for PUCCH, PUSCH without UL-SCH and PRACH. -/
@[req "REQ-37213-4.2.1-008" "REQ-37213-4.2.1-016" "REQ-37213-4.2.1-018"]
def fixedClass (kind : UlKind) (withUlSch : Bool) : Option Capc :=
  match kind with
  | .srsOnly | .pucch => some .p1
  | .randomAccess => some .p1
  | .grantPusch | .configuredPusch => if withUlSch then none else some .p1

/-- The class of a PUSCH with user data: indicated if present, else determined
as for configured grant PUSCH (clause 5.6.2 of TS 38.300, given as input). -/
@[req "REQ-37213-4.2.1-019" "REQ-37213-4.2.1-020"]
def puschClass (indicated : Option Capc) (fromHigherLayers : Capc) : Capc :=
  indicated.getD fromHigherLayers

/-- With Type 2 and no indicated class, the UE assumes the gNB used class 4. -/
@[req "REQ-37213-4.2.1-021"]
def assumedGnbClass (indicated : Option Capc) : Capc := indicated.getD .p4

/-- A UE scheduled PUSCH and SRS back to back that cannot access for the PUSCH
attempts the SRS with the SRS procedure. -/
@[req "REQ-37213-4.2.1-010"]
def afterPuschFailure (srsContiguous : Bool) : Option UlType :=
  if srsContiguous then some (ulAccessType .srsOnly none) else none

/-- A later transmission of one DCI after the UE stopped the previous one. -/
structure LaterUl where
  /-- Sensed continuously idle since the UE stopped. -/
  idleSinceStop : Bool
  withinGnbCot : Bool
  deriving Repr

/-- Non-contiguous transmissions of one DCI: the first uses the indicated type;
a later one may use Type 2 or 2A if the channel stayed idle and it lies in the
gNB occupancy, otherwise Type 1; in both cases without CP extension. The result
is `(allowedTypes, cpExtension)`. -/
@[req "REQ-37213-4.2.1-011" "REQ-37213-4.2.1-012" "REQ-37213-4.2.1-013"]
def laterTransmission (l : LaterUl) : List UlType × Bool :=
  if l.idleSinceStop && l.withinGnbCot then ([.type2a, .type2b, .type2c], false)
  else ([.type1], false)

/-- The total occupancy of autonomous UL, including a following DL transmission
when COT sharing is indicated, does not exceed `T_ulmcot,p`. -/
@[req "REQ-37213-4.2.1-023"]
def aulOccupancyOk (mcotMs ulUs dlUs : Nat) (sharing : Bool) : Bool :=
  decide (ulUs + (if sharing then dlUs else 0) ≤ 1000 * mcotMs)

/-- The transmissions that may use Type 1: PUSCH or SRS scheduled or configured
by the base station, PUCCH scheduled or configured by the gNB, and random access
related transmissions. -/
@[req "REQ-37213-4.2.1.1-001" "REQ-37213-4.2.1.1-002" "REQ-37213-4.2.1.1-003"
  "REQ-37213-4.2.1.1-004"]
def ulType1Applies (kind : UlKind) (byGnb : Bool) : Bool :=
  match kind with
  | .grantPusch | .configuredPusch | .srsOnly => true
  | .pucch => byGnb
  | .randomAccess => true

/-- Random access transmissions use Type 1 whoever schedules them. -/
@[req "REQ-37213-4.2.1.1-005"]
def ulType1ForRandomAccess (byGnb : Bool) : Bool := ulType1Applies .randomAccess byGnb

/-- Steps 3, 5 and 6 of the UL procedure are those of the common machine with
the UL defer duration. -/
@[req "REQ-37213-4.2.1.1-010" "REQ-37213-4.2.1.1-012" "REQ-37213-4.2.1.1-013"]
def ulStep (p : Capc) (s : LbtState) (o : Obs) : LbtState := lbtStep (deferSlots (ulRow p).mp) s o

/-! ## Common DCI (4.2.1.0.0) -/

/-- 'UL duration and offset' of DCI 1C in subframe `n`: offset `l`, duration `d`. -/
structure UlWindow where
  n : Nat
  l : Nat
  d : Nat
  deriving Repr

/-- Subframes `n + l + i` with `i < d`. -/
@[req "REQ-37213-4.2.1.0.0-001" "REQ-37213-4.2.1.0.0-002"]
def UlWindow.contains (w : UlWindow) (sf : Nat) : Bool :=
  decide (w.n + w.l ≤ sf) && decide (sf < w.n + w.l + w.d)

/-- A scheduled transmission may use Type 2 in the window if it ends in or
before subframe `n + l + d - 1`. -/
def scheduledMayType2 (w : UlWindow) (sf endSf : Nat) : Bool :=
  w.contains sf && decide (endSf ≤ w.n + w.l + w.d - 1)

/-- Autonomous UL with the sharing indication `1` may use Type 2 (any class) in
the window when it is contiguous and ends inside it. -/
@[req "REQ-37213-4.2.1.0.0-003"]
def autonomousMayType2 (w : UlWindow) (sharingAul contiguous : Bool) (sf endSf : Nat) : Bool :=
  sharingAul && contiguous && scheduledMayType2 w sf endSf

/-- With the indication `0`, no autonomous UL in the window. -/
@[req "REQ-37213-4.2.1.0.0-004"]
def autonomousForbidden (w : UlWindow) (sharingAul : Bool) (sf : Nat) : Bool :=
  !sharingAul && w.contains sf

/-- Remaining gNB occupancy from DCI 2_0: within it a Type 1 UE may switch to
Type 2A, and configured PUSCH may assume any class. -/
@[req "REQ-37213-4.2.1.0.0-005" "REQ-37213-4.2.1.0.0-006" "REQ-37213-4.2.1.0.0-007"]
def switchInRemainingCot (inTimeAndFreq : Bool) (t : UlType) : List UlType :=
  if inTimeAndFreq && t == .type1 then [.type1, .type2a] else [t]

/-! ## Consecutive transmissions (4.2.1.0.1) -/

/-- The type to try for the next transmission of a set after failing with `t`:
the indicated type again, except 2B which is followed by 2A. -/
@[req "REQ-37213-4.2.1.0.1-001" "REQ-37213-4.2.1.0.1-002" "REQ-37213-4.2.1.0.1-003"
  "REQ-37213-4.2.1.0.1-004"]
def nextAttemptType (failed indicatedForNext : UlType) : UlType :=
  if failed == .type2b then .type2a else indicatedForNext

/-- Only the first transmission after accessing the channel may carry a CP
extension. -/
@[req "REQ-37213-4.2.1.0.1-005" "REQ-37213-4.3.2-002"]
def cpExtensionAllowed (indexAfterAccess : Nat) : Bool := indexAfterAccess == 0

/-- After transmitting one of a set of back-to-back transmissions, the UE may
continue with the rest. -/
@[req "REQ-37213-4.2.1.0.1-006" "REQ-37213-4.2.1.0.1-009" "REQ-37213-4.3.2-003"]
def mayContinueSet (accessedAndSent : Bool) (gapsNone : Bool) : Bool := accessedAndSent && gapsNone

/-- Occasions of configured transmissions: the UE tries each with Type 1 until
one succeeds, then continues. The result is the index of the first successful
occasion. -/
@[req "REQ-37213-4.2.1.0.1-007" "REQ-37213-4.2.1.0.1-008"]
def firstOccasion (accessOk : List Bool) : Option Nat :=
  accessOk.findIdx? id

/-- Consecutive transmissions without gaps get one access type, except when the
first is 2B or 2C. -/
@[req "REQ-37213-4.2.1.0.1-010"]
def consistentTypes : List UlType → Bool
  | [] => true
  | t :: ts => t == .type2b || t == .type2c || ts.all (· == t)

/-! ### Multiple starting positions (eNB scheduled, PUSCH Mode 1) -/

/-- With Type 1, after failing at the indicated position the UE tries again at
symbol 7 of the same subframe, without limit on the number of attempts. -/
@[req "REQ-37213-4.2.1.0.1-011" "REQ-37213-4.2.1.0.1-012" "REQ-37213-4.2.1.0.1-013"]
def type1NextSymbol (failedAt : Nat) : Option Nat := if failedAt < 7 then some 7 else none

/-- With Type 2 the UE may try symbol 7, at most `w + 1` attempts over the `w`
consecutively scheduled subframes. -/
@[req "REQ-37213-4.2.1.0.1-014" "REQ-37213-4.2.1.0.1-015"]
def type2MayAttempt (attemptsMade w : Nat) : Bool := decide (attemptsMade < w + 1)

/-! ### Pauses -/

/-- Resuming after a pause inside a set: continuously idle allows Type 2 or 2A
without CP extension, otherwise Type 1 with the class of the DCI. -/
@[req "REQ-37213-4.2.1.0.1-016" "REQ-37213-4.2.1.0.1-017" "REQ-37213-4.2.1.0.1-018"]
def resumeAfterPause (continuouslyIdle : Bool) (dciClass : Capc) : UlType × Option Capc :=
  if continuouslyIdle then (.type2a, none) else (.type1, some dciClass)

/-! ### Scheduled UL after autonomous or configured UL -/

/-- What the UE does with its ongoing autonomous or configured grant
transmission. -/
inductive Takeover
  /-- Go on without a gap. -/
  | continueWithoutGap
  /-- Stop the ongoing transmission first. -/
  | terminate
  deriving DecidableEq, Repr

/-- Autonomous UL on a channel that receives a grant from another channel is
stopped at least one subframe before. -/
@[req "REQ-37213-4.2.1.0.1-019" "REQ-37213-4.2.1.0.1-020"]
def aulOnOtherChannel (grantOnSameChannel : Bool) : Option Takeover :=
  if grantOnSameChannel then none else some .terminate

/-- Conditions to continue from autonomous UL into a granted PUSCH. -/
structure AulGrant where
  /-- The granted subframe occupies all `N_RB` and starts at symbol zero. -/
  fullAndSymbolZero : Bool
  aulType1Before : Bool
  aulClass : Capc
  grantClass : Capc
  totalUs : Nat
  noOtherTech : Bool
  deriving Repr

/-- Continue without a gap if the autonomous class value is at least the one of
the grant and the total stays within the MCOT of the autonomous class;
otherwise terminate. -/
@[req "REQ-37213-4.2.1.0.1-021" "REQ-37213-4.2.1.0.1-022" "REQ-37213-4.2.1.0.1-023"]
def aulTakeover (g : AulGrant) : Takeover :=
  if g.fullAndSymbolZero && g.aulType1Before && decide (g.grantClass.val ≤ g.aulClass.val) &&
     withinMcot (ulMcotMs g.aulClass g.noOtherTech) g.totalUs
  then .continueWithoutGap else .terminate

/-- Conditions to continue from configured grant UL into scheduled UL. -/
structure CgSched where
  /-- The scheduled transmission uses all RBs of the channels of the configured
  one, or of a subset of them. -/
  coversChannels : Bool
  cgClass : Capc
  schedClass : Capc
  totalUs : Nat
  noOtherTech : Bool
  /-- The UE can still stop the configured grant transmission. -/
  canTerminate : Bool
  deriving Repr

/-- The three outcomes for configured grant followed by scheduled UL. -/
inductive CgOutcome
  | continueDirectly
  /-- Drop the configured grant symbols and access for the scheduled one. -/
  | dropCgThenAccess
  /-- The UE cannot terminate, so it ignores the scheduling DCI. -/
  | ignoreDci
  deriving DecidableEq, Repr

/-- The rule for configured grant followed by scheduled UL. -/
@[req "REQ-37213-4.2.1.0.1-024" "REQ-37213-4.2.1.0.1-025" "REQ-37213-4.2.1.0.1-026"
  "REQ-37213-4.2.1.0.1-027"]
def cgTakeover (c : CgSched) : CgOutcome :=
  if c.coversChannels && decide (c.schedClass.val ≤ c.cgClass.val) &&
     withinMcot (ulMcotMs c.cgClass c.noOtherTech) c.totalUs
  then .continueDirectly
  else if c.canTerminate then .dropCgThenAccess else .ignoreDci

/-- The dropping of symbols follows the timeline of TS 38.213 clause 11.1
relative to the last CORESET symbol of the scheduling DCI: symbols before
`coresetEnd + tProc` cannot be dropped. -/
@[req "REQ-37213-4.2.1.0.1-028"]
def droppableSymbols (coresetEnd tProc i : Nat) : List Nat :=
  (List.range i).filter (fun s => decide (coresetEnd + tProc ≤ s))

/-- If the UE cannot terminate, it ignores the DCI. -/
@[req "REQ-37213-4.2.1.0.1-029"]
def ignoresDci (c : CgSched) : Bool := cgTakeover c == .ignoreDci

/-! ## Keeping an ongoing Type 1 procedure (4.2.1.0.2) -/

/-- What to do with an ongoing Type 1 procedure with class `p1` when a DCI
schedules a transmission with class `p2`. -/
inductive Ongoing | useForDci | terminate
  deriving DecidableEq, Repr

/-- A PUSCH uses the ongoing procedure iff the class of the ongoing one is at
least the class of the DCI. -/
@[req "REQ-37213-4.2.1.0.2-001" "REQ-37213-4.2.1.0.2-002" "REQ-37213-4.2.1.0.2-003"]
def ongoingForPusch (ongoing dci : Capc) : Ongoing :=
  if dci.val ≤ ongoing.val then .useForDci else .terminate

/-- A PUCCH may use the ongoing procedure. -/
@[req "REQ-37213-4.2.1.0.2-004"]
def ongoingForPucch (_ongoing : Capc) : Ongoing := .useForDci

/-! ## Indicating Type 2 (4.2.1.0.3) -/

/-- `T_g`: the total duration of the gaps longer than 25 µs. -/
@[req "REQ-37213-4.2.1.0.3-006"]
def tg (gaps : List Nat) : Nat := (gaps.filter (fun g => decide (25 < g))).sum

/-- `T_CO = T_mcot,p + T_g` in µs, with `T_mcot,p` determined as in clause
4.1.1. -/
@[req "REQ-37213-4.2.1.0.3-003" "REQ-37213-4.2.1.0.3-005"]
def tco (p : Capc) (noOtherTech : Bool) (gaps : List Nat) : Nat :=
  1000 * dlMcotMs p noOtherTech + tg gaps

/-- The UL transmissions lie within `[t0, t0 + T_CO]`, where `t0` is the start of
the base station transmission after clause 4.1.1. -/
@[req "REQ-37213-4.2.1.0.3-002" "REQ-37213-4.2.1.0.3-004"]
def inSharingWindow (t0 tcoUs : Nat) (uls : List Tx) : Bool :=
  uls.all (fun u => decide (t0 ≤ u.start) && decide (u.stop ≤ t0 + tcoUs))

/-- The state of the base station when it wants to indicate Type 2. -/
structure IndicationState where
  accessedByType1OrMulti : Bool
  /-- eNB only: indication by 'UL duration and offset'. -/
  usedUlDurationOffset : Bool := false
  /-- eNB only: AUL with 'COT sharing indication for AUL'. -/
  aulSharing : Bool := false
  usedLargestClass : Bool := false
  includesPdsch : Bool := false
  /-- A preceding transmission of the base station on the channel is followed by
  Type 2A after 25 µs. -/
  followsDlAfter25 : Bool := false
  deriving Repr

/-- The cases in which Type 2 may be indicated. -/
@[req "REQ-37213-4.2.1.0.3-001" "REQ-37213-4.2.1.0.3-007" "REQ-37213-4.2.1.0.3-008"
  "REQ-37213-4.2.1.0.3-009"]
def mayIndicateType2 (s : IndicationState) : Bool :=
  s.accessedByType1OrMulti || s.usedUlDurationOffset || s.followsDlAfter25

/-- The autonomous UL case needs the largest class and PDSCH. -/
@[req "REQ-37213-4.2.1.0.3-010"]
def mayIndicateType2Aul (s : IndicationState) : Bool :=
  s.aulSharing && s.accessedByType1OrMulti && s.usedLargestClass && s.includesPdsch

/-- A UL transmission after a base station transmission with a 25 µs gap. -/
@[req "REQ-37213-4.2.1.0.3-011" "REQ-37213-4.2.1.0.3-013"]
def ulAfterDlType2a (gapUs : Nat) : Option UlType := if 25 ≤ gapUs then some .type2a else none

/-- Within the window, UL transmissions that can be contiguous are scheduled
without gaps. -/
@[req "REQ-37213-4.2.1.0.3-012"]
def scheduledContiguously : List Tx → Bool
  | a :: b :: rest => (a.stop == b.start) && scheduledContiguously (b :: rest)
  | _ => true

/-- With a Type 2 indication the DCI carries the class used to get the
channel. -/
@[req "REQ-37213-4.2.1.0.3-014"]
def dciClassOfIndication (usedClass : Capc) : Capc := usedClass

/-- The Type 2 the gNB may indicate for a gap: 2A from 25 µs, 2B for 16 µs, 2C
up to 16 µs. -/
@[req "REQ-37213-4.2.1.0.3-015"]
def indicableType2 (gap : Nat) : List UlType :=
  (if 25 ≤ gap then [.type2a] else []) ++ (if gap = 16 then [.type2b] else []) ++
  (if gap ≤ 16 then [.type2c] else [])

/-! ## Multiple channels (4.2.1.0.4) -/

/-- State of a UL transmission on several channels that start together. -/
structure UlMulti where
  channels : List Nat
  /-- The channel chosen at random, on which Type 1 is run. -/
  primary : Nat
  /-- The set is in one of the channel frequency sets of the RF specifications. -/
  inRasterSet : Bool
  deriving Repr

/-- The multi channel case applies to transmissions that start at the same time,
scheduled or configured. -/
@[req "REQ-37213-4.2.1.0.4-001" "REQ-37213-4.2.1.0.4-002" "REQ-37213-4.2.1.0.4-003"
  "REQ-37213-4.2.1.0.4-004"]
def startsTogether (starts : List Nat) : Bool :=
  match starts with
  | [] => true
  | s :: rest => rest.all (· == s)

/-- The primary channel is drawn uniformly before any Type 1 procedure. -/
@[req "REQ-37213-4.2.1.0.4-010"]
def choosePrimary (channels : List Nat) (random : Nat) : Option Nat :=
  channels[random % channels.length]?

/-- How to access a channel of the set: Type 2A on a non-primary channel right
before the transmission on the primary one is allowed once the primary was
accessed with Type 1 and the set is valid; otherwise Type 1. -/
@[req "REQ-37213-4.2.1.0.4-005" "REQ-37213-4.2.1.0.4-006" "REQ-37213-4.2.1.0.4-007"
  "REQ-37213-4.2.1.0.4-011"]
def channelTypes (m : UlMulti) (c : Nat) (primaryAccessed : Bool) : List UlType :=
  if c ≠ m.primary ∧ m.inRasterSet ∧ primaryAccessed then [.type2a, .type1] else [.type1]

/-- Type 2A is performed immediately before the transmission on the primary
channel, which was accessed with Type 1. -/
@[req "REQ-37213-4.2.1.0.4-008" "REQ-37213-4.2.1.0.4-009"]
def secondaryOk (primaryType1Ok type2aImmediatelyBefore type2aIdle' : Bool) : Bool :=
  primaryType1Ok && type2aImmediatelyBefore && type2aIdle'

/-- Within a carrier: without all channels (or, without intra-cell guard bands,
all channels of the bandwidth part) nothing is transmitted. -/
@[req "REQ-37213-4.2.1.0.4-012" "REQ-37213-4.2.1.0.4-013"]
def ulCarrierTransmit (ok : List Bool) : Bool := ok.all id

end FiveGLean.TS37213
