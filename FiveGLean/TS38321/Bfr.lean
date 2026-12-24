/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.MacMisc

/-!
# TS 38.321 clause 5.17: beam failure detection and recovery

In plain words: the physical layer tells the MAC entity each time the
monitored beams look bad (a beam failure instance). The MAC entity counts the
instances (`BFI_COUNTER`); if the count reaches `beamFailureInstanceMaxCount`
before a timer (`beamFailureDetectionTimer`) clears it, a beam failure is
declared. On an SpCell this starts a Random Access procedure to tell the gNB
which new beam to use; on an SCell it triggers a MAC CE (or a scheduling
request if there is no uplink room) carrying the candidate beam. A cell may
have two sets of reference signals (BFD-RS sets) counted separately.

The entity is a `TimedMachine` (docs/LTS.md), one tick is 1 ms, one timer per
BFD-RS set. Sets are numbered 0 and 1; a cell with a single set uses set 0.

Main theorems:

* `bfi_reaches_max_triggers`: a beam failure instance that brings
  `BFI_COUNTER` to `beamFailureInstanceMaxCount` makes the entity act
  (trigger BFR, initiate Random Access, or indicate the PSCell failure).
* `bfi_below_max_silent`: below the maximum the entity only counts.
* `timer_expiry_resets`: expiry of `beamFailureDetectionTimer` resets the
  counter.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Kind of Serving Cell for beam failure handling. -/
inductive BfrCellKind where
  | spCell
  | pscellWithDeactivatedScg
  | scell
  deriving Repr, DecidableEq, Inhabited

/-- Configuration (clause 5.17). -/
structure BfrConfig where
  kind : BfrCellKind := .spCell
  /-- Two BFD-RS sets configured on the active DL BWP. -/
  twoSets : Bool := false
  beamFailureInstanceMaxCount : Nat := 3
  /-- `beamFailureDetectionTimer` in ms. -/
  beamFailureDetectionTimer : Nat := 10
  /-- The MAC entity is that of an NCR-MT. -/
  ncrMt : Bool := false
  /-- The beam failure recovery procedure is configured by RRC for the Serving Cell
  or the BFD-RS set; without it no beam failure instance is counted (clause 5.17). -/
  configured : Bool := true
  /-- The same for the second BFD-RS set, when `twoSets`; `configured` then is the
  first set's. -/
  configured1 : Bool := true
  deriving Repr, Inhabited

/-- Whether the beam failure recovery procedure is configured for BFD-RS set `i`
(the only set unless `twoSets`). -/
def BfrConfig.setConfigured (cfg : BfrConfig) (i : Fin 2) : Bool :=
  if cfg.twoSets && i = 1 then cfg.configured1 else cfg.configured

/-- One `beamFailureDetectionTimer` per BFD-RS set. -/
inductive BfrTimer where
  | beamFailureDetectionTimer (set : Fin 2)
  deriving Repr, DecidableEq, Inhabited

instance : Enum BfrTimer where
  all := [.beamFailureDetectionTimer 0, .beamFailureDetectionTimer 1]
  complete t := by cases t with | beamFailureDetectionTimer g => revert g; decide
  nodup := by decide

/-- Per-set state: `BFI_COUNTER` and whether a BFR is triggered. -/
structure BfdUnit where
  counter : Nat := 0
  triggered : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- State. -/
structure BfrState where
  u0 : BfdUnit := {}
  u1 : BfdUnit := {}
  /-- Beam failure of the PSCell was indicated since the SCG was deactivated
  (or last reconfigured with BFD-RS). -/
  pscellIndicated : Bool := false
  deriving Repr, Inhabited

def BfrState.get (s : BfrState) (i : Fin 2) : BfdUnit := if i = 0 then s.u0 else s.u1

def BfrState.set (s : BfrState) (i : Fin 2) (u : BfdUnit) : BfrState :=
  if i = 0 then { s with u0 := u } else { s with u1 := u }

/-- Inputs. -/
inductive BfrInput where
  /-- Beam failure instance indication from lower layers for BFD-RS set `i`. -/
  | beamFailureInstance (i : Fin 2)
  /-- `beamFailureDetectionTimer`, `beamFailureInstanceMaxCount` or a BFD
  reference signal of a set is reconfigured, or its reference signals changed
  (also by the BFD-RS Indication MAC CE). `bfdRs`: the reference signals used
  for beam failure detection were reconfigured (clause 5.17: a PSCell beam
  failure may then be indicated again). -/
  | reconfigured (i : Fin 2) (bfdRs : Bool := false)
  /-- The SCG associated with the PSCell is deactivated. -/
  | scgDeactivated
  /-- The Random Access procedure initiated for beam failure recovery
  completed successfully (SpCell; for both sets when two are configured). -/
  | raSuccess
  /-- PDCCH addressed to the C-RNTI with an uplink grant for a new transmission
  for the HARQ process of the BFR MAC CE (or Enhanced BFR MAC CE of set `i`). -/
  | ceGrantNewTx (i : Fin 2)
  /-- The SCell is deactivated (clause 5.9). -/
  | scellDeactivated
  /-- `beamFailureRecoveryConfig` reconfigured during an ongoing Random Access
  procedure for beam failure recovery of the SpCell. -/
  | bfrConfigReconfigured (raOngoingForBfr : Bool)
  deriving Repr, DecidableEq

/-- Outputs. -/
inductive BfrOutput where
  | triggerBfr (set : Fin 2)
  | initiateRandomAccess (bothSets : Bool)
  | indicatePscellBeamFailure
  | ncrCeaseForwarding
  | ncrResumeForwarding
  | stopBeamFailureRecoveryTimer
  | recoverySuccessful (set : Option (Fin 2))
  | cancelBfr (set : Option (Fin 2))
  | stopRandomAccess
  deriving Repr, DecidableEq

abbrev BfrStep := BfrState × List (TimerCmd BfrTimer) × List BfrOutput

/-- For a Serving Cell configured with two BFD-RS sets: (re)start the
`beamFailureDetectionTimer` and increment `BFI_COUNTER` of the set (clause 5.17). -/
def onBfiTwoSetsCount (cfg : BfrConfig) (s : BfrState) (i : Fin 2) :
    BfrState × List (TimerCmd BfrTimer) × Nat :=
  let u := s.get i
  let c := u.counter + 1
  let tmr : List (TimerCmd BfrTimer) := [.start (.beamFailureDetectionTimer i) cfg.beamFailureDetectionTimer]
  let reached := decide (c ≥ cfg.beamFailureInstanceMaxCount)
  let u' := { u with counter := c, triggered := u.triggered || reached }
  (s.set i u', tmr, c)

/-- For a Serving Cell configured with two BFD-RS sets: trigger a BFR for set `i` when its
counter reached the maximum, and initiate Random Access on the SpCell when both sets are
triggered (clause 5.17). -/
def onBfiTwoSetsTrigger (cfg : BfrConfig) (s' : BfrState) (i : Fin 2) (reached : Bool) :
    List BfrOutput :=
  let both := (s'.u0.triggered && s'.u1.triggered) && cfg.kind == .spCell
  (if reached then [BfrOutput.triggerBfr i] else []) ++
  (if both && reached then [.initiateRandomAccess true] else [])

/-- For a Serving Cell with one BFD-RS set: (re)start the `beamFailureDetectionTimer` and
increment `BFI_COUNTER` by 1 (clause 5.17). -/
def onBfiOneSetCount (cfg : BfrConfig) (s : BfrState) :
    BfrState × List (TimerCmd BfrTimer) × Nat :=
  let u := s.get 0
  let c := u.counter + 1
  let tmr : List (TimerCmd BfrTimer) := [.start (.beamFailureDetectionTimer 0) cfg.beamFailureDetectionTimer]
  (s.set 0 { u with counter := c }, tmr, c)

/-- For a Serving Cell with one BFD-RS set, once `BFI_COUNTER >= beamFailureInstanceMaxCount`:
trigger a BFR on an SCell, indicate beam failure to upper layers on a PSCell with deactivated
SCG (if not yet indicated), or initiate Random Access on the SpCell (and cease forwarding for
an NCR-MT) (clause 5.17). -/
def onBfiOneSetAction (cfg : BfrConfig) (s' : BfrState) (tmr : List (TimerCmd BfrTimer)) :
    BfrStep :=
  let u' := s'.get 0
  match cfg.kind with
  | .scell => ({ s' with u0 := { u' with triggered := true } }, tmr, [.triggerBfr 0])
  | .pscellWithDeactivatedScg =>
    if s'.pscellIndicated then (s', tmr, [])
    else ({ s' with pscellIndicated := true }, tmr, [.indicatePscellBeamFailure])
  | .spCell =>
    (s', tmr, [.initiateRandomAccess false] ++ (if cfg.ncrMt then [.ncrCeaseForwarding] else []))

/-- Reaction to a beam failure instance on set `i`. -/
def onBfi (cfg : BfrConfig) (s : BfrState) (i : Fin 2) : BfrStep :=
  if cfg.twoSets then
    let (s', tmr, c) := onBfiTwoSetsCount cfg s i
    let reached := decide (c ≥ cfg.beamFailureInstanceMaxCount)
    (s', tmr, onBfiTwoSetsTrigger cfg s' i reached)
  else
    let (s', tmr, c) := onBfiOneSetCount cfg s
    if decide (c ≥ cfg.beamFailureInstanceMaxCount) then onBfiOneSetAction cfg s' tmr
    else (s', tmr, [])

/-- On successful Random Access initiated for beam failure recovery of the SpCell: reset
`BFI_COUNTER` of each BFD-RS set to 0, stop `beamFailureRecoveryTimer`, resume NCR-Fwd
forwarding when applicable, and consider BFR successfully completed (clause 5.17). -/
def bfrOnRaSuccess (cfg : BfrConfig) (s : BfrState) : BfrStep :=
  ({ s with u0 := { counter := 0, triggered := false },
            u1 := if cfg.twoSets then { counter := 0, triggered := false } else s.u1 },
   [], [.stopBeamFailureRecoveryTimer] ++ (if cfg.ncrMt then [.ncrResumeForwarding] else []) ++
       [.recoverySuccessful none])

/-- Reset `BFI_COUNTER` of the BFD-RS set to 0 (and clear `pscellIndicated` when BFD-RS was
reconfigured). -/
def bfrOnReconfigured (cfg : BfrConfig) (s : BfrState) (i : Fin 2) (bfdRs : Bool) : BfrStep :=
  let i := if cfg.twoSets then i else 0
  let s1 := if bfdRs then { s with pscellIndicated := false } else s
  (s1.set i { s1.get i with counter := 0 }, [], [])

/-- `BFI_COUNTER` of the BFD-RS set is set to 0 when its `beamFailureDetectionTimer` expires,
and when the detection parameters or reference signals of the set are reconfigured or changed
(clause 5.17). -/
@[req "REQ-38321-5.17-010"]
def bfrOnCounterReset (cfg : BfrConfig) (s : BfrState) : TEvent BfrInput BfrTimer → BfrStep
  | .expiry (.beamFailureDetectionTimer i) => (s.set i { s.get i with counter := 0 }, [], [])
  | .input (.reconfigured i bfdRs) => bfrOnReconfigured cfg s i bfdRs
  | _ => (s, [], [])

/-- On a PDCCH addressed to C-RNTI with a new-transmission UL grant for the HARQ process of
the (Enhanced) BFR MAC CE: reset `BFI_COUNTER` of the BFD-RS set to 0, consider BFR
successfully completed for that set, and cancel all triggered BFRs of that set (clause 5.17).
With one BFD-RS set this rule is for an SCell only: an SpCell recovery ends with the Random
Access procedure. -/
def bfrOnCeGrantNewTx (cfg : BfrConfig) (s : BfrState) (i : Fin 2) : BfrStep :=
  if !cfg.twoSets && cfg.kind != .scell then (s, [], [])
  else
    let i := if cfg.twoSets then i else 0
    (s.set i {}, [], [.recoverySuccessful (some i), .cancelBfr (some i)])

/-- On SCell deactivation (clause 5.9): reset `BFI_COUNTER` of each BFD-RS set to 0, consider
BFR successfully completed, and cancel all triggered BFRs of all sets (clause 5.17). -/
def bfrOnScellDeactivated (s : BfrState) : BfrStep :=
  ({ s with u0 := {}, u1 := {} }, [], [.recoverySuccessful none, .cancelBfr none])

/-- If `beamFailureRecoveryConfig` is reconfigured during an ongoing Random Access procedure
for SpCell BFR, stop the ongoing procedure and initiate a new one (clause 5.17). -/
def bfrOnConfigReconfigured (s : BfrState) (ongoing : Bool) : BfrStep :=
  if ongoing then (s, [], [.stopRandomAccess, .initiateRandomAccess false]) else (s, [], [])

/-- The handler for each Serving Cell configured for beam failure detection (clause 5.17). -/
def bfrHandle (cfg : BfrConfig) (_ctx : TCtx BfrTimer) (s : BfrState) :
    TEvent BfrInput BfrTimer → BfrStep
  | .input (.beamFailureInstance i) => onBfi cfg s i
  | .input (.reconfigured i bfdRs) => bfrOnCounterReset cfg s (.input (.reconfigured i bfdRs))
  | .input .scgDeactivated => ({ s with pscellIndicated := false }, [], [])
  | .input .raSuccess => bfrOnRaSuccess cfg s
  | .input (.ceGrantNewTx i) => bfrOnCeGrantNewTx cfg s i
  | .input .scellDeactivated => bfrOnScellDeactivated s
  | .input (.bfrConfigReconfigured ongoing) => bfrOnConfigReconfigured s ongoing
  | .expiry (.beamFailureDetectionTimer i) =>
    bfrOnCounterReset cfg s (.expiry (.beamFailureDetectionTimer i))

/-- The handler of the entity: the MAC entity may be configured by RRC per Serving Cell or
per BFD-RS set with a beam failure recovery procedure. Events about a set for which it is
not configured (beam failure instances, reconfiguration, grants, timer expiry) are ignored;
the events that end or clean up a procedure (RA success, SCG or SCell deactivation,
reconfiguration of `beamFailureRecoveryConfig`) are handled whatever the configuration. -/
@[req "REQ-38321-5.17-001"]
def bfrHandleIfConfigured (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState) :
    TEvent BfrInput BfrTimer → BfrStep
  | .input (.beamFailureInstance i) =>
    if cfg.setConfigured i then bfrHandle cfg ctx s (.input (.beamFailureInstance i))
    else (s, [], [])
  | .input (.reconfigured i b) =>
    if cfg.setConfigured i then bfrHandle cfg ctx s (.input (.reconfigured i b)) else (s, [], [])
  | .input (.ceGrantNewTx i) =>
    if cfg.setConfigured i then bfrHandle cfg ctx s (.input (.ceGrantNewTx i)) else (s, [], [])
  | .expiry (.beamFailureDetectionTimer i) =>
    if cfg.setConfigured i then bfrHandle cfg ctx s (.expiry (.beamFailureDetectionTimer i))
    else (s, [], [])
  | e => bfrHandle cfg ctx s e

/-- The beam failure entity as a timed machine. -/
def bfrMachine (cfg : BfrConfig) : TimedMachine BfrState BfrInput BfrOutput BfrTimer where
  init := {}
  handle := bfrHandleIfConfigured cfg

/-- A beam failure instance below `beamFailureInstanceMaxCount` only counts and
(re)starts the timer. -/
theorem bfi_below_max_silent (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (h : s.u0.counter + 1 < cfg.beamFailureInstanceMaxCount) (h1 : cfg.twoSets = false) :
    (bfrHandle cfg ctx s (.input (.beamFailureInstance 0))).2.2 = [] := by
  have h2 : ¬ (cfg.beamFailureInstanceMaxCount ≤ s.u0.counter + 1) := by omega
  simp [bfrHandle, onBfi, onBfiOneSetCount, h1, BfrState.get, BfrState.set, h2]

/-- A beam failure instance that brings the counter to the maximum on an
SpCell with one BFD-RS set initiates Random Access. -/
theorem bfi_reaches_max_triggers (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (h : cfg.beamFailureInstanceMaxCount ≤ s.u0.counter + 1) (h1 : cfg.twoSets = false)
    (hk : cfg.kind = .spCell) :
    BfrOutput.initiateRandomAccess false ∈
      (bfrHandle cfg ctx s (.input (.beamFailureInstance 0))).2.2 := by
  simp [bfrHandle, onBfi, onBfiOneSetCount, onBfiOneSetAction, h1, hk, BfrState.get, BfrState.set, h]

/-- On an SCell it triggers a BFR instead. -/
theorem bfi_reaches_max_triggers_scell (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (h : cfg.beamFailureInstanceMaxCount ≤ s.u0.counter + 1) (h1 : cfg.twoSets = false)
    (hk : cfg.kind = .scell) :
    BfrOutput.triggerBfr 0 ∈ (bfrHandle cfg ctx s (.input (.beamFailureInstance 0))).2.2 := by
  simp [bfrHandle, onBfi, onBfiOneSetCount, onBfiOneSetAction, h1, hk, BfrState.get, BfrState.set, h]

/-- On an SpCell with two BFD-RS sets, reaching the maximum on set 1 when set 0 is already
triggered initiates Random Access for both sets. -/
theorem bfi_twoSets_both_initiates_ra (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (h2 : cfg.twoSets = true) (hk : cfg.kind = .spCell) (h0 : s.u0.triggered = true)
    (h1 : cfg.beamFailureInstanceMaxCount ≤ s.u1.counter + 1) :
    BfrOutput.initiateRandomAccess true ∈
      (bfrHandle cfg ctx s (.input (.beamFailureInstance 1))).2.2 := by
  simp [bfrHandle, onBfi, onBfiTwoSetsCount, onBfiTwoSetsTrigger, h2, hk, h0, h1,
    BfrState.get, BfrState.set]

/-- Reconfiguring `beamFailureRecoveryConfig` during an ongoing SpCell BFR Random Access
stops it and initiates a new one. -/
@[req "REQ-38321-5.17-002"]
theorem bfrConfigReconfigured_restarts_ra (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState) :
    (bfrHandle cfg ctx s (.input (.bfrConfigReconfigured true))).2.2 =
      [.stopRandomAccess, .initiateRandomAccess false] := rfl

/-- Expiry of `beamFailureDetectionTimer` of a set resets its counter. -/
theorem timer_expiry_resets (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState) (i : Fin 2) :
    ((bfrHandle cfg ctx s (.expiry (.beamFailureDetectionTimer i))).1.get i).counter = 0 := by
  simp only [bfrHandle, bfrOnCounterReset, BfrState.get, BfrState.set]
  by_cases h : i = 0 <;> simp [h]

/-! ## The sentences of clause 5.17 about the events of the entity

Each theorem has the conditions of the sentences as hypotheses, on the configuration and on
the event, and states their effect on the handler. -/

/-- Two BFD-RS sets, beam failure instance indication for set `i`: the
`beamFailureDetectionTimer` of the set is (re)started and its `BFI_COUNTER` is incremented. -/
@[req "REQ-38321-5.17-004" "REQ-38321-5.17-005"]
theorem bfi_twoSets_counts (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState) (i : Fin 2)
    (h : cfg.twoSets = true) :
    (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).2.1 =
        [.start (.beamFailureDetectionTimer i) cfg.beamFailureDetectionTimer] ∧
      ((bfrHandle cfg ctx s (.input (.beamFailureInstance i))).1.get i).counter =
        (s.get i).counter + 1 := by
  by_cases hi : i = 0 <;>
    simp [bfrHandle, onBfi, onBfiTwoSetsCount, h, hi, BfrState.get, BfrState.set]

/-- Two BFD-RS sets, the counter of set `i` reaches `beamFailureInstanceMaxCount`: a BFR is
triggered for the set; when a BFR is then triggered for both sets of the SpCell, Random
Access is initiated on it. -/
@[req "REQ-38321-5.17-006" "REQ-38321-5.17-007"]
theorem bfi_twoSets_reaches_max (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (i : Fin 2) (h : cfg.twoSets = true)
    (hm : cfg.beamFailureInstanceMaxCount ≤ (s.get i).counter + 1) :
    BfrOutput.triggerBfr i ∈ (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).2.2 ∧
      (cfg.kind = .spCell →
        (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).1.u0.triggered = true →
        (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).1.u1.triggered = true →
        BfrOutput.initiateRandomAccess true ∈
          (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).2.2) := by
  by_cases hi : i = 0 <;> simp only [BfrState.get, hi, ite_true, ite_false] at hm <;>
    simp [bfrHandle, onBfi, onBfiTwoSetsCount, onBfiTwoSetsTrigger, h, hi, hm, BfrState.get,
      BfrState.set] <;> intros <;> simp_all

/-- One BFD-RS set, beam failure instance indication: the `beamFailureDetectionTimer` is
(re)started and `BFI_COUNTER` is incremented by 1. -/
@[req "REQ-38321-5.17-015" "REQ-38321-5.17-016"]
theorem bfi_oneSet_counts (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState) (i : Fin 2)
    (h : cfg.twoSets = false) :
    (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).2.1 =
        [.start (.beamFailureDetectionTimer 0) cfg.beamFailureDetectionTimer] ∧
      (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).1.u0.counter = s.u0.counter + 1 := by
  cases hk : cfg.kind <;> cases hp : s.pscellIndicated <;>
    by_cases hm : cfg.beamFailureInstanceMaxCount ≤ s.u0.counter + 1 <;>
    simp [bfrHandle, onBfi, onBfiOneSetCount, onBfiOneSetAction, h, hk, hp, hm, BfrState.get,
      BfrState.set]

/-- One BFD-RS set, `BFI_COUNTER >= beamFailureInstanceMaxCount`: on an SCell a BFR is
triggered; on a PSCell with deactivated SCG beam failure is indicated to upper layers if it
was not yet since the SCG was deactivated or BFD-RS last reconfigured. -/
@[req "REQ-38321-5.17-017" "REQ-38321-5.17-018"]
theorem bfi_oneSet_reaches_max (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (i : Fin 2) (h : cfg.twoSets = false)
    (hm : cfg.beamFailureInstanceMaxCount ≤ s.u0.counter + 1) :
    (cfg.kind = .scell →
        BfrOutput.triggerBfr 0 ∈ (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).2.2) ∧
      (cfg.kind = .pscellWithDeactivatedScg → s.pscellIndicated = false →
        BfrOutput.indicatePscellBeamFailure ∈
          (bfrHandle cfg ctx s (.input (.beamFailureInstance i))).2.2) := by
  refine ⟨fun hk => ?_, fun hk hp => ?_⟩
  · simp [bfrHandle, onBfi, onBfiOneSetCount, onBfiOneSetAction, h, hk, hm, BfrState.get,
      BfrState.set]
  · simp [bfrHandle, onBfi, onBfiOneSetCount, onBfiOneSetAction, h, hk, hp, hm, BfrState.get,
      BfrState.set]

/-- SpCell with two BFD-RS sets, the Random Access procedure for the recovery of both sets
succeeds: both counters are set to 0 and the recovery is successfully completed. -/
@[req "REQ-38321-5.17-008" "REQ-38321-5.17-009"]
theorem raSuccess_completes_both_sets (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (h : cfg.twoSets = true) (_hk : cfg.kind = .spCell) :
    (bfrHandle cfg ctx s (.input .raSuccess)).1.u0.counter = 0 ∧
      (bfrHandle cfg ctx s (.input .raSuccess)).1.u1.counter = 0 ∧
      BfrOutput.recoverySuccessful none ∈ (bfrHandle cfg ctx s (.input .raSuccess)).2.2 := by
  simp [bfrHandle, bfrOnRaSuccess, h]

/-- Two BFD-RS sets, uplink grant for a new transmission on the HARQ process of the Enhanced
BFR MAC CE with the information of set `i`: its counter is set to 0, the recovery is
successfully completed for the set and its triggered BFRs are cancelled. -/
@[req "REQ-38321-5.17-011" "REQ-38321-5.17-012"]
theorem ceGrant_completes_set (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (i : Fin 2) (h : cfg.twoSets = true) :
    ((bfrHandle cfg ctx s (.input (.ceGrantNewTx i))).1.get i).counter = 0 ∧
      ((bfrHandle cfg ctx s (.input (.ceGrantNewTx i))).1.get i).triggered = false ∧
      BfrOutput.recoverySuccessful (some i) ∈ (bfrHandle cfg ctx s (.input (.ceGrantNewTx i))).2.2 ∧
      BfrOutput.cancelBfr (some i) ∈ (bfrHandle cfg ctx s (.input (.ceGrantNewTx i))).2.2 := by
  by_cases hi : i = 0 <;> simp [bfrHandle, bfrOnCeGrantNewTx, h, hi, BfrState.get, BfrState.set]

/-- A deactivated SCell (with two BFD-RS sets): the counters of both sets are set to 0, the
recovery is successfully completed and all triggered BFRs are cancelled. -/
@[req "REQ-38321-5.17-013" "REQ-38321-5.17-014"]
theorem scellDeactivated_completes_all (cfg : BfrConfig) (ctx : TCtx BfrTimer) (s : BfrState)
    (_h : cfg.twoSets = true) (_hk : cfg.kind = .scell) :
    (bfrHandle cfg ctx s (.input .scellDeactivated)).1.u0 = {} ∧
      (bfrHandle cfg ctx s (.input .scellDeactivated)).1.u1 = {} ∧
      BfrOutput.recoverySuccessful none ∈ (bfrHandle cfg ctx s (.input .scellDeactivated)).2.2 ∧
      BfrOutput.cancelBfr none ∈ (bfrHandle cfg ctx s (.input .scellDeactivated)).2.2 := by
  simp [bfrHandle, bfrOnScellDeactivated]

/-! ## MAC CE or SR for the recovery (clause 5.17) -/

/-- Trigger status of the beam failure recovery of one Serving Cell, as seen by the MAC
entity when it decides to generate a BFR MAC CE (clause 5.17). -/
structure BfrTriggerCell where
  kind : BfrCellKind
  /-- BFR triggered and not cancelled, for BFD-RS set 0 and set 1. -/
  triggered0 : Bool := false
  triggered1 : Bool := false
  /-- Evaluation of the candidate beams according to TS 38.133 has been completed. -/
  evalCompleted : Bool := false
  /-- Identifier of the Serving Cell. -/
  id : Nat := 0
  /-- The Serving Cell is configured with two BFD-RS sets. -/
  twoSets : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What the MAC entity asks of Multiplexing and Assembly, or of the SR procedure. -/
inductive BfrCeAction where
  | bfrCe
  | truncatedBfrCe
  | enhancedBfrCe
  | truncatedEnhancedBfrCe
  /-- Trigger the SR for SCell beam failure recovery for each of these SCells. -/
  | triggerSrScell (cells : List Nat)
  /-- Trigger the SR for beam failure recovery of each of these BFD-RS sets, given
  as (Serving Cell, set). -/
  | triggerSrBfdSets (sets : List (Nat × Fin 2))
  deriving Repr, DecidableEq

/-- The SCells for which BFR has been triggered, not cancelled, and the evaluation of
the candidate beams has been completed. -/
def bfrSrScells (cells : List BfrTriggerCell) : List Nat :=
  (cells.filter fun c => c.kind == .scell && !c.twoSets && c.triggered0 && c.evalCompleted).map
    (·.id)

/-- The BFD-RS sets for which BFR has been triggered, not cancelled, and the evaluation
of the candidate beams has been completed. -/
def bfrSrBfdSets (cells : List BfrTriggerCell) : List (Nat × Fin 2) :=
  (cells.filter fun c => c.twoSets && c.evalCompleted).flatMap fun c =>
    (if c.triggered0 then [(c.id, 0)] else []) ++ (if c.triggered1 then [(c.id, 1)] else [])

/-- MAC CE or SR decision when no Serving Cell has two BFD-RS sets: BFR MAC CE if full fits,
Truncated BFR MAC CE if truncated fits, else trigger the SR for SCell beam failure recovery
for each SCell with a triggered and evaluated BFR (clause 5.17). -/
def bfrCeDecisionOneSet (ulNew fitsFull fitsTruncated : Bool) (cells : List BfrTriggerCell) :
    List BfrCeAction :=
  if ulNew && fitsFull then [.bfrCe]
  else if ulNew && fitsTruncated then [.truncatedBfrCe]
  else [.triggerSrScell (bfrSrScells cells)]

/-- MAC CE or SR decision when at least one Serving Cell has two BFD-RS sets: Enhanced BFR MAC
CE if full fits, Truncated Enhanced BFR MAC CE if truncated fits, else trigger the SR for each
BFD-RS set and for each SCell with a triggered and evaluated BFR (clause 5.17). -/
def bfrCeDecisionTwoSets (ulNew fitsFull fitsTruncated : Bool) (cells : List BfrTriggerCell) :
    List BfrCeAction :=
  if ulNew && fitsFull then [.enhancedBfrCe]
  else if ulNew && fitsTruncated then [.truncatedEnhancedBfrCe]
  else [.triggerSrBfdSets (bfrSrBfdSets cells), .triggerSrScell (bfrSrScells cells)]

/-- The MAC CE (or scheduling request) generated when a BFR is triggered and
not cancelled for an SCell with completed candidate beam evaluation, or for a
single set of an SpCell (clause 5.17). `anyCellTwoSets`: some Serving Cell of
the MAC entity has two BFD-RS sets; `ulNew`: UL-SCH resources for a new
transmission; `fitsFull`, `fitsTruncated`: they accommodate the CE (plus
subheader) as a result of LCP. -/
def bfrCeDecision (anyCellTwoSets ulNew fitsFull fitsTruncated : Bool)
    (cells : List BfrTriggerCell) : List BfrCeAction :=
  if !anyCellTwoSets then bfrCeDecisionOneSet ulNew fitsFull fitsTruncated cells
  else bfrCeDecisionTwoSets ulNew fitsFull fitsTruncated cells

/-- All BFRs triggered for an SCell are cancelled when a MAC PDU is transmitted that
includes a MAC CE for BFR with the beam failure information of that SCell
(clause 5.17). The state is the one of that Serving Cell. -/
@[req "REQ-38321-5.17-027"]
def cancelOnBfrCeTransmitted (kind : BfrCellKind) (s : BfrState)
    (pduTransmittedWithBfrCeOfThisCell : Bool) : BfrState :=
  if kind == .scell && pduTransmittedWithBfrCeOfThisCell then
    { s with u0 := { s.u0 with triggered := false }, u1 := { s.u1 with triggered := false } }
  else s

/-- All BFRs triggered for a BFD-RS set are cancelled when a MAC PDU is transmitted that
includes an Enhanced BFR MAC CE or Truncated Enhanced BFR MAC CE with the beam failure
recovery information of that set (clause 5.17). -/
@[req "REQ-38321-5.17-028"]
def cancelOnEnhancedBfrCeTransmitted (s : BfrState) (i : Fin 2)
    (pduTransmittedWithEnhancedOrTruncatedBfrCeOfSet : Bool) : BfrState :=
  if pduTransmittedWithEnhancedOrTruncatedBfrCeOfSet then
    s.set i { s.get i with triggered := false }
  else s

theorem cancelOnEnhancedBfrCe_not_triggered (s : BfrState) (i : Fin 2) :
    ((cancelOnEnhancedBfrCeTransmitted s i true).get i).triggered = false := by
  unfold cancelOnEnhancedBfrCeTransmitted BfrState.get BfrState.set
  by_cases h : i = 0 <;> simp [h]

/-- Guard of the MAC CE generation: when no Serving Cell has two BFD-RS sets, a BFR
triggered and not cancelled for an SCell with completed candidate beam evaluation; when
some cell has two sets, the same for either set of an SCell, or exactly one set triggered
for an SpCell configured with two BFD-RS sets with completed evaluation (clause 5.17). -/
def bfrCeTriggered (anyCellTwoSets : Bool) (cells : List BfrTriggerCell) : Bool :=
  cells.any fun c =>
    c.evalCompleted &&
      (match c.kind with
       | .scell => c.triggered0 || (anyCellTwoSets && c.triggered1)
       | _ => anyCellTwoSets && c.twoSets && (c.triggered0 != c.triggered1))

/-- The MAC CE (or scheduling request) actions including the trigger guard (clause 5.17). -/
def bfrCeActions (anyCellTwoSets : Bool) (cells : List BfrTriggerCell)
    (ulNew fitsFull fitsTruncated : Bool) : List BfrCeAction :=
  if bfrCeTriggered anyCellTwoSets cells then
    bfrCeDecision anyCellTwoSets ulNew fitsFull fitsTruncated cells
  else []

/-- Nothing is generated while no BFR is triggered with a completed evaluation. -/
theorem bfrCeActions_not_triggered (two : Bool) (cells : List BfrTriggerCell)
    (u f t : Bool) (h : bfrCeTriggered two cells = false) :
    bfrCeActions two cells u f t = [] := by
  simp [bfrCeActions, h]

/-- A triggered SCell BFR with completed evaluation generates a CE or a request. -/
theorem bfrCeActions_scell (cells : List BfrTriggerCell) (c : BfrTriggerCell)
    (hc : c ∈ cells) (hk : c.kind = .scell) (h0 : c.triggered0 = true)
    (he : c.evalCompleted = true) (u f t : Bool) :
    bfrCeActions false cells u f t ≠ [] := by
  have : bfrCeTriggered false cells = true := by
    simp only [bfrCeTriggered, List.any_eq_true]
    exact ⟨c, hc, by simp [he, hk, h0]⟩
  simp only [bfrCeActions, this, ite_true, bfrCeDecision, bfrCeDecisionOneSet, Bool.not_false]
  split <;> (try split) <;> simp

/-- No Serving Cell has two BFD-RS sets and a BFR is triggered for an SCell with completed
candidate beam evaluation: BFR MAC CE if it fits in UL-SCH resources for a new transmission,
else Truncated BFR MAC CE if that fits, else the SR for SCell beam failure recovery for each
such SCell. -/
@[req "REQ-38321-5.17-020" "REQ-38321-5.17-021" "REQ-38321-5.17-022"]
theorem bfrCeActions_oneSet (cells : List BfrTriggerCell) (ulNew fitsFull fitsTruncated : Bool)
    (h1 : cells.any (·.twoSets) = false)
    (h2 : ∃ c ∈ cells, c.kind = .scell ∧ c.triggered0 = true ∧ c.evalCompleted = true) :
    let r := bfrCeActions (cells.any (·.twoSets)) cells ulNew fitsFull fitsTruncated
    (ulNew = true → fitsFull = true → r = [.bfrCe]) ∧
      (ulNew = true → fitsFull = false → fitsTruncated = true → r = [.truncatedBfrCe]) ∧
      (ulNew = false ∨ (fitsFull = false ∧ fitsTruncated = false) →
        r = [.triggerSrScell (bfrSrScells cells)]) := by
  obtain ⟨c, hc, hk, h0, he⟩ := h2
  have ht : bfrCeTriggered false cells = true := by
    simp only [bfrCeTriggered, List.any_eq_true]
    exact ⟨c, hc, by simp [he, hk, h0]⟩
  cases ulNew <;> cases fitsFull <;> cases fitsTruncated <;>
    simp [bfrCeActions, h1, ht, bfrCeDecision, bfrCeDecisionOneSet]

/-- Some Serving Cell has two BFD-RS sets and a triggering condition holds: Enhanced BFR MAC
CE if it fits, else Truncated Enhanced BFR MAC CE if that fits, else the SR for each BFD-RS
set and for each SCell with a triggered and evaluated BFR. -/
@[req "REQ-38321-5.17-023" "REQ-38321-5.17-024" "REQ-38321-5.17-025" "REQ-38321-5.17-026"]
theorem bfrCeActions_twoSets (cells : List BfrTriggerCell) (ulNew fitsFull fitsTruncated : Bool)
    (h1 : cells.any (·.twoSets) = true)
    (h2 : bfrCeTriggered (cells.any (·.twoSets)) cells = true) :
    let r := bfrCeActions (cells.any (·.twoSets)) cells ulNew fitsFull fitsTruncated
    (ulNew = true → fitsFull = true → r = [.enhancedBfrCe]) ∧
      (ulNew = true → fitsFull = false → fitsTruncated = true →
        r = [.truncatedEnhancedBfrCe]) ∧
      (ulNew = false ∨ (fitsFull = false ∧ fitsTruncated = false) →
        r = [.triggerSrBfdSets (bfrSrBfdSets cells), .triggerSrScell (bfrSrScells cells)]) := by
  rw [h1] at h2
  cases ulNew <;> cases fitsFull <;> cases fitsTruncated <;>
    simp [bfrCeActions, h1, h2, bfrCeDecision, bfrCeDecisionTwoSets]

/-- An unevaluated candidate beam list never triggers the CE. -/
theorem bfrCeTriggered_needs_evaluation (two : Bool) (c : BfrTriggerCell)
    (he : c.evalCompleted = false) : bfrCeTriggered two [c] = false := by
  simp [bfrCeTriggered, he]

end FiveGLean.TS38321
