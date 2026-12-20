/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 5 and 6: radio link monitoring and link recovery

(Clauses 12 and 13 of TS 38.213 are the bandwidth part operation and the
Type0-PDCCH tables; radio link monitoring and beam failure recovery are
clauses 5 and 6, which are formalized here.)

* Clause 5: the physical layer out-of-sync / in-sync indication rules against
  `Q_out` and `Q_in`, the indication period, `N_RLM` per `L_max` (Table 5-1),
  selection of the RLM reference signals from the active TCI states.
* Clause 6: beam failure detection resource set `q0`, `Q_out,LR` / `Q_in,LR`,
  beam failure instance indication, candidate beam reporting, timing of the new
  beam (28 symbols), PRACH response window start.
* Counters and timers as computable state machines: the RRC counters
  `N310` / `N311` and timer `T310` driven by the indications, and the MAC
  `BFI_COUNTER` with `beamFailureDetectionTimer` (the numbers and timers are
  defined in TS 38.331 and TS 38.321, not in TS 38.213; they are modelled here
  because they consume the TS 38.213 indications and are not linked to
  requirements).

Quality measures are integers (a larger value is a better link quality).
-/

namespace FiveGLean.TS38213

/-! ### Clause 5: indications -/

/-- Class of one radio link monitoring resource against `Q_out` and `Q_in`
(`Q_out < Q_in`). -/
inductive LinkClass
  | worseThanOut | between | betterThanIn
  deriving DecidableEq, Repr

def linkClass (qOut qIn q : Int) : LinkClass :=
  if q < qOut then .worseThanOut else if qIn < q then .betterThanIn else .between

/-- Indication to higher layers. -/
inductive SyncIndication
  | outOfSync | inSync
  deriving DecidableEq, Repr

/-- Out-of-sync when the quality is worse than `Q_out` for all resources of the
set; in-sync when it is better than `Q_in` for any resource; nothing otherwise. -/
@[req "REQ-38213-5-029" "REQ-38213-5-030"]
def rlmIndication (qOut qIn : Int) (qs : List Int) : Option SyncIndication :=
  let cs := qs.map (linkClass qOut qIn)
  if !cs.isEmpty && cs.all (· == .worseThanOut) then some .outOfSync
  else if cs.any (· == .betterThanIn) then some .inSync
  else none

/-- With `Q_out ≤ Q_in` the two indications are exclusive: out-of-sync implies no
resource is better than `Q_in`. -/
theorem rlmIndication_outOfSync_no_good (qOut qIn : Int) (h : qOut ≤ qIn) (qs : List Int)
    (hi : rlmIndication qOut qIn qs = some .outOfSync) :
    ∀ q ∈ qs, ¬ (qIn < q) := by
  intro q hq hgt
  unfold rlmIndication at hi
  simp only [Bool.not_eq_true'] at hi
  split at hi
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
      List.mem_map] at hc
    have := hc.2 (linkClass qOut qIn q) ⟨q, hq, rfl⟩
    by_cases h1 : q < qOut
    · omega
    · simp [linkClass, h1, hgt] at this
  · split at hi <;> simp at hi

/-- Indication period (ms): the maximum of the shortest periodicity of the
monitoring resources and 10 ms (non-DRX) or the DRX period (DRX). -/
@[req "REQ-38213-5-025" "REQ-38213-5-026" "REQ-38213-5-027" "REQ-38213-5-028"]
def indicationPeriod (drxPeriod : Option Nat) (periodicities : List Nat) : Nat :=
  let shortest := periodicities.foldl min (periodicities.headD 0)
  max shortest (drxPeriod.getD 10)

/-- `(N_LR-RLM, N_RLM)` of Table 5-1 as a function of `L_max` (maximum number of
SS/PBCH blocks per half frame): the number of `RadioLinkMonitoringRS` that can
be configured for link recovery and RLM, and the number used for RLM. The column
header of the converted table is garbled (AMB-3803). -/
@[req "REQ-38213-5-018" "REQ-38213-5-019" "REQ-38213-5-020" "REQ-38213-5-021"
  "REQ-38213-5-022"]
def rlmTable : Nat → Option (Nat × Nat)
  | 4 => some (2, 2) | 8 => some (6, 4) | 64 => some (8, 8) | _ => none

/-- A reference signal tied to a PDCCH TCI state, for the default RLM RS choice. -/
structure TciRs where
  coreset : Nat
  /-- monitoring periodicity (slots) of the associated search space set -/
  periodicity : Nat
  /-- periodic RS (aperiodic and semi-persistent RS are not used) -/
  periodic : Bool
  deriving Repr

/-- RSs are taken in order of shortest monitoring periodicity; for equal
periodicity the CORESET with the highest index first. -/
def TciRs.before (a b : TciRs) : Bool :=
  decide (a.periodicity < b.periodicity) ||
    (a.periodicity == b.periodicity && decide (b.coreset ≤ a.coreset))

/-- RLM RSs when `RadioLinkMonitoringRS` is not provided: at most `n` periodic RSs
of the active TCI states for PDCCH, in the order above. -/
@[req "REQ-38213-5-011" "REQ-38213-5-012" "REQ-38213-5-014" "REQ-38213-5-015"
  "REQ-38213-5-016" "REQ-38213-5-017"]
def defaultRlmRs (n : Nat) (cands : List TciRs) : List TciRs :=
  ((cands.filter (·.periodic)).mergeSort TciRs.before).take n

theorem defaultRlmRs_length_le (n : Nat) (c : List TciRs) : (defaultRlmRs n c).length ≤ n := by
  simp [defaultRlmRs]; omega

theorem defaultRlmRs_periodic (n : Nat) (c : List TciRs) :
    ∀ r ∈ defaultRlmRs n c, r.periodic = true := by
  intro r hr
  unfold defaultRlmRs at hr
  have h1 := List.mem_of_mem_take hr
  have h2 := (List.mem_mergeSort).mp h1
  exact (List.mem_filter.mp h2).2

/-- Active TCI state with two RS: the one with `qcl-Type = typeD` is used. -/
@[req "REQ-38213-5-013"]
def tciRsChoice (rs1IsTypeD rs2IsTypeD : Bool) : Option Nat :=
  if rs1IsTypeD && !rs2IsTypeD then some 1
  else if rs2IsTypeD && !rs1IsTypeD then some 2
  else none

/-! ### Clause 6: beam failure -/

/-- Beam failure instance: the quality of all resources of the set `q0` is worse
than `Q_out,LR` (nothing is reported for an empty set). -/
@[req "REQ-38213-6-024" "REQ-38213-6-020"]
def beamFailureInstance (qOutLr : Int) (qs : List Int) : Bool :=
  !qs.isEmpty && qs.all (· < qOutLr)

/-- Periodicity (ms) of the indication in non-DRX mode: maximum of the shortest
periodicity of the resources and 2 ms. -/
@[req "REQ-38213-6-025"]
def bfiPeriod (periodicities : List Nat) : Nat :=
  max (periodicities.foldl min (periodicities.headD 0)) 2

/-- A candidate beam: reference signal index, measured L1-RSRP (milli-dB) and, for
a CSI-RS, the `powerControlOffsetSS` that scales its reception power. -/
structure CandBeam where
  idx : Nat
  rsrp : Int
  isCsiRs : Bool
  offsetSS : Int := 0
  deriving Repr

/-- L1-RSRP compared with `Q_in,LR`: an SS/PBCH block value as measured, a CSI-RS
value after scaling by `powerControlOffsetSS`. -/
@[req "REQ-38213-6-022" "REQ-38213-6-023"]
def CandBeam.level (c : CandBeam) : Int := if c.isCsiRs then c.rsrp - c.offsetSS else c.rsrp

/-- Beams reported to higher layers: those with L1-RSRP at least `Q_in,LR`. -/
@[req "REQ-38213-6-027" "REQ-38213-6-028"]
def reportedCandidates (qInLr : Int) (cs : List CandBeam) : List CandBeam :=
  cs.filter fun c => qInLr ≤ c.level

/-- SCell: only whether at least one candidate exists is indicated (and the list). -/
def scellHasCandidate (qInLr : Int) (cs : List CandBeam) : Bool :=
  !(reportedCandidates qInLr cs).isEmpty

/-- One valid selection (the choice is made by MAC): the reported beam with the
highest level (first in list order on ties). -/
def bestCandidate (qInLr : Int) (cs : List CandBeam) : Option CandBeam :=
  (reportedCandidates qInLr cs).foldl
    (fun acc c => match acc with
      | none => some c
      | some b => if b.level < c.level then some c else some b) none

theorem bestCandidate_reported (qInLr : Int) (cs : List CandBeam) (b : CandBeam)
    (h : bestCandidate qInLr cs = some b) : b ∈ reportedCandidates qInLr cs := by
  unfold bestCandidate at h
  generalize reportedCandidates qInLr cs = l at h ⊢
  suffices H : ∀ (acc : Option CandBeam) (l' : List CandBeam),
      (∀ a, acc = some a → a ∈ l) → (∀ x ∈ l', x ∈ l) →
      ∀ b, l'.foldl (fun acc c => match acc with
        | none => some c
        | some b => if b.level < c.level then some c else some b) acc = some b → b ∈ l from
    H none l (by simp) (fun x hx => hx) b h
  intro acc l' hacc hl'
  induction l' generalizing acc with
  | nil => intro b hb; exact hacc b hb
  | cons c t ih =>
    intro b hb
    simp only [List.foldl_cons] at hb
    refine ih _ ?_ (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) b hb
    intro a ha
    cases acc with
    | none => simp at ha; subst ha; exact hl' c (by simp)
    | some d =>
      simp only at ha
      split at ha
      · simp at ha; subst ha; exact hl' c (by simp)
      · simp at ha; subst ha; exact hacc _ rfl

/-- The beam chosen is not worse than `Q_in,LR`. -/
theorem bestCandidate_level (qInLr : Int) (cs : List CandBeam) (b : CandBeam)
    (h : bestCandidate qInLr cs = some b) : qInLr ≤ b.level := by
  have := bestCandidate_reported qInLr cs b h
  unfold reportedCandidates at this
  have := (List.mem_filter.mp this).2
  simpa using this

/-- New beam applied 28 symbols after the last symbol of the first PDCCH reception
in the recovery search space set (symbols of the smallest SCS involved). -/
@[req "REQ-38213-6-035" "REQ-38213-6-038" "REQ-38213-6-063"]
def newBeamSymbol (lastPdcchSymbol : Nat) : Nat := lastPdcchSymbol + 28

/-- First slot of the recovery PDCCH monitoring after a PRACH transmission in slot
`n`: `n + 4` plus `kmac` slots when provided (AMB-3801: the exact scaling of the
slot offset by the SCS is in an equation that is absent from the text). -/
@[req "REQ-38213-6-032"]
def bfrWindowStart (n : Nat) (kmac : Option Nat) : Nat := n + 4 + kmac.getD 0

theorem newBeamSymbol_gt (n : Nat) : n < newBeamSymbol n := by simp [newBeamSymbol]

/-- Default `q0` when not provided: RS of the active TCI states of the CORESETs in
order of ascending monitoring periodicity (equal: descending CORESET index), at
most `maxN` (two by default). Same order as for the RLM RSs. -/
@[req "REQ-38213-6-004" "REQ-38213-6-008" "REQ-38213-6-009" "REQ-38213-6-010"
  "REQ-38213-6-011"]
def defaultBfdSet (maxN : Nat) (cands : List TciRs) : List TciRs :=
  (cands.mergeSort TciRs.before).take maxN

theorem defaultBfdSet_length_le (n : Nat) (c : List TciRs) : (defaultBfdSet n c).length ≤ n := by
  simp [defaultBfdSet]; omega

/-! ### Counters and timers (TS 38.331 / TS 38.321) -/

/-- RRC radio link failure detection state. -/
structure RlfState where
  n310 : Nat := 0
  n311 : Nat := 0
  t310 : Option Nat := none
  failed : Bool := false
  deriving DecidableEq, Repr

structure RlfCfg where
  n310Max : Nat
  n311Max : Nat
  t310Ms : Nat

/-- Reaction to one indication from the physical layer. `N310` consecutive
out-of-sync indications start `T310`; `N311` consecutive in-sync indications
while `T310` runs stop it. An indication of the other kind resets the counter. -/
def RlfState.indicate (cfg : RlfCfg) (s : RlfState) : SyncIndication → RlfState
  | .outOfSync =>
    let n := s.n310 + 1
    if s.t310.isNone && cfg.n310Max ≤ n then
      { s with n310 := 0, n311 := 0, t310 := some cfg.t310Ms }
    else { s with n310 := n, n311 := 0 }
  | .inSync =>
    match s.t310 with
    | some _ =>
      let n := s.n311 + 1
      if cfg.n311Max ≤ n then { s with n310 := 0, n311 := 0, t310 := none }
      else { s with n310 := 0, n311 := n }
    | none => { s with n310 := 0, n311 := 0 }

/-- `T310` elapses by `ms`; expiry declares radio link failure. -/
def RlfState.elapse (s : RlfState) (ms : Nat) : RlfState :=
  match s.t310 with
  | some r => if r ≤ ms then { s with t310 := none, failed := true } else { s with t310 := some (r - ms) }
  | none => s

theorem RlfState.elapse_expiry (s : RlfState) (r ms : Nat) (h : s.t310 = some r) (hr : r ≤ ms) :
    (s.elapse ms).failed = true := by
  simp [RlfState.elapse, h, hr]

/-- No failure is declared while `T310` is not running, unless one was declared before. -/
theorem RlfState.indicate_failed (cfg : RlfCfg) (s : RlfState) (i : SyncIndication) :
    (s.indicate cfg i).failed = s.failed := by
  cases i <;> simp only [RlfState.indicate] <;> (try split) <;> (try split) <;> simp

/-- MAC beam failure detection state. -/
structure BfdState where
  bfiCounter : Nat := 0
  timer : Option Nat := none
  triggered : Bool := false
  deriving DecidableEq, Repr

structure BfdCfg where
  maxCount : Nat
  timerMs : Nat

/-- A beam failure instance indication restarts `beamFailureDetectionTimer`,
increments `BFI_COUNTER`, and triggers beam failure recovery at the maximum count. -/
def BfdState.instance (cfg : BfdCfg) (s : BfdState) : BfdState :=
  let c := min (s.bfiCounter + 1) cfg.maxCount
  { bfiCounter := c, timer := some cfg.timerMs,
    triggered := s.triggered || decide (cfg.maxCount ≤ s.bfiCounter + 1) }

/-- Timer expiry sets `BFI_COUNTER` to 0. -/
def BfdState.elapse (s : BfdState) (ms : Nat) : BfdState :=
  match s.timer with
  | some r => if r ≤ ms then { s with bfiCounter := 0, timer := none } else { s with timer := some (r - ms) }
  | none => s

theorem BfdState.instance_le (cfg : BfdCfg) (s : BfdState) (h : s.bfiCounter ≤ cfg.maxCount) :
    (s.instance cfg).bfiCounter ≤ cfg.maxCount := by
  simp [BfdState.instance]; omega

theorem BfdState.instance_triggers (cfg : BfdCfg) (s : BfdState) (h : s.bfiCounter + 1 = cfg.maxCount) :
    (s.instance cfg).triggered = true := by
  simp [BfdState.instance, h]

theorem BfdState.elapse_reset (s : BfdState) (r ms : Nat) (h : s.timer = some r) (hr : r ≤ ms) :
    (s.elapse ms).bfiCounter = 0 := by
  simp [BfdState.elapse, h, hr]

end FiveGLean.TS38213
