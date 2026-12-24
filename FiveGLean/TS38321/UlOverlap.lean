/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlHarq
import FiveGLean.TS38321.Sr

/-!
# TS 38.321 clauses 5.4.1, 5.4.2 and 5.4.4: overlap evaluation and SR configurations

In plain words: when two uplink transmissions would use the same air time (two
uplink grants, or a grant and the PUCCH resource of a scheduling request), the
UE can send only one of them. With `lch-basedPrioritization` the MAC entity
compares the priorities of the logical channels behind each transmission, calls
the winner the "prioritized" one and the others "de-prioritized". A
de-prioritized configured grant that has already started with `autonomousTx`
loses its `configuredGrantTimer` and `cg-RetransmissionTimer`, so that the HARQ
process can be used again.

This module gives the full evaluation as an executable function
(`evalGrantOverlap`, `evalSrOverlap`) instead of the booleans that the first
pass took as inputs, plus several small decisions of the same clauses:
the priority of a HARQ process of a configured grant (`harqCandidate`), the
Msg3 subPDU inclusion (`includeMsg3SubPdus`), the guard "generate a
transmission" (`generateTx`), the permission to retransmit on another
configured grant configuration (`cgRetransmissionAllowed`), the meaning of the
retransmission timers (`autonomousRetxAllowed`), and the mapping of logical
channels and other triggers to SR configurations (`SrMapping`).

Modelling choices (AMB-9711): the overlapping transmissions are given as the
list of those that overlap the evaluated one in time (and, for grants, in the
same BWP); `priority` values are RRC priorities (lower value, higher
priority), `none` is the lowest priority (no data multiplexed or
multiplexable).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Overlap evaluation (5.4.1 and 5.4.4) -/

/-- An uplink grant that overlaps the evaluated transmission. -/
structure OvGrant where
  /-- Identifier, to report the outcome per grant. -/
  id : Nat
  harq : Fin 32
  /-- Where the grant comes from (`cRnti` and `csRnti` stand for a dynamic
  grant, the latter with NDI 1). -/
  addr : GrantAddr
  /-- Priority of the grant (see `grantPriority`); `none`: no data. -/
  priority : Option Nat := none
  /-- The grant was already de-prioritized. -/
  deprioritized : Bool := false
  /-- Configured with `autonomousTx`. -/
  autonomousTx : Bool := false
  /-- The PUSCH of the grant has already started. -/
  puschStarted : Bool := false
  /-- Simultaneous transmission with the SR is allowed by the configuration of
  `simultaneousPUCCH-PUSCH` or one of its variants. -/
  simultaneousWithSr : Bool := false
  /-- In the same BWP as the evaluated grant. -/
  sameBwp : Bool := true
  deriving Repr, DecidableEq

/-- An SR transmission (PUCCH resource) that overlaps the evaluated grant. -/
structure OvSr where
  id : Nat
  /-- Priority of the logical channel that triggered the SR. -/
  lchPriority : Nat
  deprioritized : Bool := false
  /-- Simultaneous transmission with the evaluated grant is allowed by the
  configuration of `simultaneousPUCCH-PUSCH` or one of its variants. -/
  simultaneousAllowed : Bool := false
  deriving Repr, DecidableEq

/-- The outcome of an overlap evaluation. -/
structure OvResult where
  /-- The evaluated transmission is prioritized. -/
  prioritized : Bool
  /-- Identifiers of the other overlapping grants considered de-prioritized. -/
  deprioGrants : List Nat := []
  /-- Identifiers of the other overlapping SR transmissions considered
  de-prioritized. -/
  deprioSrs : List Nat := []
  /-- `configuredGrantTimer` and `cg-RetransmissionTimer` stops. -/
  cmds : List (TimerCmd HarqTimer) := []
  deriving Repr, DecidableEq

/-- `a` is a higher priority than `b` (lower value; `none` is the lowest). -/
def prioHigher (a b : Option Nat) : Bool := grantPriorityBetter a b

/-- `a` is a higher or equal priority than `b`. -/
def prioHigherOrEqual (a b : Option Nat) : Bool := a == b || grantPriorityBetter a b

/-- An overlapping SR transmission prevents the grant from being
prioritized: it was not already de-prioritized, its simultaneous transmission
with the grant is not allowed, and the logical channel that triggered it has a
higher priority than the grant. -/
def OvSr.blocks (s : OvSr) (gp : Option Nat) : Bool :=
  !s.deprioritized && !s.simultaneousAllowed && prioHigher (some s.lchPriority) gp

/-- The timer stops for a de-prioritized configured grant with `autonomousTx`
whose PUSCH has already started (5.4.1, 5.4.4): `configuredGrantTimer` and
`cg-RetransmissionTimer` of its HARQ process. -/
def deprioStops (g : OvGrant) : List (TimerCmd HarqTimer) :=
  if g.addr == .configured && g.autonomousTx && g.puschStarted then
    [.stop (.configuredGrant g.harq), .stop (.cgRetransmission g.harq)]
  else []

/-- The outcome when the evaluated transmission wins: every other overlapping
grant is de-prioritized (except, for an SR, those allowed to be transmitted
simultaneously), every other SR is de-prioritized unless its simultaneous
transmission is allowed. -/
def winOutcome (others : List OvGrant) (srs : List OvSr) (srSkipsSimultaneous : Bool) :
    OvResult :=
  let dg := if srSkipsSimultaneous then others.filter (fun g => !g.simultaneousWithSr) else others
  { prioritized := true
    deprioGrants := dg.map (·.id)
    deprioSrs := (srs.filter fun s => !s.simultaneousAllowed).map (·.id)
    cmds := (dg.map deprioStops).flatten }

/-- Prioritization of an uplink grant delivered to the HARQ entity, with
`lch-basedPrioritization` (5.4.1). `gp` is the priority of the grant, `others`
the overlapping grants, `srs` the overlapping SR transmissions.
A grant in a Random Access Response, for the Temporary C-RNTI or the MSGA
payload is prioritized. A grant for the CS-RNTI (NDI 1) or C-RNTI is prioritized
if no overlapping configured grant (same BWP, not already de-prioritized) has a
higher priority and no overlapping SR blocks it; a configured grant also needs
that no overlapping dynamic grant has a higher or equal priority. The winner
de-prioritizes the other grants and SRs and stops the timers of the
de-prioritized `autonomousTx` configured grants that already started. -/
def evalGrantOverlap (addr : GrantAddr) (gp : Option Nat) (others : List OvGrant)
    (srs : List OvSr) : OvResult :=
  match addr with
  | .rar | .tempCRnti | .msgA => { prioritized := true }
  | .cRnti | .csRnti =>
    let noCg := !others.any fun o =>
      o.addr == .configured && o.sameBwp && !o.deprioritized && prioHigher o.priority gp
    let noSr := !srs.any (·.blocks gp)
    if noCg && noSr then winOutcome others srs false else { prioritized := false }
  | .configured =>
    let noCg := !others.any fun o =>
      o.addr == .configured && o.sameBwp && !o.deprioritized && prioHigher o.priority gp
    let noDyn := !others.any fun o =>
      (o.addr == .cRnti || o.addr == .csRnti) && o.sameBwp && !o.deprioritized
        && prioHigherOrEqual o.priority gp
    let noSr := !srs.any (·.blocks gp)
    if noCg && noDyn && noSr then winOutcome others srs false else { prioritized := false }

/-- Prioritization applies with `lch-basedPrioritization`, to a grant delivered to the HARQ
entity whose PUSCH can be transmitted by lower layers (5.4.1); `none`: it does not apply. -/
def lchBasedGrantOutcome (lchBased puschTransmittable : Bool) (addr : GrantAddr)
    (gp : Option Nat) (others : List OvGrant) (srs : List OvSr) : Option OvResult :=
  if lchBased && puschTransmittable then some (evalGrantOverlap addr gp others srs) else none

/-- Where prioritization applies, a dynamic or configured grant that nothing blocks wins the
overlap. -/
theorem lchBasedGrantOutcome_wins (addr : GrantAddr) (gp : Option Nat)
    (others : List OvGrant) (srs : List OvSr)
    (ha : addr = .cRnti ∨ addr = .csRnti ∨ addr = .configured)
    (hcg : ∀ o ∈ others, o.addr = .configured → o.sameBwp = true → o.deprioritized = false →
      prioHigher o.priority gp = false)
    (hsr : ∀ s ∈ srs, s.blocks gp = false)
    (hdyn : addr = .configured → ∀ o ∈ others, (o.addr = .cRnti ∨ o.addr = .csRnti) →
      o.sameBwp = true → o.deprioritized = false → prioHigherOrEqual o.priority gp = false) :
    lchBasedGrantOutcome true true addr gp others srs = some (winOutcome others srs false) := by
  have noCg : (others.any fun o => o.addr == .configured && o.sameBwp && !o.deprioritized
      && prioHigher o.priority gp) = false := by
    rw [List.any_eq_false]
    intro o ho h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rw [hcg o ho h.1.1.1 h.1.1.2 h.1.2] at h
    exact Bool.false_ne_true h.2
  have noSr : (srs.any fun s => s.blocks gp) = false := by
    rw [List.any_eq_false]
    intro s hs
    simp [hsr s hs]
  rcases ha with rfl | rfl | rfl
  · simp [lchBasedGrantOutcome, evalGrantOverlap, noCg, noSr]
  · simp [lchBasedGrantOutcome, evalGrantOverlap, noCg, noSr]
  · have noDyn : (others.any fun o => (o.addr == .cRnti || o.addr == .csRnti) && o.sameBwp
        && !o.deprioritized && prioHigherOrEqual o.priority gp) = false := by
      rw [List.any_eq_false]
      intro o ho h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rw [hdyn rfl o ho h.1.1.1 h.1.1.2 h.1.2] at h
      exact Bool.false_ne_true h.2
    simp [lchBasedGrantOutcome, evalGrantOverlap, noCg, noSr, noDyn]

/-- The winner of an overlap stops both timers of every other overlapping `autonomousTx`
configured grant whose PUSCH has started. -/
theorem winOutcome_stops (others : List OvGrant) (srs : List OvSr) (g : OvGrant)
    (hg : g ∈ others) (ha : g.addr = .configured) (ht : g.autonomousTx = true)
    (hp : g.puschStarted = true) :
    TimerCmd.stop (HarqTimer.configuredGrant g.harq) ∈ (winOutcome others srs false).cmds ∧
      TimerCmd.stop (HarqTimer.cgRetransmission g.harq) ∈ (winOutcome others srs false).cmds := by
  have h : deprioStops g = [.stop (.configuredGrant g.harq), .stop (.cgRetransmission g.harq)] := by
    simp [deprioStops, ha, ht, hp]
  refine ⟨?_, ?_⟩ <;>
  · refine List.mem_flatten.2 ⟨deprioStops g, List.mem_map.2 ⟨g, by simpa using hg, rfl⟩, ?_⟩
    simp [h]

/-- A winning C-RNTI or CS-RNTI grant de-prioritizes the other overlapping grants and the SR
transmissions not allowed simultaneously, and stops the timers of the de-prioritized
`autonomousTx` configured grants that already started. -/
@[req "REQ-38321-5.4.1-032" "REQ-38321-5.4.1-033" "REQ-38321-5.4.1-034" "REQ-38321-5.4.1-035"]
theorem lchBasedGrantOutcome_dynamic_deprios (addr : GrantAddr) (gp : Option Nat)
    (others : List OvGrant) (srs : List OvSr) (ha : addr = .cRnti ∨ addr = .csRnti)
    (hcg : ∀ o ∈ others, o.addr = .configured → o.sameBwp = true → o.deprioritized = false →
      prioHigher o.priority gp = false)
    (hsr : ∀ s ∈ srs, s.blocks gp = false) :
    ∃ r, lchBasedGrantOutcome true true addr gp others srs = some r ∧
      r.deprioGrants = others.map (·.id) ∧
      r.deprioSrs = (srs.filter fun s => !s.simultaneousAllowed).map (·.id) ∧
      ∀ g ∈ others, g.addr = .configured → g.autonomousTx = true → g.puschStarted = true →
        TimerCmd.stop (HarqTimer.configuredGrant g.harq) ∈ r.cmds ∧
          TimerCmd.stop (HarqTimer.cgRetransmission g.harq) ∈ r.cmds := by
  have hne : addr ≠ .configured := by
    rcases ha with rfl | rfl <;> decide
  refine ⟨_, lchBasedGrantOutcome_wins addr gp others srs
    (ha.elim .inl fun h => .inr (.inl h)) hcg hsr (fun h => absurd h hne), rfl, rfl, ?_⟩
  intro g hg h1 h2 h3
  exact winOutcome_stops others srs g hg h1 h2 h3

/-- A winning configured grant does the same. -/
@[req "REQ-38321-5.4.1-037" "REQ-38321-5.4.1-038" "REQ-38321-5.4.1-039" "REQ-38321-5.4.1-040"]
theorem lchBasedGrantOutcome_configured_deprios (gp : Option Nat)
    (others : List OvGrant) (srs : List OvSr)
    (hcg : ∀ o ∈ others, o.addr = .configured → o.sameBwp = true → o.deprioritized = false →
      prioHigher o.priority gp = false)
    (hsr : ∀ s ∈ srs, s.blocks gp = false)
    (hdyn : ∀ o ∈ others, (o.addr = .cRnti ∨ o.addr = .csRnti) →
      o.sameBwp = true → o.deprioritized = false → prioHigherOrEqual o.priority gp = false) :
    ∃ r, lchBasedGrantOutcome true true .configured gp others srs = some r ∧
      r.deprioGrants = others.map (·.id) ∧
      r.deprioSrs = (srs.filter fun s => !s.simultaneousAllowed).map (·.id) ∧
      ∀ g ∈ others, g.addr = .configured → g.autonomousTx = true → g.puschStarted = true →
        TimerCmd.stop (HarqTimer.configuredGrant g.harq) ∈ r.cmds ∧
          TimerCmd.stop (HarqTimer.cgRetransmission g.harq) ∈ r.cmds := by
  refine ⟨_, lchBasedGrantOutcome_wins .configured gp others srs (.inr (.inr rfl)) hcg hsr
    (fun _ => hdyn), rfl, rfl, ?_⟩
  intro g hg h1 h2 h3
  exact winOutcome_stops others srs g hg h1 h2 h3

/-- Where prioritization applies, a grant in a Random Access Response, for the Temporary C-RNTI
or for the MSGA payload is prioritized; a C-RNTI or CS-RNTI grant is prioritized when no
overlapping configured grant of higher priority and no SR blocks it; a configured grant also
needs that no overlapping dynamic grant has a higher or equal priority. -/
@[req "REQ-38321-5.4.1-030" "REQ-38321-5.4.1-031" "REQ-38321-5.4.1-036"]
theorem lchBasedGrantOutcome_prioritized (addr : GrantAddr) (gp : Option Nat)
    (others : List OvGrant) (srs : List OvSr)
    (hcg : ∀ o ∈ others, o.addr = .configured → o.sameBwp = true → o.deprioritized = false →
      prioHigher o.priority gp = false)
    (hsr : ∀ s ∈ srs, s.blocks gp = false)
    (hdyn : addr = .configured → ∀ o ∈ others, (o.addr = .cRnti ∨ o.addr = .csRnti) →
      o.sameBwp = true → o.deprioritized = false → prioHigherOrEqual o.priority gp = false) :
    ∃ r, lchBasedGrantOutcome true true addr gp others srs = some r ∧ r.prioritized = true := by
  have win := fun ha => lchBasedGrantOutcome_wins addr gp others srs ha hcg hsr hdyn
  cases addr with
  | rar => exact ⟨_, rfl, rfl⟩
  | tempCRnti => exact ⟨_, rfl, rfl⟩
  | msgA => exact ⟨_, rfl, rfl⟩
  | cRnti => exact ⟨_, win (.inl rfl), rfl⟩
  | csRnti => exact ⟨_, win (.inr (.inl rfl)), rfl⟩
  | configured => exact ⟨_, win (.inr (.inr rfl)), rfl⟩

/-- Context of the decision "prioritized SR transmission" (5.4.4): the SR
transmission occasion on a valid PUCCH resource, what it overlaps with, and the
sidelink conditions of 5.22.1. -/
structure SrCtx where
  lchBasedPrioritization : Bool := false
  /-- `sr-ProhibitTimer` is running at the time of the occasion. -/
  prohibitTimerRunning : Bool := false
  /-- The PUCCH resource overlaps with a measurement gap. -/
  overlapsGap : Bool := false
  /-- Priority value of the logical channel that triggered the SR (5.4.5). -/
  lchPriority : Nat := 0
  /-- The PUCCH resource overlaps with the PUSCH of a RAR grant, a Temporary C-RNTI
  grant or a MSGA payload. -/
  overlapsRarTempMsga : Bool := false
  /-- The physical layer can signal the SR on one valid PUCCH resource. -/
  phyCanSignal : Bool := true
  /-- An SL-SCH resource overlaps with the PUCCH resource. -/
  slSchOverlap : Bool := false
  /-- An SL-PRS resource overlaps with the PUCCH resource. -/
  slPrsOverlap : Bool := false
  /-- Able to perform the SR transmission simultaneously with the SL-SCH
  transmission / with the SL-PRS transmission. -/
  ableSimultaneousSlSch : Bool := false
  ableSimultaneousSlPrs : Bool := false
  /-- The transmission on the SL-SCH resource / SL-PRS resource is prioritized as
  described in 5.22.1.3.1a (or 5.22.1.3.5). -/
  slSchPrioritized : Bool := false
  slPrsPrioritized : Bool := false
  slPrioritizationThres : Option Nat := none
  ulPrioritizationThres : Option Nat := none
  /-- The SR was triggered as specified in 5.4.5, by a BSR (and not, for instance,
  by beam failure recovery or a Timing Advance report). -/
  bsrTriggered : Bool := true
  /-- The SR was triggered as specified in 5.22.1.5 (sidelink) rather than 5.4.5,
  with this priority. -/
  slTriggered : Bool := false
  slSrPriority : Nat := 0
  /-- Priority of the MAC PDU of the overlapping SL-SCH resource / of the MAC PDU
  and SL-PRS (5.22.1.3.1a, 5.22.1.3.5). -/
  slSchPduPriority : Nat := 0
  slPrsPduPriority : Nat := 0
  /-- Condition of the `sl-PrioritizationThres` / `ul-PrioritizationThres` bullet:
  the PUCCH overlaps with an UL-SCH resource carrying a MAC PDU, the highest
  priority value of its logical channels, whether a prioritized MAC CE is included
  and whether the PDU is prioritized by upper layer (TS 23.287). -/
  overlapsUlSchPdu : Bool := false
  pduHighestLchPriority : Nat := 0
  prioritizedCeInPdu : Bool := false
  pduPrioritizedByUpper : Bool := false
  deriving Repr

/-- The SR transmission is considered a prioritized SR transmission (5.4.4): it
overlaps with no UL-SCH resource that must not be transmitted simultaneously, no
SL-SCH and no SL-PRS resource; or it can be performed simultaneously with the
SL-SCH transmission; or one of the prioritization conditions holds (priority of
the logical channel that triggered the SR higher than the priority of every
overlapping, not already de-prioritized grant that cannot go simultaneously, with
`lch-basedPrioritization`; the thresholds `sl-PrioritizationThres` and
`ul-PrioritizationThres`; the sidelink priorities). The comparison "higher than"
for grants is on priorities (lower value, higher priority); the threshold
comparisons are on priority values as written in the clause. -/
@[req "REQ-38321-5.4.4-013"]
def srPrioritized (x : SrCtx) (grants : List OvGrant) : Bool :=
  let blocking := grants.filter fun g => !g.simultaneousWithSr
  -- the occasion counts only without `sr-ProhibitTimer` running and measurement gap
  !x.prohibitTimerRunning && !x.overlapsGap && (
  -- no overlap with a resource that blocks the SR
  (blocking.isEmpty && !x.slSchOverlap && !x.slPrsOverlap)
  || (x.slSchOverlap && x.ableSimultaneousSlSch)
  -- lch-basedPrioritization: RAR / Temporary C-RNTI / MSGA payload are not overlapped,
  -- another UL-SCH resource is, the PHY can signal the SR, and the logical channel
  -- that triggered the SR beats every not already de-prioritized blocking grant
  || (x.bsrTriggered && !x.slTriggered && x.lchBasedPrioritization && !x.overlapsRarTempMsga && !grants.isEmpty
      && x.phyCanSignal
      && (blocking.filter fun g => !g.deprioritized).all fun g =>
           prioHigher (some x.lchPriority) g.priority)
  -- sl-PrioritizationThres and ul-PrioritizationThres
  || (x.slTriggered && x.overlapsUlSchPdu && !x.prioritizedCeInPdu && !x.pduPrioritizedByUpper
      && (match x.slPrioritizationThres, x.ulPrioritizationThres with
          | some st, some ut => decide (x.slSrPriority < st) && decide (ut ≤ x.pduHighestLchPriority)
          | _, _ => false))
  -- SL-SCH resource overlapping, SR triggered per 5.4.5
  || (x.bsrTriggered && !x.slTriggered && x.slSchOverlap && !x.ableSimultaneousSlSch
      && (!x.slSchPrioritized
          || (match x.ulPrioritizationThres with
              | some ut => decide (x.lchPriority < ut) | none => false)))
  -- SL-SCH resource overlapping, SR triggered per 5.22.1.5
  || (x.slTriggered && x.slSchOverlap && !x.ableSimultaneousSlSch
      && decide (x.slSrPriority < x.slSchPduPriority))
  -- SL-PRS resource overlapping
  || (x.bsrTriggered && !x.slTriggered && x.slPrsOverlap && !x.ableSimultaneousSlPrs
      && (!x.slPrsPrioritized
          || (match x.ulPrioritizationThres with
              | some ut => decide (x.lchPriority < ut) | none => false)))
  || (x.slTriggered && x.slPrsOverlap && !x.ableSimultaneousSlPrs
      && decide (x.slSrPriority < x.slPrsPduPriority)))

/-- The evaluation of an SR transmission: when it is a prioritized SR transmission
(`srPrioritized`) the other overlapping grants are de-prioritized except those
allowed to be transmitted simultaneously, and the timers of the de-prioritized
`autonomousTx` configured grants that already started are stopped; otherwise the SR
is a de-prioritized SR transmission. -/
@[req "REQ-38321-5.4.4-014" "REQ-38321-5.4.4-015" "REQ-38321-5.4.4-016"]
def evalSrOverlap (x : SrCtx) (grants : List OvGrant) : OvResult :=
  if srPrioritized x grants then winOutcome grants [] true else { prioritized := false }

/-- A lone SR with no overlapping resource at all is prioritized and
de-prioritizes nothing. -/
theorem sr_no_overlap_prioritized (x : SrCtx) (h1 : x.slSchOverlap = false)
    (h2 : x.slPrsOverlap = false) (h3 : x.prohibitTimerRunning = false)
    (h4 : x.overlapsGap = false) :
    evalSrOverlap x [] = { prioritized := true } := by
  simp [evalSrOverlap, srPrioritized, h1, h2, h3, h4, winOutcome]

/-- With `lch-basedPrioritization`, an SR whose logical channel has a lower priority
than an overlapping, not de-prioritized grant that cannot go simultaneously is
de-prioritized (when no other condition applies). -/
theorem sr_loses_to_higher_grant (g : OvGrant) (x : SrCtx)
    (hg : g.deprioritized = false) (hs : g.simultaneousWithSr = false)
    (hp : prioHigher (some x.lchPriority) g.priority = false)
    (h1 : x.ableSimultaneousSlSch = false) (h2 : x.slTriggered = false)
    (h3 : x.slSchOverlap = false) (h4 : x.slPrsOverlap = false) :
    (evalSrOverlap x [g]).prioritized = false := by
  simp [evalSrOverlap, srPrioritized, h1, h2, h3, h4, hg, hs, hp]

/-- Every grant de-prioritized by a winning SR transmission is one that is not
allowed to go simultaneously with the SR. -/
theorem srWin_deprio_not_simultaneous (gs : List OvGrant) (i : Nat)
    (x : SrCtx) (h : i ∈ (evalSrOverlap x gs).deprioGrants) :
    ∃ g ∈ gs, g.id = i ∧ g.simultaneousWithSr = false := by
  unfold evalSrOverlap at h
  split at h
  · simp only [winOutcome, ite_true, List.mem_map, List.mem_filter] at h
    obtain ⟨g, ⟨hg, hs⟩, rfl⟩ := h
    exact ⟨g, hg, rfl, by simpa using hs⟩
  · simp at h

/-- A winning dynamic grant de-prioritizes every other overlapping grant. -/
theorem cRnti_win_deprios_all (gp : Option Nat) (gs : List OvGrant) (srs : List OvSr)
    (h : (evalGrantOverlap .cRnti gp gs srs).prioritized = true) :
    (evalGrantOverlap .cRnti gp gs srs).deprioGrants = gs.map (·.id) := by
  unfold evalGrantOverlap at *
  simp only at h ⊢
  split at h <;> simp_all [winOutcome]

/-- A grant is not prioritized when an overlapping configured grant of a
higher priority exists in the same BWP and was not already de-prioritized. -/
theorem cRnti_loses_to_higher_cg (gp : Option Nat) (gs : List OvGrant) (srs : List OvSr)
    (o : OvGrant) (ho : o ∈ gs) (h1 : o.addr = .configured) (h2 : o.sameBwp = true)
    (h3 : o.deprioritized = false) (h4 : prioHigher o.priority gp = true) :
    (evalGrantOverlap .cRnti gp gs srs).prioritized = false := by
  unfold evalGrantOverlap
  simp only
  have : (gs.any fun o => o.addr == .configured && o.sameBwp && !o.deprioritized
      && prioHigher o.priority gp) = true := by
    simp only [List.any_eq_true]
    exact ⟨o, ho, by simp [h1, h2, h3, h4]⟩
  simp [this]

/-! ## Priority of a HARQ process of a configured grant (5.4.1) -/

/-- Candidate HARQ process for a configured grant with `cg-RetransmissionTimer`:
its priority is the highest priority among the logical channels in (or that can
go into) its MAC PDU according to the mapping restrictions of the grant; a channel
with `priorityAdjustmentThreshold` counts with the highest priority that can be
applied or has been applied for it in the LCP procedure (`grantPrio`); a process
with no data has the lowest priority. The result feeds `cgProcessBetter`. -/
def harqCandidate (g : LcpGrant) (chs : List (LcpChannel × PduPrio)) (isRetx : Bool) :
    HarqCandidate :=
  { priority := grantPriority (chs.filter fun x => x.1.allowedOn g), isRetx }

/-- With `intraCG-Prioritization` the HARQ process of higher priority is preferred, the priority
being that of the logical channels multiplexed or multiplexable under the mapping
restrictions. -/
@[req "REQ-38321-5.4.1-021"]
theorem cgProcessBetter_higherPriority (g : LcpGrant) (chs chs' : List (LcpChannel × PduPrio))
    (r r' : Bool)
    (h : grantPriorityBetter (grantPriority (chs.filter fun x => x.1.allowedOn g))
      (grantPriority (chs'.filter fun x => x.1.allowedOn g)) = true) :
    cgProcessBetter true (harqCandidate g chs r) (harqCandidate g chs' r') = true := by
  simp [harqCandidate, cgProcessBetter, h]

/-- For a channel with `priorityAdjustmentThreshold` and a PDU not built yet,
the priority counted is at least as high as the normal one. -/
theorem grantPrio_pending_le (c : LcpChannel) (b : Bool) :
    c.grantPrio (.notBuilt b) ≤ c.priority := by
  unfold LcpChannel.grantPrio
  split
  · simp only; split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Without a buffered priority adjustable PDCP SDU, `additionalPriority` cannot be
applied: the channel counts with its `priority`. -/
theorem grantPrio_not_buffered (c : LcpChannel) : c.grantPrio (.notBuilt false) = c.priority := by
  unfold LcpChannel.grantPrio
  split
  · simp
  · rfl

/-- With `intraCG-Prioritization`, a process with data beats a process with
none. -/
theorem harqCandidate_data_beats_empty (g : LcpGrant) (c : LcpChannel) (a : PduPrio)
    (r r' : Bool) (h : c.allowedOn g = true) :
    cgProcessBetter true (harqCandidate g [(c, a)] r) (harqCandidate g [] r') = true := by
  simp [harqCandidate, cgProcessBetter, grantPriority, grantPriorityBetter, h]

/-! ## Msg3 subPDUs and the generation of a transmission (5.4.2) -/

/-- Indications of the HARQ entity to the Multiplexing and assembly entity. -/
inductive MultiplexingIndication where
  /-- Include the MAC subPDU(s) carrying MAC SDU from the obtained MAC PDU in the subsequent
  uplink transmission. -/
  | includeSduSubPdusOfObtainedPdu
  deriving Repr, DecidableEq

/-- The HARQ entity indicates to Multiplexing and Assembly to include the MAC
subPDU(s) carrying MAC SDUs from the obtained Msg3 PDU in the subsequent uplink
transmission: the grant is in a MAC RAR (not a fallbackRAR, whose PDU is just
obtained from the Msg3 buffer) or on the PDCCH of a beam failure recovery Random
Access, the grant size does not match the Msg3 PDU and the Random Access procedure
was successfully completed upon receiving the grant. -/
@[req "REQ-38321-5.4.2.1-006"]
def includeMsg3SubPdus (g : UlGrantIn) : Option MultiplexingIndication :=
  if g.msg3Pdu && ((g.addr == .rar && !g.fallbackRar) || (g.addr == .cRnti && g.bfrRaCompleted))
      && g.grantSizeMismatch && g.raCompleted
  then some .includeSduSubPdusOfObtainedPdu else none

/-- `pduSource` returns the Msg3-then-Multiplexing source exactly when the
Msg3 subPDUs are included and the Multiplexing and Assembly entity can produce
a PDU (for a grant that does not take the MSGA branch). -/
theorem includeMsg3SubPdus_of_source (c : UlHarqConfig) (g : UlGrantIn) (au : Bool)
    (hm : (g.msgaPdu && (g.addr == .msgA || (g.addr == .rar && g.fallbackRar && g.raCompleted)))
      = false) :
    pduSource c g au = some .msg3ThenMux →
      includeMsg3SubPdus g = some .includeSduSubPdusOfObtainedPdu ∧ g.muxPdu = true := by
  unfold pduSource includeMsg3SubPdus
  rw [hm]
  simp only [Bool.false_eq_true, ite_false]
  intro h
  by_cases c1 : (g.msg3Pdu && g.addr == .rar && g.fallbackRar) = true
  · simp [c1] at h
  · by_cases c2 : (g.msg3Pdu && ((g.addr == .rar && !g.fallbackRar)
        || (g.addr == .cRnti && g.bfrRaCompleted))) = true
    · by_cases c3 : (g.grantSizeMismatch && g.raCompleted && g.muxPdu) = true
      · simp only [Bool.and_eq_true] at c3
        simp [c2, c3.2, c3.1.1, c3.1.2]
      · simp [c1, c2, c3] at h
    · simp only [c1, c2, Bool.false_eq_true, ite_false] at h
      split at h
      · simp at h
      · split at h <;> simp at h

theorem source_of_includeMsg3SubPdus (c : UlHarqConfig) (g : UlGrantIn) (au : Bool)
    (hm : (g.msgaPdu && (g.addr == .msgA || (g.addr == .rar && g.fallbackRar && g.raCompleted)))
      = false) (hmux : g.muxPdu = true) :
    includeMsg3SubPdus g = some .includeSduSubPdusOfObtainedPdu →
      pduSource c g au = some .msg3ThenMux := by
  unfold pduSource includeMsg3SubPdus
  rw [hm]
  intro hi
  split at hi
  case isFalse => simp at hi
  rename_i h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rcases h2 with h2 | h2
  · simp only [beq_iff_eq] at h2
    simp [h1, h2.1, h2.2, h3, h4, hmux]
  · simp only [beq_iff_eq] at h2
    simp [h1, h2.1, h2.2, h3, h4, hmux]

/-- A fallbackRAR grant never includes the Msg3 subPDUs: its PDU is obtained
from the Msg3 buffer as is. -/
theorem fallbackRar_no_msg3SubPdus (g : UlGrantIn) (h : g.addr = .rar) (hf : g.fallbackRar = true) :
    includeMsg3SubPdus g = none := by
  simp [includeMsg3SubPdus, h, hf]

/-- Context of the coexistence with sidelink transmission when a UL
transmission is to be generated (5.4.2.2): NR sidelink grant, configured grants
for V2X sidelink communication, which of them is prioritized, and whether the MAC
entity is able to perform the UL transmission simultaneously. -/
structure SlCoexist where
  nrSlGrant : Bool := false
  v2xCg : Bool := false
  nrPrioritized : Bool := false
  v2xPrioritized : Bool := false
  /-- Able to transmit UL simultaneously with the NR sidelink transmission. -/
  simultaneousNr : Bool := false
  /-- Able to transmit UL simultaneously with the V2X sidelink transmission(s). -/
  simultaneousV2x : Bool := false
  /-- Able to transmit UL simultaneously with the prioritized one(s) when only
  one of the two is prioritized. -/
  simultaneousPrioritized : Bool := false
  deriving Repr

/-- The UL transmission is prioritized over sidelink transmission or can be
simultaneous with it (conditions of 5.4.2.2; the case of no sidelink
transmission at all is included). The second condition reads "and/or" as: able to
be simultaneous with both the NR sidelink and the V2X transmissions (AMB-9721); the
second alternative of the fourth condition applies whenever an NR sidelink grant
exists, with or without V2X configured grants. -/
def ulOverSidelink (x : SlCoexist) : Bool :=
  (!x.nrSlGrant && !x.v2xCg)
  || (x.nrSlGrant && x.v2xCg &&
      ((!x.nrPrioritized && !x.v2xPrioritized) || x.simultaneousNr && x.simultaneousV2x
        || ((x.nrPrioritized != x.v2xPrioritized) && x.simultaneousPrioritized)))
  || (!x.nrSlGrant && x.v2xCg && (!x.v2xPrioritized || x.simultaneousV2x))
  || (x.nrSlGrant && !x.v2xCg && !x.nrPrioritized)
  -- fourth condition, second alternative: any NR sidelink grant, whatever the V2X grants
  || (x.nrSlGrant && x.simultaneousNr)

/-- Context of the "generate a transmission" step of a HARQ process. -/
structure GenTxCtx where
  fromMsg3Buffer : Bool := false
  fromMsgaBuffer : Bool := false
  noMeasurementGap : Bool := true
  isRetx : Bool := false
  /-- A retransmission collides with a transmission of a PDU from the Msg3 or
  MSGA buffer. -/
  collides : Bool := false
  sl : SlCoexist := {}
  /-- The uplink grant stored by the HARQ process. -/
  storedUplinkGrant : GrantAddr × GrantKind := (.cRnti, .normal)
  deriving Repr

/-- Instruction to the physical layer to generate a transmission according to the
stored uplink grant. -/
structure PhyGenerateTransmission where
  storedUplinkGrant : GrantAddr × GrantKind
  deriving Repr, DecidableEq

/-- The HARQ process instructs the physical layer to generate a transmission
according to the stored uplink grant (5.4.2.2): the PDU comes from the Msg3 or
MSGA buffer, or there is no measurement gap and a retransmission does not collide
with such a PDU; and, in each case, the UL transmission is not in conflict with
sidelink transmissions. -/
@[req "REQ-38321-5.4.2.2-011"]
def generateTx (x : GenTxCtx) : Option PhyGenerateTransmission :=
  if (x.fromMsg3Buffer || x.fromMsgaBuffer || (x.noMeasurementGap && (!x.isRetx || !x.collides)))
      && ulOverSidelink x.sl then
    some { storedUplinkGrant := x.storedUplinkGrant }
  else none

/-- A measurement gap blocks the transmission of a PDU that does not come from
the Msg3 or MSGA buffer. -/
theorem generateTx_gap_blocks (x : GenTxCtx) (h1 : x.fromMsg3Buffer = false)
    (h2 : x.fromMsgaBuffer = false) (h3 : x.noMeasurementGap = false) : generateTx x = none := by
  simp [generateTx, h1, h2, h3]

/-! ## Retransmission on another configured grant configuration (5.4.2.2) -/

/-- A configured grant resource used for a transmission: the configured grant configuration,
the HARQ process and the transport block size. -/
structure CgTxResource where
  configuration : Nat
  harqProcessId : Nat
  tbs : Nat
  deriving Repr, DecidableEq

/-- With `cg-RetransmissionTimer` configured, a retransmission with the same HARQ process may be
performed on any configured grant configuration of the same TBS: whether the resource
`retransmission` is allowed after `previous`. -/
@[req "REQ-38321-5.4.2.2-001"]
def cgRetransmissionAllowed (cgRetransmissionTimerConfigured : Bool)
    (previous retransmission : CgTxResource) : Bool :=
  cgRetransmissionTimerConfigured && retransmission.harqProcessId == previous.harqProcessId &&
    retransmission.tbs == previous.tbs

/-- Same for the retransmission of the initial CG-SDT transmission when
`cg-SDT-RetransmissionTimer` is configured. -/
@[req "REQ-38321-5.4.2.2-002"]
def cgSdtRetransmissionAllowed (cgSdtRetransmissionTimerConfigured previousIsInitialCgSdt : Bool)
    (previous retransmission : CgTxResource) : Bool :=
  cgSdtRetransmissionTimerConfigured && previousIsInitialCgSdt &&
    retransmission.harqProcessId == previous.harqProcessId && retransmission.tbs == previous.tbs

/-- The configured grant configuration of the retransmission is free. -/
theorem cgRetransmissionAllowed_any_configuration (r : CgTxResource) (n : Nat) :
    cgRetransmissionAllowed true r { r with configuration := n } = true ∧
      cgSdtRetransmissionAllowed true true r { r with configuration := n } = true := by
  simp [cgRetransmissionAllowed, cgSdtRetransmissionAllowed]

/-! ## Meaning of the retransmission timers (5.8.2) -/

/-- The UE may autonomously retransmit a HARQ process of a configured grant only
when the retransmission timer that applies is not running: `cg-RetransmissionTimer`
for a normal grant, `cg-SDT-RetransmissionTimer` for the initial CG-SDT transmission
with a CCCH message, `cg-RRC-RetransmissionTimer` for the first PUSCH transmission of
RACH-less handover and RACH-less LTM cell switch. -/
def autonomousRetxAllowed (c : UlHarqConfig) (ts : Timers HarqTimer) (h : Fin 32)
    (k : GrantKind) : Bool :=
  match k with
  | .normal => !(c.cgRetransmissionTimer.isSome && ts.isRunning (.cgRetransmission h))
  | .sdtInitial => !(c.cgSdtRetransmissionTimer.isSome && ts.isRunning (.cgSdtRetransmission h))
  | .rachless => !(c.cgRrcRetransmissionTimer.isSome && ts.isRunning (.cgRrcRetransmission h))

/-- While the timer runs the UE does not autonomously retransmit. -/
theorem no_autonomous_retx_while_cgRetx_runs (c : UlHarqConfig) (ts : Timers HarqTimer)
    (h : Fin 32) (hc : c.cgRetransmissionTimer.isSome = true)
    (hr : ts.isRunning (.cgRetransmission h) = true) :
    autonomousRetxAllowed c ts h .normal = false := by
  simp [autonomousRetxAllowed, hc, hr]

theorem no_autonomous_retx_while_sdtRetx_runs (c : UlHarqConfig) (ts : Timers HarqTimer)
    (h : Fin 32) (hc : c.cgSdtRetransmissionTimer.isSome = true)
    (hr : ts.isRunning (.cgSdtRetransmission h) = true) :
    autonomousRetxAllowed c ts h .sdtInitial = false := by
  simp [autonomousRetxAllowed, hc, hr]

theorem no_autonomous_retx_while_rrcRetx_runs (c : UlHarqConfig) (ts : Timers HarqTimer)
    (h : Fin 32) (hc : c.cgRrcRetransmissionTimer.isSome = true)
    (hr : ts.isRunning (.cgRrcRetransmission h) = true) :
    autonomousRetxAllowed c ts h .rachless = false := by
  simp [autonomousRetxAllowed, hc, hr]

/-- The (re)transmission of a configured grant (no LBT failure indication) starts the
retransmission timer for its duration, and while it runs the UE does not autonomously
retransmit the HARQ process. -/
@[req "REQ-38321-5.8.2-002"]
theorem no_autonomous_retx_after_cgRetx_transmission (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (v : Nat)
    (hs : st.harq.stored h = some (.configured, .normal))
    (hv : c.cgRetransmissionTimer = some v) :
    TimerCmd.start (.cgRetransmission h) v ∈
        (harqHandle c ctx st (.input (.transmitted h false))).2.1 ∧
      ∀ ts : Timers HarqTimer, ts.isRunning (.cgRetransmission h) = true →
        autonomousRetxAllowed c ts h .normal = false :=
  ⟨transmitted_starts_cgRetxTimer c ctx st h .normal v hs hv,
    fun ts hr => no_autonomous_retx_while_cgRetx_runs c ts h (by simp [hv]) hr⟩

/-- The (re)transmission of a configured grant (no LBT failure indication) starts the
retransmission timer for its duration, and while it runs the UE does not autonomously
retransmit the HARQ process. -/
@[req "REQ-38321-5.8.2-003"]
theorem no_autonomous_retx_after_sdtRetx_transmission (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (v : Nat)
    (hs : st.harq.stored h = some (.configured, .sdtInitial))
    (hv : c.cgSdtRetransmissionTimer = some v) :
    TimerCmd.start (.cgSdtRetransmission h) v ∈
        (harqHandle c ctx st (.input (.transmitted h false))).2.1 ∧
      ∀ ts : Timers HarqTimer, ts.isRunning (.cgSdtRetransmission h) = true →
        autonomousRetxAllowed c ts h .sdtInitial = false :=
  ⟨transmitted_starts_cgSdtRetxTimer c ctx st h false v hs hv,
    fun ts hr => no_autonomous_retx_while_sdtRetx_runs c ts h (by simp [hv]) hr⟩

/-- The (re)transmission of a configured grant (no LBT failure indication) starts the
retransmission timer for its duration, and while it runs the UE does not autonomously
retransmit the HARQ process. -/
@[req "REQ-38321-5.8.2-004"]
theorem no_autonomous_retx_after_rrcRetx_transmission (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (v : Nat)
    (hs : st.harq.stored h = some (.configured, .rachless))
    (hv : c.cgRrcRetransmissionTimer = some v) :
    TimerCmd.start (.cgRrcRetransmission h) v ∈
        (harqHandle c ctx st (.input (.transmitted h false))).2.1 ∧
      ∀ ts : Timers HarqTimer, ts.isRunning (.cgRrcRetransmission h) = true →
        autonomousRetxAllowed c ts h .rachless = false :=
  ⟨transmitted_starts_cgRrcRetxTimer c ctx st h false v hs hv,
    fun ts hr => no_autonomous_retx_while_rrcRetx_runs c ts h (by simp [hv]) hr⟩

/-- The three timers also block the delivery of a configured grant to the HARQ
entity: with `cg-SDT-RetransmissionTimer` running (and no other timer
configured) nothing is delivered. -/
theorem cg_delivery_blocked_while_sdt_timer_runs (x : CgDeliveryCtx)
    (h1 : x.sdtRetxConfigured = true) (h2 : x.sdtRetxRunning = true)
    (h3 : x.cgRetxConfigured = false) (h4 : x.rrcRetxConfigured = false) :
    cgGrantDelivery x = none := by
  simp [cgGrantDelivery, h1, h2, h3, h4]

theorem cg_delivery_blocked_while_rrc_timer_runs (x : CgDeliveryCtx)
    (h1 : x.rrcRetxConfigured = true) (h2 : x.rrcRetxRunning = true)
    (h3 : x.cgRetxConfigured = false) (h4 : x.sdtRetxConfigured = false) :
    cgGrantDelivery x = none := by
  simp [cgGrantDelivery, h1, h2, h3, h4]

/-! ## SR configurations and their mapping (5.4.4) -/

/-- What can be mapped to an SR configuration. -/
inductive SrSource where
  | lch (id : Nat)
  | scellBfr
  | bfdSetBfr
  | lbtFailureRecovery
  /-- Event triggered L1 measurement report. -/
  | l1Report
  | positioningGapRequest
  | preemptiveBsr
  | timingAdvanceReport
  deriving Repr, DecidableEq

/-- The SR configurations of a MAC entity (zero, one or more) and the mapping
configured by RRC: each logical channel, SCell beam failure recovery, beam
failure recovery of a BFD-RS set, consistent LBT failure recovery and event
triggered L1 measurement report is mapped to zero or one configuration (an index
into `configs`). -/
@[req "REQ-38321-5.4.4-001"]
structure SrMapping where
  configs : List SrConfig := []
  map : SrSource → Option Nat := fun _ => none

/-- Every mapped source points at an existing configuration. -/
def SrMapping.WellFormed (m : SrMapping) : Prop := ∀ s i, m.map s = some i → i < m.configs.length

/-- The SR configuration of a source, if it has one. -/
@[req "REQ-38321-5.4.4-003"]
def SrMapping.configFor (m : SrMapping) (s : SrSource) : Option SrConfig :=
  (m.map s).bind fun i => m.configs[i]?

/-- The SR configuration used for an SR triggered by the given source. An SR
triggered by a Pre-emptive BSR or by Timing Advance reporting may use any SR
configuration (`choice` is the index the UE picks). -/
@[req "REQ-38321-5.4.4-004"]
def SrMapping.configForTrigger (m : SrMapping) (s : SrSource) (choice : Nat) :
    Option SrConfig :=
  match s with
  | .preemptiveBsr | .timingAdvanceReport => m.configs[choice]?
  | _ => m.configFor s

/-- The dedicated SR configuration of the event triggered L1 measurement report,
if one is configured. -/
def SrMapping.dedicatedL1 (m : SrMapping) : Option SrConfig := m.configFor .l1Report

/-- With no SR configuration, no source has one. -/
theorem configFor_none_of_no_configs (m : SrMapping) (h : m.configs = []) (s : SrSource) :
    m.configFor s = none := by
  simp [SrMapping.configFor, h]

/-- A well-formed mapping gives every mapped source a configuration. -/
theorem configFor_some_of_mapped (m : SrMapping) (hw : m.WellFormed) (s : SrSource) (i : Nat)
    (hi : m.map s = some i) : (m.configFor s).isSome = true := by
  have := hw s i hi
  simp [SrMapping.configFor, hi, this]

/-- Any SR configuration may be used for a Pre-emptive BSR or a Timing Advance
report: for every existing configuration there is a choice that selects it. -/
theorem preemptive_any_config (m : SrMapping) (i : Nat) (hi : i < m.configs.length) :
    m.configForTrigger .preemptiveBsr i = some m.configs[i] ∧
    m.configForTrigger .timingAdvanceReport i = some m.configs[i] := by
  simp [SrMapping.configForTrigger, hi]

/-- A source without an SR configuration has no valid PUCCH resource for its
pending SR: the SR procedure of the entity initiates Random Access. -/
theorem unmapped_source_random_access (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState)
    (hp : s.pending = true) :
    (srHandle cfg ctx s (.input (.check false false false))).2.2 = [.initiateRandomAccessOnSpCell] := by
  simp [srHandle, srNoValidPucchStep, hp]

end FiveGLean.TS38321
