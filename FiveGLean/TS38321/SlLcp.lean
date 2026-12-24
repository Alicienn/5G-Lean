/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlCommon
import FiveGLean.TS38321.Lcp
import Mathlib.Data.List.SplitBy

/-!
# TS 38.321 clauses 5.22.1.4.0 to 5.22.1.4.2: sidelink logical channel prioritization

In plain words: when the UE has a sidelink grant for a new transmission it first
picks one destination (the PDU of one SCI only carries logical channels of one
Source/Destination Layer-2 ID pair): the destination that has the highest
priority among its sidelink logical channels that may use this grant (with
`SBj > 0` when some channel has a positive bucket), its pending MAC CEs and its
pending SL-PRS, and that is in SL Active time. Then, among the channels of the
destination, it keeps those that fit the grant, with one HARQ feedback mode only
(a channel with HARQ feedback enabled and one with it disabled are never
multiplexed). Finally the same two-round token-bucket allocation as in the uplink
(`Lcp.lean`) shares the grant: first up to `SBj` in priority order, then the
rest in strict priority order. MAC CEs and data have a fixed priority order.

The uplink allocator `lcp` is reused through `SlLch.toLcp`: `SBj`, `sPBR` and
`sBSD` are its `Bj`, `PBR` and `BSD`. Choices left to the UE are inputs: the
destination among equals (`oracle`), the TBS values (computed by TS 38.214).

Theorems: `slAllocate_cost_le` (the allocation never exceeds the grant, subheaders
included), `slAllocate_cfg_mem` (only channels of the selected destination are
served), `slSelectDest_best` (the selected destination has the best priority among
those in Active time), `slSelectChannels_harq_uniform` (one HARQ feedback mode),
`slRefill_le_bucket` (`SBj` never exceeds the sidelink bucket size), `slItem_order`
(SCCH data first, STCH / SL-PRS data last).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Service class of a sidelink logical channel. -/
inductive SlService where
  | discovery
  | a2xBrid
  | a2xDaa
  | comm
  deriving Repr, DecidableEq, Inhabited

/-- RRC parameters of a sidelink logical channel (clause 5.22.1.4.1.1). Lower
`priority` values are higher priorities. -/
structure SlLch where
  id : Nat
  priority : Nat
  /-- `sl-PrioritisedBitRate`. -/
  spbr : Pbr := .finite 0
  /-- `sl-BucketSizeDuration`, in ticks. -/
  sbsd : Nat := 0
  /-- `sl-configuredGrantType1Allowed`. -/
  cg1Allowed : Option Bool := none
  /-- `sl-AllowedCG-List`. -/
  allowedCg : Option (List Nat) := none
  /-- `sl-HARQ-FeedbackEnabled` is `enabled`. -/
  harqFeedback : Bool := false
  service : SlService := .comm
  /-- Allowed on the carrier of the SCI (multiple carriers, mode 2). -/
  carrierOk : Bool := true
  /-- The channel's priority has `sl-threshCBR-FreqReselection` no lower than the
  CBR of the carrier (multiple carriers, mode 2). -/
  cbrOk : Bool := true
  deriving Repr, DecidableEq

/-- Persistent state of a sidelink logical channel: data available and `SBj`. -/
structure SlLchState where
  cfg : SlLch
  avail : Nat
  sbj : Int := 0
  deriving Repr

/-- The kind of resource pool the sidelink grant belongs to. -/
inductive SlPoolClass where
  /-- `sl-DiscTxPoolSelected` or `sl-DiscTxPoolScheduling`. -/
  | discovery
  /-- A pool of `sl-BWP-PoolConfigA2X`; the services that the pool allows. -/
  | a2x (allowed : List SlService)
  /-- Any other pool (NR sidelink communication). -/
  | normal
  deriving Repr

/-- What the selection rules need to know about the sidelink grant. -/
structure SlGrantCtx where
  pool : SlPoolClass := .normal
  isCgType1 : Bool := false
  /-- Configured grant index (none for a dynamic or selected grant). -/
  cgIndex : Option Nat := none
  /-- PSFCH is configured for the grant. -/
  psfchConfigured : Bool := false
  /-- The UE is capable of PSFCH reception. -/
  psfchCapable : Bool := true
  deriving Repr

/-! ## Token bucket SBj (5.22.1.4.1.1) -/

/-- The uplink logical channel parameters that the sidelink bucket maps to. -/
def SlLch.toLcp (c : SlLch) : LcpChannel :=
  { id := c.id, priority := c.priority, pbr := c.spbr, bsd := c.sbsd,
    configuredGrantType1Allowed := c.cg1Allowed, allowedCgList := c.allowedCg }

/-- The `SBj` variables when the logical channel `j` is established: it starts at zero, the other
channels keep their value. -/
@[req "REQ-38321-5.22.1.4.1.1-001"]
def slEstablishSbj (sbj : Nat → Int) (j : Nat) : Nat → Int := fun i => if i = j then 0 else sbj i

/-- Increment `SBj` by `sPBR x T` before an LCP instance and cap it at the
sidelink bucket size `sPBR x sBSD`. -/
@[req "REQ-38321-5.22.1.4.1.1-003" "REQ-38321-5.22.1.4.1.1-004"]
def slRefill (c : SlLch) (sbj : Int) (elapsed : Nat) : Int := refill c.toLcp sbj elapsed

/-- After a refill `SBj` does not exceed the sidelink bucket size. -/
theorem slRefill_le_bucket (c : SlLch) (sbj : Int) (t b : Nat)
    (hb : bucketSize c.toLcp = some b) : slRefill c sbj t ≤ b :=
  refill_le_bucket c.toLcp sbj t b hb

/-! ## Selection of the destination and of the logical channels (5.22.1.4.1.2) -/

/-- Every condition of a logical channel for the grant except `SBj > 0`. -/
def slChanOk (g : SlGrantCtx) (c : SlLchState) : Bool :=
  decide (0 < c.avail) &&
  (match g.pool with
   | .discovery =>
     decide (c.cfg.service = .discovery)
       && (match c.cfg.cg1Allowed with | some b => !g.isCgType1 || b | none => true)
       && inclOpt c.cfg.allowedCg g.cgIndex
   | .a2x allowed => decide (c.cfg.service ∈ allowed)
   | .normal =>
     decide (c.cfg.service = .comm)
       && (match c.cfg.cg1Allowed with | some b => !g.isCgType1 || b | none => true)
       && inclOpt c.cfg.allowedCg g.cgIndex
       && (g.psfchConfigured || !c.cfg.harqFeedback)
       && c.cfg.carrierOk && c.cfg.cbrOk)

/-- Some logical channel that satisfies the other conditions has `SBj > 0`. -/
def slAnyPositive (g : SlGrantCtx) (chs : List SlLchState) : Bool :=
  chs.any fun c => slChanOk g c && decide (0 < c.sbj)

/-- Channels eligible for the destination selection: the other conditions, and
`SBj > 0` in case any logical channel has `SBj > 0` (AMB-9801: the quantifier
ranges over the channels of all destinations that satisfy the other conditions). -/
def slEligible (anyPos : Bool) (g : SlGrantCtx) (chs : List SlLchState) : List SlLchState :=
  (chs.filter (slChanOk g)).filter fun c => !anyPos || decide (0 < c.sbj)

/-! ### The branch without COT sharing

The destination and channel rules of 5.22.1.4.1.2 written for `slChanOk` and `slEligible` are
those of the branch where no COT sharing information has been received from the lower layers and
the grant is not on a Dedicated SL-PRS resource pool. -/

/-- `slChanOk` under the outer conditions of the branch; `none` when the branch does not apply. -/
def slChanOkNoCot (cotReceived dedicatedPrsGrant : Bool) (g : SlGrantCtx) (c : SlLchState) :
    Option Bool :=
  if !cotReceived && !dedicatedPrsGrant then some (slChanOk g c) else none

/-- `slEligible` under the outer conditions of the branch. -/
def slEligibleNoCot (cotReceived dedicatedPrsGrant anyPos : Bool) (g : SlGrantCtx)
    (chs : List SlLchState) : Option (List SlLchState) :=
  if !cotReceived && !dedicatedPrsGrant then some (slEligible anyPos g chs) else none

/-- Grant in a discovery pool: a channel that satisfies the conditions has discovery data
available and respects the configured grant restrictions. -/
@[req "REQ-38321-5.22.1.4.1.2-002" "REQ-38321-5.22.1.4.1.2-004" "REQ-38321-5.22.1.4.1.2-005"]
theorem slChanOkNoCot_discovery (g : SlGrantCtx) (c : SlLchState) (hp : g.pool = .discovery)
    (h : slChanOkNoCot false false g c = some true) :
    0 < c.avail ∧ c.cfg.service = .discovery ∧
      (g.isCgType1 = true → c.cfg.cg1Allowed ≠ some false) ∧
      inclOpt c.cfg.allowedCg g.cgIndex = true := by
  simp only [slChanOkNoCot, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
  simp only [slChanOk, hp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, ⟨hs, hc⟩, hl⟩ := h
  refine ⟨ha, hs, fun ht hf => ?_, hl⟩
  simp [hf, ht] at hc

/-- Grant in an A2X pool: the channel has data of a service that the pool allows. -/
@[req "REQ-38321-5.22.1.4.1.2-006"]
theorem slChanOkNoCot_a2x (g : SlGrantCtx) (c : SlLchState) (allowed : List SlService)
    (hp : g.pool = .a2x allowed) (h : slChanOkNoCot false false g c = some true) :
    0 < c.avail ∧ c.cfg.service ∈ allowed := by
  simp only [slChanOkNoCot, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
  simpa only [slChanOk, hp, Bool.and_eq_true, decide_eq_true_eq] using h

/-- Grant in any other pool: the channel has communication data, respects the configured grant
restrictions and has HARQ feedback disabled when PSFCH is not configured for the grant. -/
@[req "REQ-38321-5.22.1.4.1.2-008" "REQ-38321-5.22.1.4.1.2-010" "REQ-38321-5.22.1.4.1.2-011" "REQ-38321-5.22.1.4.1.2-012"]
theorem slChanOkNoCot_normal (g : SlGrantCtx) (c : SlLchState) (hp : g.pool = .normal)
    (h : slChanOkNoCot false false g c = some true) :
    0 < c.avail ∧ c.cfg.service = .comm ∧
      (g.isCgType1 = true → c.cfg.cg1Allowed ≠ some false) ∧
      inclOpt c.cfg.allowedCg g.cgIndex = true ∧
      (g.psfchConfigured = false → c.cfg.harqFeedback = false) := by
  simp only [slChanOkNoCot, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
  simp only [slChanOk, hp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, ⟨⟨⟨⟨hs, hc⟩, hl⟩, hf⟩, _⟩, _⟩ := h
  refine ⟨ha, hs, fun ht hn => ?_, hl, fun hn => ?_⟩
  · simp [hn, ht] at hc
  · simpa [hn] using hf

/-- In case some logical channel has `SBj > 0`, only channels with `SBj > 0` are eligible. -/
@[req "REQ-38321-5.22.1.4.1.2-003" "REQ-38321-5.22.1.4.1.2-007" "REQ-38321-5.22.1.4.1.2-009"]
theorem slEligibleNoCot_positive (g : SlGrantCtx) (chs l : List SlLchState) (c : SlLchState)
    (h : slEligibleNoCot false false true g chs = some l) (hc : c ∈ l) : 0 < c.sbj := by
  simp only [slEligibleNoCot, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
  subst h
  simp only [slEligible, List.mem_filter, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  exact hc.2

/-- A destination (Source/Destination Layer-2 ID pair and cast type) with its
channels, its pending MAC CE and pending SL-PRS priorities. -/
structure SlDest where
  id : Nat
  cast : SlCast := .unicast
  /-- In the SL Active time of the destination for the transmission occasion (or
  SL DRX is not applied). -/
  inActive : Bool := true
  chans : List SlLchState := []
  /-- Priority value of a pending MAC CE for this destination. -/
  cePriority : Option Nat := none
  /-- Priority value of a pending SL-PRS transmission for this destination. -/
  prsPriority : Option Nat := none
  deriving Repr

/-- The best (lowest) priority value of the destination among its eligible
channels, its MAC CE and its pending SL-PRS; none if it is not in Active time or
has nothing to send. -/
def slDestPriority (anyPos : Bool) (g : SlGrantCtx) (d : SlDest) : Option Nat :=
  if d.inActive then
    ((slEligible anyPos g d.chans).map (·.cfg.priority) ++ d.cePriority.toList
      ++ d.prsPriority.toList).min?
  else none

/-- The destinations that have the best priority. -/
def slBestDests (g : SlGrantCtx) (ds : List SlDest) : List SlDest :=
  let anyPos := ds.any fun d => slAnyPositive g d.chans
  match (ds.filterMap (slDestPriority anyPos g)).min? with
  | none => []
  | some m => ds.filter fun d => slDestPriority anyPos g d = some m

/-- Destination selection. Which destination is selected among several with the
same highest priority is left to the UE (NOTE 1 of 5.22.1.4.1.2): `oracle`
picks the `oracle mod n`-th of the `n` best destinations. -/
def slSelectDest (oracle : Nat) (g : SlGrantCtx) (ds : List SlDest) : Option SlDest :=
  let b := slBestDests g ds
  if h : b.length = 0 then none else b[oracle % b.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))

theorem slSelectDest_best_mem (oracle : Nat) (g : SlGrantCtx) (ds : List SlDest) (d : SlDest)
    (h : slSelectDest oracle g ds = some d) : d ∈ slBestDests g ds := by
  unfold slSelectDest at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact List.getElem_mem _

theorem slSelectDest_mem (oracle : Nat) (g : SlGrantCtx) (ds : List SlDest) (d : SlDest)
    (h : slSelectDest oracle g ds = some d) : d ∈ ds := by
  have := slSelectDest_best_mem oracle g ds d h
  unfold slBestDests at this
  dsimp only at this
  split at this
  · simp at this
  · exact (List.mem_filter.mp this).1

/-- The selected destination is in SL Active time. -/
theorem slSelectDest_active (oracle : Nat) (g : SlGrantCtx) (ds : List SlDest) (d : SlDest)
    (h : slSelectDest oracle g ds = some d) :
    ∃ p, slDestPriority (ds.any fun d => slAnyPositive g d.chans) g d = some p := by
  have := slSelectDest_best_mem oracle g ds d h
  unfold slBestDests at this
  dsimp only at this
  split at this
  · simp at this
  · rename_i m _
    exact ⟨m, by simpa using (List.mem_filter.mp this).2⟩

/-- The selected destination has the best priority: every destination that is
in Active time and has something to send has a priority value that is not
smaller. -/
theorem slSelectDest_best (oracle : Nat) (g : SlGrantCtx) (ds : List SlDest) (d : SlDest)
    (h : slSelectDest oracle g ds = some d) :
    ∃ p, slDestPriority (ds.any fun d => slAnyPositive g d.chans) g d = some p ∧
      ∀ d' ∈ ds, ∀ q, slDestPriority (ds.any fun d => slAnyPositive g d.chans) g d' = some q →
        p ≤ q := by
  have hm := slSelectDest_best_mem oracle g ds d h
  unfold slBestDests at hm
  dsimp only at hm
  split at hm
  · simp at hm
  · rename_i m hmin
    refine ⟨m, by simpa using (List.mem_filter.mp hm).2, ?_⟩
    intro d' hd' q hq
    have hmem : q ∈ ds.filterMap (slDestPriority (ds.any fun d => slAnyPositive g d.chans) g) :=
      List.mem_filterMap.mpr ⟨d', hd', hq⟩
    exact (List.min?_eq_some_iff.mp hmin).2 q hmem

/-- The first channel of highest priority (ties in list order). -/
def slHighest : List SlLchState → Option SlLchState
  | [] => none
  | c :: t =>
    match slHighest t with
    | none => some c
    | some b => if b.cfg.priority < c.cfg.priority then some b else some c

/-- The logical channels of the selected destination that take part in the
allocation: the conditions of the grant (without the `SBj` condition) and the
HARQ feedback mode of the highest priority channel (disabled if PSFCH is not
configured for the grant or the UE cannot receive PSFCH). -/
@[req "REQ-38321-5.22.1.4.0-001"]
def slSelectChannels (g : SlGrantCtx) (d : SlDest) : List SlLchState :=
  let ok := d.chans.filter (slChanOk g)
  let fb := if g.psfchConfigured && g.psfchCapable then
      (match slHighest ok with | some c => c.cfg.harqFeedback | none => false)
    else false
  ok.filter fun c => c.cfg.harqFeedback == fb

/-- Multiplexing restriction: a channel with `sl-HARQ-FeedbackEnabled` `enabled` and
one with `disabled` are never in the same MAC PDU. -/
@[req "REQ-38321-5.22.1.4.1.3-016"]
theorem slSelectChannels_harq_uniform (g : SlGrantCtx) (d : SlDest) (x y : SlLchState)
    (hx : x ∈ slSelectChannels g d) (hy : y ∈ slSelectChannels g d) :
    x.cfg.harqFeedback = y.cfg.harqFeedback := by
  unfold slSelectChannels at hx hy
  have a := (List.mem_filter.mp hx).2
  have b := (List.mem_filter.mp hy).2
  simp only [beq_iff_eq] at a b
  rw [a, b]

/-- Without PSFCH on the grant only channels with HARQ feedback disabled are
selected. -/
theorem slSelectChannels_no_psfch (g : SlGrantCtx) (d : SlDest) (h : g.psfchConfigured = false)
    (x : SlLchState) (hx : x ∈ slSelectChannels g d) : x.cfg.harqFeedback = false := by
  unfold slSelectChannels at hx
  have a := (List.mem_filter.mp hx).2
  simp [h] at a
  exact a

/-! ## Allocation (5.22.1.4.1.3) -/

/-- The grant as seen by the shared allocator: the sidelink mapping restrictions
are already applied by `slChanOk`. -/
def SlGrantCtx.toLcp (g : SlGrantCtx) : LcpGrant :=
  { scs := 0, puschDuration := 0, isCgType1 := g.isCgType1, cell := 0, cgIndex := g.cgIndex }

/-- A sidelink logical channel as a slot of the allocator. -/
def SlLchState.toSlot (c : SlLchState) : Slot :=
  { cfg := c.cfg.toLcp, avail := c.avail, bj := c.sbj }

/-- Serving logical channels of equal priority "equally": the bytes of `rem` are given round by round
in equal parts to the channels whose demand is not yet met (water filling); `fuel` bounds the
rounds. -/
def slFairShareGo : Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, served => served
  | fuel + 1, rem, demand, served =>
    let open_ := (demand.zip served).filter (fun (d, s) => s < d) |>.length
    if open_ = 0 ∨ rem = 0 then served else
      let q := rem / open_
      if q = 0 then
        -- fewer bytes than channels: one byte each to the first `rem` unsatisfied channels
        let rec give : Nat → List (Nat × Nat) → List Nat
          | _, [] => []
          | k, (d, s) :: t => if s < d ∧ 0 < k then (s + 1) :: give (k - 1) t else s :: give k t
        give rem (demand.zip served)
      else
        let served' := (demand.zip served).map fun (d, s) => if s < d then min d (s + q) else s
        let used := (served'.zip served).foldl (fun a (x, y) => a + (x - y)) 0
        slFairShareGo fuel (rem - used) demand served'

/-- Equal share of `rem` bytes among channels of equal priority with the given demands. -/
def slFairShare (rem : Nat) (demand : List Nat) : List Nat :=
  slFairShareGo (demand.length + 1) rem demand (demand.map fun _ => 0)

/-- How the UE serves logical channels of equal priority: "equally" (the default) or in list order
(the other behaviour that the "should" permits). -/
@[req "REQ-38321-5.22.1.4.1.3-010"]
def slServeEqualPriority (equally : Bool) (rem : Nat) (demand : List Nat) : List Nat :=
  if equally then slFairShare rem demand
  else (demand.foldl (fun (a : Nat × List Nat) d => (a.1 - min a.1 d, a.2 ++ [min a.1 d])) (rem, [])).2

/-- Segmentation policy of the UE for the RLC SDU (or partially transmitted SDU or retransmitted
RLC PDU) of size `sdu` and remaining resources `room`: the UE does not segment when the whole
SDU fits (the default, "should not"); `segmentAnyway` models the UE that segments nevertheless. If
the SDU does not fit, the segment is maximised to fill the room. -/
@[req "REQ-38321-5.22.1.4.1.3-012"]
def slSegmentSize (segmentAnyway : Option Nat) (sdu room : Nat) : Nat :=
  if sdu ≤ room then (match segmentAnyway with | some k => min k sdu | none => sdu) else room

/-- The choices the UE makes during the SL scheduling: whether channels of equal priority are
served equally (the "should"; otherwise in list order) and whether it segments an SDU that fits
(`some k`: it serves `k` bytes of it; the "should not" default is `none`). -/
structure SlSchedPolicy where
  equalPriority : Bool := true
  segmentAnyway : Option Nat := none
  /-- Size in bytes of the next RLC SDU (or partially transmitted SDU or retransmitted RLC PDU) of
  each channel, in the order of the channels; a missing or 0 entry means that it is unknown, then
  no segmentation rule applies. -/
  nextSdu : List Nat := []
  deriving Repr, DecidableEq

/-- A slot with the size of the next SDU of its channel. -/
abbrev SdSlot := Slot × Nat

/-- Serve one channel with a quota `q` of bytes (its share of the equal priority group): the bytes
are those of `serve` limited by the quota, except that when the quota would cut the next SDU, the
segmentation rule of the policy decides (`slSegmentSize`: the whole SDU when it fits, otherwise
the segment fills the room). `Bj` is decremented by the bytes served in the first round (it may
become negative, NOTE 1). -/
def serveQ (hdr : Nat) (r : Round) (pol : SlSchedPolicy) (rem q : Nat) (p : SdSlot) : Nat × SdSlot :=
  let s := p.1
  let want := min (s.cap r) q
  let t0 := if want < p.2 then slSegmentSize pol.segmentAnyway p.2 (s.room hdr rem) else want
  let a := serve hdr .second rem { s with avail := min t0 s.avail }
  let got := a.2.served - s.served
  (a.1, ({ a.2 with avail := s.avail - got, bj := if r = .first then s.bj - (got : Int) else s.bj }, p.2))

/-- One pass over the channels of one equal priority group with the given quotas (a missing quota
is 0). -/
def passQ (hdr : Nat) (r : Round) (pol : SlSchedPolicy) : Nat → List SdSlot → List Nat → Nat × List SdSlot
  | rem, [], _ => (rem, [])
  | rem, p :: t, qs =>
    let a := serveQ hdr r pol rem (qs.headD 0) p
    let b := passQ hdr r pol a.1 t qs.tail
    (b.1, a.2 :: b.2)

/-- The quotas of an equal priority group: with the equal-priority policy the room left is shared
equally among the channels with data (`slServeEqualPriority`, after the subheaders of the channels
not yet served), otherwise each channel may take all it can, in list order. -/
def groupQuotas (hdr : Nat) (r : Round) (pol : SlSchedPolicy) (rem : Nat) (g : List SdSlot) : List Nat :=
  let dem := g.map fun p => p.1.cap r
  let k := ((g.zip dem).filter fun (p, d) => p.1.served = 0 && 0 < d).length
  slServeEqualPriority pol.equalPriority (if pol.equalPriority then rem - hdr * k else rem) dem

/-- One pass over the channels grouped by equal priority. -/
def passG (hdr : Nat) (r : Round) (pol : SlSchedPolicy) : Nat → List (List SdSlot) → Nat × List SdSlot
  | rem, [] => (rem, [])
  | rem, g :: gs =>
    let a := passQ hdr r pol rem g (groupQuotas hdr r pol rem g)
    let b := passG hdr r pol a.1 gs
    (b.1, a.2 ++ b.2)

/-- Decreasing priority order, ties in list order, with the equal priority runs as groups. -/
def sortGroups (l : List SdSlot) : List (List SdSlot) :=
  (l.mergeSort (fun a b => decide (a.1.applied ≤ b.1.applied))).splitBy
    (fun a b => a.1.applied == b.1.applied)

/-- The LCP of the shared allocator with the equal priority and segmentation policy of 5.22.1.4.1.3
(the two rounds of `lcp`). -/
def lcpPol (hdr rem : Nat) (g : LcpGrant) (pol : SlSchedPolicy) (l : List SdSlot) : Nat × List SdSlot :=
  let r1 := passG hdr .first pol rem (sortGroups (l.map fun p => (select g p.1, p.2)))
  passG hdr .second pol r1.1 (sortGroups r1.2)

/-- The channels as slots with the size of their next SDU. -/
def slSdSlots (pol : SlSchedPolicy) (chs : List SlLchState) : List SdSlot :=
  chs.zipIdx.map fun (c, i) => (c.toSlot, pol.nextSdu.getD i 0)

theorem slSdSlots_mem (pol : SlSchedPolicy) (chs : List SlLchState) (p : SdSlot)
    (h : p ∈ slSdSlots pol chs) : ∃ c ∈ chs, p.1 = c.toSlot := by
  unfold slSdSlots at h
  obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨c, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc), rfl⟩

/-- Resource allocation of a new SL-SCH transmission: the channels selected for the
SCI with `SBj > 0` are served in decreasing priority order (all data of a channel
with infinite `sPBR` first), `SBj` is decremented by the bytes served, then the
remaining resources are served in strict decreasing priority order whatever `SBj`,
channels of equal priority equally (`pol.equalPriority`, `slServeEqualPriority`), an SDU that
fits not being segmented and a segment filling the grant (`slSegmentSize`).
`hdr` is the subheader size, `rem` the bytes of the grant for SDUs and subheaders. -/
@[req "REQ-38321-5.22.1.4.1.3-007" "REQ-38321-5.22.1.4.1.3-008" "REQ-38321-5.22.1.4.1.3-009"
  "REQ-38321-5.22.1.4.1.3-013"]
def slAllocate (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState)
    (pol : SlSchedPolicy := {}) : Nat × List Slot :=
  let r := lcpPol hdr rem g.toLcp pol (slSdSlots pol chs)
  (r.1, r.2.map (·.1))

theorem serve_cfg (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    (serve hdr r rem s).2.cfg = s.cfg := by
  unfold serve; split <;> rfl

theorem pass_cfg_mem (hdr : Nat) (r : Round) :
    ∀ (l : List Slot) (rem : Nat) (s : Slot), s ∈ (pass hdr r rem l).2 → ∃ s0 ∈ l, s.cfg = s0.cfg
  | [], rem, s, h => by simp [pass] at h
  | x :: t, rem, s, h => by
    simp only [pass, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, List.mem_cons_self .., serve_cfg hdr r rem x⟩
    · obtain ⟨s0, hs0, e⟩ := pass_cfg_mem hdr r t _ s h
      exact ⟨s0, List.mem_cons_of_mem _ hs0, e⟩

/-! ### Properties of the allocation -/

/-- Bytes charged to the grant by a list of slots with SDU sizes. -/
def costS (hdr : Nat) (l : List SdSlot) : Nat := (l.map fun p => p.1.cost hdr).sum

def costG (hdr : Nat) (gs : List (List SdSlot)) : Nat := (gs.map (costS hdr)).sum

theorem costG_eq (hdr : Nat) : ∀ gs : List (List SdSlot), costG hdr gs = costS hdr gs.flatten
  | [] => rfl
  | g :: gs => by
    have := costG_eq hdr gs
    simp only [costG, costS, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append] at *
    omega

theorem serveQ_cost (hdr : Nat) (r : Round) (pol : SlSchedPolicy) (rem q : Nat) (p : SdSlot) :
    (serveQ hdr r pol rem q p).1 + (serveQ hdr r pol rem q p).2.1.cost hdr = rem + p.1.cost hdr ∧
    (serveQ hdr r pol rem q p).1 ≤ rem := by
  unfold serveQ
  dsimp only
  generalize hs : ({ p.1 with avail := min (if min (p.1.cap r) q < p.2 then
      slSegmentSize pol.segmentAnyway p.2 (p.1.room hdr rem) else min (p.1.cap r) q) p.1.avail } : Slot) = s'
  have h := serve_cost hdr .second rem s'
  have e : s'.cost hdr = p.1.cost hdr := by rw [← hs]; rfl
  rw [e] at h
  simpa [Slot.cost] using h

theorem passQ_cost (hdr : Nat) (r : Round) (pol : SlSchedPolicy) :
    ∀ (l : List SdSlot) (rem : Nat) (qs : List Nat),
      (passQ hdr r pol rem l qs).1 + costS hdr (passQ hdr r pol rem l qs).2 = rem + costS hdr l ∧
      (passQ hdr r pol rem l qs).1 ≤ rem
  | [], rem, qs => by simp [passQ, costS]
  | p :: t, rem, qs => by
    have h1 := serveQ_cost hdr r pol rem (qs.headD 0) p
    have h2 := passQ_cost hdr r pol t (serveQ hdr r pol rem (qs.headD 0) p).1 qs.tail
    simp only [passQ, costS, List.map_cons, List.sum_cons] at h2 h1 ⊢
    constructor <;> omega

theorem passG_cost (hdr : Nat) (r : Round) (pol : SlSchedPolicy) :
    ∀ (gs : List (List SdSlot)) (rem : Nat),
      (passG hdr r pol rem gs).1 + costS hdr (passG hdr r pol rem gs).2 = rem + costG hdr gs ∧
      (passG hdr r pol rem gs).1 ≤ rem
  | [], rem => by simp [passG, costS, costG]
  | g :: gs, rem => by
    have h1 := passQ_cost hdr r pol g rem (groupQuotas hdr r pol rem g)
    have h2 := passG_cost hdr r pol gs (passQ hdr r pol rem g (groupQuotas hdr r pol rem g)).1
    simp only [passG, costG, costS, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at h2 h1 ⊢
    constructor <;> omega

theorem sortGroups_flatten (l : List SdSlot) :
    (sortGroups l).flatten = l.mergeSort (fun a b => decide (a.1.applied ≤ b.1.applied)) := by
  unfold sortGroups
  exact List.flatten_splitBy _ _

theorem costS_perm (hdr : Nat) {l l' : List SdSlot} (h : l.Perm l') : costS hdr l = costS hdr l' :=
  List.Perm.sum_nat (h.map _)

theorem costG_sortGroups (hdr : Nat) (l : List SdSlot) : costG hdr (sortGroups l) = costS hdr l := by
  rw [costG_eq, sortGroups_flatten]
  exact costS_perm hdr (List.mergeSort_perm _ _)

theorem costS_select (hdr : Nat) (g : LcpGrant) (l : List SdSlot) (h0 : ∀ p ∈ l, p.1.served = 0) :
    costS hdr (l.map fun p => (select g p.1, p.2)) = 0 := by
  unfold costS
  induction l with
  | nil => rfl
  | cons p t ih =>
    have hs := h0 p (List.mem_cons_self ..)
    have hs' : (select g p.1).served = 0 := by unfold select; split <;> simp [hs]
    simp only [List.map_cons, List.sum_cons, Slot.cost, hs', ite_true, Nat.zero_add]
    exact ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))

theorem lcpPol_cost_le (hdr rem : Nat) (g : LcpGrant) (pol : SlSchedPolicy) (l : List SdSlot)
    (h0 : ∀ p ∈ l, p.1.served = 0) :
    costS hdr (lcpPol hdr rem g pol l).2 ≤ rem := by
  unfold lcpPol
  dsimp only
  have h1 := passG_cost hdr .first pol (sortGroups (l.map fun p => (select g p.1, p.2))) rem
  generalize passG hdr .first pol rem (sortGroups (l.map fun p => (select g p.1, p.2))) = r1 at *
  have h2 := passG_cost hdr .second pol (sortGroups r1.2) r1.1
  rw [costG_sortGroups, costS_select hdr g l h0] at h1
  rw [costG_sortGroups] at h2
  omega

/-- The bytes allocated, subheaders included, never exceed the grant. -/
theorem slAllocate_cost_le (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState)
    (pol : SlSchedPolicy := {}) :
    totalCost hdr (slAllocate hdr rem g chs pol).2 ≤ rem := by
  have := lcpPol_cost_le hdr rem g.toLcp pol (slSdSlots pol chs)
    (by intro p hp; obtain ⟨c, _, e⟩ := slSdSlots_mem pol chs p hp; rw [e]; rfl)
  simpa [slAllocate, costS, totalCost, Function.comp_def] using this

theorem serveQ_cfg (hdr : Nat) (r : Round) (pol : SlSchedPolicy) (rem q : Nat) (p : SdSlot) :
    (serveQ hdr r pol rem q p).2.1.cfg = p.1.cfg := by
  unfold serveQ
  dsimp only
  exact serve_cfg hdr .second rem _

theorem passQ_cfg_mem (hdr : Nat) (r : Round) (pol : SlSchedPolicy) :
    ∀ (l : List SdSlot) (rem : Nat) (qs : List Nat) (x : SdSlot),
      x ∈ (passQ hdr r pol rem l qs).2 → ∃ p ∈ l, x.1.cfg = p.1.cfg
  | [], rem, qs, x, h => by simp [passQ] at h
  | p :: t, rem, qs, x, h => by
    simp only [passQ, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨p, List.mem_cons_self .., serveQ_cfg hdr r pol rem _ p⟩
    · obtain ⟨p0, hp0, e⟩ := passQ_cfg_mem hdr r pol t _ qs.tail x h
      exact ⟨p0, List.mem_cons_of_mem _ hp0, e⟩

theorem passG_cfg_mem (hdr : Nat) (r : Round) (pol : SlSchedPolicy) :
    ∀ (gs : List (List SdSlot)) (rem : Nat) (x : SdSlot),
      x ∈ (passG hdr r pol rem gs).2 → ∃ p ∈ gs.flatten, x.1.cfg = p.1.cfg
  | [], rem, x, h => by simp [passG] at h
  | g :: gs, rem, x, h => by
    simp only [passG, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p0, hp0, e⟩ := passQ_cfg_mem hdr r pol g rem _ x h
      exact ⟨p0, by simp [hp0], e⟩
    · obtain ⟨p0, hp0, e⟩ := passG_cfg_mem hdr r pol gs _ x h
      exact ⟨p0, by simp [hp0], e⟩

/-- Only the channels passed to the allocation (those of the selected
destination) are served: every output slot has the configuration of an input. -/
theorem slAllocate_cfg_mem (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState) (s : Slot)
    (pol : SlSchedPolicy := {})
    (h : s ∈ (slAllocate hdr rem g chs pol).2) : ∃ c ∈ chs, s.cfg = c.cfg.toLcp := by
  unfold slAllocate lcpPol at h
  dsimp only at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨p1, hp1, e1⟩ := passG_cfg_mem hdr .second pol _ _ x hx
  rw [sortGroups_flatten] at hp1
  have hp := (List.mergeSort_perm _ _).mem_iff.mp hp1
  obtain ⟨p2, hp2, e2⟩ := passG_cfg_mem hdr .first pol _ _ p1 hp
  rw [sortGroups_flatten] at hp2
  have hq := (List.mergeSort_perm _ _).mem_iff.mp hp2
  obtain ⟨p3, hp3, rfl⟩ := List.mem_map.mp hq
  obtain ⟨c, hc, e3⟩ := slSdSlots_mem pol chs p3 hp3
  refine ⟨c, hc, ?_⟩
  rw [e1, e2]
  unfold select; split <;> rw [e3] <;> rfl

/-- For a sidelink grant of a Shared SL-PRS resource pool with SL-PRS pending for
the selected destination (`pendingPrs` is its priority value): the TBS is derived
assuming the SL-PRS is transmitted (`tbsWithPrs`); the SL-PRS is transmitted if all
the SL-SCH data of channels with higher priority than the SL-PRS fits, otherwise
the TBS is derived without SL-PRS (`tbsWithout`). Returns (SL-PRS transmitted, TBS),
or `none` when there is no determination to make. -/
@[req "REQ-38321-5.22.1.4.1.3-003" "REQ-38321-5.22.1.4.1.3-004"]
def slPrsDecision (hdr tbsWithPrs tbsWithout : Nat) (sharedPrsPool : Bool)
    (pendingPrs : Option Nat) (chs : List SlLchState) : Option (Bool × Nat) :=
  if !sharedPrsPool then none else
  pendingPrs.map fun prsPriority =>
    let higher := chs.filter fun c => decide (c.cfg.priority < prsPriority) && decide (0 < c.avail)
    let need := (higher.map fun c => c.avail + hdr).sum
    if need ≤ tbsWithPrs then (true, tbsWithPrs) else (false, tbsWithout)

/-- A MAC PDU is not generated for the HARQ entity when there is no sidelink MAC CE
for the transmission, the PDU has no MAC SDU and it is not associated with an
SL-PRS on a Shared SL-PRS resource pool. -/
@[req "REQ-38321-5.22.1.4.1.3-017" "REQ-38321-5.22.1.4.1.3-018" "REQ-38321-5.22.1.4.1.3-019"
  "REQ-38321-5.22.1.4.1.3-020" "REQ-38321-5.22.1.4.1.3-021" "REQ-38321-5.22.1.4.1.3-022"]
def slSkipPdu (csiCe drxCe iucReqCe iucInfoCe : Bool) (nSdus : Nat) (prsShared : Bool) : Bool :=
  !csiCe && !drxCe && !iucReqCe && !iucInfoCe && decide (nSdus = 0) && !prsShared

/-- With a grant of at least 12 bytes and data available and allowed, the MAC entity
does not transmit only padding. -/
def slMustCarryData (grantBytes : Nat) (dataAvailableAndAllowed : Bool) : Bool :=
  dataAvailableAndAllowed && decide (12 ≤ grantBytes)

/-- Items competing for the room of a sidelink MAC PDU. -/
inductive SlItem where
  | scchData
  | csiReportCe
  | iucRequestCe
  | iucInformationCe
  | drxCommandCe
  | stchOrPrsData
  deriving Repr, DecidableEq

/-- Position in the priority order (0 is the highest). The order between the IUC
Request and IUC Information CEs is left to the UE (NOTE 2): they share a rank. -/
@[req "REQ-38321-5.22.1.4.1.3-023" "REQ-38321-5.22.1.4.1.3-024" "REQ-38321-5.22.1.4.1.3-025"
  "REQ-38321-5.22.1.4.1.3-026" "REQ-38321-5.22.1.4.1.3-027" "REQ-38321-5.22.1.4.1.3-028"]
def SlItem.rank : SlItem → Nat
  | .scchData => 0
  | .csiReportCe => 1
  | .iucRequestCe => 2
  | .iucInformationCe => 2
  | .drxCommandCe => 3
  | .stchOrPrsData => 4

/-- SCCH data first, STCH and SL-PRS data last. -/
theorem slItem_order (i : SlItem) :
    SlItem.scchData.rank ≤ i.rank ∧ i.rank ≤ SlItem.stchOrPrsData.rank := by
  cases i <;> simp [SlItem.rank]

/-- The priority order of the items of a sidelink MAC PDU (5.22.1.4.1.3); the order of the two
IUC CEs is left to the UE (NOTE 2), here Request first. The PDU layout (6.1.6) is in `PduSl`. -/
def slMuxOrder : List SlItem :=
  [.scchData, .csiReportCe, .iucRequestCe, .iucInformationCe, .drxCommandCe, .stchOrPrsData]

end FiveGLean.TS38321
