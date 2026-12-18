/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlCommon
import FiveGLean.TS38321.Lcp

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

/-- `SBj` of a newly established logical channel. -/
@[req "REQ-38321-5.22.1.4.1.1-001"]
def slInitialSbj : Int := 0

/-- Increment `SBj` by `sPBR x T` before an LCP instance and cap it at the
sidelink bucket size `sPBR x sBSD`. -/
@[req "REQ-38321-5.22.1.4.1.1-002" "REQ-38321-5.22.1.4.1.1-003" "REQ-38321-5.22.1.4.1.1-004"]
def slRefill (c : SlLch) (sbj : Int) (elapsed : Nat) : Int := refill c.toLcp sbj elapsed

/-- After a refill `SBj` does not exceed the sidelink bucket size. -/
@[req "REQ-38321-5.22.1.4.1.1-004"]
theorem slRefill_le_bucket (c : SlLch) (sbj : Int) (t b : Nat)
    (hb : bucketSize c.toLcp = some b) : slRefill c sbj t ≤ b :=
  refill_le_bucket c.toLcp sbj t b hb

/-! ## Selection of the destination and of the logical channels (5.22.1.4.1.2) -/

/-- Every condition of a logical channel for the grant except `SBj > 0`. -/
@[req "REQ-38321-5.22.1.4.1.2-002" "REQ-38321-5.22.1.4.1.2-004" "REQ-38321-5.22.1.4.1.2-005"
  "REQ-38321-5.22.1.4.1.2-006" "REQ-38321-5.22.1.4.1.2-008" "REQ-38321-5.22.1.4.1.2-010"
  "REQ-38321-5.22.1.4.1.2-011" "REQ-38321-5.22.1.4.1.2-012"]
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
@[req "REQ-38321-5.22.1.4.1.2-003" "REQ-38321-5.22.1.4.1.2-007" "REQ-38321-5.22.1.4.1.2-009"]
def slEligible (anyPos : Bool) (g : SlGrantCtx) (chs : List SlLchState) : List SlLchState :=
  (chs.filter (slChanOk g)).filter fun c => !anyPos || decide (0 < c.sbj)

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
@[req "REQ-38321-5.22.1.4.1.2-001"]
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
@[req "REQ-38321-5.22.1.4.1.2-001"]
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
@[req "REQ-38321-5.22.1.4.1.2-001"]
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
@[req "REQ-38321-5.22.1.4.1.2-001"]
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

/-- Resource allocation of a new SL-SCH transmission: the channels selected for the
SCI with `SBj > 0` are served in decreasing priority order (all data of a channel
with infinite `sPBR` first), `SBj` is decremented by the bytes served, then the
remaining resources are served in strict decreasing priority order whatever `SBj`.
`hdr` is the subheader size, `rem` the bytes of the grant for SDUs and subheaders. -/
@[req "REQ-38321-5.22.1.4.1.3-006" "REQ-38321-5.22.1.4.1.3-007" "REQ-38321-5.22.1.4.1.3-008"
  "REQ-38321-5.22.1.4.1.3-009" "REQ-38321-5.22.1.4.1.3-013"]
def slAllocate (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState) : Nat × List Slot :=
  lcp hdr rem g.toLcp (chs.map SlLchState.toSlot)

/-- The bytes allocated, subheaders included, never exceed the grant. -/
@[req "REQ-38321-5.22.1.4.1.3-006" "REQ-38321-5.22.1.4.1.3-014"]
theorem slAllocate_cost_le (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState) :
    totalCost hdr (slAllocate hdr rem g chs).2 ≤ rem :=
  lcp_cost_le hdr rem g.toLcp _ (by intro s hs; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs; rfl)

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

/-- Only the channels passed to the allocation (those of the selected
destination) are served: every output slot has the configuration of an input. -/
@[req "REQ-38321-5.22.1.4.0-001"]
theorem slAllocate_cfg_mem (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState) (s : Slot)
    (h : s ∈ (slAllocate hdr rem g chs).2) : ∃ c ∈ chs, s.cfg = c.cfg.toLcp := by
  unfold slAllocate lcp at h
  obtain ⟨s1, hs1, e1⟩ := pass_cfg_mem hdr .second _ _ s h
  have hp := (sortSlots_perm _).mem_iff.mp hs1
  obtain ⟨s2, hs2, e2⟩ := pass_cfg_mem hdr .first _ _ s1 hp
  have hq := (sortSlots_perm _).mem_iff.mp hs2
  obtain ⟨s3, hs3, rfl⟩ := List.mem_map.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs3
  refine ⟨c, hc, ?_⟩
  rw [e1, e2]
  unfold select; split <;> rfl

/-- Pending SL-PRS on a Shared SL-PRS resource pool grant: the TBS is derived
assuming the SL-PRS is transmitted (`tbsWithPrs`); the SL-PRS is transmitted if all
the SL-SCH data of channels with higher priority than the SL-PRS fits, otherwise
the TBS is derived without SL-PRS (`tbsWithout`). Returns (SL-PRS transmitted, TBS). -/
@[req "REQ-38321-5.22.1.4.1.3-001" "REQ-38321-5.22.1.4.1.3-002" "REQ-38321-5.22.1.4.1.3-003"
  "REQ-38321-5.22.1.4.1.3-004" "REQ-38321-5.22.1.4.1.3-005"]
def slPrsDecision (hdr tbsWithPrs tbsWithout prsPriority : Nat) (chs : List SlLchState) :
    Bool × Nat :=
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
@[req "REQ-38321-5.22.1.4.1.3-015"]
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
@[req "REQ-38321-5.22.1.4.1.3-023" "REQ-38321-5.22.1.4.1.3-024" "REQ-38321-5.22.1.4.1.3-028"]
theorem slItem_order (i : SlItem) :
    SlItem.scchData.rank ≤ i.rank ∧ i.rank ≤ SlItem.stchOrPrsData.rank := by
  cases i <;> simp [SlItem.rank]

/-- The priority order of the items of a sidelink MAC PDU (5.22.1.4.1.3); the order of the two
IUC CEs is left to the UE (NOTE 2), here Request first. The PDU layout (6.1.6) is in `PduSl`. -/
def slMuxOrder : List SlItem :=
  [.scchData, .csiReportCe, .iucRequestCe, .iucInformationCe, .drxCommandCe, .stchOrPrsData]

end FiveGLean.TS38321
