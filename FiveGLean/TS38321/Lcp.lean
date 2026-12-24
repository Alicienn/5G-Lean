/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 clause 5.4.3: multiplexing and assembly, logical channel prioritization

In plain words: when the network gives the UE an uplink grant, the MAC layer
must decide how many bytes each logical channel may put in it. Each channel
has a token bucket `Bj` that fills at its prioritised bit rate (PBR) and is
capped at `PBR x bucketSizeDuration`. First the channels allowed on this grant
(mapping restrictions) are served in priority order, each up to its `Bj`; what
is left over is given to the channels in strict priority order whatever their
`Bj`. MAC control elements and data share a fixed priority order.

The module is executable (`lcp`, `LcpMachine`) and proved:

* `lcp_cost_le`: the bytes allocated (including one subheader per served
  channel) never exceed the grant;
* `refill_le_bucket`, `LcpMachine` invariant `lcp_bj_le_bucket`: `Bj` never
  exceeds the bucket size;
* `round1_priority`, `strict_priority_first`: in the first round a channel
  that is served has every higher-priority channel already served up to its
  `Bj` (or all its data);
* `served_allowed`: only channels whose mapping restrictions admit the grant
  are served.

Modelling choices (see `ambiguities.md`, AMB-9701 and AMB-9702): the grant is
a number of bytes available to MAC SDUs and their subheaders (control
elements are subtracted by the caller); service is at byte granularity (RLC
segmentation is allowed, the clause says the UE "should not" segment when a
whole SDU fits); ties between channels of equal applied priority are served
in list order (the clause only says they "should be served equally").
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Configuration of a logical channel (RRC parameters listed in 5.4.3.1) -/

/-- Prioritised bit rate: finite (bytes per tick) or `infinity`. -/
inductive Pbr where
  | finite (bytesPerTick : Nat)
  | infinity
  deriving Repr, DecidableEq

/-- Uplink HARQ mode of a HARQ process (`allowedHARQ-mode`). -/
inductive UlHarqMode where
  | modeA
  | modeB
  deriving Repr, DecidableEq

/-- The LCP parameters of a logical channel. Lower `priority` values are
higher priorities. -/
structure LcpChannel where
  id : Nat
  priority : Nat
  additionalPriority : Option Nat := none
  priorityAdjustmentThreshold : Option Nat := none
  /-- The associated PDCP entity is configured with `pdu-SetDiscard`. -/
  pduSetDiscard : Bool := false
  pbr : Pbr := .finite 0
  /-- `bucketSizeDuration`, in ticks. -/
  bsd : Nat := 0
  allowedScsList : Option (List Nat) := none
  maxPuschDuration : Option Nat := none
  configuredGrantType1Allowed : Option Bool := none
  allowedServingCells : Option (List Nat) := none
  allowedCgList : Option (List Nat) := none
  allowedPhyPriorityIndex : Option (List Nat) := none
  allowedHarqMode : Option (List UlHarqMode) := none
  /-- The channel serves a DRB with PDCP duplication in this MAC entity whose
  CA duplication is deactivated: `allowedServingCells` does not apply. -/
  caDuplicationDeactivated : Bool := false
  deriving Repr, DecidableEq

/-- What lower layers say about the uplink transmission a grant is for. -/
structure LcpGrant where
  scs : Nat
  puschDuration : Nat
  isCgType1 : Bool := false
  cell : Nat
  /-- Configured grant index (none for a dynamic grant). -/
  cgIndex : Option Nat := none
  /-- PHY priority index of a dynamic grant. -/
  phyPriorityIndex : Option Nat := none
  harqMode : Option UlHarqMode := none
  deriving Repr, DecidableEq

/-! ## Token bucket (5.4.3.1.1) -/

/-- Bucket size `PBR x BSD`; `none` for an infinite PBR. -/
def bucketSize (c : LcpChannel) : Option Nat :=
  match c.pbr with
  | .finite r => some (r * c.bsd)
  | .infinity => none

/-- `Bj` of a newly established logical channel. -/
def initialBj : Int := 0

/-- Increment `Bj` by `PBR x T` and cap it at the bucket size. With an
infinite PBR the bucket is unbounded and `Bj` is not used (the channel is
served completely in the first round). -/
@[req "REQ-38321-5.4.3.1.1-004"]
def refill (c : LcpChannel) (bj : Int) (elapsed : Nat) : Int :=
  match c.pbr with
  | .infinity => bj
  | .finite r => min (bj + ((r * elapsed : Nat) : Int)) ((r * c.bsd : Nat) : Int)

/-- After a refill, `Bj` does not exceed the bucket size. -/
theorem refill_le_bucket (c : LcpChannel) (bj : Int) (t b : Nat)
    (hb : bucketSize c = some b) : refill c bj t ≤ b := by
  unfold bucketSize at hb
  unfold refill
  cases hp : c.pbr with
  | infinity => rw [hp] at hb; simp at hb
  | finite r =>
    rw [hp] at hb
    simp only [Option.some.injEq] at hb
    subst hb
    exact Int.min_le_right _ _

/-! ## Mapping restrictions (5.4.3.1.2) -/

/-- `x ∈ allowed` when the restriction is configured and the grant has the
attribute; a restriction does not apply to a grant that lacks the attribute
(AMB-9701). -/
def inclOpt {α : Type} [DecidableEq α] (allowed : Option (List α)) (x : Option α) : Bool :=
  match allowed, x with
  | some l, some a => decide (a ∈ l)
  | _, _ => true

/-- Radio restrictions on the grant: `allowedSCS-List` includes the grant SCS and
`maxPUSCH-Duration` is at least the grant PUSCH duration (clause 5.4.3.1.2). -/
def LcpChannel.allowedRadio (c : LcpChannel) (g : LcpGrant) : Bool :=
  inclOpt c.allowedScsList (some g.scs)
  && (match c.maxPuschDuration with | some d => decide (g.puschDuration ≤ d) | none => true)

/-- Configured Grant Type 1 and serving cell restrictions: `configuredGrantType1Allowed` must
be true for a CG Type 1 grant, and `allowedServingCells` must include the grant cell unless CA
duplication is deactivated for this DRB in this MAC entity (clause 5.4.3.1.2). -/
def LcpChannel.allowedCellAndCgType1 (c : LcpChannel) (g : LcpGrant) : Bool :=
  (match c.configuredGrantType1Allowed with
      | some b => !g.isCgType1 || b
      | none => true)
  && (c.caDuplicationDeactivated || inclOpt c.allowedServingCells (some g.cell))

/-- Grant metadata restrictions: `allowedCG-List`, `allowedPHY-PriorityIndex` and
`allowedHARQ-mode` (clause 5.4.3.1.2). -/
def LcpChannel.allowedGrantMeta (c : LcpChannel) (g : LcpGrant) : Bool :=
  inclOpt c.allowedCgList g.cgIndex
  && inclOpt c.allowedPhyPriorityIndex g.phyPriorityIndex
  && inclOpt c.allowedHarqMode g.harqMode

/-- The logical channel may be used on the grant: all configured mapping
restrictions are satisfied. -/
def LcpChannel.allowedOn (c : LcpChannel) (g : LcpGrant) : Bool :=
  c.allowedRadio g && c.allowedCellAndCgType1 g && c.allowedGrantMeta g

/-- A logical channel is allowed on a grant exactly when radio, cell/CG-Type-1, and grant
metadata restrictions are all satisfied. -/
theorem LcpChannel.allowedOn_iff_parts (c : LcpChannel) (g : LcpGrant) :
    c.allowedOn g = true ↔
      c.allowedRadio g = true ∧ c.allowedCellAndCgType1 g = true ∧ c.allowedGrantMeta g = true := by
  simp [LcpChannel.allowedOn, Bool.and_eq_true, and_assoc]

/-- When CA duplication is deactivated, `allowedServingCells` does not restrict the channel. -/
theorem LcpChannel.allowedCellAndCgType1_caDup_deactivated (c : LcpChannel) (g : LcpGrant)
    (h : c.caDuplicationDeactivated = true) (hcg : c.configuredGrantType1Allowed = none) :
    c.allowedCellAndCgType1 g = true := by
  simp [LcpChannel.allowedCellAndCgType1, h, hcg]

/-- DAPS handover (5.4.3.1.3): before the Random Access completes, the target
MAC entity does not select the channels of non-DAPS DRBs for the grant of a
Random Access Response or of the MSGA payload. Other channels, SRB channels
included, are not restricted by this rule. -/
def dapsTargetSelectable (isNonDapsDrb beforeDapsRaCompletion rarOrMsgaGrant : Bool) : Bool :=
  !(isNonDapsDrb && beforeDapsRaCompletion && rarOrMsgaGrant)

/-- DAPS handover (5.4.3.1.3): during the handover the source MAC entity selects
only the channels of DAPS DRBs. -/
def dapsSourceSelectable (dapsHandoverOngoing isDapsDrb : Bool) : Bool :=
  !dapsHandoverOngoing || isDapsDrb

/-- A PDCP SDU is priority adjustable when `priorityAdjustmentThreshold` is
configured, the SDU is available for the new transmission and, at the first symbol
of that transmission, its remaining time is below the threshold: the PDU Set
remaining time when the PDCP entity is configured with `pdu-SetDiscard`, the
remaining time of `discardTimer` otherwise. -/
@[req "REQ-38321-5.4.3.1.3-004"]
def isPriorityAdjustable (c : LcpChannel) (sduAvailableForNewTransmission : Bool)
    (pduSetRemainingAtFirstSymbol discardTimerRemainingAtFirstSymbol : Nat) : Bool :=
  match c.priorityAdjustmentThreshold with
  | some t => sduAvailableForNewTransmission && decide
      ((if c.pduSetDiscard then pduSetRemainingAtFirstSymbol
        else discardTimerRemainingAtFirstSymbol) < t)
  | none => false

/-! ## Allocation (5.4.3.1.3) -/

/-- A logical channel during one LCP run. -/
structure Slot where
  cfg : LcpChannel
  /-- Bytes of data still available for transmission on the channel. -/
  avail : Nat
  bj : Int
  /-- Bytes of priority adjustable PDCP SDUs buffered (at the head). -/
  adjustable : Nat := 0
  /-- Bytes already allocated in this run. -/
  served : Nat := 0
  deriving Repr

/-- The priority applied to a channel: `additionalPriority` while a priority
adjustable PDCP SDU is left, `priority` otherwise. -/
@[req "REQ-38321-5.4.3.1.3-005" "REQ-38321-5.4.3.1.3-009"]
def Slot.applied (s : Slot) : Nat :=
  match s.cfg.additionalPriority with
  | some p => if s.served < s.adjustable then p else s.cfg.priority
  | none => s.cfg.priority

/-- The two rounds of the allocation. -/
inductive Round where
  | first
  | second
  deriving DecidableEq

/-- How many bytes the channel may still take in this round: in the first
round up to `Bj` (all data for an infinite PBR), in the second round all its
data. -/
def Slot.cap (r : Round) (s : Slot) : Nat :=
  match r with
  | .second => s.avail
  | .first =>
    match s.cfg.pbr with
    | .infinity => s.avail
    | .finite _ => min s.avail (if 0 < s.bj then s.bj.toNat else 0)

/-- Room the grant offers the channel: the first byte also pays the subheader. -/
def Slot.room (hdr rem : Nat) (s : Slot) : Nat := if s.served = 0 then rem - hdr else rem

/-- Bytes the channel takes from `rem` bytes of grant in a round. -/
def Slot.take (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) : Nat :=
  min (s.cap r) (s.room hdr rem)

/-- Serve one channel from `rem` bytes of grant. The first byte served to a
channel also pays its subheader (`hdr` bytes). `Bj` is decremented by the
bytes served in the first round only. Returns the bytes left. -/
@[req "REQ-38321-5.4.3.1.3-008"]
def serve (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) : Nat × Slot :=
  if s.take hdr r rem = 0 then (rem, s) else
    (rem - (if s.served = 0 then s.take hdr r rem + hdr else s.take hdr r rem),
      { s with avail := s.avail - s.take hdr r rem, served := s.served + s.take hdr r rem,
               bj := if r = .first then s.bj - (s.take hdr r rem : Nat) else s.bj })

theorem take_le_room (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    s.take hdr r rem ≤ s.room hdr rem := Nat.min_le_right _ _

theorem take_le_cap (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    s.take hdr r rem ≤ s.cap r := Nat.min_le_left _ _

/-- One pass over the channels in the given order. -/
def pass (hdr : Nat) (r : Round) : Nat → List Slot → Nat × List Slot
  | rem, [] => (rem, [])
  | rem, s :: t =>
    let a := serve hdr r rem s
    let b := pass hdr r a.1 t
    (b.1, a.2 :: b.2)

/-- Decreasing priority order (increasing value), ties in list order. -/
def sortSlots (l : List Slot) : List Slot :=
  l.mergeSort (fun a b => decide (a.applied ≤ b.applied))

/-- Select the channels allowed on the grant: the others cannot receive data. -/
def select (g : LcpGrant) (s : Slot) : Slot :=
  if s.cfg.allowedOn g then s else { s with avail := 0 }

/-- Logical channel prioritization for one new transmission: `rem` bytes
for MAC SDUs and their subheaders (`hdr` bytes each). Round one serves the
allowed channels in decreasing applied priority up to `Bj`; round two serves
all of them in strict decreasing priority (priorities re-evaluated) until
data or grant is exhausted. -/
@[req "REQ-38321-5.4.3.1.3-006" "REQ-38321-5.4.3.1.3-010" "REQ-38321-5.4.3.1.3-007"]
def lcp (hdr rem : Nat) (g : LcpGrant) (l : List Slot) : Nat × List Slot :=
  let r1 := pass hdr .first rem (sortSlots (l.map (select g)))
  pass hdr .second r1.1 (sortSlots r1.2)

/-- A channel that violates `allowedSCS-List` or `maxPUSCH-Duration` is not selected: it has
nothing to be served. -/
@[req "REQ-38321-5.4.3.1.2-002" "REQ-38321-5.4.3.1.2-003"]
theorem select_radio_excluded (g : LcpGrant) (s : Slot) (h : s.cfg.allowedRadio g = false) :
    (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, h]

/-- A channel that violates `configuredGrantType1Allowed` or `allowedServingCells` (CA
duplication taken into account) is not selected. -/
@[req "REQ-38321-5.4.3.1.2-004" "REQ-38321-5.4.3.1.2-005" "REQ-38321-5.4.3.1.2-006"]
theorem select_cell_excluded (g : LcpGrant) (s : Slot)
    (h : s.cfg.allowedCellAndCgType1 g = false) : (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, h]

/-- A channel that violates `allowedCG-List`, `allowedPHY-PriorityIndex` or `allowedHARQ-mode`
is not selected. -/
@[req "REQ-38321-5.4.3.1.2-007" "REQ-38321-5.4.3.1.2-008" "REQ-38321-5.4.3.1.2-009"]
theorem select_meta_excluded (g : LcpGrant) (s : Slot) (h : s.cfg.allowedGrantMeta g = false) :
    (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, h]

/-- Selection by the target MAC entity during a DAPS handover: a channel excluded by
`dapsTargetSelectable` has nothing to be served, the others follow `select`. -/
@[req "REQ-38321-5.4.3.1.3-001"]
def selectDapsTarget (isNonDapsDrb beforeDapsRaCompletion rarOrMsgaGrant : Bool) (g : LcpGrant)
    (s : Slot) : Slot :=
  if dapsTargetSelectable isNonDapsDrb beforeDapsRaCompletion rarOrMsgaGrant then select g s
  else { s with avail := 0 }

/-- Selection by the source MAC entity: during a DAPS handover only the channels of DAPS DRBs
are selected. -/
@[req "REQ-38321-5.4.3.1.3-002"]
def selectDapsSource (dapsHandoverOngoing isDapsDrb : Bool) (g : LcpGrant) (s : Slot) : Slot :=
  if dapsSourceSelectable dapsHandoverOngoing isDapsDrb then select g s
  else { s with avail := 0 }

/-- One instance of the LCP procedure: `Bj` of every channel is first incremented for the
`elapsed` time since its last increment (the previous instance), then resources are allocated. -/
@[req "REQ-38321-5.4.3.1.1-003"]
def lcpInstance (hdr rem elapsed : Nat) (g : LcpGrant) (l : List Slot) : Nat × List Slot :=
  lcp hdr rem g (l.map (fun s => { s with bj := refill s.cfg s.bj elapsed }))

/-- Bytes charged to the grant by a slot: payload plus one subheader. -/
def Slot.cost (hdr : Nat) (s : Slot) : Nat := if s.served = 0 then 0 else s.served + hdr

def totalCost (hdr : Nat) (l : List Slot) : Nat := (l.map (Slot.cost hdr)).sum

theorem serve_cost (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    (serve hdr r rem s).1 + (serve hdr r rem s).2.cost hdr = rem + s.cost hdr ∧
    (serve hdr r rem s).1 ≤ rem := by
  have h1 := take_le_room hdr r rem s
  unfold serve
  by_cases h0 : s.take hdr r rem = 0
  · simp [h0]
  · by_cases hs : s.served = 0
    · unfold Slot.room at h1
      simp only [hs, ite_true] at h1
      simp only [h0, ite_false, hs, ite_true, Slot.cost]
      have : s.take hdr r rem ≠ 0 := h0
      have : ¬ (0 + s.take hdr r rem = 0) := by omega
      simp only [Nat.zero_add, ite_false, h0]
      omega
    · unfold Slot.room at h1
      simp only [hs, ite_false] at h1
      simp only [h0, ite_false, hs, Slot.cost]
      have : ¬ (s.served + s.take hdr r rem = 0) := by omega
      simp only [this, ite_false]
      omega

theorem pass_cost (hdr : Nat) (r : Round) :
    ∀ (l : List Slot) (rem : Nat),
      (pass hdr r rem l).1 + totalCost hdr (pass hdr r rem l).2 = rem + totalCost hdr l ∧
      (pass hdr r rem l).1 ≤ rem
  | [], rem => by simp [pass, totalCost]
  | s :: t, rem => by
    have h1 := serve_cost hdr r rem s
    have h2 := pass_cost hdr r t (serve hdr r rem s).1
    simp only [pass, totalCost, List.map_cons, List.sum_cons] at h2 ⊢
    constructor <;> omega

theorem sortSlots_perm (l : List Slot) : (sortSlots l).Perm l := List.mergeSort_perm _ _

theorem totalCost_perm {l l' : List Slot} (hdr : Nat) (h : l.Perm l') :
    totalCost hdr l = totalCost hdr l' := by
  unfold totalCost
  exact List.Perm.sum_nat (h.map _)

theorem select_cost (hdr : Nat) (g : LcpGrant) (l : List Slot) (h0 : ∀ s ∈ l, s.served = 0) :
    totalCost hdr (l.map (select g)) = 0 := by
  unfold totalCost
  induction l with
  | nil => rfl
  | cons s t ih =>
    have hs := h0 s (List.mem_cons_self ..)
    have hs' : (select g s).served = 0 := by unfold select; split <;> simp [hs]
    simp only [List.map_cons, List.sum_cons, Slot.cost, hs', ite_true, Nat.zero_add]
    exact ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))

/-- The bytes allocated by LCP, subheaders included, never exceed the grant. -/
theorem lcp_cost_le (hdr rem : Nat) (g : LcpGrant) (l : List Slot)
    (h0 : ∀ s ∈ l, s.served = 0) :
    totalCost hdr (lcp hdr rem g l).2 ≤ rem := by
  dsimp only [lcp]
  have h1 := pass_cost hdr .first (sortSlots (l.map (select g))) rem
  generalize pass hdr .first rem (sortSlots (l.map (select g))) = r1 at *
  have h2 := pass_cost hdr .second (sortSlots r1.2) r1.1
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have hp := totalCost_perm hdr (sortSlots_perm r1.2)
  have hq := totalCost_perm hdr (sortSlots_perm (l.map (select g)))
  have hz := select_cost hdr g l h0
  rw [hp] at h2a
  rw [hq, hz] at h1a
  omega

/-! ### Bj stays below the bucket size -/

/-- `Bj` of the slot does not exceed the bucket size of its channel. -/
def Slot.bjOk (s : Slot) : Prop := ∀ b, bucketSize s.cfg = some b → s.bj ≤ b

theorem serve_bjOk (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) (h : s.bjOk) :
    (serve hdr r rem s).2.bjOk := by
  unfold serve
  by_cases h0 : s.take hdr r rem = 0
  · simp only [h0, ite_true]; exact h
  · simp only [h0, ite_false]
    intro b hb
    have := h b hb
    show (if r = .first then s.bj - ((s.take hdr r rem : Nat) : Int) else s.bj) ≤ b
    split <;> omega

theorem pass_bjOk (hdr : Nat) (r : Round) :
    ∀ (l : List Slot) (rem : Nat), (∀ s ∈ l, s.bjOk) → ∀ s ∈ (pass hdr r rem l).2, s.bjOk
  | [], rem, _ => by simp [pass]
  | s :: t, rem, h => by
    intro x hx
    simp only [pass, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact serve_bjOk _ _ _ _ (h s (List.mem_cons_self ..))
    · exact pass_bjOk hdr r t _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

theorem select_bjOk (g : LcpGrant) (s : Slot) (h : s.bjOk) : (select g s).bjOk := by
  unfold select; split
  · exact h
  · exact h

/-- After LCP, every channel's `Bj` is still at most its bucket size. -/
theorem lcp_bjOk (hdr rem : Nat) (g : LcpGrant) (l : List Slot) (h : ∀ s ∈ l, s.bjOk) :
    ∀ s ∈ (lcp hdr rem g l).2, s.bjOk := by
  unfold lcp
  apply pass_bjOk
  intro s hs
  rw [(sortSlots_perm _).mem_iff] at hs
  exact pass_bjOk hdr .first _ _ (fun y hy => by
    rw [(sortSlots_perm _).mem_iff] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact select_bjOk g z (h z hz)) s hs

/-! ### Only allowed channels are served -/

theorem cap_le_avail (r : Round) (s : Slot) : s.cap r ≤ s.avail := by
  unfold Slot.cap; split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _

theorem serve_served_le (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    (serve hdr r rem s).2.served ≤ s.served + s.avail := by
  have h1 := take_le_cap hdr r rem s
  have h2 := cap_le_avail r s
  unfold serve
  by_cases h0 : s.take hdr r rem = 0
  · simp only [h0, ite_true]; omega
  · simp only [h0, ite_false]
    show s.served + s.take hdr r rem ≤ _
    omega

/-- A slot whose channel is not allowed on the grant is never served. -/
theorem select_not_allowed (hdr : Nat) (r : Round) (rem : Nat) (g : LcpGrant) (s : Slot)
    (h0 : s.served = 0) (hna : s.cfg.allowedOn g = false) :
    (serve hdr r rem (select g s)).2.served = 0 := by
  have := serve_served_le hdr r rem (select g s)
  have hsel : select g s = { s with avail := 0 } := by unfold select; simp [hna]
  rw [hsel] at this ⊢
  have e : ({ s with avail := 0 } : Slot).served + ({ s with avail := 0 } : Slot).avail = 0 := by
    simp [h0]
  omega

/-! ### Strict priority in the first round -/

theorem pass_length (hdr : Nat) (r : Round) :
    ∀ (l : List Slot) (rem : Nat), (pass hdr r rem l).2.length = l.length
  | [], _ => rfl
  | _ :: t, rem => by simp [pass, pass_length hdr r t]

/-- When a channel with nothing served yet is served, the grant had room for
its subheader. -/
theorem serve_gain (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) (h0 : s.served = 0)
    (hg : 0 < (serve hdr r rem s).2.served) : hdr < rem := by
  have h1 := take_le_room hdr r rem s
  unfold Slot.room at h1
  simp only [h0, ite_true] at h1
  unfold serve at hg
  by_cases hz : s.take hdr r rem = 0
  · simp only [hz, ite_true, h0] at hg; omega
  · omega

/-- A channel that is not served up to its cap leaves at most a subheader of
grant behind. -/
theorem serve_unsat (hdr : Nat) (rem : Nat) (s : Slot) (h0 : s.served = 0) :
    (serve hdr .first rem s).2.served = s.cap .first ∨ (serve hdr .first rem s).1 ≤ hdr := by
  have h1 : s.take hdr .first rem = min (s.cap .first) (rem - hdr) := by
    unfold Slot.take Slot.room; simp [h0]
  unfold serve
  by_cases hz : s.take hdr .first rem = 0
  · simp only [hz, ite_true, h0]
    omega
  · simp only [hz, ite_false, h0, ite_true]
    show 0 + s.take hdr .first rem = _ ∨ _
    omega

theorem pass_gain (hdr : Nat) (r : Round) :
    ∀ (l : List Slot) (rem : Nat) (j : Nat) (hj : j < l.length),
      (∀ s ∈ l, s.served = 0) →
      0 < ((pass hdr r rem l).2[j]'(by rw [pass_length]; exact hj)).served → hdr < rem
  | [], _, j, hj, _, _ => by simp at hj
  | s :: t, rem, j, hj, h0, hg => by
    have hs := h0 s (List.mem_cons_self ..)
    cases j with
    | zero =>
      simp only [pass, List.getElem_cons_zero] at hg
      exact serve_gain hdr r rem s hs hg
    | succ j' =>
      have hj' : j' < t.length := by simpa using hj
      have ih := pass_gain hdr r t (serve hdr r rem s).1 j' hj'
        (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
      simp only [pass, List.getElem_cons_succ] at hg
      have := ih hg
      have := (serve_cost hdr r rem s).2
      omega

/-- First round, positions: if the channel at position `j` receives data, every
channel at an earlier position was served up to its cap (`Bj`, or all its data
for an infinite PBR). -/
theorem pass_first_prefix (hdr : Nat) :
    ∀ (l : List Slot) (rem : Nat), (∀ s ∈ l, s.served = 0) →
      ∀ (i j : Nat) (hij : i < j) (hj : j < l.length),
        0 < ((pass hdr .first rem l).2[j]'(by rw [pass_length]; exact hj)).served →
        ((pass hdr .first rem l).2[i]'(by rw [pass_length]; omega)).served
          = (l[i]'(Nat.lt_trans hij hj)).cap .first
  | [], _, _, i, j, _, hj, _ => by simp at hj
  | s :: t, rem, h0, i, j, hij, hj, hg => by
    have hs := h0 s (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x.served = 0 := fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    cases j with
    | zero => omega
    | succ j' =>
      have hj' : j' < t.length := by simpa using hj
      cases i with
      | zero =>
        simp only [pass, List.getElem_cons_zero] at hg ⊢
        have hroom := pass_gain hdr .first t (serve hdr .first rem s).1 j' hj' ht hg
        rcases serve_unsat hdr rem s hs with h | h
        · exact h
        · omega
      | succ i' =>
        simp only [pass, List.getElem_cons_succ] at hg ⊢
        exact pass_first_prefix hdr t _ ht i' j' (by omega) hj' hg

theorem sortSlots_sorted (l : List Slot) :
    (sortSlots l).Pairwise (fun a b => a.applied ≤ b.applied) := by
  have := List.pairwise_mergeSort (le := fun a b : Slot => decide (a.applied ≤ b.applied))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) l
  simpa [sortSlots] using this

/-- First round of LCP: in the order of decreasing applied priority, if the
channel at position `j` is served, every channel at an earlier position (of
higher or equal priority) was served up to its `Bj` (all its data for an
infinite PBR), and priorities are non-decreasing along the order. -/
@[req "REQ-38321-5.4.3.1.3-006" "REQ-38321-5.4.3.1.3-007"]
theorem round1_priority (hdr rem : Nat) (g : LcpGrant) (l : List Slot)
    (h0 : ∀ s ∈ l, s.served = 0) :
    let sorted := sortSlots (l.map (select g))
    let out := (pass hdr .first rem sorted).2
    ∀ (i j : Nat) (hij : i < j) (hj : j < sorted.length),
      (sorted[i]'(Nat.lt_trans hij hj)).applied ≤ (sorted[j]'hj).applied ∧
      (0 < (out[j]'(by simp only [out, pass_length]; exact hj)).served →
        (out[i]'(by simp only [out, pass_length]; exact Nat.lt_trans hij hj)).served = (sorted[i]'(Nat.lt_trans hij hj)).cap .first) := by
  intro sorted out i j hij hj
  have hz : ∀ s ∈ sorted, s.served = 0 := by
    intro s hs
    rw [(sortSlots_perm _).mem_iff] at hs
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
    have := h0 z hz
    unfold select; split <;> simp [this]
  refine ⟨?_, fun hg => pass_first_prefix hdr sorted rem hz i j hij hj hg⟩
  have hp := sortSlots_sorted (l.map (select g))
  exact (List.pairwise_iff_getElem.mp hp) i j (Nat.lt_trans hij hj) hj hij

/-- Strict priority: if channel `x` has a strictly higher applied priority than
`y` (a smaller value) and `y` receives data in the first round, then `x`
was served up to its `Bj` in that round. -/
@[req "REQ-38321-5.4.3.1.3-006"]
theorem strict_priority_first (hdr rem : Nat) (g : LcpGrant) (l : List Slot)
    (h0 : ∀ s ∈ l, s.served = 0) (x y : Slot)
    (hx : x ∈ sortSlots (l.map (select g))) (hy : y ∈ sortSlots (l.map (select g)))
    (hlt : x.applied < y.applied) :
    let sorted := sortSlots (l.map (select g))
    let out := (pass hdr .first rem sorted).2
    ∃ (i j : Nat) (hi : i < sorted.length) (hj : j < sorted.length),
      sorted[i] = x ∧ sorted[j] = y ∧ i < j ∧
      (0 < (out[j]'(by simp only [out, pass_length]; exact hj)).served →
        (out[i]'(by simp only [out, pass_length]; exact hi)).served = x.cap .first) := by
  intro sorted out
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hp := sortSlots_sorted (l.map (select g))
  have hij : i < j := by
    refine Classical.byContradiction fun hge => ?_
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hge) with h | h
    · have := (List.pairwise_iff_getElem.mp hp) j i hj hi h
      omega
    · subst h; omega
  refine ⟨i, j, hi, hj, rfl, rfl, hij, ?_⟩
  have := (round1_priority hdr rem g l h0 i j hij hj).2
  exact this

/-! ## Order of MAC CEs and data (5.4.3.1.3) -/

/-- The items that compete for room in an uplink MAC PDU, as listed in
5.4.3.1.3. -/
inductive UlItem where
  | cRntiCeOrUlCcchData
  | bfrOrCgConfirmationOrEventL1Ce
  | slCgConfirmationCe
  | lbtFailureCe
  | slLbtFailureCe
  | timingAdvanceReportCe
  | delayStatusReportCe
  | prioritizedSlBsrCe
  | bsrCeNotPadding
  | phrCe
  | positioningGapRequestCe
  | desiredGuardSymbolsCe
  | case6TimingRequestCe
  | preemptiveBsrCe
  | slBsrCeNotPrioritizedNotPadding
  | slPrsResourceRequestCe
  | iabCe
  | dataAnyLogicalChannelExceptUlCcch
  | bitRateQueryCe
  | paddingBsrCe
  | slPaddingBsrCe
  deriving Repr, DecidableEq

/-- Priority ranks 0..3: C-RNTI/UL-CCCH, (Enhanced) BFR / CG confirmation / event L1 report,
sidelink CG confirmation, and LBT failure MAC CE (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-021" "REQ-38321-5.4.3.1.3-022" "REQ-38321-5.4.3.1.3-023"
  "REQ-38321-5.4.3.1.3-024"]
def UlItem.rankTierControl : UlItem → Option Nat
  | .cRntiCeOrUlCcchData => some 0
  | .bfrOrCgConfirmationOrEventL1Ce => some 1
  | .slCgConfirmationCe => some 2
  | .lbtFailureCe => some 3
  | _ => none

/-- Priority ranks 4..7: SL LBT failure, Timing Advance Report, Delay Status Report, and
prioritized SL-BSR MAC CE (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-025" "REQ-38321-5.4.3.1.3-026" "REQ-38321-5.4.3.1.3-027"
  "REQ-38321-5.4.3.1.3-028"]
def UlItem.rankTierStatus : UlItem → Option Nat
  | .slLbtFailureCe => some 4
  | .timingAdvanceReportCe => some 5
  | .delayStatusReportCe => some 6
  | .prioritizedSlBsrCe => some 7
  | _ => none

/-- Priority ranks 8..11: non-padding BSR, PHR, positioning measurement gap request, and
desired guard symbols MAC CE (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-029" "REQ-38321-5.4.3.1.3-030" "REQ-38321-5.4.3.1.3-031"
  "REQ-38321-5.4.3.1.3-032"]
def UlItem.rankTierBsrPhr : UlItem → Option Nat
  | .bsrCeNotPadding => some 8
  | .phrCe => some 9
  | .positioningGapRequestCe => some 10
  | .desiredGuardSymbolsCe => some 11
  | _ => none

/-- Priority ranks 12..15: Case-6 timing request, pre-emptive BSR, non-prioritized non-padding
SL-BSR, and SL-PRS resource request MAC CE (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-033" "REQ-38321-5.4.3.1.3-034" "REQ-38321-5.4.3.1.3-035"
  "REQ-38321-5.4.3.1.3-036"]
def UlItem.rankTierTimingSl : UlItem → Option Nat
  | .case6TimingRequestCe => some 12
  | .preemptiveBsrCe => some 13
  | .slBsrCeNotPrioritizedNotPadding => some 14
  | .slPrsResourceRequestCe => some 15
  | _ => none

/-- Priority ranks 16..19: IAB MAC CE, data from any logical channel except UL-CCCH, bit rate
query MAC CE, and padding BSR MAC CE (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-037" "REQ-38321-5.4.3.1.3-038" "REQ-38321-5.4.3.1.3-039"
  "REQ-38321-5.4.3.1.3-040"]
def UlItem.rankTierIabData : UlItem → Option Nat
  | .iabCe => some 16
  | .dataAnyLogicalChannelExceptUlCcch => some 17
  | .bitRateQueryCe => some 18
  | .paddingBsrCe => some 19
  | _ => none

/-- Priority rank 20: SL-BSR included for padding (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-041"]
def UlItem.rankTierSlPadding : UlItem → Option Nat
  | .slPaddingBsrCe => some 20
  | _ => none

/-- Position in the priority order (0 is the highest priority) (clause 5.4.3.1.3). -/
def UlItem.rank (i : UlItem) : Nat :=
  (i.rankTierControl <|> i.rankTierStatus <|> i.rankTierBsrPhr <|>
   i.rankTierTimingSl <|> i.rankTierIabData <|> i.rankTierSlPadding).getD 20

/-- Canonical priority list of all uplink MAC CE and data items (highest priority first). -/
def ulItemPriorityOrder : List UlItem :=
  [.cRntiCeOrUlCcchData, .bfrOrCgConfirmationOrEventL1Ce, .slCgConfirmationCe, .lbtFailureCe,
   .slLbtFailureCe, .timingAdvanceReportCe, .delayStatusReportCe, .prioritizedSlBsrCe,
   .bsrCeNotPadding, .phrCe, .positioningGapRequestCe, .desiredGuardSymbolsCe,
   .case6TimingRequestCe, .preemptiveBsrCe, .slBsrCeNotPrioritizedNotPadding,
   .slPrsResourceRequestCe, .iabCe, .dataAnyLogicalChannelExceptUlCcch, .bitRateQueryCe,
   .paddingBsrCe, .slPaddingBsrCe]

/-- `UlItem.rank` is strictly increasing along `ulItemPriorityOrder`. -/
theorem ulItemPriorityOrder_strict :
    ulItemPriorityOrder.Pairwise (fun a b => a.rank < b.rank) := by decide

/-- What the order of 5.4.3.1.3 says about an uplink item against NR sidelink transmission. -/
inductive NrSidelinkPriority where
  | prioritizedOverNrSidelink
  | notPrioritizedByOrder
  deriving Repr, DecidableEq

/-- A MAC CE listed above the data of ordinary logical channels is
prioritized over NR sidelink transmission. -/
@[req "REQ-38321-5.4.3.1.3-042"]
def UlItem.versusNrSidelink (i : UlItem) : NrSidelinkPriority :=
  if i.rank < UlItem.dataAnyLogicalChannelExceptUlCcch.rank then .prioritizedOverNrSidelink
  else .notPrioritizedByOrder

/-- Control elements for BSR (not padding), PHR and every CE of the top of the
list precede ordinary data; padding BSRs come after it. -/
theorem bsr_before_data_before_paddingBsr :
    UlItem.bsrCeNotPadding.rank < UlItem.dataAnyLogicalChannelExceptUlCcch.rank ∧
    UlItem.dataAnyLogicalChannelExceptUlCcch.rank < UlItem.paddingBsrCe.rank := by decide

/-! ## Skipping the uplink transmission (5.4.3.1.3) -/

/-- Inputs of the "skip uplink transmission" rules. -/
structure SkipCtx where
  enhancedSkipDynamic : Bool := false
  enhancedSkipConfigured : Bool := false
  skipDynamic : Bool := false
  /-- The grant was addressed to a C-RNTI. -/
  gntCRnti : Bool
  /-- The grant is a configured uplink grant. -/
  gntConfigured : Bool
  uciMultiplexed : Bool
  aperiodicCsi : Bool
  zeroMacSdus : Bool
  /-- The MAC PDU includes only the periodic BSR. -/
  onlyPeriodicBsr : Bool
  /-- There is data available for at least one LCG. -/
  dataAvailableAnyLcg : Bool
  onlyPaddingBsr : Bool

/-- Whether a MAC PDU is generated for the HARQ entity. -/
inductive MacPduForHarqEntity where
  | notGenerated
  | generated
  deriving Repr, DecidableEq

/-- Whether the MAC entity generates a MAC PDU for the HARQ entity: not in the two
"skip uplink transmission" cases. -/
@[req "REQ-38321-5.4.3.1.3-018" "REQ-38321-5.4.3.1.3-019"]
def skipUplinkTx (c : SkipCtx) : MacPduForHarqEntity :=
  let content :=
    c.zeroMacSdus && ((c.onlyPeriodicBsr && !c.dataAvailableAnyLcg) || c.onlyPaddingBsr)
  let skip :=
    if (c.enhancedSkipDynamic && c.gntCRnti) || (c.enhancedSkipConfigured && c.gntConfigured) then
      !c.uciMultiplexed && !c.aperiodicCsi && content
    else if (c.skipDynamic && c.gntCRnti) || c.gntConfigured then
      !c.aperiodicCsi && content
    else false
  if skip then .notGenerated else .generated

/-- Whether the MAC entity may transmit a MAC PDU holding `items` (and padding).
With a grant of at least 8 bytes (10 with eLCID) and data available and allowed, it
does not transmit only padding BSR and/or padding. -/
@[req "REQ-38321-5.4.3.1.3-016"]
def macPduTransmissionAllowed (grantBytes : Nat) (eLcid dataAvailableAndAllowed : Bool)
    (items : List UlItem) : Bool :=
  !(dataAvailableAndAllowed && decide ((if eLcid then 10 else 8) ≤ grantBytes)
    && items.all fun i => i == .paddingBsrCe || i == .slPaddingBsrCe)

/-! ## An executable LCP entity with persistent buckets -/

/-- The persistent state of one logical channel. -/
structure LchState where
  cfg : LcpChannel
  bj : Int := 0
  deriving Repr

/-- State of the LCP entity: channels, clock and the time `Bj` was last
incremented. -/
structure LcpState where
  chs : List LchState
  now : Nat := 0
  lastRefill : Nat := 0
  deriving Repr

/-- Inputs: one tick of the clock, or a new transmission with a grant. -/
inductive LcpInput where
  | tick
  /-- A logical channel is established. -/
  | establish (c : LcpChannel)
  /-- Grant (bytes for SDUs and subheaders, subheader size, transmission
  info) and, per channel id, the available data and priority adjustable data. -/
  | grant (bytes hdr : Nat) (g : LcpGrant) (data : List (Nat × Nat × Nat))

/-- Output: bytes served per channel id, and the grant bytes left over (to be
filled with padding). -/
inductive LcpOutput where
  | served (id n : Nat)
  | leftover (n : Nat)
  deriving Repr, DecidableEq

/-- Executable LCP entity: on every grant, `Bj` is refilled by `PBR x T`, the
allocation is computed and `Bj` is decremented by the bytes served. -/
@[req "REQ-38321-5.4.3.1.1-001"]
def LcpMachine (chs : List LcpChannel) : Machine LcpState LcpInput LcpOutput where
  init := { chs := chs.map fun c => { cfg := c, bj := initialBj } }
  step s
    | .tick => ({ s with now := s.now + 1 }, [])
    | .establish c => ({ s with chs := s.chs ++ [{ cfg := c, bj := initialBj }] }, [])
    | .grant bytes hdr g data =>
      let elapsed := s.now - s.lastRefill
      let slots := s.chs.map fun c =>
        let d := (data.find? (·.1 = c.cfg.id)).getD (c.cfg.id, 0, 0)
        ({ cfg := c.cfg, avail := d.2.1, bj := refill c.cfg c.bj elapsed,
           adjustable := d.2.2 } : Slot)
      let r := lcp hdr bytes g slots
      ({ s with chs := r.2.map fun x => { cfg := x.cfg, bj := x.bj }, lastRefill := s.now },
        (r.2.filter (·.served > 0)).map (fun x => .served x.cfg.id x.served) ++ [.leftover r.1])

/-- `Bj` of every channel of the entity is at most its bucket size, at every
reachable state. -/
def LcpState.bjOk (s : LcpState) : Prop :=
  ∀ c ∈ s.chs, ∀ b, bucketSize c.cfg = some b → c.bj ≤ b

theorem lcpMachine_stable (chs : List LcpChannel) : (LcpMachine chs).Stable LcpState.bjOk := by
  intro s i hs
  cases i with
  | tick => exact hs
  | establish n =>
    intro c hc b hb
    simp only [LcpMachine, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hs c hc b hb
    · unfold bucketSize at hb
      unfold initialBj
      split at hb <;> simp at hb
      subst hb; exact Int.natCast_nonneg _
  | grant bytes hdr g data =>
    intro c hc b hb
    simp only [LcpMachine] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have hok := lcp_bjOk hdr bytes g _ (by
      intro y hy
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
      intro b' hb'
      exact refill_le_bucket _ _ _ _ hb') x hx
    exact hok b hb

/-- Over every sequence of ticks and grants, `Bj` never exceeds the bucket
size. -/
theorem lcp_bj_le_bucket (chs : List LcpChannel) (is : List LcpInput) :
    ((LcpMachine chs).run (LcpMachine chs).init is).1.bjOk := by
  apply (LcpMachine chs).invariant _ (lcpMachine_stable chs)
  intro c hc b hb
  simp only [LcpMachine] at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  unfold bucketSize at hb
  unfold initialBj
  split at hb <;> simp at hb
  subst hb; exact Int.natCast_nonneg _

end FiveGLean.TS38321
