/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.LcpRules

/-!
# TS 38.321 clauses 5.4.3.1.1 and 5.4.3.1.2: mapping restrictions and the refill of `Bj`

Each mapping restriction is stated on the RRC parameter it is about: a logical channel that
violates it gets nothing from the grant. The refill of `Bj` is stated on the two executable
entities, with the elapsed time they compute. The serving of a channel with an infinite PBR is
stated on the first round of the allocation.
-/

namespace FiveGLean.TS38321

/-! ## Selection of logical channels -/

/-- `allowedSCS-List` is configured and does not include the Subcarrier Spacing index of the UL
grant: the channel is not selected (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-002"]
theorem select_scs_not_allowed (g : LcpGrant) (s : Slot) (allowed : List Nat)
    (hc : s.cfg.allowedScsList = some allowed) (hn : g.scs ∉ allowed) :
    (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedRadio, inclOpt, hc, hn]

/-- `maxPUSCH-Duration` is configured and smaller than the PUSCH transmission duration of the UL
grant: the channel is not selected (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-003"]
theorem select_duration_too_long (g : LcpGrant) (s : Slot) (maxDuration : Nat)
    (hc : s.cfg.maxPuschDuration = some maxDuration) (hn : maxDuration < g.puschDuration) :
    (select g s).avail = 0 := by
  have h : ¬ g.puschDuration ≤ maxDuration := by omega
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedRadio, hc, h]

/-- `configuredGrantType1Allowed` is configured and not set to true, and the UL grant is a
Configured Grant Type 1: the channel is not selected (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-004"]
theorem select_cgType1_not_allowed (g : LcpGrant) (s : Slot)
    (hc : s.cfg.configuredGrantType1Allowed = some false) (hg : g.isCgType1 = true) :
    (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedCellAndCgType1, hc, hg]

/-- `allowedServingCells` is configured and does not include the cell of the UL grant, and the
channel is not one of a DRB whose CA duplication is deactivated: it is not selected (clause
5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-005"]
theorem select_cell_not_allowed (g : LcpGrant) (s : Slot) (allowed : List Nat)
    (hc : s.cfg.allowedServingCells = some allowed) (hn : g.cell ∉ allowed)
    (hd : s.cfg.caDuplicationDeactivated = false) : (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedCellAndCgType1, inclOpt, hc, hn, hd]

/-- For a logical channel of a DRB with PDCP duplication in this MAC entity whose CA duplication
is deactivated, `allowedServingCells` does not apply: the selection is the same with and without
that restriction (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-006"]
theorem select_caDuplication_deactivated (g : LcpGrant) (s : Slot)
    (hd : s.cfg.caDuplicationDeactivated = true) :
    (select g s).avail =
      (select g { s with cfg := { s.cfg with allowedServingCells := none } }).avail := by
  have h : s.cfg.allowedOn g =
      ({ s.cfg with allowedServingCells := none } : LcpChannel).allowedOn g := by
    simp [LcpChannel.allowedOn, LcpChannel.allowedRadio, LcpChannel.allowedCellAndCgType1,
      LcpChannel.allowedGrantMeta, hd]
  simp only [select, ← h]
  split <;> rfl

/-- `allowedCG-List` is configured and does not include the configured grant index of the UL
grant: the channel is not selected (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-007"]
theorem select_cgIndex_not_allowed (g : LcpGrant) (s : Slot) (allowed : List Nat) (i : Nat)
    (hc : s.cfg.allowedCgList = some allowed) (hg : g.cgIndex = some i) (hn : i ∉ allowed) :
    (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedGrantMeta, inclOpt, hc, hg, hn]

/-- `allowedPHY-PriorityIndex` is configured and does not include the priority index of the
dynamic UL grant: the channel is not selected (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-008"]
theorem select_phyPriority_not_allowed (g : LcpGrant) (s : Slot) (allowed : List Nat) (p : Nat)
    (hc : s.cfg.allowedPhyPriorityIndex = some allowed) (hg : g.phyPriorityIndex = some p)
    (hn : p ∉ allowed) : (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedGrantMeta, inclOpt, hc, hg, hn]

/-- `allowedHARQ-mode` is configured and does not include the HARQ mode of the HARQ process of
the UL grant: the channel is not selected (clause 5.4.3.1.2). -/
@[req "REQ-38321-5.4.3.1.2-009"]
theorem select_harqMode_not_allowed (g : LcpGrant) (s : Slot) (allowed : List UlHarqMode)
    (m : UlHarqMode) (hc : s.cfg.allowedHarqMode = some allowed) (hg : g.harqMode = some m)
    (hn : m ∉ allowed) : (select g s).avail = 0 := by
  simp [select, LcpChannel.allowedOn, LcpChannel.allowedGrantMeta, inclOpt, hc, hg, hn]

/-! ## Increment of `Bj` -/

/-- Every instance of the LCP procedure run by the two LCP entities first refills `Bj` of each
channel by `PBR × T`, `T` being the time since the previous refill, and records the time of
this one (clause 5.4.3.1.1). -/
@[req "REQ-38321-5.4.3.1.1-003"]
theorem lcpMachines_refill_before_each_instance (chs : List LcpChannel) (s : LcpState)
    (bytes hdr : Nat) (g : LcpGrant) (data : List (Nat × Nat × Nat))
    (sdus : List (Nat × List Nat × Nat)) :
    (∃ slots : List Slot,
      slots.map (fun x => (x.cfg, x.bj)) =
        s.chs.map (fun c => (c.cfg, refill c.cfg c.bj (s.now - s.lastRefill))) ∧
      ((LcpMachine chs).step s (.grant bytes hdr g data)).1 =
        { s with chs := (lcp hdr bytes g slots).2.map (fun x => { cfg := x.cfg, bj := x.bj }),
                 lastRefill := s.now }) ∧
    (∃ slots : List SduSlot,
      slots.map (fun x => (x.cfg, x.bj)) =
        s.chs.map (fun c => (c.cfg, refill c.cfg c.bj (s.now - s.lastRefill))) ∧
      ((LcpSduMachine chs).step s (.grant bytes hdr g sdus)).1 =
        { s with chs := (lcpSdu hdr bytes g slots).2.map (fun x => { cfg := x.cfg, bj := x.bj }),
                 lastRefill := s.now }) :=
  ⟨⟨_, by simp [List.map_map, Function.comp_def], rfl⟩,
    ⟨_, by simp [List.map_map, Function.comp_def], rfl⟩⟩

/-! ## Infinite PBR -/

/-- A channel with an infinite PBR: before the first round gives anything to a channel of lower
priority (later in the allocation order), all the data this one has available for transmission
is served (clause 5.4.3.1.3). -/
@[req "REQ-38321-5.4.3.1.3-007"]
theorem round1_infinite_pbr_served_first (hdr rem : Nat) (g : LcpGrant) (l : List Slot)
    (h0 : ∀ s ∈ l, s.served = 0) (i j : Nat) (hij : i < j)
    (hj : j < (sortSlots (l.map (select g))).length)
    (hinf : ((sortSlots (l.map (select g)))[i]'(Nat.lt_trans hij hj)).cfg.pbr = .infinity)
    (hserved : 0 < ((pass hdr .first rem (sortSlots (l.map (select g)))).2[j]'(by
      simpa [pass_length] using hj)).served) :
    ((pass hdr .first rem (sortSlots (l.map (select g)))).2[i]'(by
      simpa [pass_length] using Nat.lt_trans hij hj)).served =
      ((sortSlots (l.map (select g)))[i]'(Nat.lt_trans hij hj)).avail := by
  have h := ((round1_priority hdr rem g l h0 i j hij hj).2 hserved)
  rw [h]
  simp [Slot.cap, hinf]

end FiveGLean.TS38321
