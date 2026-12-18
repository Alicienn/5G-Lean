/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Lcp

/-!
# TS 38.321 clauses 5.4.3.1.3 and 5.4.3.2: serving equal priorities, segmentation, PDU layout

In plain words: three rules complete the logical channel prioritization.
(1) Channels with the same applied priority "should be served equally": the
first pass of this formalization serves them in list order (a legal choice for a
`should`); here an explicit tie policy `TiePolicy.equalShare` splits the
remaining grant between the channels of equal priority in turn.
(2) The UE should not segment an RLC SDU that fits into the remaining
resources, and when it must segment it shall fill the grant with the largest
segment possible; in general it should maximise the transmission of data. In the
byte model of `Slot` a channel is "segmented" when it takes fewer bytes than it
has available, and the rules are theorems about `Slot.take`.
(3) The MAC entity multiplexes MAC CEs and MAC SDUs into the PDU according to the
priority order of 5.4.3.1 and the layout of 6.1.2: in the uplink the subPDUs
with SDUs come first, then those with MAC CEs, then padding.

Modelling choices (AMB-9711): the C-RNTI MAC CE and the UL CCCH SDU share one item
of the priority list (`cRntiCeOrUlCcchData`); in the PDU layout this item is
placed with the MAC CEs.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Equal service of equal priorities -/

/-- How the second round treats channels of equal applied priority. -/
inductive TiePolicy where
  /-- In list order (each channel is served until its data or the grant is
  exhausted); the behaviour of `lcp`. -/
  | listOrder
  /-- The remaining grant is shared equally between channels of equal priority
  (turn by turn, with an equal share each time). -/
  | equalShare
  deriving Repr, DecidableEq

/-- `serve` limited to `share` bytes of the channel's data in this call. -/
def serveLimited (hdr : Nat) (r : Round) (share rem : Nat) (s : Slot) : Nat × Slot :=
  let t := serve hdr r rem { s with avail := min s.avail share }
  (t.1, { t.2 with avail := s.avail - (t.2.served - s.served) })

/-- One pass over the group, each channel limited to `share` bytes. -/
def passLimited (hdr : Nat) (r : Round) (share : Nat) : Nat → List Slot → Nat × List Slot
  | rem, [] => (rem, [])
  | rem, s :: t =>
    let a := serveLimited hdr r share rem s
    let b := passLimited hdr r share a.1 t
    (b.1, a.2 :: b.2)

/-- Serve a group of equal applied priority in turns of equal shares until the
data or the grant is exhausted. -/
def fairGroup (hdr : Nat) : Nat → Nat → List Slot → Nat × List Slot
  | 0, rem, g => (rem, g)
  | fuel + 1, rem, g =>
    let n := (g.filter fun s => 0 < s.avail).length
    if n = 0 || rem = 0 then (rem, g)
    else
      let share := max 1 (rem / n)
      let r := passLimited hdr .second share rem g
      if r.1 = rem then (rem, g) else fairGroup hdr fuel r.1 r.2

theorem dropWhile_length_le {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: t => by
    simp only [List.dropWhile]
    split
    · exact Nat.le_trans (dropWhile_length_le p t) (Nat.le_succ _)
    · exact Nat.le_refl _

/-- Consecutive channels of the same applied priority (the input is sorted). -/
def groupPrio : List Slot → List (List Slot)
  | [] => []
  | s :: t =>
    (s :: t.takeWhile fun x => x.applied == s.applied) ::
      groupPrio (t.dropWhile fun x => x.applied == s.applied)
termination_by l => l.length
decreasing_by
  have := dropWhile_length_le (fun x : Slot => x.applied == s.applied) t
  simp only [List.length_cons]; omega

/-- Round two with equal service of equal priorities. -/
def secondRoundEqual (hdr : Nat) (rem : Nat) (l : List Slot) : Nat × List Slot :=
  (groupPrio (sortSlots l)).foldl
    (fun (acc : Nat × List Slot) g =>
      let r := fairGroup hdr acc.1 acc.1 g
      (r.1, acc.2 ++ r.2))
    (rem, [])

/-- Logical channel prioritization with an explicit tie policy for round two. -/
@[req "REQ-38321-5.4.3.1.3-011"]
def lcpWith (pol : TiePolicy) (hdr rem : Nat) (g : LcpGrant) (l : List Slot) :
    Nat × List Slot :=
  match pol with
  | .listOrder => lcp hdr rem g l
  | .equalShare =>
    let r1 := pass hdr .first rem (sortSlots (l.map (select g)))
    secondRoundEqual hdr r1.1 r1.2

/-- The default policy is the one of `lcp`. -/
@[req "REQ-38321-5.4.3.1.3-011"]
theorem lcpWith_listOrder (hdr rem : Nat) (g : LcpGrant) (l : List Slot) :
    lcpWith .listOrder hdr rem g l = lcp hdr rem g l := rfl

theorem serve_rem_le (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    (serve hdr r rem s).1 ≤ rem := by
  unfold serve
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le _ _

theorem serveLimited_rem_le (hdr : Nat) (r : Round) (share rem : Nat) (s : Slot) :
    (serveLimited hdr r share rem s).1 ≤ rem := serve_rem_le _ _ _ _

theorem passLimited_rem_le (hdr : Nat) (r : Round) (share : Nat) :
    ∀ (rem : Nat) (g : List Slot), (passLimited hdr r share rem g).1 ≤ rem
  | rem, [] => Nat.le_refl _
  | rem, s :: t => by
    simp only [passLimited]
    exact Nat.le_trans (passLimited_rem_le hdr r share _ t) (serveLimited_rem_le _ _ _ _ _)

/-- Serving a group never uses more than the grant it was given. -/
@[req "REQ-38321-5.4.3.1.3-011"]
theorem fairGroup_rem_le (hdr : Nat) :
    ∀ (fuel rem : Nat) (g : List Slot), (fairGroup hdr fuel rem g).1 ≤ rem
  | 0, rem, g => Nat.le_refl _
  | fuel + 1, rem, g => by
    simp only [fairGroup]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · next h =>
        exact Nat.le_trans (fairGroup_rem_le hdr fuel _ _)
          (passLimited_rem_le hdr _ _ rem g)

/-! ## Segmentation (5.4.3.1.3) -/

/-- The channel is segmented in this round: it takes fewer bytes than it has
available in the round. -/
def Slot.segmented (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) : Bool :=
  decide (s.take hdr r rem < s.cap r)

/-- A channel whose data fits into the remaining resources is not segmented. -/
@[req "REQ-38321-5.4.3.1.3-013"]
theorem not_segmented_if_fits (hdr : Nat) (r : Round) (rem : Nat) (s : Slot)
    (h : s.cap r ≤ s.room hdr rem) : s.segmented hdr r rem = false := by
  have : s.take hdr r rem = s.cap r := Nat.min_eq_left h
  simp [Slot.segmented, this]

/-- When a channel is segmented, the segment fills the grant as much as
possible: it takes all the room the grant offers. -/
@[req "REQ-38321-5.4.3.1.3-014"]
theorem segment_fills_grant (hdr : Nat) (r : Round) (rem : Nat) (s : Slot)
    (h : s.segmented hdr r rem = true) : s.take hdr r rem = s.room hdr rem := by
  simp only [Slot.segmented, decide_eq_true_eq] at h
  unfold Slot.take at *
  omega

/-- The transmission of data is maximal: a channel takes at least as many bytes
as any amount that its data and the room allow. -/
@[req "REQ-38321-5.4.3.1.3-015"]
theorem take_maximal (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) (k : Nat)
    (h1 : k ≤ s.cap r) (h2 : k ≤ s.room hdr rem) : k ≤ s.take hdr r rem :=
  Nat.le_min.2 ⟨h1, h2⟩

/-- The rules the UE follows during the scheduling procedures: segmentation
only when the data does not fit, fill the grant, maximise the data. -/
@[req "REQ-38321-5.4.3.1.3-012"]
theorem lcp_segmentation_rules (hdr : Nat) (r : Round) (rem : Nat) (s : Slot) :
    (s.cap r ≤ s.room hdr rem → s.segmented hdr r rem = false) ∧
    (s.segmented hdr r rem = true → s.take hdr r rem = s.room hdr rem) ∧
    (∀ k, k ≤ s.cap r → k ≤ s.room hdr rem → k ≤ s.take hdr r rem) :=
  ⟨not_segmented_if_fits hdr r rem s, segment_fills_grant hdr r rem s,
    fun k h1 h2 => take_maximal hdr r rem s k h1 h2⟩

/-! ## Layout of the uplink MAC PDU (6.1.2) -/

/-- Class of an item in the PDU: 0 subPDU with a MAC SDU, 1 subPDU with a MAC CE,
2 padding BSR. -/
def UlItem.pduClass : UlItem → Nat
  | .dataAnyLogicalChannelExceptUlCcch => 0
  | .paddingBsrCe | .slPaddingBsrCe => 2
  | _ => 1

/-- The order in which the items compete for room (5.4.3.1.3). -/
def spaceOrder (items : List UlItem) : List UlItem :=
  items.mergeSort fun a b => decide (a.rank ≤ b.rank)

/-- Position in the uplink MAC PDU (6.1.2): the subPDUs with MAC SDUs, then those
with MAC CEs (in the priority order of 5.4.3.1.3, the sort by class is stable),
then the padding BSR. -/
@[req "REQ-38321-5.4.3.2-001"]
def ulPduLayout (items : List UlItem) : List UlItem :=
  (spaceOrder items).mergeSort fun a b => decide (a.pduClass ≤ b.pduClass)

/-- The layout contains exactly the multiplexed items. -/
@[req "REQ-38321-5.4.3.2-001"]
theorem ulPduLayout_perm (items : List UlItem) : (ulPduLayout items).Perm items :=
  (List.mergeSort_perm _ _).trans (List.mergeSort_perm _ _)

/-- In the layout, subPDUs with SDUs precede those with MAC CEs, which precede
the padding. -/
@[req "REQ-38321-5.4.3.2-001"]
theorem ulPduLayout_sorted (items : List UlItem) :
    (ulPduLayout items).Pairwise (fun a b => a.pduClass ≤ b.pduClass) := by
  have := List.pairwise_mergeSort (le := fun a b : UlItem => decide (a.pduClass ≤ b.pduClass))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) (spaceOrder items)
  simpa [ulPduLayout] using this

end FiveGLean.TS38321
