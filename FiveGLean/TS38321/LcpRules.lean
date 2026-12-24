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
(2) The UE should not segment an RLC SDU that fits into the
remaining resources, and when it must segment it shall fill the grant with the largest
segment possible; in general it should maximise the transmission of data. The byte
model of `Slot` cannot express this, so the data of a channel is also given as a
queue of RLC SDUs (`SduSlot`): `sduServe` serves whole SDUs while credit (`Bj`)
remains and cuts only the first SDU that does not fit, filling the grant; `lcpSdu`
and `LcpSduMachine` run the two rounds on it, with theorems for the three rules.
(3) The MAC entity multiplexes MAC CEs and MAC SDUs into the PDU according to the
priority order of 5.4.3.1 and the layout of 6.1.2: in the uplink the subPDUs
with SDUs come first, then those with MAC CEs, then padding.

Modelling choices (AMB-9711, AMB-9723): the C-RNTI MAC CE and the UL CCCH SDU share one item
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

/-- The equal share of a turn: the grant, once the subheader of every channel with
data is paid, divided by the number of channels (at least one byte). -/
def fairShare (hdr rem n : Nat) : Nat := max 1 ((rem - n * hdr) / n)

/-- Serve a group of equal applied priority in turns of equal shares until the
data or the grant is exhausted. -/
def fairGroup (hdr : Nat) : Nat → Nat → List Slot → Nat × List Slot
  | 0, rem, g => (rem, g)
  | fuel + 1, rem, g =>
    let n := (g.filter fun s => 0 < s.avail).length
    if n = 0 || rem = 0 then (rem, g)
    else
      let share := fairShare hdr rem n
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

/-- One turn of equal service for one channel: when the grant covers the share and
its subheader and the channel has at least the share to send, it receives exactly the
share, and the grant left is at least what remains after charging the share and the
subheader. -/
theorem serveLimited_equal (hdr share rem : Nat) (s : Slot) (hs : share ≤ s.avail)
    (hr : hdr + share ≤ rem) :
    (serveLimited hdr .second share rem s).2.served = s.served + share ∧
    rem - (hdr + share) ≤ (serveLimited hdr .second share rem s).1 := by
  have hav : min s.avail share = share := Nat.min_eq_right hs
  have htake : Slot.take hdr .second rem { s with avail := min s.avail share } = share := by
    unfold Slot.take Slot.cap Slot.room
    simp only [hav]
    by_cases h0 : s.served = 0 <;> simp [h0] <;> omega
  unfold serveLimited serve
  simp only [htake]
  by_cases hz : share = 0
  · subst hz; simp
  · simp only [hz, ite_false]
    constructor
    · simp
    · by_cases h0 : s.served = 0 <;> simp [h0] <;> omega

/-- Equal service of equal priorities (`TiePolicy.equalShare`): in one turn over a
group, if the grant covers a share and a subheader for each channel and each channel
has at least the share to send, every channel receives exactly the same number of
bytes. -/
theorem passLimited_equal_service (hdr share : Nat) :
    ∀ (g : List Slot) (rem : Nat), (∀ s ∈ g, share ≤ s.avail) →
      g.length * (hdr + share) ≤ rem →
      (passLimited hdr .second share rem g).2.map (·.served) = g.map (·.served + share)
  | [], rem, _, _ => by simp [passLimited]
  | s :: t, rem, h1, h2 => by
    simp only [List.length_cons] at h2
    have hs := h1 s (List.mem_cons_self ..)
    have he := serveLimited_equal hdr share rem s hs (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h2)
    have ih := passLimited_equal_service hdr share t (serveLimited hdr .second share rem s).1
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (by
        have : (t.length + 1) * (hdr + share) = t.length * (hdr + share) + (hdr + share) :=
          Nat.succ_mul _ _
        omega)
    simp only [passLimited, List.map_cons]
    rw [ih, he.1]

/-- The equal share of a turn is covered by the grant for all `n` channels when it
is at least one byte. -/
theorem fairShare_covered (hdr rem n : Nat) (hq : 1 ≤ (rem - n * hdr) / n) :
    n * (hdr + fairShare hdr rem n) ≤ rem := by
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h; simp at hq
  have h1 : n * ((rem - n * hdr) / n) ≤ rem - n * hdr := Nat.mul_div_le _ _
  have h2 : fairShare hdr rem n = (rem - n * hdr) / n := by
    unfold fairShare; omega
  have h3 : 1 * n ≤ rem - n * hdr := (Nat.le_div_iff_mul_le hn).1 hq
  rw [h2, Nat.mul_add]
  omega

/-- The first turn of `equalShare` service of a group of `n` channels with data:
every channel receives the same number of bytes (the share), when each has at least
the share to send and the grant covers the subheaders and one byte each. -/
theorem equalShare_first_turn (hdr rem : Nat) (g : List Slot)
    (hq : 1 ≤ (rem - g.length * hdr) / g.length)
    (hs : ∀ s ∈ g, fairShare hdr rem g.length ≤ s.avail) :
    (passLimited hdr .second (fairShare hdr rem g.length) rem g).2.map (·.served)
      = g.map (·.served + fairShare hdr rem g.length) :=
  passLimited_equal_service hdr _ g rem hs (fairShare_covered hdr rem g.length hq)

/-! ## Segmentation at RLC SDU granularity (5.4.3.1.3) -/

/-- Serve a queue of RLC SDUs (sizes in bytes, the head first; the head may be a
partially transmitted SDU or a retransmitted RLC PDU) with `credit` bytes of
allowance for starting new SDUs (the remaining `Bj` in the first round, all the data
otherwise) and `room` bytes of grant. An SDU is started while credit remains, so
`Bj` can go negative (NOTE 1); an SDU that fits into the remaining room is served
whole; the first SDU that does not fit is segmented to fill the grant. Returns the
bytes taken and the queue left. -/
def sduServe : List Nat → Nat → Nat → Nat × List Nat
  | [], _, _ => (0, [])
  | z :: t, c, room =>
    if c = 0 ∨ room = 0 then (0, z :: t)
    else if z ≤ room then
      let r := sduServe t (c - z) (room - z)
      (z + r.1, r.2)
    else (room, (z - room) :: t)

theorem sduServe_stop (z : Nat) (t : List Nat) (c room : Nat) (h : c = 0 ∨ room = 0) :
    sduServe (z :: t) c room = (0, z :: t) := by
  simp [sduServe, h]

theorem sduServe_step (z : Nat) (t : List Nat) (c room : Nat) (h : ¬ (c = 0 ∨ room = 0))
    (hz : z ≤ room) :
    sduServe (z :: t) c room
      = (z + (sduServe t (c - z) (room - z)).1, (sduServe t (c - z) (room - z)).2) := by
  simp [sduServe, h, hz]

theorem sduServe_cut (z : Nat) (t : List Nat) (c room : Nat) (h : ¬ (c = 0 ∨ room = 0))
    (hz : ¬ z ≤ room) : sduServe (z :: t) c room = (room, (z - room) :: t) := by
  simp [sduServe, h, hz]

/-- Conservation: the bytes taken and the queue left make up the queue. -/
theorem sduServe_conserve :
    ∀ (zs : List Nat) (c room : Nat),
      (sduServe zs c room).1 + (sduServe zs c room).2.sum = zs.sum
  | [], c, room => by simp [sduServe]
  | z :: t, c, room => by
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0]; simp
    · by_cases hz : z ≤ room
      · have ih := sduServe_conserve t (c - z) (room - z)
        rw [sduServe_step _ _ _ _ h0 hz]
        simp only [List.sum_cons]
        omega
      · rw [sduServe_cut _ _ _ _ h0 hz]
        simp only [List.sum_cons]
        omega

/-- The bytes taken never exceed the room. -/
theorem sduServe_le_room :
    ∀ (zs : List Nat) (c room : Nat), (sduServe zs c room).1 ≤ room
  | [], c, room => by simp [sduServe]
  | z :: t, c, room => by
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0]; simp
    · by_cases hz : z ≤ room
      · have ih := sduServe_le_room t (c - z) (room - z)
        rw [sduServe_step _ _ _ _ h0 hz]
        omega
      · rw [sduServe_cut _ _ _ _ h0 hz]; exact Nat.le_refl _

/-- When an SDU is segmented, it is the first SDU that does not fit into the
remaining room, and the segment takes all of that room: the grant is filled. All
the SDUs before it were served whole and the later ones are untouched. -/
@[req "REQ-38321-5.4.3.1.3-014"]
theorem sduServe_segment :
    ∀ (zs : List Nat) (c room : Nat), (∀ k, (sduServe zs c room).2 ≠ zs.drop k) →
      ∃ (pre : List Nat) (z : Nat) (t : List Nat) (p : Nat),
        zs = pre ++ z :: t ∧ (sduServe zs c room).2 = (z - p) :: t ∧ 0 < p ∧ p < z
        ∧ (sduServe zs c room).1 = pre.sum + p ∧ pre.sum + p = room
  | [], c, room, h => absurd (by simp [sduServe]) (h 0)
  | z :: t, c, room, h => by
    by_cases h0 : c = 0 ∨ room = 0
    · exact absurd (by rw [sduServe_stop _ _ _ _ h0]; simp) (h 0)
    · have hr : room ≠ 0 := fun e => h0 (Or.inr e)
      by_cases hz : z ≤ room
      · rw [sduServe_step _ _ _ _ h0 hz] at h ⊢
        obtain ⟨pre, z', t', p, h1, h2, h3, h4, h5, h6⟩ :=
          sduServe_segment t (c - z) (room - z) (fun k hk => h (k + 1) (by simpa using hk))
        refine ⟨z :: pre, z', t', p, by simp [h1], h2, h3, h4, ?_, ?_⟩ <;>
          simp only [List.sum_cons] <;> omega
      · rw [sduServe_cut _ _ _ _ h0 hz]
        exact ⟨[], z, t, room, rfl, rfl, by omega, by omega, by simp, by simp⟩

/-- An SDU (or partially transmitted SDU) that fits into the remaining resources is
not segmented: if the SDUs before it were started (credit left) and it fits after
them, it is served whole, so the queue left starts after it. -/
@[req "REQ-38321-5.4.3.1.3-013"]
theorem sduServe_whole :
    ∀ (pre : List Nat) (z : Nat) (t : List Nat) (c room : Nat),
      pre.sum < c → pre.sum + z ≤ room →
      pre.sum + z ≤ (sduServe (pre ++ z :: t) c room).1
  | [], z, t, c, room, h1, h2 => by
    simp only [List.nil_append, List.sum_nil] at h1 h2 ⊢
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0]; omega
    · rw [sduServe_step _ _ _ _ h0 (by omega)]; omega
  | a :: pre, z, t, c, room, h1, h2 => by
    simp only [List.sum_cons] at h1 h2
    by_cases hr : room = 0
    · have : sduServe ((a :: pre) ++ z :: t) c room = (0, (a :: pre) ++ z :: t) := by
        rw [List.cons_append, sduServe_stop _ _ _ _ (Or.inr hr)]
      rw [this]; simp only [List.sum_cons]; omega
    · have h0 : ¬ (c = 0 ∨ room = 0) := by omega
      have ih := sduServe_whole pre z t (c - a) (room - a) (by omega) (by omega)
      rw [List.cons_append, sduServe_step _ _ _ _ h0 (by omega)]
      simp only [List.sum_cons]
      omega

/-- With enough credit (all the data may be served: the second round, or an infinite
PBR) the transmission of data is maximal: the grant is filled or the queue is empty. -/
theorem sduServe_maximal :
    ∀ (zs : List Nat) (c room : Nat), zs.sum ≤ c →
      (sduServe zs c room).1 = min zs.sum room
  | [], c, room, h => by simp [sduServe]
  | z :: t, c, room, h => by
    simp only [List.sum_cons] at h ⊢
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0]
      rcases h0 with h0 | h0 <;> omega
    · by_cases hz : z ≤ room
      · have ih := sduServe_maximal t (c - z) (room - z) (by omega)
        rw [sduServe_step _ _ _ _ h0 hz]
        omega
      · rw [sduServe_cut _ _ _ _ h0 hz]
        omega

/-- With limited credit the segmenting allocation never transmits less than the byte
allocation `min credit data room` of `Slot.take`: it takes at least what the credit
and the room allow. -/
theorem sduServe_ge_bytes :
    ∀ (zs : List Nat) (c room : Nat), min (min c zs.sum) room ≤ (sduServe zs c room).1
  | [], c, room => by simp [sduServe]
  | z :: t, c, room => by
    simp only [List.sum_cons]
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0]
      rcases h0 with h0 | h0 <;> omega
    · by_cases hz : z ≤ room
      · have ih := sduServe_ge_bytes t (c - z) (room - z)
        rw [sduServe_step _ _ _ _ h0 hz]
        omega
      · rw [sduServe_cut _ _ _ _ h0 hz]
        omega

/-- Room is left unused only when the queue is empty or the credit is used up: the
UE maximises the transmission of data. -/
theorem sduServe_unused :
    ∀ (zs : List Nat) (c room : Nat), (sduServe zs c room).1 < room →
      (sduServe zs c room).2 = [] ∨ c ≤ (sduServe zs c room).1
  | [], c, room, h => Or.inl (by simp [sduServe])
  | z :: t, c, room, h => by
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0] at h ⊢
      rcases h0 with h0 | h0
      · right; simp only; omega
      · simp only at h; omega
    · by_cases hz : z ≤ room
      · rw [sduServe_step _ _ _ _ h0 hz] at h ⊢
        simp only at h ⊢
        rcases sduServe_unused t (c - z) (room - z) (by omega) with h' | h'
        · exact Or.inl h'
        · right; omega
      · rw [sduServe_cut _ _ _ _ h0 hz] at h
        simp only at h; omega

/-- A logical channel during one LCP run with its data kept as RLC SDUs. -/
structure SduSlot where
  cfg : LcpChannel
  /-- Sizes of the RLC SDUs (or partially transmitted SDU, or RLC PDU to
  retransmit) waiting, head first. -/
  sdus : List Nat
  bj : Int
  /-- Bytes of priority adjustable PDCP SDUs buffered (at the head). -/
  adjustable : Nat := 0
  /-- Bytes already allocated in this run. -/
  served : Nat := 0
  deriving Repr

/-- The byte-level view of the slot. -/
def SduSlot.toSlot (s : SduSlot) : Slot :=
  { cfg := s.cfg, avail := s.sdus.sum, bj := s.bj, adjustable := s.adjustable, served := s.served }

/-- The credit for starting SDUs in a round: in the first round the remaining `Bj`
(all the data for an infinite PBR), in the second round all the data. -/
def SduSlot.credit (r : Round) (s : SduSlot) : Nat :=
  match r with
  | .second => s.sdus.sum
  | .first =>
    match s.cfg.pbr with
    | .infinity => s.sdus.sum
    | .finite _ => if 0 < s.bj then s.bj.toNat else 0

/-- Room the grant offers the channel (the first byte also pays the subheader). -/
def SduSlot.room (hdr rem : Nat) (s : SduSlot) : Nat := if s.served = 0 then rem - hdr else rem

/-- Serve one channel at SDU granularity from `rem` bytes of grant; `Bj` is
decremented by the bytes served in the first round. Returns the grant left. -/
def serveSdu (hdr : Nat) (r : Round) (rem : Nat) (s : SduSlot) : Nat × SduSlot :=
  let t := sduServe s.sdus (s.credit r) (s.room hdr rem)
  if t.1 = 0 then (rem, s) else
    (rem - (if s.served = 0 then t.1 + hdr else t.1),
      { s with sdus := t.2, served := s.served + t.1,
               bj := if r = .first then s.bj - (t.1 : Int) else s.bj })

/-- One pass over the channels in the given order. -/
def passSdu (hdr : Nat) (r : Round) : Nat → List SduSlot → Nat × List SduSlot
  | rem, [] => (rem, [])
  | rem, s :: t =>
    let a := serveSdu hdr r rem s
    let b := passSdu hdr r a.1 t
    (b.1, a.2 :: b.2)

/-- Decreasing priority order, ties in list order. -/
def sortSduSlots (l : List SduSlot) : List SduSlot :=
  l.mergeSort (fun a b => decide (a.toSlot.applied ≤ b.toSlot.applied))

theorem sortSduSlots_perm (l : List SduSlot) : (sortSduSlots l).Perm l := List.mergeSort_perm _ _

/-- Channels not allowed on the grant have nothing to send. -/
def selectSdu (g : LcpGrant) (s : SduSlot) : SduSlot :=
  if s.cfg.allowedOn g then s else { s with sdus := [] }

/-- Logical channel prioritization at RLC SDU granularity: the two rounds of `lcp`,
with the segmentation rules of 5.4.3.1.3 (`sduServe`). -/
def lcpSdu (hdr rem : Nat) (g : LcpGrant) (l : List SduSlot) : Nat × List SduSlot :=
  let r1 := passSdu hdr .first rem (sortSduSlots (l.map (selectSdu g)))
  passSdu hdr .second r1.1 (sortSduSlots r1.2)

theorem sduServe_left_fills_room :
    ∀ (zs : List Nat) (c room : Nat), zs.sum ≤ c → 0 < (sduServe zs c room).2.sum →
      (sduServe zs c room).1 = room
  | [], c, room, _, h => by simp [sduServe] at h
  | z :: t, c, room, hc, h => by
    simp only [List.sum_cons] at hc
    by_cases h0 : c = 0 ∨ room = 0
    · rw [sduServe_stop _ _ _ _ h0] at h ⊢
      simp only [List.sum_cons] at h ⊢
      omega
    · by_cases hz : z ≤ room
      · rw [sduServe_step _ _ _ _ h0 hz] at h ⊢
        have ih := sduServe_left_fills_room t (c - z) (room - z) (by omega) h
        simp only [ih]; omega
      · rw [sduServe_cut _ _ _ _ h0 hz]

theorem serveSdu_second_no_room (hdr rem : Nat) (s : SduSlot)
    (h : 0 < (serveSdu hdr .second rem s).2.sdus.sum) :
    (serveSdu hdr .second rem s).2.room hdr (serveSdu hdr .second rem s).1 = 0 := by
  have hfill := sduServe_left_fills_room s.sdus s.sdus.sum (s.room hdr rem) (Nat.le_refl _)
  have hcons := sduServe_conserve s.sdus s.sdus.sum (s.room hdr rem)
  unfold serveSdu at h ⊢
  simp only [SduSlot.credit] at h ⊢
  by_cases h0 : (sduServe s.sdus s.sdus.sum (s.room hdr rem)).1 = 0
  · simp only [h0, ite_true] at h ⊢
    have := hfill (by omega)
    omega
  · simp only [h0, ite_false] at h ⊢
    have h1 := hfill h
    generalize (sduServe s.sdus s.sdus.sum (s.room hdr rem)).1 = t at h1 h0 ⊢
    have h2 : s.served + t ≠ 0 := by omega
    unfold SduSlot.room at h1 ⊢
    simp only [h2, ite_false]
    by_cases hs : s.served = 0
    · simp only [hs, ite_true] at h1 ⊢
      omega
    · simp only [hs, ite_false] at h1 ⊢
      omega

theorem SduSlot.room_zero_of_le (hdr a b : Nat) (s : SduSlot) (h : s.room hdr a = 0)
    (hab : b ≤ a) : s.room hdr b = 0 := by
  unfold SduSlot.room at h ⊢
  split at h <;> rename_i hs <;> simp only [hs, ite_true, ite_false] <;> omega

/-- Bytes charged to the grant by a slot: payload plus one subheader. -/
def SduSlot.cost (hdr : Nat) (s : SduSlot) : Nat := if s.served = 0 then 0 else s.served + hdr

def totalCostSdu (hdr : Nat) (l : List SduSlot) : Nat := (l.map (SduSlot.cost hdr)).sum

theorem serveSdu_cost (hdr : Nat) (r : Round) (rem : Nat) (s : SduSlot) :
    (serveSdu hdr r rem s).1 + (serveSdu hdr r rem s).2.cost hdr = rem + s.cost hdr ∧
    (serveSdu hdr r rem s).1 ≤ rem := by
  have h1 := sduServe_le_room s.sdus (s.credit r) (s.room hdr rem)
  unfold serveSdu
  simp only
  generalize (sduServe s.sdus (s.credit r) (s.room hdr rem)).1 = t at h1 ⊢
  unfold SduSlot.room at h1
  by_cases h0 : t = 0
  · simp [h0]
  · by_cases hs : s.served = 0
    · simp only [hs, ite_true] at h1
      simp only [h0, ite_false, hs, ite_true, SduSlot.cost]
      have : ¬ (0 + t = 0) := by omega
      simp only [Nat.zero_add, h0, ite_false]
      omega
    · simp only [hs, ite_false] at h1
      simp only [h0, ite_false, hs, SduSlot.cost]
      have : ¬ (s.served + t = 0) := by omega
      simp only [this, ite_false]
      omega

theorem passSdu_cost (hdr : Nat) (r : Round) :
    ∀ (l : List SduSlot) (rem : Nat),
      (passSdu hdr r rem l).1 + totalCostSdu hdr (passSdu hdr r rem l).2 = rem + totalCostSdu hdr l ∧
      (passSdu hdr r rem l).1 ≤ rem
  | [], rem => by simp [passSdu, totalCostSdu]
  | s :: t, rem => by
    have h1 := serveSdu_cost hdr r rem s
    have h2 := passSdu_cost hdr r t (serveSdu hdr r rem s).1
    simp only [passSdu, totalCostSdu, List.map_cons, List.sum_cons] at h2 ⊢
    constructor <;> omega

theorem totalCostSdu_perm {l l' : List SduSlot} (hdr : Nat) (h : l.Perm l') :
    totalCostSdu hdr l = totalCostSdu hdr l' := by
  unfold totalCostSdu
  exact List.Perm.sum_nat (h.map _)

theorem selectSdu_cost (hdr : Nat) (g : LcpGrant) (l : List SduSlot)
    (h0 : ∀ s ∈ l, s.served = 0) : totalCostSdu hdr (l.map (selectSdu g)) = 0 := by
  unfold totalCostSdu
  induction l with
  | nil => rfl
  | cons s t ih =>
    have hs := h0 s (List.mem_cons_self ..)
    have hs' : (selectSdu g s).served = 0 := by unfold selectSdu; split <;> simp [hs]
    simp only [List.map_cons, List.sum_cons, SduSlot.cost, hs', ite_true, Nat.zero_add]
    exact ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))

theorem passSdu_second_no_room (hdr : Nat) :
    ∀ (l : List SduSlot) (rem : Nat), ∀ s ∈ (passSdu hdr .second rem l).2, 0 < s.sdus.sum →
      s.room hdr (passSdu hdr .second rem l).1 = 0
  | [], rem, s, hs, _ => by simp [passSdu] at hs
  | x :: t, rem, s, hs, hd => by
    simp only [passSdu, List.mem_cons] at hs ⊢
    rcases hs with rfl | hs
    · exact SduSlot.room_zero_of_le hdr _ _ _ (serveSdu_second_no_room hdr rem x hd)
        (passSdu_cost hdr .second t _).2
    · exact passSdu_second_no_room hdr t _ s hs hd

/-- The transmission of data is maximised: a channel keeps data after the allocation only
when the grant has no room left for it. -/
@[req "REQ-38321-5.4.3.1.3-015"]
theorem lcpSdu_maximises_data (hdr rem : Nat) (g : LcpGrant) (l : List SduSlot) :
    ∀ s ∈ (lcpSdu hdr rem g l).2, 0 < s.sdus.sum →
      s.room hdr (lcpSdu hdr rem g l).1 = 0 := by
  unfold lcpSdu
  exact passSdu_second_no_room hdr _ _

/-- The bytes allocated at SDU granularity, subheaders included, never exceed the
grant. -/
theorem lcpSdu_cost_le (hdr rem : Nat) (g : LcpGrant) (l : List SduSlot)
    (h0 : ∀ s ∈ l, s.served = 0) : totalCostSdu hdr (lcpSdu hdr rem g l).2 ≤ rem := by
  dsimp only [lcpSdu]
  have h1 := passSdu_cost hdr .first (sortSduSlots (l.map (selectSdu g))) rem
  generalize passSdu hdr .first rem (sortSduSlots (l.map (selectSdu g))) = r1 at *
  have h2 := passSdu_cost hdr .second (sortSduSlots r1.2) r1.1
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have hp := totalCostSdu_perm hdr (sortSduSlots_perm r1.2)
  have hq := totalCostSdu_perm hdr (sortSduSlots_perm (l.map (selectSdu g)))
  have hz := selectSdu_cost hdr g l h0
  rw [hp] at h2a
  rw [hq, hz] at h1a
  omega

/-- Slot-level statement of the segmentation rules. If a channel's queue is left
with a cut SDU after being served, the grant is exhausted (the segment fills the
grant as much as possible); an SDU that fits after the ones before it, with credit
left, is served whole. -/
theorem serveSdu_segmentation_rules (hdr : Nat) (r : Round) (rem : Nat) (s : SduSlot) :
    ((∀ k, (serveSdu hdr r rem s).2.sdus ≠ s.sdus.drop k) → (serveSdu hdr r rem s).1 = 0) ∧
    (∀ (pre : List Nat) (z : Nat) (t : List Nat), s.sdus = pre ++ z :: t →
      pre.sum < s.credit r → pre.sum + z ≤ s.room hdr rem →
      s.served + pre.sum + z ≤ (serveSdu hdr r rem s).2.served) ∧
    (s.sdus.sum ≤ s.credit r → (serveSdu hdr r rem s).2.served - s.served
        = min s.sdus.sum (s.room hdr rem)) ∧
    (min (min (s.credit r) s.sdus.sum) (s.room hdr rem)
        ≤ (serveSdu hdr r rem s).2.served - s.served) := by
  have hcons := sduServe_conserve s.sdus (s.credit r) (s.room hdr rem)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hseg
    by_cases h0 : (sduServe s.sdus (s.credit r) (s.room hdr rem)).1 = 0
    · exfalso; apply hseg 0
      simp [serveSdu, h0]
    · obtain ⟨pre, z, t, p, -, -, -, -, h5, h6⟩ := sduServe_segment s.sdus (s.credit r)
        (s.room hdr rem) (by
          intro k hk
          apply hseg k
          simpa [serveSdu, h0] using hk)
      unfold serveSdu
      simp only [h0, ite_false]
      unfold SduSlot.room at h6
      split <;> simp_all <;> omega
  · intro pre z t hs h1 h2
    have := sduServe_whole pre z t (s.credit r) (s.room hdr rem) h1 h2
    rw [← hs] at this
    unfold serveSdu
    by_cases h0 : (sduServe s.sdus (s.credit r) (s.room hdr rem)).1 = 0
    · simp only [h0, ite_true]; omega
    · simp only [h0, ite_false]; omega
  · intro h
    have := sduServe_maximal s.sdus (s.credit r) (s.room hdr rem) h
    unfold serveSdu
    by_cases h0 : (sduServe s.sdus (s.credit r) (s.room hdr rem)).1 = 0
    · simp only [h0, ite_true]; omega
    · simp only [h0, ite_false]; omega
  · have := sduServe_ge_bytes s.sdus (s.credit r) (s.room hdr rem)
    unfold serveSdu
    by_cases h0 : (sduServe s.sdus (s.credit r) (s.room hdr rem)).1 = 0
    · simp only [h0, ite_true]; omega
    · simp only [h0, ite_false]; omega

/-! ### An executable LCP entity at SDU granularity -/

/-- `Bj` of the slot does not exceed the bucket size of its channel. -/
def SduSlot.bjOk (s : SduSlot) : Prop := ∀ b, bucketSize s.cfg = some b → s.bj ≤ b

theorem serveSdu_bjOk (hdr : Nat) (r : Round) (rem : Nat) (s : SduSlot) (h : s.bjOk) :
    (serveSdu hdr r rem s).2.bjOk := by
  unfold serveSdu
  simp only
  by_cases h0 : (sduServe s.sdus (s.credit r) (s.room hdr rem)).1 = 0
  · simp only [h0, ite_true]; exact h
  · simp only [h0, ite_false]
    intro b hb
    have := h b hb
    show (if r = .first then s.bj - (((sduServe s.sdus (s.credit r) (s.room hdr rem)).1 : Nat) : Int)
      else s.bj) ≤ b
    split <;> omega

theorem passSdu_bjOk (hdr : Nat) (r : Round) :
    ∀ (l : List SduSlot) (rem : Nat), (∀ s ∈ l, s.bjOk) → ∀ s ∈ (passSdu hdr r rem l).2, s.bjOk
  | [], rem, _ => by simp [passSdu]
  | s :: t, rem, h => by
    intro x hx
    simp only [passSdu, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact serveSdu_bjOk _ _ _ _ (h s (List.mem_cons_self ..))
    · exact passSdu_bjOk hdr r t _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

theorem selectSdu_bjOk (g : LcpGrant) (s : SduSlot) (h : s.bjOk) : (selectSdu g s).bjOk := by
  unfold selectSdu; split
  · exact h
  · exact h

/-- After LCP at SDU granularity, `Bj` of every channel is still at most its bucket
size. -/
theorem lcpSdu_bjOk (hdr rem : Nat) (g : LcpGrant) (l : List SduSlot) (h : ∀ s ∈ l, s.bjOk) :
    ∀ s ∈ (lcpSdu hdr rem g l).2, s.bjOk := by
  unfold lcpSdu
  apply passSdu_bjOk
  intro s hs
  rw [(sortSduSlots_perm _).mem_iff] at hs
  exact passSdu_bjOk hdr .first _ _ (fun y hy => by
    rw [(sortSduSlots_perm _).mem_iff] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact selectSdu_bjOk g z (h z hz)) s hs

/-- Inputs of the SDU-granular LCP entity: one tick of the clock, or a new
transmission with a grant and, per channel id, the sizes of the RLC SDUs buffered and
the bytes of priority adjustable PDCP SDUs. -/
inductive LcpSduInput where
  | tick
  /-- A logical channel is established. -/
  | establish (c : LcpChannel)
  | grant (bytes hdr : Nat) (g : LcpGrant) (data : List (Nat × List Nat × Nat))

/-- Executable LCP entity that segments at RLC SDU granularity: on every grant `Bj`
is refilled by `PBR x T`, the allocation `lcpSdu` is computed and `Bj` is decremented
by the bytes served in the first round (it can become negative). -/
@[req "REQ-38321-5.4.3.1.1-001"]
def LcpSduMachine (chs : List LcpChannel) : Machine LcpState LcpSduInput LcpOutput where
  init := { chs := chs.map fun c => { cfg := c, bj := initialBj } }
  step s
    | .tick => ({ s with now := s.now + 1 }, [])
    | .establish c => ({ s with chs := s.chs ++ [{ cfg := c, bj := initialBj }] }, [])
    | .grant bytes hdr g data =>
      let elapsed := s.now - s.lastRefill
      let slots := s.chs.map fun c =>
        let d := (data.find? (·.1 = c.cfg.id)).getD (c.cfg.id, [], 0)
        ({ cfg := c.cfg, sdus := d.2.1, bj := refill c.cfg c.bj elapsed,
           adjustable := d.2.2 } : SduSlot)
      let r := lcpSdu hdr bytes g slots
      ({ s with chs := r.2.map fun x => { cfg := x.cfg, bj := x.bj }, lastRefill := s.now },
        (r.2.filter (·.served > 0)).map (fun x => .served x.cfg.id x.served) ++ [.leftover r.1])

theorem lcpSduMachine_stable (chs : List LcpChannel) :
    (LcpSduMachine chs).Stable LcpState.bjOk := by
  intro s i hs
  cases i with
  | tick => exact hs
  | establish n =>
    intro c hc b hb
    simp only [LcpSduMachine, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hs c hc b hb
    · unfold bucketSize at hb
      unfold initialBj
      split at hb <;> simp at hb
      subst hb; exact Int.natCast_nonneg _
  | grant bytes hdr g data =>
    intro c hc b hb
    simp only [LcpSduMachine] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have hok := lcpSdu_bjOk hdr bytes g _ (by
      intro y hy
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
      intro b' hb'
      exact refill_le_bucket _ _ _ _ hb') x hx
    exact hok b hb

/-- Over every sequence of ticks and grants, `Bj` of the SDU-granular entity never
exceeds the bucket size. -/
theorem lcpSdu_bj_le_bucket (chs : List LcpChannel) (is : List LcpSduInput) :
    ((LcpSduMachine chs).run (LcpSduMachine chs).init is).1.bjOk := by
  apply (LcpSduMachine chs).invariant _ (lcpSduMachine_stable chs)
  intro c hc b hb
  simp only [LcpSduMachine] at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  unfold bucketSize at hb
  unfold initialBj
  split at hb <;> simp at hb
  subst hb; exact Int.natCast_nonneg _

/-! ## Layout of the uplink MAC PDU (6.1.2) -/

/-- Class of an item in the PDU: 0 subPDU with a MAC SDU, 1 subPDU with a MAC CE,
2 padding BSR. -/
def UlItem.pduClass : UlItem → Nat
  | .dataAnyLogicalChannelExceptUlCcch => 0
  | .paddingBsrCe | .slPaddingBsrCe => 2
  | _ => 1

/-- The order in which the items compete for room (5.4.3.1.3): highest priority first. -/
@[req "REQ-38321-5.4.3.1.3-020"]
def spaceOrder (items : List UlItem) : List UlItem :=
  items.mergeSort fun a b => decide (a.rank ≤ b.rank)

/-- Position in the uplink MAC PDU (6.1.2): the subPDUs with MAC SDUs, then those
with MAC CEs (in the priority order of 5.4.3.1.3, the sort by class is stable),
then the padding BSR. -/
@[req "REQ-38321-5.4.3.2-001"]
def ulPduLayout (items : List UlItem) : List UlItem :=
  (spaceOrder items).mergeSort fun a b => decide (a.pduClass ≤ b.pduClass)

/-- The layout contains exactly the multiplexed items. -/
theorem ulPduLayout_perm (items : List UlItem) : (ulPduLayout items).Perm items :=
  (List.mergeSort_perm _ _).trans (List.mergeSort_perm _ _)

/-- In the layout, subPDUs with SDUs precede those with MAC CEs, which precede
the padding. -/
theorem ulPduLayout_sorted (items : List UlItem) :
    (ulPduLayout items).Pairwise (fun a b => a.pduClass ≤ b.pduClass) := by
  have := List.pairwise_mergeSort (le := fun a b : UlItem => decide (a.pduClass ≤ b.pduClass))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) (spaceOrder items)
  simpa [ulPduLayout] using this

end FiveGLean.TS38321
