/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36321.Pdu

/-!
# TS 36.321 clause 5.4.3: logical channel prioritization and assembly

In plain words: when the network grants room for a block, several data flows
compete for it. Each has a priority and a guaranteed rate (the **Prioritized
Bit Rate**), kept as a token bucket `Bj`. First every flow with tokens gets a
share in priority order (step 1), the tokens are taken back (step 2), then what
is left goes strictly by priority (step 3).

Sizes are bytes of MAC SDUs; the model does not split data into RLC SDUs, so a
channel never goes below zero tokens here (the text allows it when a whole SDU
is served). Theorems: `lcp_alloc_le_grant`, `lcp_work_conserving`,
`bucket_le_size`.
-/

namespace FiveGLean.TS36321

open FiveGLean.Spec

structure Lch where
  /-- Priority; a larger value is a lower priority. -/
  priority : Nat
  /-- Prioritized Bit Rate in bytes per TTI; `none` is infinity. -/
  pbr : Option Nat
  /-- `bucketSizeDuration` in TTIs. -/
  bsd : Nat
  bj : Nat
  /-- Bytes available for transmission. -/
  data : Nat
  /-- Not suspended and allowed by the restrictions of the grant. -/
  allowed : Bool
  deriving Repr, DecidableEq

/-- The bucket size `PBR x BSD`; unlimited with an infinite PBR. -/
def Lch.bucketSize (c : Lch) : Option Nat := c.pbr.map (· * c.bsd)

/-- A new channel starts with `Bj = 0`. -/
@[req "REQ-36321-5.4.3.1-001" "REQ-36321-5.4.3.1-002"]
def Lch.establish (priority : Nat) (pbr : Option Nat) (bsd : Nat) : Lch :=
  { priority := priority, pbr := pbr, bsd := bsd, bj := 0, data := 0, allowed := true }

/-- Each TTI adds `PBR x TTI` to `Bj`, capped at the bucket size. -/
@[req "REQ-36321-5.4.3.1-002" "REQ-36321-5.4.3.1-003"]
def Lch.tick (c : Lch) : Lch :=
  match c.pbr with
  | some r => { c with bj := min (c.bj + r) (r * c.bsd) }
  | none => c

/-- `Bj` never exceeds the bucket size. -/
theorem bucket_le_size (c : Lch) (s : Nat) (h : c.tick.bucketSize = some s) : c.tick.bj ≤ s := by
  unfold Lch.tick Lch.bucketSize at h
  unfold Lch.tick
  cases hp : c.pbr with
  | none => simp [hp] at h
  | some r =>
    simp only [hp, Option.map_some, Option.some.injEq] at h ⊢
    omega

/-- Give each channel in turn what it takes out of the grant. -/
def serve (cap : Lch → Nat) (grant : Nat) : List Lch → List Nat × Nat
  | [] => ([], grant)
  | c :: cs =>
    let a := min grant (cap c)
    let r := serve cap (grant - a) cs
    (a :: r.1, r.2)

theorem serve_sum (cap : Lch → Nat) (g : Nat) (l : List Lch) :
    (serve cap g l).1.sum + (serve cap g l).2 = g := by
  induction l generalizing g with
  | nil => simp [serve]
  | cons c cs ih =>
    have := ih (g - min g (cap c))
    simp only [serve, List.sum_cons]
    omega

theorem serve_length (cap : Lch → Nat) (g : Nat) (l : List Lch) :
    (serve cap g l).1.length = l.length := by
  induction l generalizing g with
  | nil => rfl
  | cons c cs ih => simp [serve, ih]

/-- With grant left over, every channel got all it wanted. -/
theorem serve_all (cap : Lch → Nat) (g : Nat) (l : List Lch) (h : 0 < (serve cap g l).2) :
    (serve cap g l).1 = l.map cap := by
  induction l generalizing g with
  | nil => rfl
  | cons c cs ih =>
    simp only [serve] at h ⊢
    have h2 := serve_sum cap (g - min g (cap c)) cs
    have h3 : min g (cap c) = cap c := by omega
    rw [ih _ h, List.map_cons, h3]

/-- No channel gets more than it wants. -/
theorem serve_le (cap : Lch → Nat) (g : Nat) (l : List Lch) :
    ∀ x ∈ List.zip (serve cap g l).1 l, x.1 ≤ cap x.2 := by
  induction l generalizing g with
  | nil => simp [serve]
  | cons c cs ih =>
    intro x hx
    simp only [serve, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.min_le_right _ _
    · exact ih _ x hx

/-- Step 1: the channels with tokens, up to their tokens (all the data with an
infinite PBR). -/
@[req "REQ-36321-5.4.3.1-007" "REQ-36321-5.4.3.1-008" "REQ-36321-5.4.3.1-009"]
def step1Cap (c : Lch) : Nat :=
  if !c.allowed then 0
  else match c.pbr with
    | none => c.data
    | some _ => min c.data c.bj

/-- The channels after step 1: its bytes leave the data and, by step 2, `Bj`. -/
@[req "REQ-36321-5.4.3.1-010"]
def afterStep1 (grant : Nat) (chans : List Lch) : List Lch :=
  ((serve step1Cap grant chans).1.zip chans).map (fun x =>
    { x.2 with bj := x.2.bj - x.1, data := if x.2.allowed then x.2.data - x.1 else 0 })

/-- Step 3: what is left goes to the channels in strict priority order. -/
@[req "REQ-36321-5.4.3.1-041"]
def step3 (grant : Nat) (chans : List Lch) : List Nat × Nat :=
  serve (·.data) (serve step1Cap grant chans).2 (afterStep1 grant chans)

/-- Steps 1 to 3 on channels given in decreasing priority order: the bytes of
each channel with its new `Bj`, and the leftover grant. -/
@[req "REQ-36321-5.4.3.1-006" "REQ-36321-5.4.3.1-007" "REQ-36321-5.4.3.1-015"]
def lcp (grant : Nat) (chans : List Lch) : List (Nat × Lch) × Nat :=
  (((serve step1Cap grant chans).1.zip (step3 grant chans).1 |>.map (fun y => y.1 + y.2)).zip
      (((serve step1Cap grant chans).1.zip chans).map (fun x => { x.2 with bj := x.2.bj - x.1 })),
    (step3 grant chans).2)

def lcpBytes (grant : Nat) (chans : List Lch) : Nat := (lcp grant chans).1.foldr (·.1 + ·) 0

/-- Data the grant could carry. -/
def allowedData (chans : List Lch) : Nat := (chans.map (fun c => if c.allowed then c.data else 0)).sum

theorem sum_zip_add (a b : List Nat) (h : a.length = b.length) :
    ((a.zip b).map (fun y => y.1 + y.2)).sum = a.sum + b.sum := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih b (by simpa using h)]
      omega

theorem foldr_fst_sum (l : List (Nat × Lch)) : l.foldr (·.1 + ·) 0 = (l.map (·.1)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem map_fst_zip_sum (a : List Nat) (b : List Lch) (h : a.length = b.length) :
    ((a.zip b).map (·.1)).sum = a.sum := by
  rw [List.map_fst_zip (by omega)]

theorem afterStep1_length (g : Nat) (l : List Lch) : (afterStep1 g l).length = l.length := by
  simp [afterStep1, serve_length]

theorem step3_length (g : Nat) (l : List Lch) : (step3 g l).1.length = l.length := by
  rw [step3, serve_length, afterStep1_length]

theorem lcpBytes_split (g : Nat) (l : List Lch) :
    lcpBytes g l = (serve step1Cap g l).1.sum + (step3 g l).1.sum := by
  have h1 := serve_length step1Cap g l
  have h3 := step3_length g l
  unfold lcpBytes lcp
  rw [foldr_fst_sum, map_fst_zip_sum _ _ (by
    simp [h1, h3]), sum_zip_add _ _ (by rw [h1, h3])]

/-- The bytes of the PDU and the leftover make up the grant. -/
theorem lcpBytes_eq (g : Nat) (l : List Lch) :
    lcpBytes g l + (lcp g l).2 = g := by
  have s1 := serve_sum step1Cap g l
  have s3 : (step3 g l).1.sum + (step3 g l).2 = (serve step1Cap g l).2 := serve_sum _ _ _
  have e : (lcp g l).2 = (step3 g l).2 := rfl
  rw [lcpBytes_split, e]
  omega

/-- The PDU never exceeds the grant. -/
theorem lcp_alloc_le_grant (g : Nat) (l : List Lch) : lcpBytes g l ≤ g := by
  have := lcpBytes_eq g l
  omega

/-- Step 1 plus all the data still left is all the allowed data. -/
theorem step1_plus_rest (a : List Nat) (l : List Lch) (hl : a.length = l.length)
    (hle : ∀ y ∈ a.zip l, y.1 ≤ step1Cap y.2) :
    a.sum + ((a.zip l).map (fun x => if x.2.allowed then x.2.data - x.1 else 0)).sum
      = allowedData l := by
  unfold allowedData
  induction l generalizing a with
  | nil =>
    cases a with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons c cs ih =>
    cases a with
    | nil => simp at hl
    | cons x a =>
      have hx : x ≤ step1Cap c := hle (x, c) List.mem_cons_self
      have htl : ∀ y ∈ a.zip cs, y.1 ≤ step1Cap y.2 := fun y hy =>
        hle y (List.mem_cons_of_mem _ hy)
      have hxd : x + (if c.allowed then c.data - x else 0) = if c.allowed then c.data else 0 := by
        unfold step1Cap at hx
        cases ha : c.allowed
        · simp [ha] at hx
          simp [hx]
        · cases hp : c.pbr <;> simp [ha, hp] at hx ⊢ <;> omega
      have := ih a (by simpa using hl) htl
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      omega

/-- With grant left over, each allowed channel has sent all its data. -/
theorem lcp_sum_of_leftover (g : Nat) (l : List Lch) (h : 0 < (lcp g l).2) :
    lcpBytes g l = allowedData l := by
  have h3 : (step3 g l).1 = (afterStep1 g l).map (·.data) := serve_all _ _ _ h
  have e : (afterStep1 g l).map (·.data) = ((serve step1Cap g l).1.zip l).map
      (fun x => if x.2.allowed then x.2.data - x.1 else 0) := by
    simp [afterStep1, Function.comp_def]
  rw [lcpBytes_split, h3, e]
  exact step1_plus_rest _ _ (serve_length _ _ _) (serve_le _ _ _)

/-- The procedure fills the grant unless the allowed data runs out. -/
@[req "REQ-36321-5.4.3.1-015"]
theorem lcp_work_conserving (g : Nat) (l : List Lch) (h : 0 < (lcp g l).2) :
    lcpBytes g l = allowedData l ∧ allowedData l < g := by
  refine ⟨lcp_sum_of_leftover g l h, ?_⟩
  have := lcpBytes_eq g l
  rw [lcp_sum_of_leftover g l h] at this
  omega

/-! ## Restrictions on logical channels -/

structure LchFacts where
  suspended : Bool
  /-- Frame structure type 3 and `laa-UL-Allowed` not configured. -/
  laaForbidden : Bool
  /-- Cell restricted by `lch-CellRestriction` while CA duplication is active. -/
  cellRestricted : Bool
  /-- `allowedHARQ-mode` does not match the HARQ process mode. -/
  harqModeMismatch : Bool
  /-- TTI length of the grant not allowed. -/
  ttiForbidden : Bool
  /-- DAPS: a non-DAPS bearer at the target before contention resolution, or at
  the source. -/
  dapsForbidden : Bool

@[req "REQ-36321-5.4.3.1-017" "REQ-36321-5.4.3.1-018"
  "REQ-36321-5.4.3.1-019" "REQ-36321-5.4.3.1-021"]
def lchAllowed (f : LchFacts) : Bool :=
  !f.suspended && !f.laaForbidden && !f.cellRestricted && !f.harqModeMismatch &&
    !f.ttiForbidden && !f.dapsForbidden

@[req "REQ-36321-5.4.3.1-004" "REQ-36321-5.4.3.1-005"]
theorem lchAllowed_daps (f : LchFacts) (h : f.dapsForbidden = true) : lchAllowed f = false := by
  simp [lchAllowed, h]

/-! ## Priority of control elements and data -/

inductive UlItem where
  | crntiOrCcch
  | dpr
  | spsConfirmation
  | aulConfirmation
  | taReport
  | gnssValidity
  | bsr
  | phr
  | slBsr
  | dcqrAsRai
  | data
  | dcqrAsRaiMsg3
  | bitRateQuery
  | paddingBsr
  | paddingSlBsr
  deriving DecidableEq, Repr

/-- Rank in the decreasing priority order of 5.4.3.1; 0 is the highest. -/
@[req "REQ-36321-5.4.3.1-023" "REQ-36321-5.4.3.1-024"
  "REQ-36321-5.4.3.1-030" "REQ-36321-5.4.3.1-034"]
def UlItem.rank : UlItem → Nat
  | .crntiOrCcch => 0
  | .dpr => 1
  | .spsConfirmation => 2
  | .aulConfirmation => 3
  | .taReport => 4
  | .gnssValidity => 5
  | .bsr => 6
  | .phr => 7
  | .slBsr => 8
  | .dcqrAsRai => 9
  | .data => 10
  | .dcqrAsRaiMsg3 => 11
  | .bitRateQuery => 12
  | .paddingBsr => 13
  | .paddingSlBsr => 14

theorem UlItem.rank_inj (a b : UlItem) (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [UlItem.rank] at h)

@[req "REQ-36321-5.4.3.1-025" "REQ-36321-5.4.3.1-028"
  "REQ-36321-5.4.3.1-031" "REQ-36321-5.4.3.1-037"]
theorem UlItem.order :
    [UlItem.crntiOrCcch, .dpr, .spsConfirmation, .aulConfirmation, .taReport, .gnssValidity, .bsr,
      .phr, .slBsr, .dcqrAsRai, .data, .dcqrAsRaiMsg3, .bitRateQuery, .paddingBsr,
      .paddingSlBsr].map UlItem.rank = List.range 15 := by decide

/-- Triggered AS RAI only outranks data when including it does not segment an
RLC SDU. -/
@[req "REQ-36321-5.4.3.1-039" "REQ-36321-5.4.3.1-040"]
def asRaiRank (segmentationNeeded : Bool) : Nat :=
  if segmentationNeeded then UlItem.dcqrAsRaiMsg3.rank else UlItem.dcqrAsRai.rank

theorem asRaiRank_vs_data (s : Bool) : (asRaiRank s < UlItem.data.rank) ↔ s = false := by
  cases s <;> simp [asRaiRank, UlItem.rank]

/-! ## Skipping a transmission -/

inductive GrantOrigin where
  | dynamicCRnti
  | spsConfigured
  | aulConfigured
  | preconfigured
  | other
  deriving DecidableEq, Repr

/-- No MAC PDU is generated for a grant if it would only hold a padding or
periodic BSR with no SDU, no aperiodic CSI is requested, and the grant may be
skipped. -/
@[req "REQ-36321-5.4.3.1-022"]
def skipTransmission (onlyPaddingOrPeriodicBsr aperiodicCsi : Bool) (skipDynamic skipSps : Bool) :
    GrantOrigin → Bool
  | .dynamicCRnti => onlyPaddingOrPeriodicBsr && !aperiodicCsi && skipDynamic
  | .spsConfigured => onlyPaddingOrPeriodicBsr && !aperiodicCsi && skipSps
  | .aulConfigured => onlyPaddingOrPeriodicBsr && !aperiodicCsi
  | .preconfigured => onlyPaddingOrPeriodicBsr && !aperiodicCsi
  | .other => false

theorem skipTransmission_csi (p d s : Bool) (o : GrantOrigin) :
    skipTransmission p true d s o = false := by
  cases o <;> simp [skipTransmission]

/-- A grant of at least 4 bytes with data is not filled with padding BSR and
padding alone, unless it is below 7 bytes and an AMD PDU segment is needed. -/
@[req "REQ-36321-5.4.3.1-016"]
def paddingOnlyAllowed (grant : Nat) (hasData amdSegmentNeeded : Bool) : Bool :=
  !(decide (4 ≤ grant) && hasData && !(decide (grant < 7) && amdSegmentNeeded))

/-! ## Fairness, segmentation and multiplexing (5.4.3) -/

/-- Share of channel `i` of `n` channels of equal priority. -/
@[req "REQ-36321-5.4.3.1-011" "REQ-36321-5.14.1.3.1-010"]
def equalShare (grant n i : Nat) : Nat := grant / n + if i < grant % n then 1 else 0

theorem equalShare_balanced (g n i j : Nat) : equalShare g n i ≤ equalShare g n j + 1 := by
  unfold equalShare
  split <;> split <;> omega

/-- Bytes of an SDU put into the remaining room: all of it if it fits, otherwise
the largest segment. -/
@[req "REQ-36321-5.4.3.1-012" "REQ-36321-5.4.3.1-013" "REQ-36321-5.4.3.1-014"]
def segmentSize (sdu room : Nat) : Nat := min sdu room

theorem segmentSize_whole (s r : Nat) (h : s ≤ r) : segmentSize s r = s := by
  unfold segmentSize; omega

theorem segmentSize_fills (s r : Nat) (h : r < s) : segmentSize s r = r := by
  unfold segmentSize; omega

/-- With `edt-SmallTBS-Enabled`, the smallest allowed transport block that holds
the data. -/
@[req "REQ-36321-5.4.3.1-020"]
def edtTbSize (sizes : List Nat) (data : Nat) : Option Nat :=
  (sizes.filter (fun s => decide (data ≤ s))).min?

theorem edtTbSize_holds (l : List Nat) (d s : Nat) (h : edtTbSize l d = some s) :
    d ≤ s ∧ s ∈ l := by
  have := List.min?_mem h
  simp at this
  exact ⟨this.2, this.1⟩

@[req "REQ-36321-5.4.3.1-026" "REQ-36321-5.4.3.1-027"
  "REQ-36321-5.4.3.1-029" "REQ-36321-5.4.3.1-032"]
theorem UlItem.rank_confirmations :
    UlItem.spsConfirmation.rank < UlItem.aulConfirmation.rank ∧
      UlItem.aulConfirmation.rank < UlItem.taReport.rank ∧
      UlItem.gnssValidity.rank < UlItem.bsr.rank ∧ UlItem.phr.rank < UlItem.slBsr.rank := by decide

@[req "REQ-36321-5.4.3.1-033" "REQ-36321-5.4.3.1-035"
  "REQ-36321-5.4.3.1-036" "REQ-36321-5.4.3.1-038"]
theorem UlItem.rank_late :
    UlItem.dcqrAsRai.rank < UlItem.data.rank ∧ UlItem.data.rank < UlItem.dcqrAsRaiMsg3.rank ∧
      UlItem.dcqrAsRaiMsg3.rank < UlItem.bitRateQuery.rank ∧
      UlItem.paddingBsr.rank < UlItem.paddingSlBsr.rank := by decide

/-- The PDU holds the control elements and SDUs in the order of 6.1.2: it is
read back unchanged. -/
@[req "REQ-36321-5.4.3.2-001"]
theorem ulMultiplex_roundTrip (l : List SubPdu) (h : PduWf .ul l) :
    decodePdu .ul (encodePdu .ul l) = some l :=
  decodePdu_encodePdu .ul l h

end FiveGLean.TS36321
