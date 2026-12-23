/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Epdcch

/-!
# TS 36.211: MTC physical downlink control channel (clause 6.8B)

The MPDCCH is the EPDCCH with exceptions: repetitions, elements that are counted but lost, a copy in
the control region and frequency hopping over narrowbands.
-/

namespace FiveGLean.TS36211.Mpdcch

open FiveGLean.Spec

/-! ## Formats and repetitions -/

/-- Table 6.8B.1-2: ECCEs in a subframe for one MPDCCH, with `g` EREGs per ECCE. -/
def ecces (g format : Nat) : Option Nat :=
  if format = 4 then none
  else if format = 5 then some (if g = 4 then 24 else 12)
  else if format < 4 then some ((if g = 4 then 2 else 1) * 2 ^ format)
  else none

theorem ecces_eight_is_half : ∀ f < 6, (ecces 4 f) = (ecces 8 f).map (2 * ·) := by decide

/-- The mapping is repeated in each of the `nRep` BL/CE downlink subframes from the first one; the
other subframes are passed over, and carry no MPDCCH. -/
@[req "REQ-36211-6.8B.5-003" "REQ-36211-6.8B.5-019" "REQ-36211-6.8B.5-025"]
def repetitionSubframes (blce : Nat → Bool) (nRep : Nat) (subframes : List Nat) : List Nat :=
  (subframes.filter blce).take nRep

theorem repetitionSubframes_blce (blce : Nat → Bool) (nRep : Nat) (subframes : List Nat) :
    ∀ i ∈ repetitionSubframes blce nRep subframes, blce i = true := fun _ hi =>
  (List.mem_filter.mp (List.mem_of_mem_take hi)).2

/-- The number of ECCEs of the transmission is the one of its first subframe. -/
@[req "REQ-36211-6.8B.5-004"]
def transmissionEcces (perSubframe : Nat → Nat) (subframes : List Nat) : Option Nat :=
  subframes.head?.map perSubframe

/-- With a 2+4 resource-block set, format 5 is mapped over the 6 pairs and the other formats over
the 2 or the 4 pairs, in increasing order of `k` then `l`. -/
@[req "REQ-36211-6.8B.5-005"]
def mappingSubcarriers (format : Nat) (all part : List Nat) : List Nat :=
  if format = 5 then all else part

/-- The port of localized format 5 uses `n' = n_RNTI mod N_ECCE^RB`. -/
def format5PortIndex (perPair rnti : Nat) : Nat := rnti % perPair

/-! ## Elements counted but not used -/

/-- What makes an element of an MPDCCH subframe special, besides the EPDCCH criteria. -/
structure Lost where
  /-- CSI reference signal. -/
  csiRs : Nat × Nat → Bool
  /-- Element of a resource-block pair occupied by the resynchronization signal. -/
  rss : Nat × Nat → Bool
  /-- Element of a resource block with positioning reference signals, muted subframes included. -/
  prs : Nat × Nat → Bool
  /-- Synchronization signal, core part of PBCH, PBCH repetition, or reserved by the PBCH. -/
  syncPbch : Nat × Nat → Bool
  /-- Reserved element of a partially reserved subframe. -/
  reserved : Nat × Nat → Bool

/-- The element takes a symbol that is not transmitted. -/
@[req "REQ-36211-6.8B.5-006" "REQ-36211-6.8B.5-007" "REQ-36211-6.8B.5-008"
  "REQ-36211-6.8B.5-013"]
def lost (x : Lost) (e : Nat × Nat) : Bool :=
  x.csiRs e || x.rss e || x.prs e || x.syncPbch e || x.reserved e

/-- Status of an element. `notAssigned`: not in the EREGs, on a CRS or before the start symbol;
`modeBCrs`: in CE mode B, an MBSFN subframe position of the CRS of subframe 0. -/
@[req "REQ-36211-6.8B.5-012" "REQ-36211-6.8B.5-017"]
def status (notAssigned modeBCrs : Nat × Nat → Bool) (x : Lost) (e : Nat × Nat) :
    Mapper.Status :=
  if notAssigned e || modeBCrs e then .skipped
  else if lost x e then .counted
  else .sent

/-- The mapping of the symbols of one subframe. -/
@[req "REQ-36211-6.8B.5-001"]
def mapping {α : Type} (notAssigned modeBCrs : Nat × Nat → Bool) (x : Lost)
    (elements : List (Nat × Nat)) (y : List α) : List ((Nat × Nat) × α) :=
  Mapper.mapSymbols (status notAssigned modeBCrs x) elements y

/-- Nothing is transmitted on a lost element. -/
theorem mapping_not_lost {α : Type} (na crs : Nat × Nat → Bool) (x : Lost)
    (els : List (Nat × Nat)) (y : List α) :
    ∀ p ∈ mapping na crs x els y, lost x p.1 = false := by
  intro p hp
  have h := Mapper.mapSymbols_sent _ _ _ p hp
  unfold status at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hl
      simpa using hl

/-- Losing elements only removes transmissions: every transmitted symbol is where it would be
without CSI-RS, RSS, PRS, PBCH or reservation. -/
theorem mapping_stable {α : Type} (na crs : Nat × Nat → Bool) (x : Lost)
    (els : List (Nat × Nat)) (y : List α) :
    ∀ p ∈ mapping na crs x els y,
      p ∈ mapping na crs ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false,
        fun _ => false⟩ els y := by
  apply Mapper.mapSymbols_counted_subset
  intro e
  unfold status
  split
  · exact .inl rfl
  · cases h : lost x e
    · exact .inl (by simp [lost])
    · exact .inr ⟨by simp [lost], by simp⟩

/-! ## Assumptions on the overlap with PDSCH -/

/-- `X`, the largest resource-block span of MPDCCH and PDSCH in overlapping subframes, from
`ce-pdsch-maxBandwidth-config` in MHz. -/
def maxSpan (bandwidthMHz : Nat) : Nat := if bandwidthMHz = 5 then 25 else 100

/-- Whether a UE may assume that there is no such MPDCCH transmission: without the two
configurations, one that overlaps the PDSCH in another narrowband; with a maximum bandwidth, one
spanning more than `X` resource blocks with it; with a flexible start, one not inside the tuning
narrowband of the PDSCH. -/
@[req "REQ-36211-6.8B.5-009" "REQ-36211-6.8B.5-010" "REQ-36211-6.8B.5-011"]
def mayAssumeNone (maxBandwidth : Option Nat) (flexibleStart overlaps sameNarrowband : Bool)
    (span : Nat) (insideTuning : Bool) : Bool :=
  (maxBandwidth.isNone && !flexibleStart && overlaps && !sameNarrowband) ||
  (maxBandwidth.any fun bw => overlaps && decide (maxSpan bw < span)) ||
  (flexibleStart && !insideTuning)

/-! ## Copy in the control region -/

/-- With `transmissionInControlChRegion`, the symbols of the second slot at `l < l_start` are also
sent at the same place of the first slot. -/
@[req "REQ-36211-6.8B.5-014"]
def controlCopy {α : Type} (nSymb lStart : Nat) (mapped : List ((Nat × Nat) × α)) :
    List ((Nat × Nat) × α) :=
  mapped.filterMap fun p =>
    if nSymb ≤ p.1.2 ∧ p.1.2 < nSymb + lStart then some ((p.1.1, p.1.2 - nSymb), p.2) else none

/-- In special subframe configurations 9 and 10, the symbol of `(k, l + 4)` of the first slot is
also sent at `(k, l)` when that element has no CRS. -/
@[req "REQ-36211-6.8B.5-015"]
def controlCopySpecial {α : Type} (lStart : Nat) (crs : Nat × Nat → Bool)
    (mapped : List ((Nat × Nat) × α)) : List ((Nat × Nat) × α) :=
  mapped.filterMap fun p =>
    if 4 ≤ p.1.2 ∧ p.1.2 < 4 + lStart ∧ crs (p.1.1, p.1.2 - 4) = false
    then some ((p.1.1, p.1.2 - 4), p.2) else none

theorem controlCopy_in_region {α : Type} (nSymb lStart : Nat) (m : List ((Nat × Nat) × α)) :
    ∀ p ∈ controlCopy nSymb lStart m, p.1.2 < lStart := by
  intro p hp
  simp only [controlCopy, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hp
  obtain ⟨q, _, h, rfl⟩ := hp
  simp only []
  omega

theorem controlCopySpecial_in_region {α : Type} (lStart : Nat) (crs : Nat × Nat → Bool)
    (m : List ((Nat × Nat) × α)) :
    ∀ p ∈ controlCopySpecial lStart crs m, p.1.2 < lStart ∧ crs p.1 = false := by
  intro p hp
  simp only [controlCopySpecial, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hp
  obtain ⟨q, _, h, rfl⟩ := hp
  simp only []
  exact ⟨by omega, h.2.2⟩

/-! ## Frequency hopping and precoding blocks -/

/-- `i_Delta`: 0 for frame structure type 1, `N_NB^ch - 2` for type 2. -/
def iDelta (frameType2 : Bool) (nCh : Nat) : Nat := if frameType2 then nCh - 2 else 0

/-- Index of the block of `nCh` subframes of absolute subframe `i`. -/
def block (nCh iD i : Nat) : Nat := (i + iD) / nCh

/-- Narrowband of an MPDCCH candidate in absolute subframe `i >= i0`, from the narrowband `n0` of
the first subframe of the search space. -/
@[req "REQ-36211-6.8B.5-018"]
def narrowband (nCh iD nHop fHop nNb n0 i0 i : Nat) : Nat :=
  (n0 + (block nCh iD i - block nCh iD i0) % nHop * fHop) % nNb

/-- The narrowband is the same in all subframes of a block. -/
theorem narrowband_block (nCh iD nHop fHop nNb n0 i0 i i' : Nat)
    (h : block nCh iD i = block nCh iD i') :
    narrowband nCh iD nHop fHop nNb n0 i0 i = narrowband nCh iD nHop fHop nNb n0 i0 i' := by
  unfold narrowband
  rw [h]

/-- The first subframe uses the configured narrowband. -/
theorem narrowband_first (nCh iD nHop fHop nNb n0 i0 : Nat) (h : n0 < nNb) :
    narrowband nCh iD nHop fHop nNb n0 i0 i0 = n0 := by
  unfold narrowband
  simp [Nat.mod_eq_of_lt h]

theorem narrowband_lt (nCh iD nHop fHop nNb n0 i0 i : Nat) (h : 0 < nNb) :
    narrowband nCh iD nHop fHop nNb n0 i0 i < nNb := Nat.mod_lt _ h

/-- A UE may assume one precoding matrix per resource block over a block of subframes. -/
@[req "REQ-36211-6.8B.5-020"]
def samePrecoding (nCh iD a b : Nat) : Bool := block nCh iD a == block nCh iD b

/-- From a first subframe `n` with `(n + i_Delta) mod N_NB^ch = 0`, the `N_NB^ch` subframes of
the block share the precoding. -/
theorem samePrecoding_from_start (nCh iD n j : Nat) (h : (n + iD) % nCh = 0) (hj : j < nCh) :
    samePrecoding nCh iD n (n + j) = true := by
  have e : n + j + iD = n + iD + j := by omega
  simp only [samePrecoding, block, beq_iff_eq, e,
    Nat.add_div_of_dvd_right (Nat.dvd_of_mod_eq_zero h), Nat.div_eq_of_lt hj, Nat.add_zero]

/-- When the antenna port of a candidate of aggregation level 2 is changed, the port of level 4 of
the same search space is used. -/
@[req "REQ-36211-6.8B.5-021"]
def candidatePort (changed : Bool) (level : Nat) (port : Nat → Nat) : Nat :=
  if changed && level == 2 then port 4 else port level

/-! ## MPDCCH for paging -/

/-- Index of the first paging narrowband of the set `s_j`: `(N_NB^p + N_ID^cell) mod N_NB^S`. -/
def pagingIndex (nPaging cell nS : Nat) : Nat := (nPaging + cell) % nS

/-- Narrowband of an MPDCCH with P-RNTI in subframe `i`: fixed without hopping, else hopping over
the set of narrowbands `s`. -/
@[req "REQ-36211-6.8B.5-022" "REQ-36211-6.8B.5-023" "REQ-36211-6.8B.5-024"]
def pagingNarrowband (hopping : Bool) (s : List Nat) (nCh iD nHop fHop nPaging cell i0 i : Nat) :
    Option Nat :=
  if hopping then
    s[(nPaging + cell + (block nCh iD i - block nCh iD i0) % nHop * fHop) % s.length]?
  else s[pagingIndex nPaging cell s.length]?

/-- The paging MPDCCH is always on a narrowband of the set. -/
theorem pagingNarrowband_mem (h : Bool) (s : List Nat) (nCh iD nHop fHop nPaging cell i0 i nb : Nat)
    (hp : pagingNarrowband h s nCh iD nHop fHop nPaging cell i0 i = some nb) : nb ∈ s := by
  unfold pagingNarrowband at hp
  split at hp <;> exact List.mem_of_getElem? hp

/-- In the first subframe, with or without hopping, it is the same narrowband. -/
theorem pagingNarrowband_first (s : List Nat) (nCh iD nHop fHop nPaging cell i0 : Nat) :
    pagingNarrowband true s nCh iD nHop fHop nPaging cell i0 i0 =
      pagingNarrowband false s nCh iD nHop fHop nPaging cell i0 i0 := by
  simp [pagingNarrowband, pagingIndex]

/-! ## PDSCH of bandwidth reduced UEs (clause 6.4.1) -/

/-- With frequency hopping the PDSCH of subframe `i` uses the resource blocks of the same
resource indication value in the narrowband of that subframe. -/
@[req "REQ-36211-6.4.1-009"]
def pdschHoppingAllocation (riv nCh iD nHop fHop nNb n0 i0 i : Nat) : Nat × Nat :=
  (narrowband nCh iD nHop fHop nNb n0 i0 i, riv)

/-- With UE-specific reference signals, a UE may assume one precoding matrix per resource block
over a block of `N_NB^ch` subframes. -/
@[req "REQ-36211-6.4.1-011"]
def pdschSamePrecoding (ueRs : Bool) (nCh iD a b : Nat) : Bool := ueRs && samePrecoding nCh iD a b

end FiveGLean.TS36211.Mpdcch
