/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.NbDownlink

/-!
# TS 36.213: narrowband control, wake-up signals and GNSS gaps

The NPDCCH procedures (clause 16.6), the assumptions and wake-up signal of NB-IoT (16.7 to
16.9), the GNSS measurement gaps of NB-IoT and BL/CE UEs (16.10 and 18) and the wake-up signal
of BL/CE UEs (17).
-/

namespace FiveGLean.TS36213.Nb

/-! ### NPDCCH search spaces (clause 16.6) -/

/-- Monitoring means trying to decode each candidate with all the monitored DCI formats. -/
@[req "REQ-36213-16.6-001"]
def npdcchAttempts {α β : Type} (candidates : List α) (formats : List β) : List (α × β) :=
  candidates.flatMap fun c => formats.map fun f => (c, f)

theorem mem_npdcchAttempts {α β : Type} (cands : List α) (formats : List β) (c : α) (f : β)
    (hc : c ∈ cands) (hf : f ∈ formats) : (c, f) ∈ npdcchAttempts cands formats :=
  List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

/-- The search spaces a UE monitors, one or more of these. -/
@[req "REQ-36213-16.6-002"]
def npdcchSearchSpaces : List NbSearchSpace := [.type1, .type1A, .type2, .type2A, .ueSpecific]

theorem npdcchSearchSpaces_complete (s : NbSearchSpace) : s ∈ npdcchSearchSpaces := by
  cases s <;> decide

/-- The Type1 common search space or NWUS need not be monitored when their subframes include
one in which the UE started a preconfigured uplink resource transmission. -/
@[req "REQ-36213-16.6-003"]
def mayskipType1 (subframes purSubframes : List Nat) : Bool :=
  subframes.any fun s => purSubframes.contains s

/-- The NB-IoT carrier of the UE-specific search space: the one configured by higher layers
(`carrierConfig` for PUR-RNTI), else the one on which NPSS, NSSS and NPBCH were detected. -/
@[req "REQ-36213-16.6-004" "REQ-36213-16.6-005"]
def ussCarrier (configured : Option Nat) (anchor : Nat) : Nat := configured.getD anchor

@[req "REQ-36213-16.6-006"]
theorem ussCarrier_configured (c anchor : Nat) : ussCarrier (some c) anchor = c := rfl

/-- After a preconfigured uplink resource transmission ending in subframe `n`, the search space
window starts in subframe `n + 4 + K_mac` and lasts `pur-ResponseWindowTimer`. -/
@[req "REQ-36213-16.6-007"]
def inPurWindow (n kMac duration sf : Nat) : Bool :=
  decide (n + 4 + kMac ≤ sf ∧ sf < n + 4 + kMac + duration)

/-- Table 16.6-1: the repetition levels of the UE-specific search space for `R_max`, indexed by
the DCI subframe repetition number. -/
def ussRepetitions (rMax : Nat) : List Nat :=
  if rMax ≤ 1 then [1]
  else if rMax = 2 then [1, 2]
  else if rMax = 4 then [1, 2, 4]
  else [rMax / 8, rMax / 4, rMax / 2, rMax]

/-- Table 16.6-1: the NCCE sets of the candidates at aggregation level `l` and repetition
`r`. -/
def ussCandidates (rMax r l : Nat) : List (List Nat) :=
  if l = 1 then (if r = 1 ∧ rMax ≤ 2 then [[0], [1]] else []) else [[0, 1]]

/-- Table 16.6-2: the repetition levels of the Type1 and Type1A common search spaces. -/
def type1Repetitions : Nat → List Nat
  | 1 => [1]
  | 2 => [1, 2]
  | 4 => [1, 2, 4]
  | 8 => [1, 2, 4, 8]
  | 16 => [1, 2, 4, 8, 16]
  | 32 => [1, 2, 4, 8, 16, 32]
  | 64 => [1, 2, 4, 8, 16, 32, 64]
  | 128 => [1, 2, 4, 8, 16, 32, 64, 128]
  | 256 => [1, 4, 8, 16, 32, 64, 128, 256]
  | 512 => [1, 4, 16, 32, 64, 128, 256, 512]
  | 1024 => [1, 8, 32, 64, 128, 256, 512, 1024]
  | 2048 => [1, 8, 64, 128, 256, 512, 1024, 2048]
  | _ => []

def rMaxValues : List Nat := (List.range 12).map (2 ^ ·)

/-- The DCI repetition number identifies the repetition level: each row increases strictly to
`R_max` and has at most eight values (three bits), and at most four in the UE-specific space
(two bits). -/
theorem repetitions_wellFormed :
    ∀ r ∈ rMaxValues, (type1Repetitions r).Pairwise (· < ·) ∧
      (type1Repetitions r).getLast? = some r ∧ (type1Repetitions r).length ≤ 8 ∧
      (ussRepetitions r).Pairwise (· < ·) ∧ (ussRepetitions r).getLast? = some r ∧
      (ussRepetitions r).length ≤ 4 := by
  decide +kernel

/-- A search space starts in subframe `sf` (`10 n_f + ⌊n_s / 2⌋`) when
`sf mod T = ⌊α_offset T⌋`, with `T = R_max · G` and `α_offset = a / 8`. -/
def searchSpaceStarts (t a sf : Nat) : Bool := sf % t == a * t / 8

/-- Consecutive occasions are `T` subframes apart: the next start after one is `T` later, with
none in between. -/
theorem searchSpaceStarts_period (t a sf sf' : Nat) (h : searchSpaceStarts t a sf = true)
    (h1 : sf < sf') (h2 : sf' < sf + t) :
    searchSpaceStarts t a sf' = false ∧ searchSpaceStarts t a (sf + t) = true := by
  simp only [searchSpaceStarts, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at h ⊢
  refine ⟨?_, by rw [Nat.add_mod_right]; exact h⟩
  intro h'
  have hm : sf % t = sf' % t := h.trans h'.symm
  have := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- A NPDCCH whose control information is not consistent is discarded. -/
@[req "REQ-36213-16.6.2-001"]
def keptNpdcch {α : Type} (consistent : α → Bool) (decoded : List α) : List α :=
  decoded.filter consistent

/-! ### Semi-persistent scheduling (clause 16.6.3) -/

/-- The fields of a DCI format N0 that validation looks at. -/
structure SpsN0 where
  /-- The CRC is scrambled with the Semi-Persistent Scheduling C-RNTI. -/
  crcSpsCRnti : Bool
  ndi : Bool
  harqProcess : Nat
  rv : Nat
  mcs : Nat
  resourceAssignment : Nat
  repetition : Nat
  subcarrierIndicationAllOnes : Bool
deriving DecidableEq, Repr

/-- Table 16.6.3-1: activation fields. -/
def isSpsActivation (d : SpsN0) : Bool :=
  d.harqProcess == 0 && d.rv == 0 && d.mcs == 0 && d.resourceAssignment == 0

/-- Table 16.6.3-2: release fields. -/
def isSpsRelease (d : SpsN0) : Bool :=
  d.harqProcess == 0 && d.rv == 0 && d.repetition == 0 && d.mcs == 15 &&
    d.subcarrierIndicationAllOnes

/-- No DCI is both an activation and a release. -/
theorem sps_activation_release_disjoint (d : SpsN0) (h : isSpsActivation d = true) :
    isSpsRelease d = false := by
  simp only [isSpsActivation, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, hm⟩, _⟩ := h
  simp [isSpsRelease, hm]

inductive SpsResult
  | activation
  | release
  /-- Treated as received with a non-matching CRC. -/
  | discard
deriving DecidableEq, Repr

/-- Validation: CRC with the SPS C-RNTI and new data indicator 0, then the fields of one of the
tables; anything else is discarded as a CRC mismatch. -/
@[req "REQ-36213-16.6.3-001" "REQ-36213-16.6.3-004" "REQ-36213-16.6.3-005"]
def validateSps (d : SpsN0) : SpsResult :=
  if !(d.crcSpsCRnti && !d.ndi) then .discard
  else if isSpsActivation d then .activation
  else if isSpsRelease d then .release
  else .discard

@[req "REQ-36213-16.6.3-002" "REQ-36213-16.6.3-003"]
theorem validateSps_conditions (d : SpsN0) (h : validateSps d ≠ .discard) :
    d.crcSpsCRnti = true ∧ d.ndi = false := by
  unfold validateSps at h
  split at h
  · exact absurd rfl h
  · rename_i hc
    simpa using hc

/-! ### Preconfigured uplink resource ACK (clause 16.6.4) -/

/-- A DCI format N0 for PUR-RNTI in the search space window whose MCS field is 14 gives the PUR
ACK/fallback indication and the repetition adjustment to higher layers. -/
@[req "REQ-36213-16.6.4-001"]
def purAck? (n kMac duration sf mcsField repetitionAdjustment : Nat) : Option Nat :=
  if inPurWindow n kMac duration sf && mcsField == 14 then some repetitionAdjustment else none

theorem purAck?_in_window (n kMac duration sf mcs adj v : Nat)
    (h : purAck? n kMac duration sf mcs adj = some v) : n + 4 + kMac ≤ sf ∧ mcs = 14 := by
  unfold purAck? at h
  split at h
  · rename_i hc
    simp only [inPurWindow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact ⟨hc.1.1, hc.2⟩
  · cases h

/-! ### Assumptions, CRS sequence and wake-up signals (clauses 16.7 to 16.9 and 17) -/

/-- Ports 2000 and 2001 are quasi co-located for all large scale properties. -/
@[req "REQ-36213-16.7-001"]
def nrsQcl : List QclParam :=
  [.delaySpread, .dopplerSpread, .dopplerShift, .averageGain, .averageDelay]

/-- Table 16.8-1: the E-UTRA PRB index `n'_PRB` and raster offset (in units of 100 Hz) of
`eutra-CRS-SequenceInfo`; indices 0 to 13 are for an odd number of E-UTRA resource blocks, 14
to 31 for an even one. -/
def crsInfo? (i : Nat) : Option (Int × Int) :=
  if i < 7 then some (-35 + 5 * i, -75)
  else if i < 14 then some (5 * ((i : Int) - 6), 75)
  else if i < 23 then some (-46 + 5 * ((i : Int) - 14), 25)
  else if i < 32 then some (5 * ((i : Int) - 22), -25)
  else none

/-- With `inband-SamePCI` the CRS sequence and raster offset may be derived from the value. -/
@[req "REQ-36213-16.8-001"]
def deriveCrs? (mode : OperationMode) (info : Nat) : Option (Int × Int) :=
  if mode = .inbandSamePci then crsInfo? info else none

/-- The 32 values name different PRB and offset pairs. -/
theorem crsInfo?_injective :
    ∀ i < 32, ∀ j < 32, crsInfo? i = crsInfo? j → i = j := by
  decide +kernel

/-- One wake-up signal sequence at most on a resource at a given time, for NB-IoT (NWUS) and
BL/CE (MWUS) UEs. `sent` lists `(resource, time, sequence)`. -/
@[req "REQ-36213-16.9-001" "REQ-36213-17-001"]
def oneWusSequence (sent : List (Nat × Nat × Nat)) : Prop :=
  ∀ a ∈ sent, ∀ b ∈ sent, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2

/-- The wake-up signal is on the carrier (NB-IoT) or narrowband (BL/CE) of the paging occasion
it announces. -/
@[req "REQ-36213-16.9-002" "REQ-36213-17-002"]
def wusWithPaging (wusLocation pagingLocation : Nat) : Prop := wusLocation = pagingLocation

/-- Table 16.9-1: the possible actual NWUS durations for a maximum duration `2 ^ k`. -/
def nwusDurations (k : Nat) : List Nat := (List.range (k + 1)).map (2 ^ ·)

theorem nwusDurations_le (k : Nat) : ∀ d ∈ nwusDurations k, d ≤ 2 ^ k := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  rw [List.mem_range] at hi
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### GNSS measurement gaps (clauses 16.10 and 18) -/

/-- The first subframe of the gap after a GNSS Measurement Command MAC CE received in an
(N)PDSCH ending in subframe `n`. Without HARQ-ACK feedback it is `n + delay`; with feedback it
is `k + 2`, `k` being the first downlink subframe after the HARQ-ACK transmission. -/
def gnssGapStart (delay : Nat) (feedback : Bool) (n k : Nat) : Nat :=
  if feedback then k + 2 else n + delay

/-- NB-IoT: 13 subframes without feedback. -/
@[req "REQ-36213-16.10-001" "REQ-36213-16.10-002" "REQ-36213-16.10-003"]
def nbGnssGapStart (feedback : Bool) (n k : Nat) : Nat := gnssGapStart 13 feedback n k

/-- BL/CE: 6 subframes without feedback. -/
@[req "REQ-36213-18-001" "REQ-36213-18-002" "REQ-36213-18-003"]
def blCeGnssGapStart (feedback : Bool) (n k : Nat) : Nat := gnssGapStart 6 feedback n k

/-- With feedback the gap starts after the HARQ-ACK transmission. -/
theorem gnssGapStart_after_feedback (delay n k ackEnd : Nat) (h : ackEnd < k) :
    ackEnd + 2 < gnssGapStart delay true n k := by
  simp only [gnssGapStart, ite_true]; omega

end FiveGLean.TS36213.Nb
