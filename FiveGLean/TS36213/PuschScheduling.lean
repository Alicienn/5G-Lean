/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PuschTiming

/-!
# TS 36.213 clause 8.0: how PUSCH is scheduled

The DCI format, search space and PUSCH transmission scheme combinations of Tables 8-3 to 8-10,
BL/CE scheduling with repetitions, DCI format 0C, and scheduled and autonomous uplink on LAA
serving cells.
-/

namespace FiveGLean.TS36213.Ul

/-! ### DCI combinations (Tables 8-3 to 8-10) -/

/-- The RNTI the CRC of a control channel is scrambled with. -/
inductive Rnti where
  | cRnti
  | spsCRnti
  | temporaryCRnti
  | aulCRnti
  | purRnti
  | tpcPucch
  | tpcPusch
  | srsTpc
deriving DecidableEq, Repr

/-- The downlink control channel. -/
inductive ControlChannel where
  | pdcch
  | epdcch
  | mpdcch
  | spdcch
deriving DecidableEq, Repr

/-- The search spaces a combination is monitored in. -/
inductive SearchSpace where
  | commonAndUeSpecific
  | ueSpecific
  | common
  | type0CommonAndUeSpecific
deriving DecidableEq, Repr

/-- The PUSCH transmission scheme. -/
inductive PuschScheme where
  | port10
  | closedLoop
deriving DecidableEq, Repr

/-- One row of a combination table. -/
structure DciRow where
  mode : Nat
  format : String
  space : SearchSpace
  scheme : PuschScheme
deriving DecidableEq, Repr

open SearchSpace PuschScheme in
/-- Tables 8-3, 8-3A, 8-3B and 8-3C: C-RNTI. -/
def cRntiRows : ControlChannel → List DciRow
  | .pdcch =>
    [⟨1, "0", commonAndUeSpecific, port10⟩, ⟨1, "0A", ueSpecific, port10⟩,
      ⟨1, "0B", ueSpecific, port10⟩, ⟨1, "0C", ueSpecific, port10⟩,
      ⟨1, "7-0A", ueSpecific, port10⟩, ⟨2, "0", commonAndUeSpecific, port10⟩,
      ⟨2, "0A", ueSpecific, port10⟩, ⟨2, "0B", ueSpecific, port10⟩,
      ⟨2, "0C", ueSpecific, port10⟩, ⟨2, "4", ueSpecific, closedLoop⟩,
      ⟨2, "4A", ueSpecific, closedLoop⟩, ⟨2, "4B", ueSpecific, closedLoop⟩,
      ⟨2, "7-0B", ueSpecific, closedLoop⟩]
  | .epdcch =>
    [⟨1, "0", ueSpecific, port10⟩, ⟨1, "0A", ueSpecific, port10⟩,
      ⟨1, "0B", ueSpecific, port10⟩, ⟨1, "0C", ueSpecific, port10⟩,
      ⟨2, "0", ueSpecific, port10⟩, ⟨2, "0A", ueSpecific, port10⟩,
      ⟨2, "0B", ueSpecific, port10⟩, ⟨2, "0C", ueSpecific, port10⟩,
      ⟨2, "4", ueSpecific, closedLoop⟩, ⟨2, "4A", ueSpecific, closedLoop⟩,
      ⟨2, "4B", ueSpecific, closedLoop⟩]
  | .mpdcch =>
    [⟨1, "6-0A", type0CommonAndUeSpecific, port10⟩, ⟨1, "6-0B", ueSpecific, port10⟩]
  | .spdcch => [⟨1, "7-0A", ueSpecific, port10⟩, ⟨2, "7-0B", ueSpecific, closedLoop⟩]

open SearchSpace PuschScheme in
/-- Tables 8-5, 8-5A, 8-5B and 8-5C: SPS C-RNTI and UL-SPS-V-RNTI. -/
def spsRows : ControlChannel → List DciRow
  | .pdcch =>
    [⟨1, "0", commonAndUeSpecific, port10⟩, ⟨1, "7-0A", ueSpecific, port10⟩,
      ⟨2, "0", commonAndUeSpecific, port10⟩, ⟨2, "7-0B", ueSpecific, port10⟩]
  | .epdcch => [⟨1, "0", ueSpecific, port10⟩, ⟨2, "0", ueSpecific, port10⟩]
  | .mpdcch => [⟨1, "6-0A", type0CommonAndUeSpecific, port10⟩]
  | .spdcch => [⟨1, "7-0A", ueSpecific, port10⟩, ⟨2, "7-0B", ueSpecific, port10⟩]

/-- Every PDCCH and EPDCCH C-RNTI format of transmission mode 1 is also one of mode 2, with the
same search space and scheme. -/
theorem cRntiRows_mode1_in_mode2 (ch : ControlChannel) (h : ch = .pdcch ∨ ch = .epdcch) :
    ∀ r ∈ cRntiRows ch, r.mode = 1 → r.format ≠ "7-0A" →
      { r with mode := 2 } ∈ cRntiRows ch := by
  rcases h with h | h <;> subst h <;> decide

/-- Closed-loop spatial multiplexing only comes with formats of mode 2 in the UE specific
search space. -/
theorem cRntiRows_closedLoop (ch : ControlChannel) :
    ∀ r ∈ cRntiRows ch, r.scheme = .closedLoop → r.mode = 2 ∧ r.space = .ueSpecific := by
  cases ch <;> decide

/-- The C-RNTI combinations a UE decodes. -/
@[req "REQ-36213-8.0-079" "REQ-36213-8.0-080" "REQ-36213-8.0-081" "REQ-36213-8.0-089"]
def cRntiAllowed (ch : ControlChannel) (mode : Nat) (format : String) : Bool :=
  (cRntiRows ch).any fun r => r.mode == mode && r.format == format

/-- The SPS combinations a UE decodes. -/
@[req "REQ-36213-8.0-094" "REQ-36213-8.0-095" "REQ-36213-8.0-096" "REQ-36213-8.0-097"]
def spsAllowed (ch : ControlChannel) (mode : Nat) (format : String) : Bool :=
  (spsRows ch).any fun r => r.mode == mode && r.format == format

/-- DCI formats decoded with the other RNTIs: PDCCH order (Tables 8-4 to 8-4B), temporary
C-RNTI (8-6, 8-6A), the TPC RNTIs (8-7 to 8-8B), AUL C-RNTI (8-9) and PUR-RNTI (8-10). -/
def otherRntiFormats (ch : ControlChannel) : Rnti → List String
  | .temporaryCRnti => if ch = .mpdcch then ["6-0A", "6-0B"] else ["0"]
  | .tpcPucch | .tpcPusch => if ch = .mpdcch then ["3", "3A"] else ["3", "3A"]
  | .srsTpc => ["3B"]
  | .aulCRnti => ["0A", "4A"]
  | .purRnti => ["6-0A", "6-0B"]
  | _ => []

/-- PDCCH order: DCI format 1A, on PDCCH and EPDCCH, and 6-1A/6-1B on MPDCCH. -/
@[req "REQ-36213-8.0-091" "REQ-36213-8.0-092" "REQ-36213-8.0-093"]
def pdcchOrderFormats (ch : ControlChannel) : List String :=
  if ch = .mpdcch then ["6-1A", "6-1B"] else ["1A"]

/-- Temporary C-RNTI, also for a UE with a C-RNTI, during random access. -/
@[req "REQ-36213-8.0-098" "REQ-36213-8.0-099" "REQ-36213-8.0-100"]
theorem otherRntiFormats_temporary :
    otherRntiFormats .pdcch .temporaryCRnti = ["0"] ∧
      otherRntiFormats .mpdcch .temporaryCRnti = ["6-0A", "6-0B"] := ⟨rfl, rfl⟩

/-- DCI formats 3 and 3A for PUCCH and PUSCH TPC, which of the two depending on the
configuration. -/
@[req "REQ-36213-8.0-101" "REQ-36213-8.0-102" "REQ-36213-8.0-103" "REQ-36213-8.0-104"]
def tpcFormat (configured3A : Bool) : String := if configured3A then "3A" else "3"

/-- The TPC-PUSCH formats, the same notation. -/
@[req "REQ-36213-8.0-105" "REQ-36213-8.0-106" "REQ-36213-8.0-107" "REQ-36213-8.0-108"]
theorem tpcFormat_allowed (c : Bool) (ch : ControlChannel) :
    tpcFormat c ∈ otherRntiFormats ch .tpcPusch ∧ tpcFormat c ∈ otherRntiFormats ch .tpcPucch
    := by cases c <;> cases ch <;> decide

/-- SRS TPC and autonomous uplink formats. -/
@[req "REQ-36213-8.0-109" "REQ-36213-8.0-110"]
theorem otherRntiFormats_srs_aul (ch : ControlChannel) :
    otherRntiFormats ch .srsTpc = ["3B"] ∧ otherRntiFormats ch .aulCRnti = ["0A", "4A"] :=
  ⟨rfl, rfl⟩

/-- Preconfigured uplink resources: a transmission, and on PUR-RNTI retransmissions. -/
@[req "REQ-36213-8.0-111" "REQ-36213-8.0-112"]
def purTransmission (configured retransmissionIndicated : Bool) : Bool :=
  configured || retransmissionIndicated

/-- A format 0C, 7-0A or 7-0B is monitored in the UE specific search space. -/
@[req "REQ-36213-8.0-082" "REQ-36213-8.0-083"]
theorem cRntiRows_ueSpecific_only (ch : ControlChannel) :
    ∀ r ∈ cRntiRows ch, r.format = "0C" ∨ r.format = "7-0A" ∨ r.format = "7-0B" →
      r.space = .ueSpecific := by cases ch <;> decide

/-- With `pusch-EnhancementsConfig` a retransmission is scheduled in the search space of the
initial transmission. -/
@[req "REQ-36213-8.0-084" "REQ-36213-8.0-085"]
def assumedRetransmissionSpace (initialInCommon : Bool) : SearchSpace :=
  if initialInCommon then .common else .ueSpecific

/-- In mode 2, formats 0, 0A, 0B and 0C schedule transport block 1 with block 2 disabled. -/
@[req "REQ-36213-8.0-090"]
def singleBlockGrant (format : String) : List Bool :=
  if format ∈ ["0", "0A", "0B", "0C"] then [true, false] else [true, true]

/-! ### BL/CE scheduling and DCI format 0C -/

/-- The subframes `n + k_i + K_offset` of a BL/CE PUSCH scheduled by an MPDCCH ending in
subframe `n`: `N` times `N_TB` consecutive BL/CE uplink subframes from `n + x + K_offset`, given
the BL/CE uplink subframes from there on. -/
def blceSubframes (blceUl : Nat → Bool) (start total horizon : Nat) : List Nat :=
  ((List.range' start horizon).filter blceUl).take total

/-- The subframes are BL/CE uplink subframes, none before the start, in increasing order. -/
theorem blceSubframes_spec (u : Nat → Bool) (s t h : Nat) :
    (blceSubframes u s t h).Pairwise (· < ·) ∧ ∀ n ∈ blceSubframes u s t h,
      u n = true ∧ s ≤ n := by
  constructor
  · have hr : (List.range' s h).Pairwise (· < ·) := List.pairwise_lt_range'
    exact (hr.filter u).take
  · intro n hn
    have hf := List.mem_of_mem_take hn
    rw [List.mem_filter, List.mem_range'_1] at hf
    exact ⟨hf.2, hf.1.1⟩

/-- The transmission after an MPDCCH: `x` is 4 for FDD and `k` of Table 8-2 for TDD. -/
@[req "REQ-36213-8.0-063"]
def blceScheduled (blceUl : Nat → Bool) (n x kOffset total horizon : Nat) : List Nat :=
  blceSubframes blceUl (n + x + kOffset) total horizon

/-- A transmission without MPDCCH starts at `n + k_0` with `k_0 = 0` for one repetition, over
consecutive BL/CE uplink subframes. -/
@[req "REQ-36213-8.0-064"]
def blceSemiPersistent (blceUl : Nat → Bool) (n repetitions horizon : Nat) : List Nat :=
  blceSubframes blceUl n repetitions horizon

/-- For a preconfigured uplink resource the configured repetition number is used. -/
@[req "REQ-36213-8.0-062"]
def purRepetitions (configured : Nat) : Nat := configured

/-- With HARQ-ACK feedback on MPDCCH in subframe `n` the remaining transmissions stop by
`n + k + K_offset`. -/
@[req "REQ-36213-8.0-065"]
def remainingAfterAck (transmissions : List Nat) (n k kOffset : Nat) : List Nat :=
  transmissions.filter fun t => decide (t < n + k + kOffset)

/-- A second MPDCCH with a toggled NDI that overlaps drops the first transmission from a
subframe between its MPDCCH and the second transmission's start, and reports HARQ-ACK. -/
@[req "REQ-36213-8.0-066"]
def overlapDrop (first : List Nat) (dropFrom : Nat) : List Nat :=
  first.filter fun t => decide (t < dropFrom)

/-- Nothing at or after the drop point is left. -/
theorem overlapDrop_before (f : List Nat) (d t : Nat) (h : t ∈ overlapDrop f d) : t < d := by
  simpa using (List.mem_filter.mp h).2

/-- Table 8-2k: repetitions of DCI format 0C. -/
def repetitions0C (field : Fin 8) : Nat := [1, 2, 4, 8, 12, 16, 24, 32].getD field.val 0

/-- The repetitions of a format 0C PUSCH: `N` consecutive uplink subframes from `n + x`. -/
@[req "REQ-36213-8.0-067"]
def format0CSubframes (uplink : Nat → Bool) (n x : Nat) (field : Fin 8) (horizon : Nat) :
    List Nat := blceSubframes uplink (n + x) (repetitions0C field) horizon

/-- Table 8-2k increases with the field value. -/
theorem repetitions0C_strictMono : ∀ a b : Fin 8, a < b → repetitions0C a < repetitions0C b := by
  decide

/-! ### LAA serving cells -/

/-- Table 8-2d: timing offset with `PUSCH trigger A` 0; Table 8-2e with 1 (two bits). -/
def laaTimingOffset (triggerA : Bool) (field : Fin 16) : Nat :=
  if triggerA then field.val / 4 else field.val

/-- Table 8-2f: validation duration of a trigger A grant, from the last two bits. -/
def laaValidationDuration (field : Fin 16) : Nat := [8, 12, 16, 20].getD (field.val % 4) 0

/-- A grant with `PUSCH trigger A` 0 in subframe `n` gives PUSCH in `n + l + k + i`,
`i < N`, with `l` 3 with short processing time and 4 otherwise. -/
@[req "REQ-36213-8.0-068"]
def laaScheduled (shortProcessing : Bool) (n k count : Nat) : List Nat :=
  (List.range count).map fun i => n + (if shortProcessing then 3 else 4) + k + i

/-- `N` consecutive subframes, none sooner than 3 after the grant. -/
theorem laaScheduled_spec (s : Bool) (n k c : Nat) :
    (laaScheduled s n k c).length = c ∧ ∀ t ∈ laaScheduled s n k c, n + 3 ≤ t := by
  refine ⟨by simp [laaScheduled], fun t ht => ?_⟩
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ht
  subst hi
  cases s <;> simp <;> omega

/-- The conditions for an autonomous uplink transmission on a LAA SCell in subframe `n`. -/
structure AulConditions where
  usable : Bool
  grantReceived : Bool
  activated : Bool
  inDmtcWindow : Bool
  channelAccess : Bool
  /-- A subframe the UE need not receive in (clause 13A), and whether CC-RNTI shared it. -/
  notMonitored : Bool
  sharedByCcRnti : Bool

/-- Autonomous uplink is allowed when the subframe is usable, no dynamic grant was received,
it is activated, the subframe is outside the DMTC window and the channel is accessed. -/
@[req "REQ-36213-8.0-069" "REQ-36213-8.0-070" "REQ-36213-8.0-071" "REQ-36213-8.0-072"]
def aulAllowed (c : AulConditions) : Bool :=
  c.usable && !c.grantReceived && c.activated && !c.inDmtcWindow && c.channelAccess &&
    (!c.notMonitored || c.sharedByCcRnti)

/-- A dynamic grant, a DMTC window or a failed channel access forbid it. -/
@[req "REQ-36213-8.0-073" "REQ-36213-8.0-074"]
theorem aulAllowed_false (c : AulConditions) (h : c.grantReceived = true ∨
    c.inDmtcWindow = true ∨ c.channelAccess = false) : aulAllowed c = false := by
  rcases h with h | h | h <;> simp [aulAllowed, h]

/-- In a subframe it need not receive in, the UE needs a CC-RNTI indication that it is
shared. -/
@[req "REQ-36213-8.0-075"]
theorem aulAllowed_shared (c : AulConditions) (h : c.notMonitored = true)
    (ha : aulAllowed c = true) : c.sharedByCcRnti = true := by
  simp only [aulAllowed, Bool.and_eq_true, h, Bool.not_true, Bool.false_or] at ha
  exact ha.2

/-! ### Delivery to higher layers -/

/-- What goes to higher layers for an uplink grant: NDI, RV and TBS always, the HARQ process
identity on LAA SCells, for BL/CE UEs and with short TTI or short processing time. -/
def deliveredFields (laa blce shortTtiOrProcessing : Bool) : List String :=
  ["NDI", "RV", "TBS"] ++ (if laa || blce || shortTtiOrProcessing then ["HARQ process ID"]
  else [])

/-- NDI, RV and TBS are always delivered. -/
@[req "REQ-36213-8.0-017"]
theorem deliveredFields_base (a b c : Bool) : "NDI" ∈ deliveredFields a b c ∧
    "RV" ∈ deliveredFields a b c ∧ "TBS" ∈ deliveredFields a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The HARQ process identity in the three cases. -/
@[req "REQ-36213-8.0-076" "REQ-36213-8.0-077" "REQ-36213-8.0-078"]
theorem deliveredFields_harq (a b c : Bool) :
    "HARQ process ID" ∈ deliveredFields a b c ↔ a = true ∨ b = true ∨ c = true := by
  cases a <;> cases b <;> cases c <;> decide

end FiveGLean.TS36213.Ul
