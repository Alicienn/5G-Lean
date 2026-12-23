/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.NbDownlink

/-!
# TS 36.213: narrowband IoT uplink

Random access (clauses 16.3 and 16.3.2), NPUSCH power headroom (16.2.1.1) and NPUSCH format 1
(clause 16.5): subframes, scheduling, resources, modulation and transport block sizes.
-/

namespace FiveGLean.TS36213.Nb

/-! ### Uplink power (clause 16.2.1) -/

/-- Enhanced random access power control applies to a capable and configured UE whose
procedure started at the first or second NPRACH repetition level, in FDD and IoT NTN TDD; in
TN TDD it applies to such a start. -/
@[req "REQ-36213-16.2.1.1.1-001"]
def enhancedRachPower (tnTdd capable configured : Bool) (startLevel : Nat) : Bool :=
  decide (startLevel < 2) && (tnTdd || (capable && configured))

/-- The power headroom is rounded down to the closest value of the reporting set; below the
whole set, to its smallest value. `values` is in increasing order. -/
@[req "REQ-36213-16.2.1.1.2-001"]
def roundHeadroom (values : List Int) (ph : Int) : Option Int :=
  match (values.filter (· ≤ ph)).getLast? with
  | some v => some v
  | none => values.head?

/-- The reported value is a value of the set not above the headroom, when there is one. -/
theorem roundHeadroom_le (values : List Int) (ph v : Int) (h : roundHeadroom values ph = some v)
    (hex : ∃ w ∈ values, w ≤ ph) : v ∈ values ∧ v ≤ ph := by
  unfold roundHeadroom at h
  split at h
  · rename_i w hw
    cases h
    have := List.mem_of_getLast? hw
    rw [List.mem_filter] at this
    simpa using this
  · rename_i hw
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hw
    obtain ⟨w, hm, hle⟩ := hex
    exact absurd (by simpa using hle) (hw w hm)

/-! ### Random access (clause 16.3) -/

/-- What layer 1 receives from higher layers before starting: the NPRACH configuration. -/
structure NprachConfig where
  /-- Repetitions `R₁ < R₂ < R₃` of the NPRACH resources (`R₂`, `R₃` optional). -/
  repetitions : List Nat
  periodicity : Nat
deriving DecidableEq, Repr

/-- Without that configuration the procedure does not start. -/
@[req "REQ-36213-16.3-001" "REQ-36213-16.3-002"]
def startNbRa? (cfg : Option NprachConfig) (level : Nat) : Option Nat :=
  cfg.bind (·.repetitions[level]?)

/-- Table 16.3.3-1: modulation order index, number of resource units and TBS of Msg3 NPUSCH by
`I_MCS` in `0..2`; the other values are reserved. -/
def msg3Mcs? (iMcs : Nat) : Option (Nat × Nat) :=
  [(4, 88), (3, 88), (1, 88)][iMcs]?

/-- What follows the random access response window. -/
inductive RarOutcome
  /-- A response to the preamble was decoded. -/
  | answered
  /-- Decoded, but for other preambles. -/
  | otherPreambles
  /-- No NPDCCH in the window, whose last subframe is `n`. -/
  | noNpdcch
  /-- NPDCCH detected but the DL-SCH block could not be decoded. -/
  | decodingFailed
deriving DecidableEq, Repr

inductive RaNext
  /-- Transmit the Msg3 UL-SCH block as the response says. -/
  | sendMsg3
  /-- Be ready for a new preamble no later than the NB-IoT UL slot starting at this time,
  in ms. -/
  | preambleBy (ms : Nat)
deriving DecidableEq, Repr

@[req "REQ-36213-16.3.2-001" "REQ-36213-16.3.2-002" "REQ-36213-16.3.2-003"
  "REQ-36213-16.3.2-004"]
def afterRar (o : RarOutcome) (n : Nat) : RaNext :=
  match o with
  | .answered => .sendMsg3
  | .otherPreambles | .noNpdcch | .decodingFailed => .preambleBy (n + 12)

theorem afterRar_retry (o : RarOutcome) (n : Nat) (h : o ≠ .answered) :
    afterRar o n = .preambleBy (n + 12) := by
  cases o <;> first | rfl | exact absurd rfl h

/-- A PDCCH order ending in subframe `n`: the preamble starts at the end of the first subframe
`n + k₂` or later (`k₂ ≥ 8`, plus the cell offset) where an NPRACH resource is available. -/
@[req "REQ-36213-16.3.2-005"]
def orderPreambleSubframe? (available : List Nat) (n k2 kCell : Nat) : Option Nat :=
  available.find? fun s => decide (n + k2 + kCell ≤ s)

theorem orderPreambleSubframe?_ge (available : List Nat) (n k2 kCell s : Nat) (hk : 8 ≤ k2)
    (h : orderPreambleSubframe? available n k2 kCell = some s) : n + 8 ≤ s := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  omega

/-- The preamble goes on the NB-IoT carrier of the "Carrier indication of NPRACH" field when
the order has it, else on the carrier of the random access configuration. -/
@[req "REQ-36213-16.3.2-006"]
def orderCarrier (indication : Option Nat) (default : Nat) : Nat := indication.getD default

inductive PreambleFormat
  | format01
  | format2
deriving DecidableEq, Repr

/-- With `nprach-ParametersListFmt2` and the format 2 capability the "Preamble format indicator"
decides, otherwise formats 0/1. -/
@[req "REQ-36213-16.3.2-007"]
def orderPreambleFormat (fmt2Configured fmt2Capable indicator : Bool) : PreambleFormat :=
  if fmt2Configured && fmt2Capable && indicator then .format2 else .format01

/-! ### NPUSCH subframes and HARQ (clause 16.5) -/

/-- At most two uplink HARQ processes with `twoHARQ-Processes-r14` or
`npusch-MultiTB-Config`, one for preconfigured uplink resources. -/
@[req "REQ-36213-16.5-001" "REQ-36213-16.5-002"]
def maxUlHarq (pur twoHarq multiTb : Bool) : Nat :=
  if pur then 1 else if twoHarq || multiTb then 2 else 1

/-- What the UE knows of a subframe when it decides whether it is an NB-IoT UL subframe. -/
structure UlSubframe where
  fdd : Bool
  /-- TN TDD, configured as NB-IoT UL by higher layers. -/
  configuredTdd : Bool
  /-- IoT NTN TDD, inside the `U` uplink subframes; `none` otherwise. -/
  ntnTddUplink : Option Bool
  /-- `resourceReservationConfigUL` applies: the DCI reservation field (format 1 with C-RNTI or
  SPS C-RNTI), or `some true` for format 2 and other format 1 cases. -/
  reservation : Option Bool
  fullyReserved : Bool
deriving DecidableEq, Repr

@[req "REQ-36213-16.5-003" "REQ-36213-16.5-004" "REQ-36213-16.5-005" "REQ-36213-16.5-006"]
def isNbUl (s : UlSubframe) : Bool :=
  match s.reservation with
  | some false => true
  | some true => !s.fullyReserved
  | none =>
    match s.ntnTddUplink with
    | some u => u
    | none => s.fdd || s.configuredTdd

theorem isNbUl_fdd (s : UlSubframe) (hf : s.fdd = true) (hr : s.reservation = none)
    (hn : s.ntnTddUplink = none) : isNbUl s = true := by
  simp [isNbUl, hr, hn, hf]

/-! ### NPUSCH scheduling (clause 16.5.1) -/

/-- Tables 16.5.1-1 and 16.5.1-1A: `k₀` by the scheduling delay field. -/
def npuschK0 (tnTdd : Bool) (field : Fin 4) : Nat :=
  if tnTdd then [0, 8, 16, 32].getD field.val 0 else [8, 16, 32, 64].getD field.val 0

/-- The `N` NB-IoT UL slots of an NPUSCH scheduled by a DCI ending in subframe `n`: in FDD and
IoT NTN TDD from the first slot after subframe `n + k₀ + K_offset`; in TN TDD after `k₀` UL
subframes following `n + 8`. `slots` lists candidate NB-IoT UL slots with their subframes. -/
@[req "REQ-36213-16.5.1-001"]
def npuschSlots (tnTdd : Bool) (slots : List (Nat × Nat)) (n k0 kOffset num : Nat) :
    List Nat :=
  if tnTdd then
    (((slots.filter fun s => decide (n + 8 < s.2)).drop (2 * k0)).take num).map (·.1)
  else
    (((slots.filter fun s => decide (n + k0 + kOffset < s.2))).take num).map (·.1)

theorem npuschSlots_length (t : Bool) (slots : List (Nat × Nat)) (n k0 kOffset num : Nat) :
    (npuschSlots t slots n k0 kOffset num).length ≤ num := by
  unfold npuschSlots; split <;> simp <;> omega

/-- The DCI format and search space of each NPDCCH that leads to an NPUSCH (Tables 16.5.1-2 to
16.5.1-6). The PDCCH order uses format N1 and leads to a preamble. -/
@[req "REQ-36213-16.5.1-002" "REQ-36213-16.5.1-004" "REQ-36213-16.5.1-005"
  "REQ-36213-16.5.1-006"]
def npuschMonitoring (rnti : NbRnti) (randomAccess : Bool) : Option (NbDci × NbSearchSpace) :=
  match rnti with
  | .cRnti => some (.n0, if randomAccess then .type2 else .ueSpecific)
  | .temporaryCRnti => some (.n0, .type2)
  | .purRnti => some (.n0, .ueSpecific)
  | _ => none

/-- Table 16.5.1-3: a PDCCH order is DCI format N1 in the UE-specific search space. -/
@[req "REQ-36213-16.5.1-003"]
def pdcchOrderMonitoring : NbDci × NbSearchSpace := (.n1, .ueSpecific)

@[req "REQ-36213-16.5.1-008"]
theorem npuschMonitoring_pur (ra : Bool) :
    npuschMonitoring .purRnti ra = some (.n0, .ueSpecific) := rfl

/-- A UE may send NPUSCH on the preconfigured uplink resources of higher layers, without a
DCI. -/
@[req "REQ-36213-16.5.1-007"]
def mayUsePur (configured : List Nat) (resource : Nat) : Bool := configured.contains resource

/-! ### NPUSCH resources (clause 16.5.1.1) -/

/-- Table 16.5.1.1-3: NPUSCH repetitions; preconfigured and CB-Msg3 transmissions use the
higher layer value, and 16QAM has one repetition. -/
@[req "REQ-36213-16.5.1.1-001"]
def npuschRepetitions (field : Fin 8) (higherLayer : Option Nat) (qam16 : Bool) : Nat :=
  if qam16 then 1 else higherLayer.getD ([1, 2, 4, 8, 16, 32, 64, 128].getD field.val 1)

/-- Table 16.5.1.1-2: number of resource units. -/
def npuschRus (field : Fin 8) : Nat := [1, 2, 3, 4, 5, 6, 8, 10].getD field.val 1

/-- Table 16.5.1.1-1: the subcarriers of a 15 kHz allocation by the subcarrier indication
`I_sc`; values from 19 are reserved. -/
def nbSubcarriers? (i : Nat) : Option (Nat × Nat) :=
  if i ≤ 11 then some (i, 1)
  else if i ≤ 15 then some (3 * (i - 12), 3)
  else if i ≤ 17 then some (6 * (i - 16), 6)
  else if i = 18 then some (0, 12)
  else none

/-- Every allocation is a contiguous set inside the 12 subcarriers, aligned on its own
size. -/
theorem nbSubcarriers?_within (i s len : Nat) (h : nbSubcarriers? i = some (s, len)) :
    s + len ≤ 12 ∧ s % len = 0 := by
  unfold nbSubcarriers? at h
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  · cases h

/-! ### NPUSCH modulation, redundancy version and size (clause 16.5.1.2) -/

/-- Table 16.5.1.2-1: modulation order and `I_TBS` of a single-subcarrier NPUSCH by
`I_MCS` in `0..10`. -/
def singleToneMcs? (iMcs : Nat) : Option (Nat × Nat) :=
  [(1, 0), (1, 2), (2, 1), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9),
    (2, 10)][iMcs]?

/-- The modulation order and `I_TBS`: single tone from Table 16.5.1.2-1, several tones QPSK
with `I_TBS = I_MCS`, or 16QAM with `I_TBS = I_MCS' + 14` (from higher layers for
preconfigured resources). -/
@[req "REQ-36213-16.5.1.2-001" "REQ-36213-16.5.1.2-002" "REQ-36213-16.5.1.2-003"
  "REQ-36213-16.5.1.2-004"]
def npuschMcs? (subcarriers : Nat) (iMcs : Nat) (qam16 : Option Nat)
    (higherLayerTbs : Option Nat) : Option (Nat × Nat) :=
  if subcarriers = 1 then singleToneMcs? iMcs
  else match qam16 with
    | some m16 => some (4, higherLayerTbs.getD (m16 + 14))
    | none => some (2, iMcs)

/-- Table 16.5.1.2-2: NPUSCH transport block size by `I_TBS` (rows) and `I_RU` (columns);
large sizes end at 2536 bits. -/
def npuschTbsTable : List (List Nat) :=
  [[16, 32, 56, 88, 120, 152, 208, 256],
   [24, 56, 88, 144, 176, 208, 256, 344],
   [32, 72, 144, 176, 208, 256, 328, 424],
   [40, 104, 176, 208, 256, 328, 440, 568],
   [56, 120, 208, 256, 328, 408, 552, 680],
   [72, 144, 224, 328, 424, 504, 680, 872],
   [88, 176, 256, 392, 504, 600, 808, 1000],
   [104, 224, 328, 472, 584, 712, 1000, 1224],
   [120, 256, 392, 536, 680, 808, 1096, 1384],
   [136, 296, 456, 616, 776, 936, 1256, 1544],
   [144, 328, 504, 680, 872, 1000, 1384, 1736],
   [176, 376, 584, 776, 1000, 1192, 1608, 2024],
   [208, 440, 680, 1000, 1128, 1352, 1800, 2280],
   [224, 488, 744, 1032, 1256, 1544, 2024, 2536],
   [256, 552, 840, 1128, 1416, 1736, 2280],
   [280, 600, 904, 1224, 1544, 1800, 2472],
   [328, 632, 968, 1288, 1608, 1928, 2536],
   [336, 696, 1064, 1416, 1800, 2152],
   [376, 776, 1160, 1544, 1992, 2344],
   [408, 840, 1288, 1736, 2152, 2536],
   [440, 904, 1384, 1864, 2344],
   [488, 1000, 1480, 1992, 2536]]

def npuschTbs? (iTbs iRu : Nat) : Option Nat := (npuschTbsTable[iTbs]?).bind (·[iRu]?)

/-- All sizes are multiples of 8 not above 2536, and they never decrease with `I_RU` or
with `I_TBS`. -/
theorem npuschTbsTable_monotone :
    (∀ r ∈ npuschTbsTable, r.Pairwise (· ≤ ·) ∧ ∀ x ∈ r, x % 8 = 0 ∧ x ≤ 2536) ∧
      npuschTbsTable.Pairwise (fun a b => (a.zip b).all (fun p => p.1 ≤ p.2) = true) := by
  decide +kernel

/-- The redundancy version of the `j`-th block of repetitions: `2 · ((rv_DCI + j) mod 2)`. -/
def npuschRv (rvDci j : Nat) : Nat := 2 * ((rvDci + j) % 2)

/-- The two redundancy versions 0 and 2 alternate. -/
theorem npuschRv_alternates (rv j : Nat) :
    (npuschRv rv j = 0 ∨ npuschRv rv j = 2) ∧ npuschRv rv (j + 1) ≠ npuschRv rv j := by
  unfold npuschRv; omega

structure UlDelivery where
  ndi : Bool
  harqId : Option Nat
  rv : Nat
  tbs : Nat
deriving DecidableEq, Repr

@[req "REQ-36213-16.5.1.2-005" "REQ-36213-16.5.1.2-006"]
def ulDelivery (twoHarq ndi : Bool) (harqId rv tbs : Nat) : UlDelivery :=
  ⟨ndi, if twoHarq then some harqId else none, rv, tbs⟩

@[req "REQ-36213-16.5.1.2-007"]
def ulHarqIds (multiTbConfigured : Bool) (numTb : Nat) : List Nat :=
  dlHarqIds multiTbConfigured numTb

/-- For a retransmission the HARQ information of the DCI is followed: the redundancy version,
NDI and process come from the new DCI. -/
@[req "REQ-36213-16.5.2-001"]
def npuschRetx (previous : UlDelivery) (ndi : Bool) (rv : Nat) : UlDelivery :=
  { previous with ndi := ndi, rv := rv }

/-- A scheduling request by NPRACH: on the carrier of `sr-NPRACH-Resource`, at the next
available NPRACH resource that does not overlap NPDSCH reception. -/
@[req "REQ-36213-16.5.3-001"]
def srNprach? (resources : List Nat) (now : Nat) (npdsch : List Nat) : Option Nat :=
  resources.find? fun s => decide (now ≤ s) && !npdsch.contains s

theorem srNprach?_free (resources npdsch : List Nat) (now s : Nat)
    (h : srNprach? resources now npdsch = some s) : now ≤ s ∧ s ∉ npdsch := by
  have := List.find?_some h
  simpa using this

end FiveGLean.TS36213.Nb
