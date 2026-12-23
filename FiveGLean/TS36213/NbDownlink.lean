/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Sync

/-!
# TS 36.213: narrowband IoT downlink

Clauses 16, 16.1 and 16.2.2 (subframes, cell search, power), and clause 16.4 (NB-IoT downlink
subframes, NPDSCH scheduling and transport block sizes, ACK/NACK resources).

EPRE ratios are in dB. Subframe numbers count from the start of the system frame number cycle.
-/

namespace FiveGLean.TS36213.Nb

/-! ### IoT NTN TDD subframes (clause 16) -/

/-- The `D` consecutive downlink or `U` consecutive uplink subframes of frame structure type 1
for IoT NTN TDD, repeating every `period` subframes. -/
structure NtnTddPattern where
  period : Nat
  dStart : Nat
  d : Nat
  uStart : Nat
  u : Nat
deriving DecidableEq, Repr

/-- A UE assumes downlink signals only in the `D` subframes. -/
@[req "REQ-36213-16-001"]
def NtnTddPattern.dlAssumed (p : NtnTddPattern) (sf : Nat) : Bool :=
  decide (p.dStart ≤ sf % p.period ∧ sf % p.period < p.dStart + p.d)

/-- A UE transmits only in the `U` subframes. -/
@[req "REQ-36213-16-002"]
def NtnTddPattern.ulAllowed (p : NtnTddPattern) (sf : Nat) : Bool :=
  decide (p.uStart ≤ sf % p.period ∧ sf % p.period < p.uStart + p.u)

/-- With disjoint `D` and `U` sets the UE is never asked to receive and transmit at once. -/
theorem ntnTdd_exclusive (p : NtnTddPattern) (h : p.dStart + p.d ≤ p.uStart) (sf : Nat)
    (hd : p.dlAssumed sf = true) : p.ulAllowed sf = false := by
  simp only [NtnTddPattern.dlAssumed, NtnTddPattern.ulAllowed, decide_eq_true_eq,
    decide_eq_false_iff_not] at hd ⊢
  omega

/-! ### Cell search and timing (clause 16.1) -/

inductive OperationMode
  | inbandSamePci
  | inbandDifferentPci
  | guardband
  | standalone
deriving DecidableEq, Repr

/-- The physical cell identity the UE may assume: with `inband-SamePCI` or `samePCI`, the one of
the narrowband cell. -/
@[req "REQ-36213-16.1.1-001"]
def assumedPci? (mode : OperationMode) (samePciIndicator : Bool) (npci : Nat) : Option Nat :=
  if mode = .inbandSamePci ∨ samePciIndicator = true then some npci else none

/-- Antenna ports 2000, 2001 and the port of the narrowband synchronisation signals. -/
inductive NbPort
  | nrs2000
  | nrs2001
  | syncSignals
deriving DecidableEq, Repr

/-- Ports 2000, 2001 and the synchronisation signals are quasi co-located for Doppler shift and
average delay. -/
@[req "REQ-36213-16.1.1-002"]
def nbSyncQcl (a b : NbPort) : List QclParam :=
  if a = .syncSignals ∨ b = .syncSignals then [.dopplerShift, .averageDelay] else []

theorem nbSyncQcl_symm (a b : NbPort) : nbSyncQcl a b = nbSyncQcl b a := by
  simp [nbSyncQcl, or_comm]

/-- The new timing advance after a command: the one of a random access response or the 6-bit
command of clause 4.2.3. -/
@[req "REQ-36213-16.1.2-001"]
def nbApplyTa (ntaOld : Nat) (command : Fin 64) : Nat := Sync.applyCommand ntaOld command

/-- A command received in a transmission ending in downlink subframe `n` applies to the NPUSCH
transmissions starting from subframe `n + 12 + K_offset + 1`. -/
@[req "REQ-36213-16.1.2-002"]
def taApplies (n kOffset start : Nat) : Bool := decide (n + 12 + kOffset + 1 ≤ start)

/-- When the adjustment makes slot `n + 1` start before slot `n` ends, the UE sends all of
slot `n` and drops the overlapped part of slot `n + 1`. Times are in `T_s`; the result is what
is sent of each slot. -/
@[req "REQ-36213-16.1.2-003"]
def overlappedSlots (startN endN startNext endNext : Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((startN, endN), (max startNext endN, endNext))

theorem overlappedSlots_disjoint (a b c d : Nat) :
    (overlappedSlots a b c d).1.2 ≤ (overlappedSlots a b c d).2.1 := by
  simp only [overlappedSlots]; omega

/-- A CB-Msg3 EDT transmission over NTN starts with `N_TA = 0`. -/
@[req "REQ-36213-16.1.2-004"]
def nbCbMsg3Nta : Nat := 0

/-! ### Downlink power allocation (clause 16.2.2) -/

/-- The NRS energy per resource element is constant over the bandwidth and over the subframes
with NRS, while the signalled value is unchanged. -/
@[req "REQ-36213-16.2.2-001"]
def nrsEpreConstant (epre : Nat → Nat → Int) (hasNrs : Nat → Bool) : Prop :=
  ∀ re sf re' sf', hasNrs sf = true → hasNrs sf' = true → epre re sf = epre re' sf'

inductive NbChannel
  | nwus
  | npdsch
  | npbch
  | npdcch
deriving DecidableEq, Repr

/-- The ratio of the channel's energy per resource element to the NRS one, for the resource
elements with non-zero energy and, for NPDSCH, without `nrs-PowerRatio`. -/
@[req "REQ-36213-16.2.2-002" "REQ-36213-16.2.2-003" "REQ-36213-16.2.2-004"
  "REQ-36213-16.2.2-005"]
def toNrsRatioDb (c : NbChannel) (nrsPorts : Nat) : Int :=
  match c with
  | .nwus => 0
  | .npdsch | .npbch | .npdcch => if nrsPorts = 1 then 0 else -3

/-- The NRS to CRS ratio when both carriers have the same cell identity: the signalled offset,
or 0 dB. -/
@[req "REQ-36213-16.2.2-006"]
def nrsToCrsRatioDb (mode : OperationMode) (samePciIndicator : Bool) (offset : Option Int) :
    Option Int :=
  if mode = .inbandSamePci ∨ samePciIndicator = true then some (offset.getD 0) else none

/-! ### NB-IoT downlink subframes (clause 16.4) -/

/-- What the UE knows of a subframe when it decides whether it is an NB-IoT DL subframe. -/
structure DlSubframe where
  /-- It carries NPSS, NSSS, NPBCH or SIB1-NB. -/
  syncOrSib1 : Bool
  /-- IoT NTN TDD, and outside the `D` downlink subframes. -/
  outsideNtnTdd : Bool
  /-- `resourceReservationConfigDL` applies to the transmission being received, with the
  reservation field of the DCI (`none` when the transmission uses none). -/
  reservation : Option Bool
  /-- Every OFDM symbol is reserved by higher layers. -/
  fullyReserved : Bool
  /-- Configured as NB-IoT DL or special subframe (after SIB1-NB was obtained), or by
  `downlinkBitmapNonAnchor`. -/
  configured : Bool
deriving DecidableEq, Repr

@[req "REQ-36213-16.4-001" "REQ-36213-16.4-002"]
def isNbDl (s : DlSubframe) : Bool :=
  if s.syncOrSib1 || s.outsideNtnTdd then false
  else match s.reservation with
    | some false => true
    | some true => !s.fullyReserved
    | none => s.configured

theorem isNbDl_not_sync (s : DlSubframe) (h : s.syncOrSib1 = true) : isNbDl s = false := by
  simp [isNbDl, h]

/-- At most two downlink HARQ processes with `twoHARQ-Processes-r14` or
`npdsch-MultiTB-Config`. -/
@[req "REQ-36213-16.4-003"]
def maxDlHarq (twoHarq multiTb : Bool) : Nat := if twoHarq || multiTb then 2 else 1

/-! ### NPDSCH scheduling and monitoring (clause 16.4.1) -/

/-- Table 16.4.1-1: `k₀` of DCI format N1 by the scheduling delay field. -/
def k0Table (rMaxAtLeast128 gRnti : Bool) : List Nat :=
  if gRnti then [0, 4, 8, 12, 16, 32, 64, 128]
  else if rMaxAtLeast128 then [0, 16, 32, 64, 128, 256, 512, 1024]
  else [0, 4, 8, 12, 16, 32, 64, 128]

theorem k0Table_sorted (a b : Bool) : (k0Table a b).Pairwise (· < ·) ∧
    (k0Table a b).length = 8 := by
  cases a <;> cases b <;> decide

/-- The `N` NB-IoT DL subframes carrying the NPDSCH scheduled by an NPDCCH ending in subframe
`n`: after `k₀` NB-IoT DL subframes counted from `n + 5`. `nbDl` lists the NB-IoT DL
subframes without those of SI messages, in increasing order. -/
@[req "REQ-36213-16.4.1-001"]
def npdschSubframes (nbDl : List Nat) (n k0 num : Nat) : List Nat :=
  (((nbDl.filter fun s => decide (n + 5 ≤ s)).drop k0)).take num

/-- The decoding never starts before subframe `n + 5`. -/
theorem npdschSubframes_ge (nbDl : List Nat) (n k0 num : Nat) :
    ∀ s ∈ npdschSubframes nbDl n k0 num, n + 5 ≤ s := by
  intro s hs
  have := List.mem_of_mem_drop (List.mem_of_mem_take hs)
  simpa using (List.mem_filter.mp this).2

theorem npdschSubframes_length (nbDl : List Nat) (n k0 num : Nat) :
    (npdschSubframes nbDl n k0 num).length ≤ num := by
  simp [npdschSubframes]
  omega

inductive NbRnti
  | pRnti
  | raRnti
  | cRnti
  | temporaryCRnti
  | cbRnti
  | siRnti
  | scRnti
  | gRnti
  | purRnti
deriving DecidableEq, Repr

inductive NbDci
  | n0
  | n1
  | n2
deriving DecidableEq, Repr

inductive NbSearchSpace
  | ueSpecific
  | type1
  | type1A
  | type2
  | type2A
deriving DecidableEq, Repr

/-- Tables 16.4.1-2 to 16.4.1-9: DCI format and search space of the NPDCCH scheduling an
NPDSCH, for the C-RNTI outside random access; `none` for SI, which has no NPDCCH. -/
@[req "REQ-36213-16.4.1-002" "REQ-36213-16.4.1-003" "REQ-36213-16.4.1-004"
  "REQ-36213-16.4.1-008"]
def npdschMonitoring : NbRnti → Option (NbDci × NbSearchSpace)
  | .pRnti => some (.n2, .type1)
  | .raRnti => some (.n1, .type2)
  | .cRnti => some (.n1, .ueSpecific)
  | .temporaryCRnti => some (.n1, .type2)
  | .cbRnti => some (.n1, .type2)
  | .siRnti => none
  | .scRnti => some (.n2, .type1A)
  | .gRnti => some (.n1, .type2A)
  | .purRnti => some (.n1, .ueSpecific)

/-- During random access the C-RNTI and the Temporary C-RNTI are both monitored in the Type-2
common search space, and so is the CB-RNTI of CB-Msg3 EDT (Table 16.4.1-5). -/
@[req "REQ-36213-16.4.1-005" "REQ-36213-16.4.1-006" "REQ-36213-16.4.1-007"]
def npdschMonitoringRa (rnti : NbRnti) : Option (NbDci × NbSearchSpace) :=
  if rnti = .cRnti ∨ rnti = .temporaryCRnti then some (.n1, .type2) else npdschMonitoring rnti

/-- The remaining rows: SC-RNTI, G-RNTI and PUR-RNTI. -/
@[req "REQ-36213-16.4.1-009" "REQ-36213-16.4.1-010" "REQ-36213-16.4.1-011"]
theorem npdschMonitoring_multicast_pur :
    npdschMonitoring .scRnti = some (.n2, .type1A) ∧
      npdschMonitoring .gRnti = some (.n1, .type2A) ∧
      npdschMonitoring .purRnti = some (.n1, .ueSpecific) := ⟨rfl, rfl, rfl⟩

inductive NbScheme
  | singlePort
  | transmitDiversity
deriving DecidableEq, Repr

/-- One NPBCH antenna port: port 2000 alone; two ports: transmit diversity, as in
TS 36.211 clauses 6.3.4.1 and 6.3.4.3. -/
@[req "REQ-36213-16.4.1.1-001" "REQ-36213-16.4.1.2-001"]
def npdschScheme (npbchPorts : Nat) : NbScheme :=
  if npbchPorts = 1 then .singlePort else .transmitDiversity

/-! ### Modulation order and transport block size (clause 16.4.1.5) -/

/-- The DCI configuration of an NPDSCH: whether 16QAM is configured and the DCI is mapped to
the UE-specific search space (C-RNTI, or PUR-RNTI with PUR 16QAM). -/
structure NpdschMcs where
  qam16Configured : Bool
  /-- The 4-bit "modulation and coding scheme" field. -/
  mcs : Fin 16
  /-- The 4-bit "modulation and coding scheme for 16QAM" field. -/
  mcs16 : Fin 16
deriving DecidableEq, Repr

/-- The 16QAM case: 16QAM configured and the MCS field all ones. -/
def NpdschMcs.is16qam (c : NpdschMcs) : Bool := c.qam16Configured && c.mcs == 15

@[req "REQ-36213-16.4.1.5-001"]
def npdschQm (c : NpdschMcs) : Nat := if c.is16qam then 4 else 2

/-- `I_TBS`: the SIB1 value for SIB1-NB; for 16QAM the 16QAM field plus 11 on in-band carriers
and plus 14 otherwise; else the MCS field. -/
@[req "REQ-36213-16.4.1.5-002"]
def npdschTbsIndex (sib1 : Option Nat) (inband : Bool) (c : NpdschMcs) : Nat :=
  match sib1 with
  | some v => v
  | none =>
    if c.is16qam then c.mcs16.val + (if inband then 11 else 14) else c.mcs.val

/-- The 16QAM indices of a field value up to 6 on in-band carriers and up to 7 elsewhere stay
in the ranges of the clause (11 to 17, resp. 14 to 21). -/
theorem npdschTbsIndex_16qam (inband : Bool) (c : NpdschMcs) (h : c.is16qam = true)
    (hm : c.mcs16.val ≤ if inband then 6 else 7) :
    (if inband then 11 else 14) ≤ npdschTbsIndex none inband c ∧
      npdschTbsIndex none inband c ≤ (if inband then 17 else 21) := by
  cases inband <;> simp only [npdschTbsIndex, h, Bool.false_eq_true, ite_true, ite_false]
    at hm ⊢ <;> omega

/-- Table 16.4.1.5.1-1: NPDSCH transport block size by `I_TBS` (rows) and `I_SF` (columns). -/
def npdschTbsTable : List (List Nat) :=
  [[16, 32, 56, 88, 120, 152, 208, 256],
   [24, 56, 88, 144, 176, 208, 256, 344],
   [32, 72, 144, 176, 208, 256, 328, 424],
   [40, 104, 176, 208, 256, 328, 440, 568],
   [56, 120, 208, 256, 328, 408, 552, 680],
   [72, 144, 224, 328, 424, 504, 680, 872],
   [88, 176, 256, 392, 504, 600, 808, 1032],
   [104, 224, 328, 472, 584, 680, 968, 1224],
   [120, 256, 392, 536, 680, 808, 1096, 1352],
   [136, 296, 456, 616, 776, 936, 1256, 1544],
   [144, 328, 504, 680, 872, 1032, 1384, 1736],
   [176, 376, 584, 776, 1000, 1192, 1608, 2024],
   [208, 440, 680, 904, 1128, 1352, 1800, 2280],
   [224, 488, 744, 1032, 1256, 1544, 2024, 2536],
   [256, 552, 840, 1128, 1416, 1736, 2280, 2856],
   [280, 600, 904, 1224, 1544, 1800, 2472, 3112],
   [296, 632, 968, 1288, 1608, 1928, 2600, 3240],
   [336, 696, 1064, 1416, 1800, 2152, 2856, 3624],
   [376, 776, 1160, 1544, 1992, 2344, 3112, 4008],
   [408, 840, 1288, 1736, 2152, 2600, 3496, 4264],
   [440, 904, 1384, 1864, 2344, 2792, 3752, 4584],
   [488, 1000, 1480, 1992, 2472, 2984, 4008, 4968]]

def npdschTbs? (iTbs iSf : Nat) : Option Nat := (npdschTbsTable[iTbs]?).bind (·[iSf]?)

/-- All sizes are multiples of 8, and they never decrease with `I_SF` or with `I_TBS`. -/
theorem npdschTbsTable_monotone :
    (∀ r ∈ npdschTbsTable, r.length = 8 ∧ r.Pairwise (· ≤ ·) ∧ ∀ x ∈ r, x % 8 = 0) ∧
      npdschTbsTable.Pairwise (fun a b => (a.zip b).all (fun p => p.1 ≤ p.2) = true) := by
  decide

/-- What goes to higher layers after decoding: with two HARQ processes (or multiple TB
configured with one scheduled) the NDI, HARQ process ID and TBS, otherwise the NDI and TBS. -/
structure DlDelivery where
  ndi : Bool
  harqId : Option Nat
  tbs : Nat
deriving DecidableEq, Repr

@[req "REQ-36213-16.4.1.5-003" "REQ-36213-16.4.1.5-004"]
def dlDelivery (twoHarq : Bool) (ndi : Bool) (harqId tbs : Nat) : DlDelivery :=
  ⟨ndi, if twoHarq then some harqId else none, tbs⟩

/-- HARQ process IDs assumed for the transport blocks of one DCI: 0 and 1 for two with
`npdsch-MultiTB-Config`, else 0. -/
@[req "REQ-36213-16.4.1.5-005"]
def dlHarqIds (multiTbConfigured : Bool) (numTb : Nat) : List Nat :=
  if multiTbConfigured ∧ numTb = 2 then [0, 1] else [0]

/-! ### ACK/NACK reporting (clause 16.4.2) -/

/-- Tables 16.4.2-1 and 16.4.2-2: subcarrier and `k₀` of the ACK/NACK resource field, for
3.75 kHz (`khz15 = false`) and 15 kHz. -/
@[req "REQ-36213-16.4.2-001"]
def ackResource (khz15 : Bool) (field : Fin 16) : Nat × Nat :=
  if khz15 then
    (field.val % 4, [13, 15, 17, 18].getD (field.val / 4) 0)
  else
    (38 + field.val % 8, if field.val < 8 then 13 else 21)

/-- Different field values give different resources. -/
theorem ackResource_injective (k : Bool) : Function.Injective (ackResource k) := by
  intro a b
  revert a b
  cases k <;> decide +kernel

/-- Where NPUSCH format 2 starts: after the `k₀' - 1` subframes following `n`, plus
`K_offset`. -/
def ackStart (n k0 kOffset : Nat) : Nat := n + k0 + kOffset - 1

/-- For an NTN cell, without `downlinkHARQ-FeedbackDisabledDCI-NB`, a process marked disabled
in the bitmap is acknowledged with ACK. -/
@[req "REQ-36213-16.4.2-002"]
def nbHarqAck (ntn disabledDciConfigured disabledByBitmap decoded : Bool) : Bool :=
  if ntn && !disabledDciConfigured && disabledByBitmap then true else decoded

end FiveGLean.TS36213.Nb
