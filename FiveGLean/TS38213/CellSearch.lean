/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 4.1 and 4.3: cell search and secondary cell activation

Positions of candidate SS/PBCH blocks in a half frame (Cases A to G), the candidate index
read from the PBCH, the transmitted blocks of `ssb-PositionsInBurst`, the discovery burst
window and quasi co-location of shared spectrum operation, and the slot of SCell
activation actions. Frequencies are in MHz.
-/

namespace FiveGLean.TS38213.CellSearch

/-- The SS/PBCH block cases, by SCS (15, 30, 30, 120, 240, 480, 960 kHz). -/
inductive Case | A | B | C | D | E | F | G
  deriving DecidableEq, Repr

/-- First symbols of the candidate blocks in one group, and the group stride: the block with
offset `o` of group `n` starts at symbol `o + stride * n`. -/
@[req "REQ-38213-4.1-008" "REQ-38213-4.1-013" "REQ-38213-4.1-016"]
def patternA : Case → List Nat × Nat
  | .A => ([2, 8], 14)
  | .B => ([4, 8, 16, 20], 28)
  | .C => ([2, 8], 14)
  | c => patternHigh c
where
  /-- The patterns of 120 kHz and above. -/
  patternHigh : Case → List Nat × Nat
    | .D => ([4, 8, 16, 20], 28)
    | .E => ([8, 12, 16, 20, 32, 36, 40, 44], 56)
    | _ => ([2, 9], 14)

/-- The patterns of Cases D to G. -/
@[req "REQ-38213-4.1-025" "REQ-38213-4.1-027" "REQ-38213-4.1-029" "REQ-38213-4.1-031"]
theorem pattern_high : patternA .D = ([4, 8, 16, 20], 28) ∧
    patternA .E = ([8, 12, 16, 20, 32, 36, 40, 44], 56) ∧ patternA .F = ([2, 9], 14) ∧
    patternA .G = ([2, 9], 14) := by
  decide

/-- Carrier conditions of a serving cell. -/
structure Carrier where
  freqMhz : Nat
  shared : Bool
  paired : Bool
  deriving DecidableEq, Repr

/-- The values of `n` of Cases A and B. -/
@[req "REQ-38213-4.1-010" "REQ-38213-4.1-011" "REQ-38213-4.1-012" "REQ-38213-4.1-014"]
def groupsAB (c : Case) (k : Carrier) : List Nat :=
  match c with
  | .A => if k.shared then List.range 5 else if k.freqMhz ≤ 3000 then [0, 1] else List.range 4
  | _ => if k.freqMhz ≤ 3000 then [0] else [0, 1]

/-- The values of `n` of Case C: for paired spectrum (and no shared access) the threshold
is 3 GHz, for unpaired 1.88 GHz; with shared access ten groups. -/
@[req "REQ-38213-4.1-019" "REQ-38213-4.1-020" "REQ-38213-4.1-022" "REQ-38213-4.1-023"]
def groupsC (k : Carrier) : List Nat :=
  if k.shared then List.range 10
  else if k.paired then (if k.freqMhz ≤ 3000 then [0, 1] else List.range 4)
  else if k.freqMhz < 1880 then [0, 1] else List.range 4

/-- The values of `n` of Cases D and E in FR2. -/
@[req "REQ-38213-4.1-024" "REQ-38213-4.1-026" "REQ-38213-4.1-028"]
def groupsDE (c : Case) : List Nat :=
  if c = .D then [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18]
  else [0, 1, 2, 3, 5, 6, 7, 8]

/-- All values of `n` of a case on a carrier. -/
@[req "REQ-38213-4.1-015" "REQ-38213-4.1-030" "REQ-38213-4.1-032"]
def groups (c : Case) (k : Carrier) : List Nat :=
  match c with
  | .A | .B => groupsAB c k
  | .C => groupsC k
  | .D | .E => groupsDE c
  | .F | .G => List.range 32

/-- First symbols of the candidate SS/PBCH blocks of a half frame, in increasing order;
their positions in the list are the candidate indexes. -/
@[req "REQ-38213-4.1-007" "REQ-38213-4.1-037"]
def candidates (c : Case) (k : Carrier) : List Nat :=
  (groups c k).flatMap fun n => (patternA c).1.map (· + (patternA c).2 * n)

/-- `L̄max`, the number of candidate blocks. -/
def lMaxBar (c : Case) (k : Carrier) : Nat := (candidates c k).length

/-- Carriers that select every branch of the group lists. -/
def sampleCarriers : List Carrier :=
  [⟨1000, false, true⟩, ⟨2000, false, false⟩, ⟨3500, false, true⟩, ⟨3500, false, false⟩,
    ⟨5000, true, false⟩, ⟨28000, false, false⟩]

/-- The first symbols are strictly increasing and every block (four symbols) fits in the
slots of a half frame (`5 · 2^mu` slots). -/
theorem candidates_wf : ∀ x ∈ [(Case.A, 0), (.B, 1), (.C, 1), (.D, 3), (.E, 4), (.F, 5), (.G, 6)],
    ∀ k ∈ sampleCarriers, (candidates x.1 k).Pairwise (· < ·) ∧
      ∀ s ∈ candidates x.1 k, s + 4 ≤ 5 * 2 ^ x.2 * 14 := by
  decide +kernel

/-- Maximum number of SS/PBCH block indexes: `L̄max`, except 8 on shared spectrum in FR1
for `L̄max = 10` (15 kHz) or 20 (30 kHz). -/
@[req "REQ-38213-4.1-038" "REQ-38213-4.1-039" "REQ-38213-4.1-050"]
def lMax (sharedFr1 : Bool) (lbar : Nat) : Nat :=
  if sharedFr1 && (lbar == 10 || lbar == 20) then 8 else lbar

/-- Number of low bits of the candidate index given by the PBCH DM-RS sequence, and of high
bits given by PBCH payload bits. -/
@[req "REQ-38213-4.1-040" "REQ-38213-4.1-041"]
def dmrsBits (lbar : Nat) : Nat := if lbar = 4 then 2 else 3

@[req "REQ-38213-4.1-042" "REQ-38213-4.1-043" "REQ-38213-4.1-044"]
def payloadBits (lbar : Nat) : Nat :=
  match lbar with
  | 10 => 1
  | 20 => 2
  | 64 => 3
  | _ => 0

/-- Candidate index from the DM-RS part `lsb` and the payload part `msb`. -/
def candidateIndex (lbar lsb msb : Nat) : Nat := msb * 2 ^ dmrsBits lbar + lsb

/-- The two parts are recovered from the index. -/
theorem candidateIndex_parts (lbar lsb msb : Nat) (h : lsb < 2 ^ dmrsBits lbar) :
    candidateIndex lbar lsb msb % 2 ^ dmrsBits lbar = lsb ∧
      candidateIndex lbar lsb msb / 2 ^ dmrsBits lbar = msb := by
  have hp : 0 < 2 ^ dmrsBits lbar := Nat.two_pow_pos _
  unfold candidateIndex
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add]

/-- Period in ms of the half frames with SS/PBCH blocks that a UE assumes: the configured
one, else 5 ms; in initial cell selection 20 ms, or 160 ms for NTN. -/
@[req "REQ-38213-4.1-045" "REQ-38213-4.1-046" "REQ-38213-4.1-048" "REQ-38213-4.1-049"]
def halfFramePeriodMs (initialSelection ntn : Bool) (configured : Option Nat) : Nat :=
  if initialSelection then (if ntn then 160 else 20) else configured.getD 5

/-- Transmitted block indexes of the bitmap `ssb-PositionsInBurst`: MSB `k` set means the
block of index `k - 1` may be transmitted. -/
@[req "REQ-38213-4.1-056"]
def transmitted (bits : List Bool) : List Nat :=
  (List.range bits.length).filter fun i => bits.getD i false

/-- Transmitted indexes from `inOneGroup` (8 positions) and `groupPresence`: group `m`
(from 1) and position `k` give index `8 (m - 1) + k - 1`. -/
@[req "REQ-38213-4.1-057"]
def transmittedGrouped (inOne groupPresence : List Bool) : List Nat :=
  (transmitted groupPresence).flatMap fun m => (transmitted inOne).map (8 * m + ·)

theorem transmitted_lt (bits : List Bool) : ∀ i ∈ transmitted bits, i < bits.length := by
  intro i h
  exact List.mem_range.1 (List.mem_filter.1 h).1

/-- Duration of the discovery burst window in half milliseconds: configured, else a half
frame (5 ms). -/
@[req "REQ-38213-4.1-051" "REQ-38213-4.1-052" "REQ-38213-4.1-053" "REQ-38213-4.1-054"]
def discoveryWindowHalfMs (configured : Option Nat) : Nat := configured.getD 10

/-- Two candidate blocks are quasi co-located when their values modulo `N_SSB^QCL` agree
(the DM-RS sequence index in FR1, the candidate index in FR2-2). -/
@[req "REQ-38213-4.1-058" "REQ-38213-4.1-059" "REQ-38213-4.1-069" "REQ-38213-4.1-070"]
def quasiColocated (nQcl a b : Nat) : Bool := a % nQcl == b % nQcl

/-- In a discovery burst window at most `N_SSB^QCL` blocks are sent, and at most one per
block index. -/
@[req "REQ-38213-4.1-055" "REQ-38213-4.1-060" "REQ-38213-4.1-071"]
def windowOk (nQcl : Nat) (sent : List Nat) : Bool :=
  decide (sent.length ≤ nQcl) && decide (sent.map (· % nQcl)).Nodup

/-- A valid window never holds two quasi co-located blocks. -/
theorem windowOk_distinct (n : Nat) (sent : List Nat) (h : windowOk n sent = true) :
    (sent.map (· % n)).Nodup := by
  simp only [windowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Table 4.1-1 (FR1): `N_SSB^QCL` from `subCarrierSpacingCommon` (`false`: scs15or60) and
the LSB of `ssb-SubcarrierOffset`. -/
@[req "REQ-38213-4.1-065" "REQ-38213-4.1-066" "REQ-38213-4.1-067" "REQ-38213-4.1-068"]
def qclFr1 (scs30or120 lsb : Bool) : Nat :=
  match scs30or120, lsb with
  | false, false => 1
  | false, true => 2
  | true, false => 4
  | true, true => 8

/-- Table 4.1-2 (FR2-2). -/
@[req "REQ-38213-4.1-076" "REQ-38213-4.1-077"]
def qclFr22 (scs30or120 : Bool) : Nat := if scs30or120 then 64 else 32

/-- Without shared spectrum access in FR2-2 the MIB indicates `scs30or120`. -/
@[req "REQ-38213-4.1-078"]
def mibFr22Ok (shared scs30or120 : Bool) : Bool := shared || scs30or120

/-- From the MIB: a CORESET for Type0-PDCCH is present if `k_SSB < 24` (FR1) or `< 12`
(FR2). -/
@[req "REQ-38213-4.1-079"]
def coreset0Present (fr1 : Bool) (kSsb : Nat) : Bool := decide (kSsb < if fr1 then 24 else 12)

/-! ### SCell activation timing (clause 4.3) -/

/-- Earliest slot (of the PUCCH numerology) for the actions of an activation command
received in a PDSCH ending in slot `n`, with HARQ-ACK in slot `n + m`: `n + k` with
`k = m + 3 N_slot^{subframe,mu} + 1`. -/
@[req "REQ-38213-4.3-001" "REQ-38213-4.3-005"]
def activationSlot (n m mu : Nat) : Nat := n + (m + 3 * 2 ^ mu + 1)

/-- The activation actions come at least 3 ms after the HARQ-ACK slot. -/
theorem activationSlot_after_ack (n m mu : Nat) :
    n + m + 3 * 2 ^ mu < activationSlot n m mu := by
  unfold activationSlot; omega

/-- CSI reporting actions of an inactive serving cell are applied in the first later slot
where it is active. -/
@[req "REQ-38213-4.3-002" "REQ-38213-4.3-004"]
def csiActionSlot (k : Nat) (activeSlots : List Nat) : Option Nat := activeSlots.find? (k ≤ ·)

end FiveGLean.TS38213.CellSearch
