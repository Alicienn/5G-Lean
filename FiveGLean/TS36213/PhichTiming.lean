/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Nat.ModEq
import FiveGLean.TS36213.HarqAckTdd

/-!
# TS 36.213 clauses 8.3, 8.3A, 8.7 and the PHICH timing of clause 9.1.2

Where, on which resource and when the HARQ-ACK of an uplink transmission is received (PHICH or AUL-DFI), how it is
delivered to higher layers, and uplink transmit antenna selection. The main results show that the
PHICH tables of clauses 8.3 and 9.1.2 are inverse to each other.
-/

namespace FiveGLean.TS36213.Ul

open HarqAck (isUplink)

/-! ### Which PHICH subframe (clause 9.1.2) -/

/-- `k_PHICH` of Tables 9.1.2-1 and 9.1.2-3 (the latter with `symPUSCH-UpPts-r14`): the PUSCH of
subframe `n` is acknowledged in subframe `n + k`. -/
def kPhich (sym : Bool) (c : Fin 7) (n : Nat) : Option Nat :=
  let row : List (Nat × Nat) :=
    if sym then
      match c with
      | 0 => [(1, 5), (2, 4), (3, 7), (4, 6), (6, 5), (7, 4), (8, 7), (9, 6)]
      | 1 => [(1, 5), (2, 4), (3, 6), (6, 5), (7, 4), (8, 6)]
      | 2 => [(1, 7), (2, 6), (6, 7), (7, 6)]
      | 3 => [(1, 7), (2, 6), (3, 6), (4, 6)]
      | 4 => [(1, 7), (2, 6), (3, 6)]
      | 5 => [(1, 7), (2, 6)]
      | 6 => [(1, 4), (2, 4), (3, 6), (4, 6), (6, 4), (7, 4), (8, 7)]
    else
      match c with
      | 0 => [(2, 4), (3, 7), (4, 6), (7, 4), (8, 7), (9, 6)]
      | 1 => [(2, 4), (3, 6), (7, 4), (8, 6)]
      | 2 => [(2, 6), (7, 6)]
      | 3 => [(2, 6), (3, 6), (4, 6)]
      | 4 => [(2, 6), (3, 6)]
      | 5 => [(2, 6)]
      | 6 => [(2, 4), (3, 6), (4, 6), (7, 4), (8, 7)]
  row.lookup (n % 10)

/-- `k` of Tables 8.3-1 and 8.3-2 in PHICH subframe `i`, plus the second resource of
configuration 0 in subframes 0 and 5, which is for the PUSCH of `i - 6`. -/
def phichPuschK (sym : Bool) (c : Fin 7) (i : Nat) : List Nat :=
  let row : List (Nat × List Nat) :=
    if sym then
      match c with
      | 0 => [(0, [7]), (1, [5, 4]), (5, [7]), (6, [5, 4])]
      | 1 => [(1, [5, 4]), (4, [6]), (6, [5, 4]), (9, [6])]
      | 2 => [(3, [7, 6]), (8, [7, 6])]
      | 3 => [(0, [6]), (8, [7, 6]), (9, [6])]
      | 4 => [(8, [7, 6]), (9, [6])]
      | 5 => [(8, [7, 6])]
      | 6 => [(0, [6, 4]), (1, [4]), (5, [7, 4]), (6, [4]), (9, [6])]
    else
      match c with
      | 0 => [(0, [7]), (1, [4]), (5, [7]), (6, [4])]
      | 1 => [(1, [4]), (4, [6]), (6, [4]), (9, [6])]
      | 2 => [(3, [6]), (8, [6])]
      | 3 => [(0, [6]), (8, [6]), (9, [6])]
      | 4 => [(8, [6]), (9, [6])]
      | 5 => [(8, [6])]
      | 6 => [(0, [6]), (1, [4]), (5, [7]), (6, [4]), (9, [6])]
  (row.lookup (i % 10)).getD [] ++
    (if c = 0 ∧ (i % 10 = 0 ∨ i % 10 = 5) then [6] else [])

/-- Every PUSCH subframe is acknowledged in a subframe whose PHICH table points back to it. -/
theorem kPhich_in_phichPuschK : ∀ (sym : Bool) (c : Fin 7), ∀ n < 10, ∀ k ∈ kPhich sym c n,
    k ∈ phichPuschK sym c ((n + k) % 10) := by
  decide +kernel

/-- Conversely every `k` of the PHICH tables is the delay of a PUSCH subframe. -/
theorem phichPuschK_complete : ∀ (sym : Bool) (c : Fin 7), ∀ i < 10, ∀ k ∈ phichPuschK sym c i,
    kPhich sym c ((i + 10 - k % 10) % 10) = some k := by
  decide +kernel

/-- Without UpPTS PUSCH, the PHICH delay exists exactly for uplink subframes. -/
theorem kPhich_iff_uplink : ∀ (c : Fin 7), ∀ n < 10,
    (kPhich false c n).isSome = isUplink c n := by
  decide +kernel

/-- Subframe structure of a serving cell. -/
inductive Fs where
  | fdd
  | tdd
  | laa
deriving DecidableEq, Repr

/-- The PHICH delay of a PUSCH in subframe `n`: `sched` is the cell that carries the PHICH and
`pusch` the cell of the PUSCH; `c` is the configuration of the TDD table. -/
@[req "REQ-36213-9.1.2-001"]
def phichDelay (sched pusch : Fs) (sym : Bool) (c : Fin 7) (n : Nat) : Option Nat :=
  match sched, pusch with
  | .fdd, .fdd => some 4
  | .tdd, .fdd => some 6
  | _, .tdd => kPhich sym c n
  | _, _ => none

/-- A cross-carrier FDD PUSCH scheduled from a TDD cell is acknowledged after 6 subframes, as
clause 8.3 states from the PHICH side. -/
theorem phichDelay_tdd_fdd (sym : Bool) (c : Fin 7) (n : Nat) :
    phichDelay .tdd .fdd sym c n = some 6 := rfl

/-- The configuration of the PHICH tables: the serving cell's own, or the UL-reference
configuration when the cells differ, with eIMTA, or for a TDD cell in FDD-TDD. -/
@[req "REQ-36213-9.1.2-002" "REQ-36213-9.1.2-003"]
def phichConfig (configsDiffer eimta fddTdd : Bool) (serving ulReference : Fin 7) : Fin 7 :=
  if configsDiffer || eimta || fddTdd then ulReference else serving

/-- With identical configurations, no eIMTA and a single duplex mode, the cell's own applies. -/
theorem phichConfig_same (serving ulReference : Fin 7) :
    phichConfig false false false serving ulReference = serving := rfl

/-- The cell carrying the PHICH of a secondary cell PUSCH sent after a random access response of
that cell: the secondary cell itself unless it is cross-carrier scheduled. -/
@[req "REQ-36213-9.1.2-004" "REQ-36213-9.1.2-005"]
def phichCell (crossScheduled : Bool) (scell schedulingCell : Nat) : Nat :=
  if crossScheduled then schedulingCell else scell

/-! ### PHICH resource (clause 9.1.2) -/

/-- Table 9.1.2-2: `n_DMRS` of the cyclic shift for DMRS field of the latest uplink grant of the
block, 0 without one. -/
@[req "REQ-36213-9.1.2-006"]
def nDmrs (latestCyclicShift : Option (Fin 8)) : Nat := (latestCyclicShift.map Fin.val).getD 0

/-- `I_PHICH`: 1 for TDD configuration 0 and a PUSCH in subframe 4 or 9. -/
def iPhich (c : Fin 7) (n : Nat) : Nat := if c = 0 ∧ (n % 10 = 4 ∨ n % 10 = 9) then 1 else 0

/-- The second PHICH resource of configuration 0 is exactly that of the PUSCH subframes
acknowledged after 6 subframes. -/
theorem iPhich_iff : ∀ n < 10, (iPhich 0 n = 1 ↔ kPhich false 0 n = some 6) := by
  decide +kernel

/-- `(n_group, n_seq)` of the PHICH of a PUSCH whose lowest resource block is `iPrb` (plus 1 for
the second block), with `nGroup` PHICH groups and spreading factor `nSf`. -/
def phichResource (nGroup nSf iPrb d iP : Nat) : Nat × Nat :=
  ((iPrb + d) % nGroup + iP * nGroup, (iPrb / nGroup + d) % (2 * nSf))

/-- PUSCH allocations starting on different blocks, with the same cyclic shift, get different
PHICH resources, within a range of `2 · N_SF · N_group` blocks. -/
theorem phichResource_injective (g s i j d ip : Nat) (hg : 0 < g) (hi : i < 2 * s * g)
    (hj : j < 2 * s * g) (h : phichResource g s i d ip = phichResource g s j d ip) : i = j := by
  simp only [phichResource, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hr : i % g = j % g := by
    have : (i + d) % g = (j + d) % g := by omega
    exact Nat.ModEq.add_right_cancel' d this
  have hqi : i / g < 2 * s := (Nat.div_lt_iff_lt_mul hg).mpr hi
  have hqj : j / g < 2 * s := (Nat.div_lt_iff_lt_mul hg).mpr hj
  have hq : i / g = j / g := by
    have := Nat.ModEq.add_right_cancel' d (show (i / g + d) % (2 * s) = (j / g + d) % (2 * s)
      from h2)
    exact Nat.ModEq.eq_of_lt_of_lt this hqi hqj
  rw [← Nat.div_add_mod i g, ← Nat.div_add_mod j g, hr, hq]

/-! ### Delivery of the HARQ-ACK (clause 8.3) -/

/-- Reasons for which the UE is not expected to receive a PHICH. -/
structure NoPhich where
  blce : Bool := false
  laaUl : Bool := false
  shortProcessing : Bool := false
  shortTti : Bool := false
  endcTdmPattern : Bool := false

/-- Whether a PHICH is expected for a transport block. -/
def NoPhich.expected (r : NoPhich) : Bool :=
  !(r.blce || r.laaUl || r.shortProcessing || r.shortTti || r.endcTdmPattern)

/-- ACK (`true`) or NACK delivered to higher layers for a transport block in subframe `i`:
`present` says whether a PHICH resource for it exists, `disabled` whether a grant of the
subframe disables the block. -/
@[req "REQ-36213-8.3-002" "REQ-36213-8.3-003" "REQ-36213-8.3-004" "REQ-36213-8.3-006"]
def phichIndication (expected present ackDecoded disabled : Bool) : Bool :=
  !expected || !present || ackDecoded || disabled

/-- A NACK is delivered only when an expected and present PHICH is not decoded as ACK and the
block is not disabled. -/
@[req "REQ-36213-8.3-005"]
theorem phichIndication_nack (e p a d : Bool) :
    phichIndication e p a d = false ↔ e = true ∧ p = true ∧ a = false ∧ d = false := by
  revert e p a d
  decide

/-- With an EN-DC or NE-DC TDM pattern on an FDD cell, ACK is delivered for every block. -/
@[req "REQ-36213-8.3-001"]
theorem phichIndication_endc (r : NoPhich) (h : r.endcTdmPattern = true) (p a d : Bool) :
    phichIndication r.expected p a d = true := by
  simp [phichIndication, NoPhich.expected, h]

/-! ### Autonomous uplink feedback (clause 8.3A) -/

/-- The HARQ-ACK of AUL-DFI delivered to higher layers: only processes configured for
autonomous transmission, with the bit of each. -/
@[req "REQ-36213-8.3A-001"]
def aulDeliver (configured : List Nat) (bit : Nat → Bool) : List (Nat × Bool) :=
  configured.map fun p => (p, bit p)

/-- A process that is not configured for autonomous transmission is never reported. -/
theorem aulDeliver_only_configured (configured : List Nat) (bit : Nat → Bool) (p : Nat)
    (b : Bool) (h : (p, b) ∈ aulDeliver configured bit) : p ∈ configured := by
  simp only [aulDeliver, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨q, hq, rfl, _⟩ := h
  exact hq

/-- A TPMI of AUL-DFI applies to autonomous transmissions from 4 subframes later and keeps the
number of layers. -/
@[req "REQ-36213-8.3A-003"]
def aulTpmiValid (received transmission layers newLayers : Nat) : Bool :=
  decide (received + 4 ≤ transmission) && decide (newLayers = layers)

/-! ### Transmit antenna selection (clause 8.7) -/

/-- The UE port of the PUSCH of subframe `n`: port 0 without selection, else the port of the most
recent DCI format 0 command received in subframe `n - 4` or earlier. `commands` lists
`(subframe, port)` in order of reception. -/
@[req "REQ-36213-8.7-001" "REQ-36213-8.7-002"]
def antennaPort (closedLoop : Bool) (commands : List (Nat × Fin 2)) (n : Nat) : Fin 2 :=
  if closedLoop then
    ((commands.filter fun c => decide (c.1 + 4 ≤ n)).getLast?.map Prod.snd).getD 0
  else 0

/-- Commands received less than 4 subframes before `n` do not change the port. -/
theorem antennaPort_ignores_late (commands late : List (Nat × Fin 2)) (n : Nat)
    (h : ∀ c ∈ late, n < c.1 + 4) :
    antennaPort true (commands ++ late) n = antennaPort true commands n := by
  have : late.filter (fun c => decide (c.1 + 4 ≤ n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    have := h c hc
    simp only [decide_eq_true_eq]
    omega
  simp [antennaPort, this]

/-- Cells of bands switched together are commanded the same port in a subframe. -/
@[req "REQ-36213-8.7-003"]
def samePortAcross (ports : List (Fin 2)) : Bool := ports.all fun p => ports.head? == some p

end FiveGLean.TS36213.Ul
