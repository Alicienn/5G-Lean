/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Frame
import FiveGLean.TS38211.Prach

/-!
# TS 36.211 clause 5.7: physical random access channel

Preamble formats (Table 5.7.1-1), the configurations of Tables 5.7.1-2 (FDD) and 5.7.1-3 (TDD),
resource allocation in time and frequency, and the cyclic shifts of the preambles. The
Zadoff-Chu construction, the `N_CS` values of Table 5.7.2-2 and the restricted sets are the
long-sequence ones of TS 38.211 clause 6.3.3.1, which are reused. Tables were read from the
rendered document.
-/

namespace FiveGLean.TS36211.Prach

/-- Sequence length: 839 for formats 0 to 3, 139 for format 4 (Table 5.7.2-1). -/
def nZc (format : Nat) : Nat := if format = 4 then 139 else 839

/-- `(T_CP, T_SEQ)` of a preamble format in `T_s` (Table 5.7.1-1). -/
def preambleTiming : Nat → Option (Nat × Nat)
  | 0 => some (3168, 24576)
  | 1 => some (21024, 24576)
  | 2 => some (6240, 2 * 24576)
  | 3 => some (21024, 2 * 24576)
  | 4 => some (448, 4096)
  | _ => none

/-- Subframes a preamble of formats 0 to 3 occupies. -/
def preambleSubframes (format : Nat) : Nat :=
  if format = 0 then 1 else if format = 3 then 3 else 2

/-- Formats 0 to 3 fit in their subframes with a guard time, and format 4 fits in the `4832 T_s`
before the end of the UpPTS. -/
theorem preamble_fits :
    (∀ f < 4, ∀ t ∈ preambleTiming f, t.1 + t.2 < preambleSubframes f * Frame.subframeTs) ∧
    (∀ t ∈ preambleTiming 4, t.1 + t.2 ≤ 4832) := by decide

/-- Start of the preamble relative to the uplink subframe (formats 0 to 3, `N_TA = 0`). -/
@[req "REQ-36211-5.7.1-001"]
def startFormat03 (subframeStart : Nat) : Nat := subframeStart

/-- Format 4 starts `4832 T_s` before the end of the UpPTS; formats 0 to 3 at the start of the
subframe. -/
@[req "REQ-36211-5.7.1-004"]
def preambleStart (format subframeStart upPtsEnd : Nat) : Nat :=
  if format = 4 then upPtsEnd - 4832 else startFormat03 subframeStart

/-! ## Frame structure type 1 configurations (Table 5.7.1-2) -/

/-- `(even frames only, subframes)` by configuration index modulo 16. -/
def fddPatterns : List (Bool × List Nat) :=
  [(true, [1]), (true, [4]), (true, [7]), (false, [1]), (false, [4]), (false, [7]),
   (false, [1, 6]), (false, [2, 7]), (false, [3, 8]), (false, [1, 4, 7]), (false, [2, 5, 8]),
   (false, [3, 6, 9]), (false, [0, 2, 4, 6, 8]), (false, [1, 3, 5, 7, 9]),
   (false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (true, [9])]

/-- `(format, even only, subframes)` of configuration `c`; `none` for the N/A indices. -/
def fddConfig (c : Nat) : Option (Nat × Bool × List Nat) :=
  if [30, 46, 60, 61, 62].contains c then none
  else if c < 64 then (fddPatterns[c % 16]?).map fun p => (c / 16, p.1, p.2) else none

/-- Configurations for which the UE may assume, for handover, a frame offset below
`153600 T_s` (half a frame). -/
@[req "REQ-36211-5.7.1-002"]
def fddHandoverConfigs : List Nat :=
  [0, 1, 2, 15, 16, 17, 18, 31, 32, 33, 34, 47, 48, 49, 50, 63]

/-- These are exactly the configurations using even frames only. -/
theorem fddHandover_iff_evenOnly :
    ∀ c < 64, c ∈ fddHandoverConfigs ↔ (fddConfig c).any (fun x => x.2.1) = true := by
  decide +kernel

/-- At most one random access resource per subframe: subframes of a configuration are
distinct. -/
theorem fdd_subframes_distinct : ∀ c < 64, ∀ x ∈ fddConfig c, x.2.2.Nodup := by
  decide +kernel

/-! ## Frame structure type 2 configurations (Table 5.7.1-3) -/

/-- `(format, density × 2, version)` of configurations 0 to 57. -/
def tddTable : List (Nat × Nat × Nat) :=
  let block (f : Nat) (l : List (Nat × Nat)) := l.map fun p => (f, p.1, p.2)
  block 0 [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (4, 0), (4, 1), (4, 2), (6, 0),
    (6, 1), (6, 2), (8, 0), (8, 1), (8, 2), (10, 0), (10, 1), (10, 2), (12, 0), (12, 1)] ++
  block 1 [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (4, 0), (6, 0), (8, 0), (10, 0), (12, 0)] ++
  block 2 [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (4, 0), (6, 0), (8, 0), (10, 0), (12, 0)] ++
  block 3 [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (4, 0), (6, 0), (8, 0)] ++
  block 4 [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (4, 0), (6, 0), (8, 0), (10, 0), (12, 0)]

theorem tddTable_length : tddTable.length = 58 := by decide

/-- TDD configurations allowing the handover assumption: a fixed list, plus 51 and 53 to 57 in
uplink-downlink configurations 3 to 5. -/
@[req "REQ-36211-5.7.1-003"]
def tddHandoverOk (cfg udCfg : Nat) : Bool :=
  [0, 1, 2, 20, 21, 22, 30, 31, 32, 40, 41, 42, 48, 49, 50].contains cfg ||
    ([51, 53, 54, 55, 56, 57].contains cfg && [3, 4, 5].contains udCfg)

/-- Outside the uplink-downlink specific part the list is exactly the configurations of density
0.5 per 10 ms. -/
theorem tddHandover_iff_halfDensity :
    ∀ c < 58, tddHandoverOk c 0 = (tddTable[c]?).any fun x => x.2.1 == 1 := by decide +kernel

/-! ## Allocation of opportunities and frequency multiplexing -/

/-- Opportunity `i` of a configuration with `timeSlots` non-overlapping time positions: time
first, then frequency. -/
@[req "REQ-36211-5.7.1-005"]
def opportunity (timeSlots i : Nat) : Nat × Nat := (i / timeSlots, i % timeSlots)

/-- Frequency multiplexing is used only when time multiplexing is not sufficient. -/
theorem opportunity_time_first (timeSlots i : Nat) (h : i < timeSlots) :
    (opportunity timeSlots i).1 = 0 := by simp [opportunity, Nat.div_eq_of_lt h]

theorem opportunity_inj (t i j : Nat) (e : opportunity t i = opportunity t j) : i = j := by
  simp only [opportunity, Prod.mk.injEq] at e
  rw [← Nat.div_add_mod i t, ← Nat.div_add_mod j t, e.1, e.2]

/-- First resource block of the opportunity with frequency index `f_RA`, formats 0 to 3. -/
@[req "REQ-36211-5.7.1-006"]
def nPrb03 (nUlRb offset fRa : Nat) : Nat :=
  if fRa % 2 = 0 then offset + 6 * (fRa / 2) else nUlRb - 6 - offset - 6 * (fRa / 2)

/-- Format 4: hops between the two ends of the band. -/
@[req "REQ-36211-5.7.1-007"]
def nPrb4 (nUlRb fRa nf nSp t1 : Nat) : Nat :=
  if (nf % 2 * (2 - nSp) + t1) % 2 = 0 then 6 * fRa else nUlRb - 6 * (fRa + 1)

/-- Low and high opportunities mirror each other when the offset is zero. -/
theorem nPrb03_mirror (N k : Nat) :
    nPrb03 N 0 (2 * k + 1) = N - 6 - nPrb03 N 0 (2 * k) := by
  unfold nPrb03
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  have h3 : 2 * k % 2 = 0 := by omega
  have h4 : 2 * k / 2 = k := by omega
  simp [h1, h2, h3, h4]

/-! ## Preamble sequences (clause 5.7.2) -/

/-- `N_CS` of preamble format 4 by `zeroCorrelationZoneConfig` (Table 5.7.2-3). -/
def nCs4 : Nat → Option Nat
  | 0 => some 2
  | 1 => some 4
  | 2 => some 6
  | 3 => some 8
  | 4 => some 10
  | 5 => some 12
  | 6 => some 15
  | _ => none

/-- The kind of cyclic shift set. -/
inductive SetKind | unrestricted | restrictedA | restrictedB
  deriving DecidableEq, Repr

/-- `N_CS` from Table 5.7.2-2 (formats 0 to 3) or 5.7.2-3 (format 4), selected by the
`zeroCorrelationZoneConfig` of the preamble set. -/
@[req "REQ-36211-5.7.2-001"]
def nCs (format : Nat) (kind : SetKind) (zczc : Nat) : Option Nat :=
  if format = 4 then nCs4 zczc
  else do
    let r ← TS38211.Prach.nCsTable5[zczc]?
    match kind with
    | .unrestricted => some r.1
    | .restrictedA => r.2.1
    | .restrictedB => r.2.2

/-- Preamble set 2 always uses restricted set type B; for set 1 the High-speed-flag selects type
A or the unrestricted set. -/
@[req "REQ-36211-5.7.2-002"]
def setKind (set2 highSpeedFlag : Bool) : SetKind :=
  if set2 then .restrictedB else if highSpeedFlag then .restrictedA else .unrestricted

/-- Every `N_CS` of Table 5.7.2-3 is shorter than the format 4 sequence. -/
theorem nCs4_lt : ∀ z < 7, ∀ n ∈ nCs4 z, n < nZc 4 := by decide

end FiveGLean.TS36211.Prach
