/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38202.Model

/-!
# TS 38.202 clause 6: simultaneous physical channels and signals

The tables of clause 6 are encoded as data, and the supported combinations as executable
checks: a combination is supported if it is included in one of the rows of the combination
table, for the numbers of carriers and cell groups and the capabilities of the UE. "Any
subset of the combinations is also supported" then holds by construction and is proved.
-/

namespace FiveGLean.TS38202

open TS38201

/-! ## Notation (6) -/

/-- Carrier and group counts. `p`: uplink carriers for physical channels, `pSrs` (`p'`):
uplink carriers for SRS, `q`: downlink carriers, `j`: cell groups, `k`: PUCCH groups. -/
@[req "REQ-38202-6-003" "REQ-38202-6-004" "REQ-38202-6-005" "REQ-38202-6-006"]
structure Carriers where
  p : Nat
  pSrs : Nat
  q : Nat
  j : Nat
  /-- Number of PUCCH groups. -/
  k : Nat
  deriving DecidableEq, Repr

@[req "REQ-38202-6-007" "REQ-38202-6-001" "REQ-38202-6-002"]
def Carriers.single : Carriers := ⟨1, 1, 1, 1, 1⟩

/-! ## Uplink (6.1) -/

/-- Uplink "Transmission Types" (Table 6.1-1). -/
inductive UlType | a | b | c | d
  deriving DecidableEq, Repr

/-- Physical channel or sounding reference signal of a transmission type. -/
inductive UlSignal | channel (c : PhyChannel) | srs
  deriving DecidableEq, Repr

/-- Type A: PRACH, RACH. -/
@[req "REQ-38202-6.1-010" "REQ-38202-6.1-011" "REQ-38202-6.1-012"]
def ulRowA : UlSignal × Option TransportChannel := (.channel .prach, some .rach)

/-- Type B: PUCCH. -/
@[req "REQ-38202-6.1-013" "REQ-38202-6.1-014" "REQ-38202-6.1-015"]
def ulRowB : UlSignal × Option TransportChannel := (.channel .pucch, none)

/-- Type C: PUSCH, UL-SCH. -/
@[req "REQ-38202-6.1-016" "REQ-38202-6.1-017" "REQ-38202-6.1-018"]
def ulRowC : UlSignal × Option TransportChannel := (.channel .pusch, some .ulSch)

/-- Type D: SRS. -/
@[req "REQ-38202-6.1-019" "REQ-38202-6.1-020" "REQ-38202-6.1-021"]
def ulRowD : UlSignal × Option TransportChannel := (.srs, none)

def UlType.row : UlType → UlSignal × Option TransportChannel
  | .a => ulRowA | .b => ulRowB | .c => ulRowC | .d => ulRowD

/-- The transport channels of Table 6.1-1 are carried by the physical channel of the same
row. -/
theorem ulRow_consistent (t : UlType) (tc : TransportChannel) (h : t.row.2 = some tc) :
    t.row.1 = .channel (physicalChannel tc) := by
  cases t <;> simp [UlType.row, ulRowA, ulRowB, ulRowC, ulRowD] at h <;> subst h <;> rfl

/-- UE capabilities for parallel uplink transmission. -/
structure UlCapability where
  interBandCa : Bool := false
  parallelPucchPusch : Bool := false
  /-- Up to two PUSCHs within the same active uplink BWP. -/
  twoPuschPerBwp : Bool := false
  /-- One of the uplink carriers is a supplementary uplink. -/
  sul : Bool := false
  deriving DecidableEq, Repr

/-- Largest number of simultaneous PUSCHs on `p` carriers: `Σ m_i` with `m_i` 1 or 2
(Note 10), one carrier fewer with a supplementary uplink (Note 4). -/
def maxPusch (cap : UlCapability) (p : Nat) : Nat :=
  (p - (if cap.sul then 1 else 0)) * (if cap.twoPuschPerBwp then 2 else 1)

/-- Bounds of one row of Table 6.1-2: maximal number of each transmission type. -/
structure UlBound where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  deriving DecidableEq, Repr

/-- Rows with one transmission type: `j x A`, `k x B`, `(Σ m_i) x C`, `p' x D`. -/
@[req "REQ-38202-6.1-025" "REQ-38202-6.1-026" "REQ-38202-6.1-027" "REQ-38202-6.1-028"]
def ulSingleRows (n : Carriers) (cap : UlCapability) : List UlBound :=
  [{ a := n.j }, { b := n.k }, { c := maxPusch cap n.p }, { d := n.pSrs }]

/-- PRACH with PUCCH, PUSCH or SRS, inter-band carrier aggregation only (Note 6). -/
@[req "REQ-38202-6.1-029" "REQ-38202-6.1-030" "REQ-38202-6.1-031"]
def ulPrachRows (n : Carriers) (cap : UlCapability) : List UlBound :=
  if cap.interBandCa then
    [{ a := n.j, b := n.k }, { a := n.j, c := maxPusch cap n.p }, { a := n.j, d := n.pSrs }]
  else []

/-- PUCCH with PUSCH in different PUCCH groups (`k̂ < k`, Note 8), or in the same group
with inter-band carrier aggregation and the capability (Note 9). -/
@[req "REQ-38202-6.1-032" "REQ-38202-6.1-033"]
def ulPucchPuschRows (n : Carriers) (cap : UlCapability) : List UlBound :=
  [{ b := n.k - 1, c := maxPusch cap n.p }] ++
  (if cap.interBandCa && cap.parallelPucchPusch then [{ b := 1, c := maxPusch cap n.p }] else [])

/-- SRS with PUCCH or PUSCH, inter-band carrier aggregation only (Note 7). -/
@[req "REQ-38202-6.1-034" "REQ-38202-6.1-035"]
def ulSrsRows (n : Carriers) (cap : UlCapability) : List UlBound :=
  if cap.interBandCa then [{ b := n.k, d := n.pSrs }, { c := maxPusch cap n.p, d := n.pSrs }]
  else []

/-- Table 6.1-2. -/
def ulRows (n : Carriers) (cap : UlCapability) : List UlBound :=
  ulSingleRows n cap ++ ulPrachRows n cap ++ ulPucchPuschRows n cap ++ ulSrsRows n cap

def UlBound.covers (r x : UlBound) : Bool := x.a ≤ r.a && x.b ≤ r.b && x.c ≤ r.c && x.d ≤ r.d

/-- Whether the UE can send the numbers `x` of each transmission type at the same time. -/
@[req "REQ-38202-6.1-001" "REQ-38202-6.1-002" "REQ-38202-6.1-003"]
def ulSupported (n : Carriers) (cap : UlCapability) (x : UlBound) : Bool :=
  (ulRows n cap).any (·.covers x)

/-- Sending fewer signals than a supported combination is supported. -/
theorem ulSupported_mono (n : Carriers) (cap : UlCapability) (x y : UlBound)
    (h : x.covers y = true) (hx : ulSupported n cap x = true) : ulSupported n cap y = true := by
  unfold ulSupported at *
  rw [List.any_eq_true] at *
  obtain ⟨r, hr, hc⟩ := hx
  refine ⟨r, hr, ?_⟩
  simp [UlBound.covers] at h hc ⊢
  omega

/-- Without inter-band carrier aggregation and with a single PUCCH group, PRACH and SRS are
sent alone and PUCCH is never sent with PUSCH. -/
theorem ul_no_parallel (n : Carriers) (cap : UlCapability) (x : UlBound)
    (hca : cap.interBandCa = false) (hk : n.k = 1) (hx : ulSupported n cap x = true) :
    (x.a = 0 ∨ x.b = 0 ∧ x.c = 0 ∧ x.d = 0) ∧ (x.d = 0 ∨ x.b = 0 ∧ x.c = 0) ∧
      (x.b = 0 ∨ x.c = 0) := by
  unfold ulSupported at hx
  rw [List.any_eq_true] at hx
  obtain ⟨r, hr, hc⟩ := hx
  simp [ulRows, ulSingleRows, ulPrachRows, ulPucchPuschRows, ulSrsRows, hca, hk] at hr
  simp [UlBound.covers] at hc
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at hc <;> omega

/-! ## Downlink (6.2) -/

/-- Downlink "Reception Types" (Table 6.2-1). -/
inductive RxType
  | a | b | c0 | c1 | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | e | f0 | f1 | f2 | g | h
  | j0 | j1 | j2 | k | l0 | l1 | m | n | o | p | q
  deriving DecidableEq, Repr

/-- Physical channels of a reception type. -/
inductive RxChannels | pbch | pdcch | pdcchPdsch
  deriving DecidableEq, Repr

/-- Monitored RNTIs. -/
inductive Rnti
  | si | p | ra | tc | msgB | c | cs | mcsC | g | gCs | mcch | multicastMcch | sfi | int
  | tpcPusch | tpcPucch | tpcSrs | spCsi | sl | slCs | slSpsV | ps | ai | ci | pei
  deriving DecidableEq, Repr

/-- A row of Table 6.2-1. -/
structure RxRow where
  channels : RxChannels
  rntis : List Rnti
  transport : Option TransportChannel
  deriving DecidableEq, Repr

@[req "REQ-38202-6.2-014" "REQ-38202-6.2-015" "REQ-38202-6.2-016" "REQ-38202-6.2-017"]
def rxRowA : RxRow := ⟨.pbch, [], some .bch⟩

@[req "REQ-38202-6.2-018" "REQ-38202-6.2-019" "REQ-38202-6.2-020" "REQ-38202-6.2-021"]
def rxRowB : RxRow := ⟨.pdcchPdsch, [.si], some .dlSch⟩

@[req "REQ-38202-6.2-022" "REQ-38202-6.2-023" "REQ-38202-6.2-024" "REQ-38202-6.2-025"]
def rxRowC0 : RxRow := ⟨.pdcch, [.p], none⟩

@[req "REQ-38202-6.2-026" "REQ-38202-6.2-027" "REQ-38202-6.2-028" "REQ-38202-6.2-029"]
def rxRowC1 : RxRow := ⟨.pdcchPdsch, [.p], some .pch⟩

@[req "REQ-38202-6.2-030" "REQ-38202-6.2-031" "REQ-38202-6.2-032" "REQ-38202-6.2-033"]
def rxRowD0 : RxRow := ⟨.pdcchPdsch, [.ra, .tc, .msgB], some .dlSch⟩

@[req "REQ-38202-6.2-034" "REQ-38202-6.2-035" "REQ-38202-6.2-036" "REQ-38202-6.2-037"]
def rxRowD1 : RxRow := ⟨.pdcchPdsch, [.c, .cs, .mcsC], some .dlSch⟩

@[req "REQ-38202-6.2-038" "REQ-38202-6.2-039" "REQ-38202-6.2-040" "REQ-38202-6.2-041"]
def rxRowD2 : RxRow := ⟨.pdcch, [.c, .cs, .mcsC], some .dlSch⟩

@[req "REQ-38202-6.2-042" "REQ-38202-6.2-043" "REQ-38202-6.2-044" "REQ-38202-6.2-045"]
def rxRowD3 : RxRow := ⟨.pdcchPdsch, [.g, .gCs], some .dlSch⟩

@[req "REQ-38202-6.2-046" "REQ-38202-6.2-047" "REQ-38202-6.2-048" "REQ-38202-6.2-049"]
def rxRowD4 : RxRow := ⟨.pdcch, [.gCs], none⟩

@[req "REQ-38202-6.2-050" "REQ-38202-6.2-051" "REQ-38202-6.2-052" "REQ-38202-6.2-053"]
def rxRowD5 : RxRow := ⟨.pdcchPdsch, [.mcch], some .dlSch⟩

@[req "REQ-38202-6.2-054" "REQ-38202-6.2-055" "REQ-38202-6.2-056" "REQ-38202-6.2-057"]
def rxRowD6 : RxRow := ⟨.pdcchPdsch, [.g], some .dlSch⟩

@[req "REQ-38202-6.2-058" "REQ-38202-6.2-059" "REQ-38202-6.2-060" "REQ-38202-6.2-061"]
def rxRowD7 : RxRow := ⟨.pdcchPdsch, [.c], some .dlSch⟩

@[req "REQ-38202-6.2-062" "REQ-38202-6.2-063" "REQ-38202-6.2-064" "REQ-38202-6.2-065"]
def rxRowD8 : RxRow := ⟨.pdcchPdsch, [.multicastMcch], some .dlSch⟩

@[req "REQ-38202-6.2-066" "REQ-38202-6.2-067" "REQ-38202-6.2-068" "REQ-38202-6.2-069"]
def rxRowE : RxRow := ⟨.pdcch, [.c], none⟩

@[req "REQ-38202-6.2-070" "REQ-38202-6.2-071" "REQ-38202-6.2-072" "REQ-38202-6.2-073"]
def rxRowF0 : RxRow := ⟨.pdcch, [.tc], some .ulSch⟩

@[req "REQ-38202-6.2-074" "REQ-38202-6.2-075" "REQ-38202-6.2-076" "REQ-38202-6.2-077"]
def rxRowF1 : RxRow := ⟨.pdcch, [.c, .cs, .mcsC], some .ulSch⟩

@[req "REQ-38202-6.2-078" "REQ-38202-6.2-079" "REQ-38202-6.2-080" "REQ-38202-6.2-081"]
def rxRowF2 : RxRow := ⟨.pdcch, [.c, .cs], some .ulSch⟩

@[req "REQ-38202-6.2-082" "REQ-38202-6.2-083" "REQ-38202-6.2-084" "REQ-38202-6.2-085"]
def rxRowG : RxRow := ⟨.pdcch, [.sfi], none⟩

@[req "REQ-38202-6.2-086" "REQ-38202-6.2-087" "REQ-38202-6.2-088" "REQ-38202-6.2-089"]
def rxRowH : RxRow := ⟨.pdcch, [.int], none⟩

@[req "REQ-38202-6.2-090" "REQ-38202-6.2-091" "REQ-38202-6.2-092" "REQ-38202-6.2-093"]
def rxRowJ0 : RxRow := ⟨.pdcch, [.tpcPusch], none⟩

@[req "REQ-38202-6.2-094" "REQ-38202-6.2-095" "REQ-38202-6.2-096" "REQ-38202-6.2-097"]
def rxRowJ1 : RxRow := ⟨.pdcch, [.tpcPucch], none⟩

@[req "REQ-38202-6.2-098" "REQ-38202-6.2-099" "REQ-38202-6.2-100" "REQ-38202-6.2-101"]
def rxRowJ2 : RxRow := ⟨.pdcch, [.tpcSrs], none⟩

@[req "REQ-38202-6.2-102" "REQ-38202-6.2-103" "REQ-38202-6.2-104" "REQ-38202-6.2-105"]
def rxRowK : RxRow := ⟨.pdcch, [.spCsi], none⟩

@[req "REQ-38202-6.2-106" "REQ-38202-6.2-107" "REQ-38202-6.2-108" "REQ-38202-6.2-109"]
def rxRowL0 : RxRow := ⟨.pdcch, [.sl], some .slSch⟩

@[req "REQ-38202-6.2-110" "REQ-38202-6.2-111" "REQ-38202-6.2-112" "REQ-38202-6.2-113"]
def rxRowL1 : RxRow := ⟨.pdcch, [.slCs], some .slSch⟩

@[req "REQ-38202-6.2-114" "REQ-38202-6.2-115" "REQ-38202-6.2-116" "REQ-38202-6.2-117"]
def rxRowM : RxRow := ⟨.pdcch, [.slSpsV], some .slSch⟩

@[req "REQ-38202-6.2-118" "REQ-38202-6.2-119" "REQ-38202-6.2-120" "REQ-38202-6.2-121"]
def rxRowN : RxRow := ⟨.pdcch, [.ps], none⟩

@[req "REQ-38202-6.2-122" "REQ-38202-6.2-123" "REQ-38202-6.2-124" "REQ-38202-6.2-125"]
def rxRowO : RxRow := ⟨.pdcch, [.ai], none⟩

@[req "REQ-38202-6.2-126" "REQ-38202-6.2-127" "REQ-38202-6.2-128" "REQ-38202-6.2-129"]
def rxRowP : RxRow := ⟨.pdcch, [.ci], none⟩

@[req "REQ-38202-6.2-130" "REQ-38202-6.2-131" "REQ-38202-6.2-132" "REQ-38202-6.2-133"]
def rxRowQ : RxRow := ⟨.pdcch, [.pei], none⟩

def RxType.row : RxType → RxRow
  | .a => rxRowA
  | .b => rxRowB
  | .c0 => rxRowC0
  | .c1 => rxRowC1
  | .d0 => rxRowD0
  | .d1 => rxRowD1
  | .d2 => rxRowD2
  | .d3 => rxRowD3
  | .d4 => rxRowD4
  | .d5 => rxRowD5
  | .d6 => rxRowD6
  | .d7 => rxRowD7
  | .d8 => rxRowD8
  | .e => rxRowE
  | .f0 => rxRowF0
  | .f1 => rxRowF1
  | .f2 => rxRowF2
  | .g => rxRowG
  | .h => rxRowH
  | .j0 => rxRowJ0
  | .j1 => rxRowJ1
  | .j2 => rxRowJ2
  | .k => rxRowK
  | .l0 => rxRowL0
  | .l1 => rxRowL1
  | .m => rxRowM
  | .n => rxRowN
  | .o => rxRowO
  | .p => rxRowP
  | .q => rxRowQ


def RxType.all : List RxType :=
  [.a, .b, .c0, .c1, .d0, .d1, .d2, .d3, .d4, .d5, .d6, .d7, .d8, .e, .f0, .f1, .f2, .g, .h,
    .j0, .j1, .j2, .k, .l0, .l1, .m, .n, .o, .p, .q]

theorem RxType.mem_all (t : RxType) : t ∈ RxType.all := by cases t <;> decide

/-- Every reception type with a PDCCH monitors at least one RNTI, and only the PBCH type
monitors none. -/
@[req "REQ-38202-6.2-002"]
theorem rx_rnti_present : ∀ t ∈ RxType.all, t.row.rntis = [] ↔ t = .a := by decide

/-- A type that receives a transport block on the PDSCH is associated with the DL-SCH or
the PCH. -/
theorem rx_pdsch_transport : ∀ t ∈ RxType.all, t.row.channels = .pdcchPdsch →
    t.row.transport = some .dlSch ∨ t.row.transport = some .pch := by decide

/-- Uplink and sidelink transport channels are only granted (PDCCH alone). -/
theorem rx_grants_pdcch_only : ∀ t ∈ RxType.all,
    (t.row.transport = some .ulSch ∨ t.row.transport = some .slSch) →
      t.row.channels = .pdcch := by decide

/-! ### Table 6.2-2 -/

inductive RrcState | idle | inactive | connected
  deriving DecidableEq, Repr

inductive Cell | pcell | pscell | scell
  deriving DecidableEq, Repr

/-- UE capabilities of Table 6.2-2 (Notes 4, 6, 9, 11). -/
structure RxCapability where
  m1 : Nat := 1
  m2 : Nat := 0
  n : Nat := 0
  m3 : Nat := 0
  m4 : Nat := 0
  m5 : Nat := 0
  mbsBroadcast : Bool := false
  mbsMulticast : Bool := false
  deriving DecidableEq, Repr

/-- Notes 9 and 11: `m3, m5 ≤ 1`, and if either is 1 then `m1 ≤ 1`. -/
def RxCapability.valid (c : RxCapability) : Bool :=
  c.m3 ≤ 1 && c.m5 ≤ 1 && (c.m3 != 1 || c.m1 ≤ 1) && (c.m5 != 1 || c.m1 ≤ 1)

/-- A combination row: how many receptions of each type at most. -/
abbrev RxBound := List (RxType × Nat)

def RxBound.max (r : RxBound) (t : RxType) : Nat :=
  r.foldl (fun acc e => if e.1 = t then acc + e.2 else acc) 0

def once (l : List RxType) : RxBound := l.map (·, 1)

/-- RRC_IDLE: `A + (B and/or (C1 or Q) and/or D0) + F0`, and `A + D5` for MBS broadcast. -/
@[req "REQ-38202-6.2-140" "REQ-38202-6.2-141" "REQ-38202-6.2-142" "REQ-38202-6.2-143"]
def idleRows (cap : RxCapability) : List RxBound :=
  [once [.a, .b, .c1, .d0, .f0], once [.a, .b, .q, .d0, .f0]] ++
  (if cap.mbsBroadcast then [once [.a, .d5]] else [])

@[req "REQ-38202-6.2-144"]
theorem idle_mbs_row : once [.a, .d5] ∈ idleRows { mbsBroadcast := true } := by decide

/-- RRC_INACTIVE: `A + (B and/or (C0 or C1 or Q) and/or (D0 or D7)) + (F0 or F2)`. -/
@[req "REQ-38202-6.2-145" "REQ-38202-6.2-146" "REQ-38202-6.2-147"]
def inactiveCommonRows : List RxBound :=
  [RxType.c0, .c1, .q].flatMap fun paging =>
    [RxType.d0, .d7].flatMap fun data =>
      [RxType.f0, .f2].map fun grant => once [.a, .b, paging, data, grant]

/-- `A + D5` for MBS broadcast and `A + D8` for MBS multicast. -/
@[req "REQ-38202-6.2-148" "REQ-38202-6.2-149" "REQ-38202-6.2-150" "REQ-38202-6.2-151"]
def inactiveRows (cap : RxCapability) : List RxBound :=
  inactiveCommonRows ++
  (if cap.mbsBroadcast then [once [.a, .d5]] else []) ++
  (if cap.mbsMulticast then [once [.a, .d8]] else [])

/-- The receptions of dedicated data in RRC_CONNECTED: `D0 or (m1*D1 + m2*D2 + ((m3*D3 +
m4*D4) or m5*(D5 or D6)))`. -/
def dataAlternatives (cap : RxCapability) : List RxBound :=
  [ [(.d0, 1)],
    [(.d1, cap.m1), (.d2, cap.m2), (.d3, cap.m3), (.d4, cap.m4)],
    [(.d1, cap.m1), (.d2, cap.m2), (.d5, cap.m5)],
    [(.d1, cap.m1), (.d2, cap.m2), (.d6, cap.m5)] ]

/-- Control-only receptions of the PCell row. -/
def pcellControl (cap : RxCapability) : RxBound :=
  once [.e, .f0, .g, .h, .j0, .j1, .j2, .k, .o, .l0, .l1, .m, .n, .p] ++ [(.f1, cap.n)]

/-- PCell: `A + ((C0 + (B and/or (...)) + E + F0 + n*F1 + ... + P) or D5)`. -/
@[req "REQ-38202-6.2-152" "REQ-38202-6.2-153"]
def pcellRows (cap : RxCapability) : List RxBound :=
  (dataAlternatives cap).map (fun d => once [.a, .c0, .b] ++ d ++ pcellControl cap) ++
  [once [.a, .d5]]

/-- PSCell: `A + (D0 or (m1*D1 + m2*D2)) + E + F0 + n*F1 + ... + P`. -/
@[req "REQ-38202-6.2-154"]
def pscellRows (cap : RxCapability) : List RxBound :=
  [[(.d0, 1)], [(.d1, cap.m1), (.d2, cap.m2)]].map fun d =>
    once [.a, .e, .f0, .g, .h, .j0, .j1, .j2, .k, .o, .n, .p] ++ [(.f1, cap.n)] ++ d

/-- SCell: `m1*D1 + m2*D2 + ((m3*D3 + m4*D4) or m5*(D5 or D6)) + E + n*F1 + ...`. -/
@[req "REQ-38202-6.2-155" "REQ-38202-6.2-156"]
def scellRows (cap : RxCapability) : List RxBound :=
  (dataAlternatives cap).tail.map fun d =>
    d ++ once [.e, .g, .h, .j0, .j1, .j2, .k, .o, .l0, .l1, .m, .p] ++ [(.f1, cap.n)]

/-- Table 6.2-2. -/
@[req "REQ-38202-6.2-134" "REQ-38202-6.2-135" "REQ-38202-6.2-137" "REQ-38202-6.2-138"]
def rxRows (cap : RxCapability) : RrcState → Cell → List RxBound
  | .idle, .pcell => idleRows cap
  | .inactive, .pcell => inactiveRows cap
  | .connected, .pcell => pcellRows cap
  | .connected, .pscell => pscellRows cap
  | .connected, .scell => scellRows cap
  | _, _ => []

/-- Whether a list of simultaneous receptions (with repetitions) is supported. -/
@[req "REQ-38202-6.2-139" "REQ-38202-6.2-001" "REQ-38202-6.2-003" "REQ-38202-6.2-004"]
def rxSupported (cap : RxCapability) (s : RrcState) (cell : Cell) (rx : List RxType) : Bool :=
  (rxRows cap s cell).any fun r => rx.all fun t => rx.count t ≤ r.max t

/-- Any subset of a supported combination is supported. -/
@[req "REQ-38202-6.2-005"]
theorem rxSupported_sublist (cap : RxCapability) (s : RrcState) (cell : Cell)
    (small big : List RxType) (h : small.Sublist big) (hb : rxSupported cap s cell big = true) :
    rxSupported cap s cell small = true := by
  unfold rxSupported at *
  rw [List.any_eq_true] at *
  obtain ⟨r, hr, hc⟩ := hb
  refine ⟨r, hr, ?_⟩
  rw [List.all_eq_true] at *
  intro t ht
  have := hc t (h.subset ht)
  simp only [decide_eq_true_eq] at this ⊢
  exact Nat.le_trans (h.count_le t) this

/-- The types that the notes of Table 6.2-1 restrict to the PCell (Note 1). -/
def pcellOnly : List RxType := [.b, .c0, .c1, .q]

/-- The types restricted to the PCell or PSCell (Note 3), and PS-RNTI (Note 8 of Table
6.2-2). -/
def spcellOnly : List RxType := [.d0, .f0, .n]

/-- The combination table agrees with the notes on the cells: no SCell row lists a type
restricted to the SpCells or the PCell, and no PSCell row lists a PCell-only type. -/
theorem rx_cell_notes (cap : RxCapability) :
    (∀ r ∈ scellRows cap, ∀ e ∈ r, e.1 ∉ pcellOnly ++ spcellOnly) ∧
    (∀ r ∈ pscellRows cap, ∀ e ∈ r, e.1 ∉ pcellOnly) := by
  constructor <;> intro r hr e he
  · simp [scellRows, dataAlternatives, once] at hr
    rcases hr with rfl | rfl | rfl <;> simp at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp [pcellOnly, spcellOnly]
  · simp [pscellRows, once] at hr
    rcases hr with rfl | rfl <;> simp at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp [pcellOnly]

/-! ## Sidelink (6.3) -/

/-- Sidelink types: the same letters are used for transmission and reception. -/
inductive SlType | a | b | c | d | e
  deriving DecidableEq, Repr

inductive SlSignal | channel (c : PhyChannel) | prs
  deriving DecidableEq, Repr

/-- Table 6.3-1, type A. -/
@[req "REQ-38202-6.3-010" "REQ-38202-6.3-011" "REQ-38202-6.3-012"]
def slTxA : SlSignal × Option TransportChannel := (.channel .psbch, some .slBch)

/-- Table 6.3-1, type B. -/
@[req "REQ-38202-6.3-013" "REQ-38202-6.3-014" "REQ-38202-6.3-015"]
def slTxB : SlSignal × Option TransportChannel := (.channel .pssch, some .slSch)

/-- Table 6.3-1, type C. -/
@[req "REQ-38202-6.3-016" "REQ-38202-6.3-017" "REQ-38202-6.3-018"]
def slTxC : SlSignal × Option TransportChannel := (.channel .pscch, some .slSch)

/-- Table 6.3-1, type D. -/
@[req "REQ-38202-6.3-019" "REQ-38202-6.3-020" "REQ-38202-6.3-021"]
def slTxD : SlSignal × Option TransportChannel := (.channel .psfch, none)

/-- Table 6.3-1, type E. -/
@[req "REQ-38202-6.3-022" "REQ-38202-6.3-023" "REQ-38202-6.3-024"]
def slTxE : SlSignal × Option TransportChannel := (.prs, none)

def slTxRow : SlType → SlSignal × Option TransportChannel
  | .a => slTxA | .b => slTxB | .c => slTxC | .d => slTxD | .e => slTxE

/-- Table 6.3-3, type A. -/
@[req "REQ-38202-6.3-044" "REQ-38202-6.3-045" "REQ-38202-6.3-046"]
def slRxA : SlSignal × Option TransportChannel := (.channel .psbch, some .slBch)

/-- Table 6.3-3, type B. -/
@[req "REQ-38202-6.3-047" "REQ-38202-6.3-048" "REQ-38202-6.3-049"]
def slRxB : SlSignal × Option TransportChannel := (.channel .pssch, some .slSch)

/-- Table 6.3-3, type C. -/
@[req "REQ-38202-6.3-050" "REQ-38202-6.3-051" "REQ-38202-6.3-052"]
def slRxC : SlSignal × Option TransportChannel := (.channel .pscch, some .slSch)

/-- Table 6.3-3, type D. -/
@[req "REQ-38202-6.3-053" "REQ-38202-6.3-054" "REQ-38202-6.3-055"]
def slRxD : SlSignal × Option TransportChannel := (.channel .psfch, none)

/-- Table 6.3-3, type E. -/
@[req "REQ-38202-6.3-056" "REQ-38202-6.3-057" "REQ-38202-6.3-058"]
def slRxE : SlSignal × Option TransportChannel := (.prs, none)

def slRxRow : SlType → SlSignal × Option TransportChannel
  | .a => slRxA | .b => slRxB | .c => slRxC | .d => slRxD | .e => slRxE

/-- Transmission and reception tables of types agree. -/
theorem sl_rows_agree (t : SlType) : slTxRow t = slRxRow t := by cases t <;> rfl

/-- A sidelink combination on one carrier: the number of each type. -/
structure SlBound where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  e : Nat := 0
  deriving DecidableEq, Repr

def SlBound.covers (r x : SlBound) : Bool :=
  x.a ≤ r.a && x.b ≤ r.b && x.c ≤ r.c && x.d ≤ r.d && x.e ≤ r.e

@[req "REQ-38202-6.3-028" "REQ-38202-6.3-029" "REQ-38202-6.3-030" "REQ-38202-6.3-031"]
def slTxSingle : List SlBound := [{ a := 1 }, { b := 1 }, { c := 1 }, { e := 1 }]

/-- Table 6.3-2: `E` is listed for both shared and dedicated SL PRS pools; `N x D` for the
`N` PSFCHs given by the capability; `B + C` for PSSCH with its PSCCH. -/
@[req "REQ-38202-6.3-032" "REQ-38202-6.3-033" "REQ-38202-6.3-034" "REQ-38202-6.3-003"]
def slTxRows (nPsfch : Nat) : List SlBound :=
  slTxSingle ++ [{ d := nPsfch }, { b := 1, c := 1 }]

@[req "REQ-38202-6.3-062" "REQ-38202-6.3-063" "REQ-38202-6.3-064" "REQ-38202-6.3-065"]
def slRxSingle : List SlBound := [{ a := 1 }, { b := 1 }, { c := 1 }, { e := 1 }]

/-- Table 6.3-4: `M1 x E` in a dedicated SL PRS pool, `M x D` PSFCHs, and `B + C`. -/
@[req "REQ-38202-6.3-066" "REQ-38202-6.3-067" "REQ-38202-6.3-068" "REQ-38202-6.3-037"]
def slRxRows (m1 mPsfch : Nat) : List SlBound :=
  slRxSingle ++ [{ e := m1 }, { d := mPsfch }, { b := 1, c := 1 }]

@[req "REQ-38202-6.3-001" "REQ-38202-6.3-002"]
def slTxSupported (nPsfch : Nat) (x : SlBound) : Bool := (slTxRows nPsfch).any (·.covers x)

@[req "REQ-38202-6.3-035" "REQ-38202-6.3-036"]
def slRxSupported (m1 mPsfch : Nat) (x : SlBound) : Bool := (slRxRows m1 mPsfch).any (·.covers x)

/-- On one carrier a PSBCH (the sidelink synchronisation broadcast) is never sent with
another channel. -/
theorem sl_psbch_alone (nPsfch : Nat) (x : SlBound) (ha : 0 < x.a)
    (h : slTxSupported nPsfch x = true) : x.b = 0 ∧ x.c = 0 ∧ x.d = 0 ∧ x.e = 0 := by
  unfold slTxSupported at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hc⟩ := h
  simp [slTxRows, slTxSingle] at hr
  simp [SlBound.covers] at hc
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hc <;> omega

end FiveGLean.TS38202
