/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PdcchSearch

/-!
# TS 36.213 clauses 9.1.3 to 9.1.6: CFI, EPDCCH, MPDCCH and SPDCCH

The assumed control format indicator, the EPDCCH search space and monitoring rules, the MPDCCH
rules of BL/CE UEs and the SPDCCH of short transmission.
-/

namespace FiveGLean.TS36213.Pdcch

/-! ### Control format indicator (clause 9.1.3) -/

/-- The semi-static CFI parameters of a cell. -/
structure CfiConfig where
  slotNonMbsfn : Option Nat := none
  slotMbsfn : Option Nat := none
  slotPattern : Option Nat := none
  subframeNonMbsfn : Option Nat := none
  subframeMbsfn : Option Nat := none
  subframePattern : Option Nat := none

/-- The CFI assumed for PDSCH of slot or subslot duration (the TDD pattern before the MBSFN
type), `none` when it is read from the PCFICH. -/
@[req "REQ-36213-9.1.3-001" "REQ-36213-9.1.3-002" "REQ-36213-9.1.3-003"]
def slotCfi (c : CfiConfig) (mbsfn : Bool) : Option Nat :=
  c.slotPattern.or (if mbsfn then c.slotMbsfn else c.slotNonMbsfn)

/-- The CFI assumed for PDSCH of subframe duration. -/
@[req "REQ-36213-9.1.3-004" "REQ-36213-9.1.3-005" "REQ-36213-9.1.3-006"]
def subframeCfi (c : CfiConfig) (mbsfn : Bool) : Option Nat :=
  c.subframePattern.or (if mbsfn then c.subframeMbsfn else c.subframeNonMbsfn)

/-- The configuration condition of the clause: parameters of the two durations that are both
present have the same value. -/
def CfiConfig.consistent (c : CfiConfig) : Prop :=
  (∀ a ∈ c.slotNonMbsfn, ∀ b ∈ c.subframeNonMbsfn, a = b) ∧
    (∀ a ∈ c.slotMbsfn, ∀ b ∈ c.subframeMbsfn, a = b) ∧
    (∀ a ∈ c.slotPattern, ∀ b ∈ c.subframePattern, a = b) ∧
    c.slotPattern = none ∧ c.subframePattern = none

/-- Without TDD patterns, a consistent configuration never gives different CFIs to the two
durations of a subframe. -/
theorem cfi_agree (c : CfiConfig) (h : c.consistent) (m : Bool) (a b : Nat)
    (ha : slotCfi c m = some a) (hb : subframeCfi c m = some b) : a = b := by
  obtain ⟨h1, h2, _, h4, h5⟩ := h
  cases m <;> simp [slotCfi, subframeCfi, h4, h5] at ha hb
  · exact h1 a ha b hb
  · exact h2 a ha b hb

/-- The CFI overrides that follow from other signalling: extended PHICH duration, PMCH
subframes and MBMS-dedicated cells. `dlRbs` is `N_RB^DL`. -/
@[req "REQ-36213-9.1.3-007" "REQ-36213-9.1.3-008" "REQ-36213-9.1.3-009"]
def signalledCfi (dlRbs : Nat) (extendedPhich : Option Nat) (pmchRegion : Option Nat)
    (mbmsCfi : Nat) : Option Nat :=
  if mbmsCfi ≠ 0 then some mbmsCfi
  else if 10 < dlRbs then extendedPhich.or pmchRegion
  else none

/-- On narrow carriers only the MBMS value fixes the CFI. -/
theorem signalledCfi_narrow (n : Nat) (h : n ≤ 10) (e p : Option Nat) :
    signalledCfi n e p 0 = none := by
  simp [signalledCfi, Nat.not_lt.mpr h]

/-! ### EPDCCH (clause 9.1.4) -/

/-- `A_p` of the two EPDCCH-PRB-sets. -/
def epdcchA (p : Fin 2) : Nat := if p = 0 then 39827 else 39829

/-- `Y_{p,k}`, starting from `n_RNTI`. -/
def epdcchY (p : Fin 2) (rnti : Nat) : Nat → Nat
  | 0 => epdcchA p * rnti % yD
  | k + 1 => epdcchA p * epdcchY p rnti k % yD

/-- The first ECCE of candidate `m` of `M_full` candidates at level `L` in a set of `n`
ECCEs, with `b = n_CI` under cross-carrier scheduling and 0 otherwise. -/
def firstEcce (n l y m mFull b : Nat) : Nat := l * ((y + m * n / (l * mFull) + b) % (n / l))

/-- The candidates of one set and level never share an ECCE, as long as there are no more of
them than positions. -/
theorem epdcch_disjoint (n l y b mFull m1 m2 : Nat) (hl : 0 < l) (h12 : m1 < m2)
    (hm2 : m2 < mFull) (hM : mFull ≤ n / l) :
    firstEcce n l y m1 mFull b + l ≤ firstEcce n l y m2 mFull b ∨
      firstEcce n l y m2 mFull b + l ≤ firstEcce n l y m1 mFull b := by
  have hF : 0 < mFull := by omega
  have hP : 0 < n / l := by omega
  have hLM : 0 < l * mFull := Nat.mul_pos hl hF
  have hbig : l * mFull ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_left l hM) (Nat.mul_div_le n l)
  have hstrict : m1 * n / (l * mFull) < m2 * n / (l * mFull) := by
    have h1 : m1 * n + l * mFull ≤ m2 * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h12)
      rw [Nat.succ_mul] at this
      omega
    have h2 := Nat.div_le_div_right (c := l * mFull) h1
    rw [Nat.add_div_right _ hLM] at h2
    omega
  have hspan : m2 * n / (l * mFull) < m1 * n / (l * mFull) + n / l := by
    have h1 : m2 * n < n / l * (l * mFull) := by
      have hr : mFull * (n % l) < n :=
        calc mFull * (n % l) ≤ n / l * (n % l) := Nat.mul_le_mul_right _ hM
          _ < n / l * l := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hl) hP
          _ ≤ n := Nat.div_mul_le_self n l
      have h3 : m2 * n + n ≤ mFull * n := by
        have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hm2)
        rwa [Nat.succ_mul] at this
      have h4 : n / l * (l * mFull) + mFull * (n % l) = mFull * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm (n / l) l, Nat.mul_comm _ mFull, ← Nat.mul_add,
          Nat.div_add_mod]
      omega
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hLM).mpr h1) (Nat.le_add_left _ _)
  have hne : (y + m1 * n / (l * mFull) + b) % (n / l) ≠
      (y + m2 * n / (l * mFull) + b) % (n / l) := by
    intro he
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
    rw [show (y + m2 * n / (l * mFull) + b) - (y + m1 * n / (l * mFull) + b) =
      m2 * n / (l * mFull) - m1 * n / (l * mFull) by omega] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  unfold firstEcce
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this
  · right
    have := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this

/-- Subframes in which the UE does not monitor EPDCCH. -/
structure EpdcchSubframe where
  normalCp : Bool
  /-- Special subframe configuration, `none` outside special subframes. -/
  special : Option Nat
  ssp10CrsLess : Bool
  pmch : Bool
  /-- The primary cell has a special subframe at this downlink subframe of the secondary cell,
  and the UE cannot receive and transmit at once. -/
  halfDuplexClash : Bool

/-- Whether EPDCCH is monitored. -/
@[req "REQ-36213-9.1.4-002"]
def epdcchMonitored (s : EpdcchSubframe) : Bool :=
  !s.pmch && !s.halfDuplexClash &&
    s.special.all fun c =>
      if s.normalCp then !(c == 0 || c == 5 || (c == 10 && s.ssp10CrsLess))
      else !(c == 0 || c == 4 || c == 7)

/-- With the same candidate in both sets, the first ECCE for the PUCCH resource is that of set
0. -/
@[req "REQ-36213-9.1.4-003"]
def pucchEcce (sameResources : Bool) (received : Fin 2) (ecce : Fin 2 → Nat) : Nat :=
  if sameResources then ecce 0 else ecce received

/-- EPDCCH monitoring: decode each candidate with the monitored formats; candidates of the
UE-specific spaces per carrier, as for PDCCH. -/
@[req "REQ-36213-9.1.4-001" "REQ-36213-9.1.4-005" "REQ-36213-9.1.4-006"]
def epdcchSpaces (levels : List Nat) (carriers : List Nat) : List (Nat × Nat) :=
  carriers.flatMap fun c => levels.map (c, ·)

/-- The carriers scheduled from a cell by EPDCCH, and the formats of their transmission
modes. -/
@[req "REQ-36213-9.1.4-004" "REQ-36213-9.1.4-007" "REQ-36213-9.1.4-008"]
def epdcchFormats (formatsOfTm : Nat → List Nat) (tmOfCell : Nat → Nat) (self : Nat)
    (cross : List Nat) : List (Nat × Nat) :=
  (scheduledCells self cross).flatMap fun c => (formatsOfTm (tmOfCell c)).map (c, ·)

/-- The formats of the cell itself are monitored. -/
@[req "REQ-36213-9.1.4-009" "REQ-36213-9.1.4-010" "REQ-36213-9.1.4-011"]
theorem epdcchFormats_self (f : Nat → List Nat) (tm : Nat → Nat) (self : Nat)
    (cross : List Nat) (x : Nat) (h : x ∈ f (tm self)) :
    (self, x) ∈ epdcchFormats f tm self cross := by
  simp only [epdcchFormats, scheduledCells, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨self, List.mem_cons_self, x, h, rfl, rfl⟩

/-- Antenna ports monitored together have the same `n_ID`: 107 with 108, 109 with 110. -/
@[req "REQ-36213-9.1.4-012" "REQ-36213-9.1.4-013"]
def samePortGroup (p q : Nat) : Bool :=
  (p == 107 && q == 108) || (p == 108 && q == 107) || (p == 109 && q == 110) ||
    (p == 110 && q == 109) || p == q

/-- The quasi co-location assumption of EPDCCH: CRS ports 0 to 3 with 107 to 110 (type A, and
all transmission modes below 10), or the configured CSI-RS ports 15 to 22 (type B). -/
@[req "REQ-36213-9.1.4.2-001" "REQ-36213-9.1.4.2-002" "REQ-36213-9.1.4.2-003"]
def epdcchQcl (typeB : Bool) : List Nat :=
  if typeB then List.range' 15 8 ++ List.range' 107 4 else List.range' 0 4 ++ List.range' 107 4

/-- In transmission mode 10, each EPDCCH-PRB-set uses its own parameter set of resource
mapping. -/
@[req "REQ-36213-9.1.4.3-001"]
def epdcchParamSet {α : Type} (tm10 : Bool) (perSet : Fin 2 → α) (dflt : α) (p : Fin 2) : α :=
  if tm10 then perSet p else dflt

/-! ### MPDCCH (clause 9.1.5) -/

/-- The search spaces of a BL/CE UE. -/
inductive MpdcchSpace where
  | type0 | type1 | type1A | type2 | type2A | ueSpecific
deriving DecidableEq, Repr

/-- The monitored search spaces are among the configured ones, on the configured
narrowbands. -/
@[req "REQ-36213-9.1.5-001" "REQ-36213-9.1.5-003"]
def mpdcchMonitored (configured : List (MpdcchSpace × Nat)) (narrowbands : List Nat) :
    List (MpdcchSpace × Nat) :=
  configured.filter fun p => p.2 ∈ narrowbands

/-- The search space of CB-Msg4 is that of EDT random access, type 2. -/
@[req "REQ-36213-9.1.5-002"]
def cbMsg4Space : MpdcchSpace := .type2

/-- Type1-MPDCCH (and MWUS) need not be monitored when they overlap a PUR transmission. -/
@[req "REQ-36213-9.1.5-004"]
def type1Required (overlapsPur : Bool) : Bool := !overlapsPur

/-- A special subframe without MPDCCH counts as carrying `N_p` ECCE resources of a normal
subframe: the value is that of the cyclic prefix. -/
@[req "REQ-36213-9.1.5-005"]
def assumedEcceRatio (supported : Bool) (actual normalCpValue extendedCpValue : Nat)
    (normalCp : Bool) : Nat :=
  if supported then actual else if normalCp then normalCpValue else extendedCpValue

/-- With `localizedMappingType` the DMRS to CRS relation follows the last PMI (`CSI-based`) or
nothing may be assumed (`Reciprocity-based`). -/
@[req "REQ-36213-9.1.5-006" "REQ-36213-9.1.5-007" "REQ-36213-9.1.5-008"
  "REQ-36213-9.1.5-009"]
def dmrsFollowsPmi (csiBased : Bool) (lastPmiSubframe : Option Nat) (k0 : Nat) : Option Nat :=
  if csiBased then lastPmiSubframe.filter fun s => decide (s + 4 ≤ k0) else none

/-- A reciprocity-based mapping never relates the ports to a PMI. -/
theorem dmrs_reciprocity (p : Option Nat) (k : Nat) : dmrsFollowsPmi false p k = none := rfl

/-- MPDCCH is dropped in a narrowband that carries SIB1-BR or an SI message. -/
@[req "REQ-36213-9.1.5-010"]
def mpdcchDropped (narrowband : Nat) (siNarrowband : Option Nat) : Bool :=
  siNarrowband == some narrowband

/-- An MPDCCH candidate common to Type0 and UE-specific spaces is in the UE-specific one. -/
@[req "REQ-36213-9.1.5-011"]
def ambiguousMpdcchSpace : MpdcchSpace := .ueSpecific

/-- The PUR response window starts `n + 4 + K_mac` after the transmission ending in `n`. -/
@[req "REQ-36213-9.1.5-012"]
def purWindow (n kMac duration : Nat) : List Nat := List.range' (n + 4 + kMac) duration

/-- The window has its configured length and starts at least 4 subframes later. -/
theorem purWindow_spec (n k d : Nat) : (purWindow n k d).length = d ∧
    ∀ s ∈ purWindow n k d, n + 4 ≤ s := by
  refine ⟨by simp [purWindow], fun s hs => ?_⟩
  simp only [purWindow, List.mem_range'_1] at hs
  omega

/-- With HARQ-ACK bundling in half duplex, one MPDCCH repetition is assumed. -/
@[req "REQ-36213-9.1.5-013"]
def assumedRepetitions (bundlingFlag : Bool) (signalled : Nat) : Nat :=
  if bundlingFlag then 1 else signalled

/-- The BL/CE UE may assume ports 0 to 3 and 107 to 110 quasi co-located, whatever the
transmission mode. -/
@[req "REQ-36213-9.1.5.2-001"]
def mpdcchQcl : List Nat := epdcchQcl false

/-- The 3-bit repetition adjustment delivered to higher layers: a 2-bit field gets a leading
0. -/
@[req "REQ-36213-9.1.5.3-001" "REQ-36213-9.1.5.3-002"]
def repetitionAdjustment (bits : List Bool) : List Bool :=
  if bits.length = 2 then false :: bits else bits

/-- Both field sizes give 3 bits. -/
theorem repetitionAdjustment_length (b : List Bool) (h : b.length = 2 ∨ b.length = 3) :
    (repetitionAdjustment b).length = 3 := by
  unfold repetitionAdjustment
  split
  · simp [*]
  · omega

/-! ### SPDCCH (clause 9.1.6) -/

/-- SPDCCH candidates are decoded on activated cells with the monitored formats. -/
@[req "REQ-36213-9.1.6-001"]
def spdcchAttempts {α : Type} (perCell : Nat → List α) (activated : List Nat) (sizes : List Nat) :
    List ((Nat × α) × Nat) :=
  decodingAttempts (activated.flatMap fun c => (perCell c).map (c, ·)) sizes

/-- CRS-based SPDCCH takes the symbols from the start of the slot or subslot. -/
@[req "REQ-36213-9.1.6.1-001"]
def crsSpdcchSymbols (nSymbols : Nat) : List Nat := List.range nSymbols

/-- One precoder on both PRBs of a precoding resource block group. -/
@[req "REQ-36213-9.1.6.3-001"]
def samePrg (a b : Nat) : Bool := a / 2 == b / 2

/-- The quasi co-location assumption of DMRS-based SPDCCH, port 107. -/
@[req "REQ-36213-9.1.6.4-001" "REQ-36213-9.1.6.4-002" "REQ-36213-9.1.6.4-003"]
def spdcchQcl (typeB : Bool) : List Nat :=
  if typeB then List.range' 15 8 ++ [107] else List.range' 0 4 ++ [107]

end FiveGLean.TS36213.Pdcch
