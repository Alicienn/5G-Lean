/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 7.2: general CSI reporting rules

Which CSI report goes on which channel, which CQI table applies, the RI and CRI reports, the
resource each CRI value stands for, and the subbands of CQI reporting.
-/

namespace FiveGLean.TS36213.Csi

/-! ### Cell groups and LAA cells -/

/-- The frame structure assumed for CSI procedures of a serving cell: type 1 for an LAA SCell
with uplink, else the cell's own. -/
@[req "REQ-36213-7.2-002"]
def assumedStructureCsi (laaUl : Bool) (own : FrameStructure) : FrameStructure :=
  if laaUl then .type1 else own

/-- The procedures run once per PUCCH group, for the primary group and, with a PUCCH SCell,
the secondary one. -/
@[req "REQ-36213-7.2-001"]
def csiGroups (pucchSCell : Bool) : List Nat := if pucchSCell then [0, 1] else [0]

/-- The RI for spatial multiplexing is the number of useful layers, at least 1 and at most the
maximum the configuration allows. -/
@[req "REQ-36213-7.2-003"]
def rankIndicator (usefulLayers maxLayers : Nat) : Nat := max 1 (min usefulLayers maxLayers)

theorem rankIndicator_range (u m : Nat) (h : 1 ≤ m) :
    1 ≤ rankIndicator u m ∧ rankIndicator u m ≤ m := by
  unfold rankIndicator
  omega

/-! ### Which channel carries a CSI report -/

/-- What a subframe holds for CSI. -/
structure CsiSubframe where
  periodicDue : Bool
  aperiodicDue : Bool
  puschAllocated : Bool
  simultaneousPuschPucch : Bool

/-- The CSI reports a UE sends in a subframe: the aperiodic one alone when both are due,
otherwise a periodic one on PUCCH or, without simultaneous PUSCH and PUCCH transmission, on
the PUSCH of the cell with the smallest index. -/
inductive CsiSent where
  | nothing
  | aperiodicOnPusch
  | periodicOnPucch
  | periodicOnPusch
deriving DecidableEq, Repr

/-- The CSI transmitted in a subframe. -/
@[req "REQ-36213-7.2-004" "REQ-36213-7.2-005" "REQ-36213-7.2-006" "REQ-36213-7.2-007"]
def csiSent (s : CsiSubframe) : CsiSent :=
  if s.aperiodicDue then .aperiodicOnPusch
  else if !s.periodicDue then .nothing
  else if s.puschAllocated && !s.simultaneousPuschPucch then .periodicOnPusch
  else .periodicOnPucch

/-- An aperiodic report displaces the periodic one of the same subframe. -/
theorem csiSent_aperiodic (s : CsiSubframe) (h : s.aperiodicDue = true) :
    csiSent s = .aperiodicOnPusch := by
  simp [csiSent, h]

/-- Without simultaneous transmission a periodic report never goes on PUCCH in a subframe with
a PUSCH. -/
theorem csiSent_noPucch (s : CsiSubframe) (hs : s.simultaneousPuschPucch = false)
    (hp : s.puschAllocated = true) : csiSent s ≠ .periodicOnPucch := by
  obtain ⟨p, a, pu, sim⟩ := s
  simp_all only [csiSent]
  cases a <;> cases p <;> simp

/-- For the collision rule an aperiodic report on an LAA SCell counts as if the channel access
had succeeded. -/
@[req "REQ-36213-7.2-008"]
def aperiodicDueForCollision (triggered _laaScell _accessSucceeded : Bool) : Bool := triggered

/-! ### CQI table (clauses 7.2 and 7.2.3) -/

/-- The CQI tables 7.2.3-1 to 7.2.3-6. -/
inductive CqiTable where
  | t1
  | t2
  | t3
  | t4
  | t5
  | t6
deriving DecidableEq, Repr

/-- The value of an alternative CQI table parameter: all subframes or one CSI subframe set. -/
inductive AltScope where
  | allSubframes
  | subframeSet (index : Fin 2)
deriving DecidableEq, Repr

/-- The CQI table configuration of a non-BL/CE UE. -/
structure CqiConfig where
  stti256 : Option AltScope := none
  stti1024 : Option AltScope := none
  r12_256 : Option AltScope := none
  r15_1024 : Option AltScope := none

/-- Whether an alternative table applies to a report for CSI subframe set `set`. -/
def AltScope.covers (s : AltScope) (set : Fin 2) : Bool :=
  match s with
  | .allSubframes => true
  | .subframeSet i => i == set

/-- The CQI table of a non-BL/CE report, triggered or not by DCI format 7-0A or 7-0B: the
short TTI parameters apply to those triggers, the others to the rest, 256QAM before
1024QAM. -/
def cqiTable (c : CqiConfig) (stti : Bool) (set : Fin 2) : CqiTable :=
  let a := if stti then c.stti256 else c.r12_256
  let b := if stti then c.stti1024 else c.r15_1024
  if a == some .allSubframes then .t2
  else if b == some .allSubframes then .t4
  else if a.any (·.covers set) then .t2
  else if a.isSome then .t1
  else if b.any (·.covers set) then .t4
  else .t1

/-- A short TTI trigger uses Table 7.2.3-2 or 7.2.3-4 when the parameter covers all
subframes. -/
@[req "REQ-36213-7.2-009" "REQ-36213-7.2-010"]
theorem cqiTable_sttiAll (c : CqiConfig) (set : Fin 2) :
    (c.stti256 = some .allSubframes → cqiTable c true set = .t2) ∧
    (c.stti1024 = some .allSubframes → c.stti256 ≠ some .allSubframes →
      cqiTable c true set = .t4) := by
  constructor
  · intro h; simp [cqiTable, h]
  · intro h h'; simp [cqiTable, h, h']

/-- With a short TTI table configured for one CSI subframe set, that set uses it and the other
set uses Table 7.2.3-1. -/
@[req "REQ-36213-7.2-011" "REQ-36213-7.2-012" "REQ-36213-7.2-013" "REQ-36213-7.2-014"]
theorem cqiTable_sttiSet (i j : Fin 2) (hij : i ≠ j) :
    cqiTable { stti256 := some (.subframeSet i) } true i = .t2 ∧
    cqiTable { stti256 := some (.subframeSet i) } true j = .t1 ∧
    cqiTable { stti1024 := some (.subframeSet i) } true i = .t4 ∧
    cqiTable { stti1024 := some (.subframeSet i) } true j = .t1 := by
  revert i j; decide

/-- A short TTI trigger without short TTI parameters uses Table 7.2.3-1, whatever the other
parameters say. -/
@[req "REQ-36213-7.2-015"]
theorem cqiTable_sttiNone (c : CqiConfig) (set : Fin 2) (h1 : c.stti256 = none)
    (h2 : c.stti1024 = none) : cqiTable c true set = .t1 := by
  simp [cqiTable, h1, h2]

/-- Other reports use Table 7.2.3-2 or 7.2.3-4 when `altCQI-Table-r12` or the 1024QAM table
covers all subframes. -/
@[req "REQ-36213-7.2-016" "REQ-36213-7.2-017"]
theorem cqiTable_all (c : CqiConfig) (set : Fin 2) :
    (c.r12_256 = some .allSubframes → cqiTable c false set = .t2) ∧
    (c.r15_1024 = some .allSubframes → c.r12_256 ≠ some .allSubframes →
      cqiTable c false set = .t4) := by
  constructor
  · intro h; simp [cqiTable, h]
  · intro h h'; simp [cqiTable, h, h']

/-- For one CSI subframe set, those tables apply to that set and Table 7.2.3-1 to the
other. -/
@[req "REQ-36213-7.2-018" "REQ-36213-7.2-019" "REQ-36213-7.2-020" "REQ-36213-7.2-021"]
theorem cqiTable_set (i j : Fin 2) (hij : i ≠ j) :
    cqiTable { r12_256 := some (.subframeSet i) } false i = .t2 ∧
    cqiTable { r12_256 := some (.subframeSet i) } false j = .t1 ∧
    cqiTable { r15_1024 := some (.subframeSet i) } false i = .t4 ∧
    cqiTable { r15_1024 := some (.subframeSet i) } false j = .t1 := by
  revert i j; decide

/-- Without any parameter Table 7.2.3-1 applies. -/
@[req "REQ-36213-7.2-022"]
theorem cqiTable_default (stti : Bool) (set : Fin 2) : cqiTable {} stti set = .t1 := by
  cases stti <;> rfl

/-- The CQI table of a BL/CE UE. -/
@[req "REQ-36213-7.2-023" "REQ-36213-7.2-024" "REQ-36213-7.2-025"]
def cqiTableBlCe (ce64Qam severalRepetitions alternativeTable : Bool) : CqiTable :=
  if (ce64Qam && severalRepetitions) || alternativeTable then .t6
  else if ce64Qam then .t5 else .t3

/-- A BL/CE UE without the 64QAM and alternative table parameters uses Table 7.2.3-3. -/
theorem cqiTableBlCe_default (r : Bool) : cqiTableBlCe false r false = .t3 := rfl

/-! ### RI and CRI reports -/

/-- How a UE reports the rank in an RI reporting interval: the RI of the supported set in mode
4 and in modes 8 to 10 with PMI/RI reporting, the detected number in mode 3 to choose between
transmit diversity and large delay CDD. -/
@[req "REQ-36213-7.2-026" "REQ-36213-7.2-027"]
def reportsRi (mode : Nat) (pmiRi : Bool) : Bool :=
  mode == 4 || mode == 3 || ((mode == 8 || mode == 9 || mode == 10) && pmiRi)

/-- A CSI process whose CRI chooses among several CSI-RS resources. -/
structure CriConfig where
  classB : Bool
  nzpModeConfigured : Bool
  multiShot : Bool
  configured : Nat
  activated : Nat

/-- Whether a CRI is reported: CLASS B with more than one configured resource, or with
`multiShot` and more than one activated resource. -/
@[req "REQ-36213-7.2-028" "REQ-36213-7.2-029"]
def reportsCri (c : CriConfig) : Bool :=
  c.classB && ((!c.nzpModeConfigured && decide (1 < c.configured)) ||
    (c.multiShot && decide (1 < c.activated)))

/-- A CLASS B process with one resource reports no CRI. -/
theorem reportsCri_single (c : CriConfig) (h1 : c.configured ≤ 1) (h2 : c.activated ≤ 1) :
    reportsCri c = false := by
  have h3 : ¬ 1 < c.configured := by omega
  have h4 : ¬ 1 < c.activated := by omega
  simp [reportsCri, h3, h4]

/-- The configuration entries CRI value `k` stands for: the CSI-RS resource (0 is
`csi-RS-ConfigNZPId`, `j + 1` the `j`th of the extension list, from 0), the entry of
`csi-IM-ConfigIdList`, the entry of the power and codebook subset list and, for `k > 0`, the
entry of `ace-For4Tx-PerResourceConfigList`. -/
structure CriResource where
  csiRs : Nat
  csiIm : Nat
  power : Nat
  ace4Tx : Option Nat
deriving DecidableEq, Repr

/-- The resource of a CRI value when `k` indexes configured resources. -/
def criResource (k : Nat) : CriResource :=
  { csiRs := k, csiIm := k, power := k, ace4Tx := if k = 0 then none else some (k - 1) }

/-- With `multiShot`, CRI `k` stands for the `k + 1`th activated resource, the activated
resources being listed in configuration order (0 for `csi-RS-ConfigNZPId`). -/
def criResourceActivated (activated : List Nat) (k : Nat) : Option CriResource :=
  activated[k]?.map criResource

/-- When all configured resources are activated, the two rules agree. -/
theorem criResourceActivated_all (n k : Nat) (h : k < n) :
    criResourceActivated (List.range n) k = some (criResource k) := by
  simp [criResourceActivated, List.getElem?_range h]

/-- Different CRI values stand for different CSI-RS resources when the activated list has no
repetition. -/
theorem criResourceActivated_injective (l : List Nat) (hl : l.Nodup) (a b : Nat)
    (r r' : CriResource) (ha : criResourceActivated l a = some r)
    (hb : criResourceActivated l b = some r') (h : r.csiRs = r'.csiRs) : a = b := by
  unfold criResourceActivated at ha hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp only [criResource] at h
  subst h
  have ha' := (List.getElem?_eq_some_iff.mp hx).1
  exact (List.Nodup.getElem?_inj ha' hl).mp (hx.trans hy.symm)

/-! ### Codebook subset restriction and subbands -/

/-- The precoding matrices a UE assumes the eNB may use: those whose bit is set in
`codebookSubsetRestriction`; every subset of the codebook can be expressed. -/
@[req "REQ-36213-7.2-030" "REQ-36213-7.2-031"]
def allowedPrecoders (bitmap : List Bool) : List Nat :=
  (List.range bitmap.length).filter fun i => bitmap.getD i false

/-- Every set of precoder indices below `n` is expressible by a bitmap of length `n`. -/
theorem allowedPrecoders_complete (n : Nat) (p : Nat → Bool) :
    allowedPrecoders ((List.range n).map p) = (List.range n).filter p := by
  unfold allowedPrecoders
  rw [List.length_map, List.length_range]
  refine List.filter_congr fun i hi => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (List.mem_range.mp hi)]

/-- The subbands of a bandwidth of `n` blocks in order of increasing frequency, of `k` blocks
except a smaller last one; together they span the bandwidth. -/
@[req "REQ-36213-7.2-032" "REQ-36213-7.2-033" "REQ-36213-7.2-034"]
def subbandSizes (n k : Nat) : List Nat :=
  List.replicate (n / k) k ++ (if n % k = 0 then [] else [n % k])

/-- The subbands cover every block, and there are `⌈n / k⌉` of them. -/
theorem subbandSizes_spec (n k : Nat) (hk : 0 < k) :
    (subbandSizes n k).sum = n ∧ (subbandSizes n k).length = (n + k - 1) / k := by
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.mod_lt n hk
  have hcomm : n / k * k = k * (n / k) := Nat.mul_comm _ _
  unfold subbandSizes
  split
  · rename_i h0
    refine ⟨by simp; omega, ?_⟩
    have hn : n + k - 1 = k * (n / k) + (k - 1) := by omega
    rw [hn, Nat.mul_add_div hk, Nat.div_eq_of_lt (show k - 1 < k by omega)]
    simp
  · rename_i h0
    refine ⟨by simp; omega, ?_⟩
    have hn : n + k - 1 = k * (n / k + 1) + (n % k - 1) := by rw [Nat.mul_succ]; omega
    rw [hn, Nat.mul_add_div hk, Nat.div_eq_of_lt (show n % k - 1 < k by omega)]
    simp

end FiveGLean.TS36213.Csi
