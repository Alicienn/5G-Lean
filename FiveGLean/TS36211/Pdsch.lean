/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36211.Mapper

/-!
# TS 36.211: resource element mapping of the PDSCH (clauses 6.3.5, 6.4, 6.4.1 and 6.4.2)

Which resource elements carry a PDSCH symbol, which are counted but lost and which are not part of
the mapping, as a decision function over properties of the element. The properties themselves
(positions of the reference signals, of the control channels) are computed elsewhere.
-/

namespace FiveGLean.TS36211.Pdsch

open FiveGLean.Spec
open FiveGLean.TS36211.Mapper (Status)

/-! ## Antenna ports -/

/-- Antenna port sets of a PDSCH without UE-specific reference signals: those of the PBCH. -/
@[req "REQ-36211-6.4-002"]
def commonPortSets : List (List Nat) := [[0], [0, 1], [0, 1, 2, 3]]

/-- Table 6.3.4.4-1: ports of codeword 0 and of codeword 1 for `v` layers with two sets of
quasi-co-location parameters. -/
def qclPorts : Nat → List Nat × List Nat
  | 2 => ([7], [8])
  | 3 => ([7], [9, 10])
  | 4 => ([7, 8], [9, 10])
  | 5 => ([7, 8], [9, 10, 12])
  | 6 => ([7, 8, 11], [9, 10, 12])
  | 7 => ([7, 8, 11], [9, 10, 12, 14])
  | 8 => ([7, 8, 11, 13], [9, 10, 12, 14])
  | _ => ([], [])

/-- The table uses one port per layer, all distinct. -/
theorem qclPorts_layers :
    ∀ v < 9, 2 ≤ v →
      ((qclPorts v).1 ++ (qclPorts v).2).length = v ∧ ((qclPorts v).1 ++ (qclPorts v).2).Nodup := by
  decide

/-- Whether `ports` is an antenna port set of a PDSCH with UE-specific reference signals and `v`
layers; in MBSFN subframes only the sets that depend on `v` are allowed. -/
@[req "REQ-36211-6.4-003" "REQ-36211-6.4-004"]
def ueRsPortSet (mbsfn : Bool) (v : Nat) (ports : List Nat) : Bool :=
  (!mbsfn && [[5], [7], [8], [11], [13], [11, 13]].contains ports) ||
    ports == List.range' 7 v ||
    ports == (qclPorts v).1 ++ (qclPorts v).2

/-! ## The mapping decision -/

/-- Properties of the PDSCH transmission. -/
structure Ctx where
  /-- The antenna port mapped. -/
  port : Nat := 0
  /-- Frame structure type 1, 2 or 3. -/
  frameType : Nat := 1
  /-- The DCI uses the C-RNTI or semi-persistent C-RNTI. -/
  crnti : Bool := true
  /-- The UE is a bandwidth reduced low complexity or coverage enhancement UE. -/
  blce : Bool := false
  deriving Repr, Inhabited

/-- Properties of a resource element. -/
structure ReInfo where
  /-- In a physical resource block assigned for transmission. -/
  assigned : Bool := true
  /-- Core part of the PBCH or a synchronization signal. -/
  pbchSync : Bool := false
  /-- Cell-specific reference signal (assumed position). -/
  crs : Bool := false
  /-- UE-specific reference signal of this PDSCH. -/
  ueRs : Bool := false
  /-- Zero-power or non-zero-power CSI reference signal. -/
  csi : Bool := false
  /-- The PRB pair carries the EPDCCH associated with the PDSCH. -/
  epdcchPrbPair : Bool := false
  /-- The PRB pair carries PBCH or synchronization signals. -/
  syncPrbPair : Bool := false
  /-- The PRB pair carries the PBCH. -/
  pbchPrbPair : Bool := false
  /-- Before the data start symbol. -/
  beforeStart : Bool := false
  /-- Belongs to a PRB pair of RSS. -/
  rss : Bool := false
  /-- Belongs to a PRB in which PRS is transmitted, muted or not. -/
  prs : Bool := false
  /-- Reserved in a partially reserved subframe. -/
  reserved : Bool := false
  /-- Punctured at a narrowband edge. -/
  punctured : Bool := false
  /-- Position of the CRS of subframe 0 in an MBSFN subframe, for CE mode B in mode 9. -/
  ceMbsfnCrs : Bool := false
  deriving Repr, Inhabited

/-- Ports that avoid whole PRB pairs carrying PBCH or synchronization signals. -/
def portExcluded (c : Ctx) (e : ReInfo) : Bool :=
  (decide (7 ≤ c.port ∧ c.port ≤ 14) && e.syncPrbPair) ||
    (c.port == 5 && c.frameType == 1 && e.syncPrbPair) ||
    (c.port == 5 && c.frameType == 2 && e.pbchPrbPair)

/-- Elements that are not part of the mapping whatever the UE. -/
def outside (c : Ctx) (e : ReInfo) : Bool :=
  !e.assigned || e.crs || e.ueRs || e.epdcchPrbPair || e.beforeStart || portExcluded c e ||
    (c.blce && e.ceMbsfnCrs)

/-- Elements that are counted in the mapping of a BL/CE UE but not transmitted. -/
def ceLost (e : ReInfo) : Bool :=
  e.pbchSync || e.csi || e.rss || e.prs || e.reserved || e.punctured

/-- What happens to a resource element in the PDSCH mapping. -/
@[req "REQ-36211-6.4-001"]
def pdschStatus (c : Ctx) (e : ReInfo) : Status :=
  if outside c e then .skipped
  else if c.blce && ceLost e then .counted
  else if e.pbchSync || (c.crnti && e.csi) then .skipped
  else .sent

/-- Symbols are mapped in sequence onto the resource elements that are sent. -/
@[req "REQ-36211-6.3.5-001"]
def pdschMap {ρ α : Type} (c : Ctx) (info : ρ → ReInfo) (res : List ρ) (symbols : List α) :
    List (ρ × α) :=
  Mapper.mapSymbols (fun r => pdschStatus c (info r)) res symbols

theorem pdschMap_only_sent {ρ α : Type} (c : Ctx) (info : ρ → ReInfo) (res : List ρ)
    (symbols : List α) :
    ∀ p ∈ pdschMap c info res symbols, pdschStatus c (info p.1) = .sent :=
  Mapper.mapSymbols_sent _ res symbols

/-- The first criteria of the general mapping: only assigned resource blocks, no core PBCH or
synchronization signals, no cell-specific reference signals. -/
@[req "REQ-36211-6.3.5-002" "REQ-36211-6.3.5-003" "REQ-36211-6.3.5-004"]
theorem status_general (c : Ctx) (e : ReInfo)
    (h : e.assigned = false ∨ e.pbchSync = true ∨ e.crs = true) : pdschStatus c e ≠ .sent := by
  intro hs
  unfold pdschStatus at hs
  split at hs
  · cases hs
  · rename_i ho
    split at hs
    · cases hs
    · rename_i hc
      split at hs
      · cases hs
      · rename_i hn
        rcases h with h | h | h
        · simp [outside, h] at ho
        · simp [h] at hn
        · simp [outside, h] at ho

/-- No symbol on the UE-specific reference signals of the PDSCH, on the PRB pairs of its EPDCCH,
or before the data start symbol. -/
@[req "REQ-36211-6.4-005" "REQ-36211-6.4-013" "REQ-36211-6.4-017" "REQ-36211-6.4-018"]
theorem status_excluded (c : Ctx) (e : ReInfo)
    (h : e.ueRs = true ∨ e.epdcchPrbPair = true ∨ e.beforeStart = true) :
    pdschStatus c e = .skipped := by
  rcases h with h | h | h <;> simp [pdschStatus, outside, h]

/-- With the C-RNTI, no symbol on zero-power nor non-zero-power CSI reference signals. -/
@[req "REQ-36211-6.4-007" "REQ-36211-6.4-011"]
theorem status_csi (c : Ctx) (e : ReInfo) (h : c.crnti = true) (hc : e.csi = true) :
    pdschStatus c e ≠ .sent := by
  unfold pdschStatus
  split
  · simp
  · split
    · simp
    · simp [h, hc]

/-- Ports 7 to 14, and port 5 in frame structure type 1, avoid the PRB pairs of the PBCH and
synchronization signals; port 5 in frame structure type 2 avoids those of the PBCH. -/
@[req "REQ-36211-6.4-014" "REQ-36211-6.4-015" "REQ-36211-6.4-016"]
theorem status_port (c : Ctx) (e : ReInfo)
    (h : (7 ≤ c.port ∧ c.port ≤ 14 ∧ e.syncPrbPair = true) ∨
      (c.port = 5 ∧ c.frameType = 1 ∧ e.syncPrbPair = true) ∨
      (c.port = 5 ∧ c.frameType = 2 ∧ e.pbchPrbPair = true)) :
    pdschStatus c e = .skipped := by
  have : portExcluded c e = true := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [portExcluded, *]
  simp [pdschStatus, outside, this]

/-- A BL/CE UE counts but does not transmit: CSI reference signals, synchronization signals and
PBCH, RSS PRB pairs, PRS PRBs, reserved elements and punctured subcarriers. -/
@[req "REQ-36211-6.4.1-001" "REQ-36211-6.4.1-002" "REQ-36211-6.4.1-003" "REQ-36211-6.4.1-005"]
theorem status_ce_counted (c : Ctx) (e : ReInfo) (hc : c.blce = true) (ho : outside c e = false)
    (h : ceLost e = true) : pdschStatus c e = .counted := by
  simp [pdschStatus, ho, hc, h]

/-- Partially reserved subframes and punctured subcarriers. -/
@[req "REQ-36211-6.4.1-008" "REQ-36211-6.3.5-006"]
theorem status_ce_reserved (c : Ctx) (e : ReInfo) (hc : c.blce = true) (ho : outside c e = false)
    (h : e.reserved = true ∨ e.punctured = true) : pdschStatus c e = .counted :=
  status_ce_counted c e hc ho (by rcases h with h | h <;> simp [ceLost, h])

/-- For CE mode B in transmission mode 9, MBSFN subframes: the positions of the reference signals
of subframe 0 are neither counted nor used. -/
@[req "REQ-36211-6.4.1-004"]
theorem status_ce_mbsfn (c : Ctx) (e : ReInfo) (hc : c.blce = true) (h : e.ceMbsfnCrs = true) :
    pdschStatus c e = .skipped := by
  simp [pdschStatus, outside, hc, h]

/-! ## Puncturing at the narrowband edges -/

/-- `ce-punctured-subcarriers-DL`: number of subcarriers punctured at the upper or lower edge of
the narrowbands above and below the DC subcarrier. -/
def punctureSetting : Nat → Option (Bool × Nat × Nat)
  | 0 => some (true, 2, 1)
  | 1 => some (true, 1, 0)
  | 2 => some (false, 0, 1)
  | 3 => some (false, 1, 2)
  | _ => none

/-- Whether subcarrier `k` of a narrowband of 72 subcarriers is punctured, for setting `s` and a
narrowband above or below DC. -/
def punctured (s : Nat) (aboveDc : Bool) (k : Nat) : Bool :=
  match punctureSetting s with
  | none => false
  | some (upper, above, below) =>
    let n := if aboveDc then above else below
    if upper then decide (72 - n ≤ k ∧ k < 72) else decide (k < n)

/-- With transmit diversity, a pair of elements of a symbol closer than 3 subcarriers is counted
and lost as soon as one of the two is. -/
@[req "REQ-36211-6.4.1-006"]
def pairPunctured (p1 p2 : Bool) : Bool × Bool := (p1 || p2, p1 || p2)

theorem pairPunctured_joint (p1 p2 : Bool) :
    (pairPunctured p1 p2).1 = (pairPunctured p1 p2).2 ∧
      (p1 = true ∨ p2 = true → (pairPunctured p1 p2).1 = true) := by
  cases p1 <;> cases p2 <;> simp [pairPunctured]

/-! ## Order of the mapping -/

/-- The resource elements of a subframe in the order of the mapping: in the first slot, then the
second, in each slot symbol by symbol and, within a symbol, in increasing subcarrier order. -/
@[req "REQ-36211-6.3.5-005" "REQ-36211-6.4.1-007"]
def subframeOrder (ks : List Nat) (symbols : Nat → List Nat) (slots : List Nat) :
    List (Nat × Nat × Nat) :=
  slots.flatMap fun s => (symbols s).flatMap fun l => ks.map fun k => (s, l, k)

/-- The order of the mapping is lexicographic on slot, symbol and subcarrier. -/
theorem subframeOrder_sorted (ks : List Nat) (symbols : Nat → List Nat) (slots : List Nat)
    (hk : ks.Pairwise (· < ·)) (hs : slots.Pairwise (· < ·))
    (hl : ∀ s, (symbols s).Pairwise (· < ·)) :
    (subframeOrder ks symbols slots).Pairwise fun a b =>
      a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))) := by
  unfold subframeOrder
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, hs.imp fun {a b} hab x hx y hy => ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun l _ => ?_, (hl s).imp fun {a b} hab x hx y hy => ?_⟩
    · rw [List.pairwise_map]
      exact hk.imp fun {a b} h => Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact Or.inr ⟨rfl, Or.inl hab⟩
  · simp only [List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨_, _, _, _, rfl⟩ := hx
    obtain ⟨_, _, _, _, rfl⟩ := hy
    exact Or.inl hab

/-- Table 6.4.2-1: the first symbol `l_0` of a subslot PDSCH, per number of PDCCH symbols `1..3`
and downlink subslot `0..5`; `none` is the dash of the table. -/
def subslotStart (pdcchSymbols subslot : Nat) : Option Nat :=
  let table : List (List (Option Nat)) :=
    [[some 1, some 3, some 5, some 0, some 2, some 4],
     [none, some 2, some 5, some 0, some 2, some 4],
     [none, some 3, some 5, some 0, some 2, some 4]]
  match pdcchSymbols with
  | 0 => none
  | n + 1 => ((table[n]?).bind (·[subslot]?)).join

/-- The symbols of subslot PDSCH start at `l_0`; slot-PDSCH covers its own slot. -/
@[req "REQ-36211-6.4.2-001" "REQ-36211-6.4.2-002"]
def shortSymbols (l0 last : Nat) : List Nat := List.range' l0 (last + 1 - l0)

theorem shortSymbols_from (l0 last l : Nat) (h : l ∈ shortSymbols l0 last) : l0 ≤ l ∧ l ≤ last := by
  unfold shortSymbols at h
  rw [List.mem_range'_1] at h
  omega

/-- The first subslots of a subframe whose PDCCH takes two or three symbols cannot carry
PDSCH. -/
theorem subslot_blocked_by_control :
    subslotStart 2 0 = none ∧ subslotStart 3 0 = none ∧ subslotStart 1 0 = some 1 := by
  decide

/-- With UE-specific reference signals the PDSCH uses a physical resource block only if the
assignment contains the whole precoding resource block group, and not a group that carries the
SPDCCH. -/
@[req "REQ-36211-6.4.2-003" "REQ-36211-6.4.2-004"]
def prgUsable (assigned spdcch : Nat → Bool) (prg : List Nat) : Bool :=
  prg.all assigned && !prg.any spdcch

theorem prgUsable_all (assigned spdcch : Nat → Bool) (prg : List Nat)
    (h : prgUsable assigned spdcch prg = true) :
    ∀ n ∈ prg, assigned n = true ∧ spdcch n = false := by
  intro n hn
  simp only [prgUsable, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.any_eq_false, Bool.not_eq_true] at h
  exact ⟨h.1 n hn, h.2 n hn⟩

/-! ## Transmit diversity on symbols with CSI reference signals -/

/-- Groups the free subcarriers of a symbol in one resource block into pairs. -/
def pairsOf : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

/-- A symbol that contains CSI reference signals is used with transmit diversity only if it has an
even number of free elements and each pair of layer symbols falls on elements less than 3
subcarriers apart. -/
@[req "REQ-36211-6.4-019" "REQ-36211-6.4-020" "REQ-36211-6.4-021"]
def csiSymbolUsable (free : List Nat) : Bool :=
  free.length % 2 == 0 && (pairsOf free).all fun p => decide (p.2 - p.1 < 3)

/-- With semi-open-loop transmit diversity each pair is used or not on its own: the two elements
must be less than 3 subcarriers apart in the same resource block. -/
@[req "REQ-36211-6.4-022" "REQ-36211-6.4-023"]
def semiOpenLoopPairs (free : List Nat) : List (Nat × Nat) :=
  (pairsOf free).filter fun p => decide (p.2 - p.1 < 3)

theorem semiOpenLoopPairs_close (free : List Nat) :
    ∀ p ∈ semiOpenLoopPairs free, p.2 - p.1 < 3 := by
  intro p hp
  simpa [semiOpenLoopPairs] using (List.mem_filter.mp hp).2

/-! ## Subframes of a BL/CE transmission -/

/-- The subframes of a transmission of `n` subframes starting at `start`: the first `n` BL/CE
downlink subframes that are not fully reserved, within a horizon. A UE expects no PDSCH in the
other ones. -/
@[req "REQ-36211-6.4.1-010"]
def ceSubframes (usable : Nat → Bool) (start n horizon : Nat) : List Nat :=
  ((List.range' start horizon).filter usable).take n

theorem ceSubframes_usable (usable : Nat → Bool) (start n horizon : Nat) :
    ∀ i ∈ ceSubframes usable start n horizon, usable i = true ∧ start ≤ i := by
  intro i hi
  have := List.mem_filter.mp (List.mem_of_mem_take hi)
  refine ⟨this.2, ?_⟩
  have := (List.mem_range'_1.mp this.1).1
  omega

/-! ## Reference signal configurations assumed in the mapping -/

/-- The cell-specific reference positions excluded from a PDSCH are those of all the ports of the
cell with its frequency shift, whatever the port of the PDSCH. -/
@[req "REQ-36211-6.4-006"]
def assumedCrs {α : Type} (cellPorts : List Nat) (positions : Nat → List α) (_pdschPort : Nat) :
    List α :=
  cellPorts.flatMap positions

theorem assumedCrs_port_independent {α : Type} (ports : List Nat) (pos : Nat → List α)
    (a b : Nat) : assumedCrs ports pos a = assumedCrs ports pos b := rfl

end FiveGLean.TS36211.Pdsch
