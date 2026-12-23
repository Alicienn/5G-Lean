/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.212 clause 6.2.7: data and control multiplexing on PUSCH with UL-SCH

The six steps of the clause on resource elements: reservation for a HARQ-ACK of at most two
bits, HARQ-ACK, CG-UCI, CSI part 1 and part 2, UL-SCH, puncturing of the reserved elements
and the read out in symbol order. One resource element carries `N_L · Q_m` coded bits, so
all lengths here are numbers of resource elements (the clause's `G(i)` divided by
`N_L · Q_m`); with these multiples the clause's tests on bits and on elements agree.

Theorems: the spread selection takes the requested number of distinct elements; CSI part 1 is
never punctured by the HARQ-ACK; every resource element of the PUSCH receives a source. Step 2A
of TS 38.212 V19.4.0 tests the count of the first hop `m(1)` where hop `i` is meant; the
literal rule can place many modulation symbols on one element (`cgUciLiteral_collides`).
-/

namespace FiveGLean.TS38212.UlschMux

/-! ## Spread selection -/

variable {α : Type}

/-- Take `n` elements of `l`, one every `d`, and return them with the elements left over. -/
def spread (d : Nat) : Nat → List α → List α × List α
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs =>
    let r := spread d n (xs.drop (d - 1))
    (x :: r.1, xs.take (d - 1) ++ r.2)

theorem spread_perm (d n : Nat) (l : List α) :
    ((spread d n l).1 ++ (spread d n l).2).Perm l := by
  induction n generalizing l with
  | zero => simp [spread]
  | succ n ih =>
    cases l with
    | nil => simp [spread]
    | cons x xs =>
      simp only [spread, List.cons_append]
      refine List.Perm.cons x ?_
      have h := ih (xs.drop (d - 1))
      refine (List.perm_append_comm_assoc _ _ _).trans ?_
      exact (h.append_left _).trans (by rw [List.take_append_drop])

theorem spread_length (d : Nat) (hd : 0 < d) (n : Nat) (l : List α) (h : n * d ≤ l.length) :
    (spread d n l).1.length = n := by
  induction n generalizing l with
  | zero => simp [spread]
  | succ n ih =>
    rw [Nat.succ_mul] at h
    cases l with
    | nil => simp at h; omega
    | cons x xs =>
      simp only [List.length_cons] at h
      simp only [spread, List.length_cons]
      rw [ih]
      rw [List.length_drop]
      omega

/-- The selection of one OFDM symbol: all free elements (`d = 1`) when at least as many are
needed, otherwise `n` elements at the distance `d = ⌊free / n⌋`. -/
@[req "REQ-38212-6.2.7-108" "REQ-38212-6.2.7-111" "REQ-38212-6.2.7-207"
  "REQ-38212-6.2.7-210"]
def pick (free : List α) (n : Nat) : List α × List α :=
  if free.length ≤ n then (free, []) else spread (free.length / n) n free

/-- The chosen and the remaining elements are the free elements, so none is chosen twice. -/
theorem pick_perm (free : List α) (n : Nat) : ((pick free n).1 ++ (pick free n).2).Perm free := by
  unfold pick
  split
  · simp
  · exact spread_perm _ _ _

theorem pick_length (free : List α) (n : Nat) : (pick free n).1.length = min n free.length := by
  unfold pick
  split
  · show free.length = min n free.length
    omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [spread]
    · rw [spread_length _ (Nat.div_pos (by omega) hn) _ _ (Nat.mul_div_le _ _)]
      omega

theorem pick_subset (free : List α) (n : Nat) : (pick free n).1 ⊆ free := fun _ h =>
  (pick_perm free n).subset (List.mem_append_left _ h)

/-! ## Symbols and the walk over them -/

/-- What a coded bit of the PUSCH belongs to. -/
inductive Src where
  | ulsch | ack | cgUci | csi1 | csi2
  deriving DecidableEq, Repr

/-- The state of one OFDM symbol: the subcarriers still free for UCI, those still free for
UL-SCH, and those reserved for a HARQ-ACK of at most two bits. -/
structure Sym where
  uci : List Nat
  data : List Nat
  rvd : List Nat := []
  deriving Repr

/-- A symbol carrying DM-RS offers no element to UCI. -/
@[req "REQ-38212-6.2.7-021" "REQ-38212-6.2.7-022"]
def Sym.init (dmrs : Bool) (res : List Nat) : Sym := ⟨if dmrs then [] else res, res, []⟩

/-- Visit the symbols `syms` (the first one has index `l`), from index `start` on, and place
`need` elements among the candidates `cand` of each symbol. `upd` records the choice. Returns
the new symbols and the placed `(symbol, subcarrier)` pairs in the order of the coded bits. -/
def walk (cand : Sym → List Nat) (upd : Sym → List Nat → Sym) (start : Nat) :
    Nat → List Sym → Nat → List Sym × List (Nat × Nat)
  | _, [], _ => ([], [])
  | l, s :: ss, need =>
    let t := if l < start then [] else (pick (cand s) need).1
    let r := walk cand upd start (l + 1) ss (need - t.length)
    (upd s t :: r.1, t.map (Prod.mk l) ++ r.2)

/-- Number of candidates in the symbols from `start` on. -/
def capacity (cand : Sym → List Nat) (start : Nat) : Nat → List Sym → Nat
  | _, [] => 0
  | l, s :: ss => (if l < start then 0 else (cand s).length) + capacity cand start (l + 1) ss

/-- A walk places exactly the requested number of elements, or all candidates if there are
not enough. -/
theorem walk_length (cand : Sym → List Nat) (upd : Sym → List Nat → Sym) (start l need : Nat)
    (syms : List Sym) :
    (walk cand upd start l syms need).2.length = min need (capacity cand start l syms) := by
  induction syms generalizing l need with
  | nil => simp [walk, capacity]
  | cons s ss ih =>
    simp only [walk, capacity, List.length_append, List.length_map, ih]
    split
    · simp
    · rw [pick_length]
      omega

/-- Placed elements come from the candidates of their symbol. -/
theorem walk_mem (cand : Sym → List Nat) (upd : Sym → List Nat → Sym) (start l need : Nat)
    (syms : List Sym) (p : Nat × Nat) (h : p ∈ (walk cand upd start l syms need).2) :
    ∃ i s, syms[i]? = some s ∧ p.1 = l + i ∧ p.2 ∈ cand s := by
  induction syms generalizing l need with
  | nil => simp [walk] at h
  | cons s ss ih =>
    simp only [walk, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      refine ⟨0, s, rfl, rfl, ?_⟩
      split at hk
      · simp at hk
      · exact pick_subset _ _ hk
    · obtain ⟨i, s', hi, hl, hc⟩ := ih _ _ h
      exact ⟨i + 1, s', by simpa using hi, by omega, hc⟩

/-- A walk whose update leaves a field of a symbol unchanged leaves it unchanged. -/
theorem walk_keeps {β : Type} (field : Sym → β) (cand : Sym → List Nat)
    (upd : Sym → List Nat → Sym) (hupd : ∀ s t, field (upd s t) = field s)
    (start l need : Nat) (syms : List Sym) :
    (walk cand upd start l syms need).1.map field = syms.map field := by
  induction syms generalizing l need with
  | nil => simp [walk]
  | cons s ss ih => simp [walk, hupd, ih]

/-! ## The steps -/

/-- Chosen elements stop being free for UCI and for UL-SCH. -/
def occupy (s : Sym) (t : List Nat) : Sym :=
  { s with uci := s.uci.filter (· ∉ t), data := s.data.filter (· ∉ t) }

def reserve (s : Sym) (t : List Nat) : Sym := { s with rvd := s.rvd ++ t }

def keep (s : Sym) (_t : List Nat) : Sym := s

/-- The elements of one hop: first symbol for HARQ-ACK and CG-UCI (`l⁽ⁱ⁾`), first symbol for
CSI (`l_CSI⁽ⁱ⁾`), and the numbers of elements of each kind. -/
structure Hop where
  l : Nat
  lCsi : Nat
  ackRvd : Nat := 0
  ack : Nat := 0
  cgUci : Nat := 0
  csi1 : Nat := 0
  csi2 : Nat := 0
  deriving Repr

/-- One walk per hop, each from its own first symbol. -/
def perHop (cand : Sym → List Nat) (upd : Sym → List Nat → Sym) (start need : Hop → Nat) :
    List Hop → List Sym → List Sym × List (Nat × Nat)
  | [], syms => (syms, [])
  | h :: hs, syms =>
    let r := walk cand upd (start h) 0 syms (need h)
    let r' := perHop cand upd start need hs r.1
    (r'.1, r.2 ++ r'.2)

theorem perHop_keeps {β : Type} (field : Sym → β) (cand : Sym → List Nat)
    (upd : Sym → List Nat → Sym) (hupd : ∀ s t, field (upd s t) = field s)
    (start need : Hop → Nat) (hops : List Hop) (syms : List Sym) :
    (perHop cand upd start need hops syms).1.map field = syms.map field := by
  induction hops generalizing syms with
  | nil => rfl
  | cons h hs ih => simp only [perHop]; rw [ih, walk_keeps field _ _ hupd]

/-- The reserved sets do not change once step 1 is done, and every element placed by a later
walk is a candidate with respect to them. -/
theorem perHop_mem_of_rvd (cand : Sym → List Nat) (upd : Sym → List Nat → Sym)
    (hupd : ∀ s t, (upd s t).rvd = s.rvd) (P : Nat → List Nat → Prop)
    (hcand : ∀ s k, k ∈ cand s → P k s.rvd) (start need : Hop → Nat) (hops : List Hop)
    (syms : List Sym) (p : Nat × Nat) (h : p ∈ (perHop cand upd start need hops syms).2) :
    ∃ r, (syms.map (·.rvd))[p.1]? = some r ∧ P p.2 r := by
  induction hops generalizing syms with
  | nil => simp [perHop] at h
  | cons x xs ih =>
    simp only [perHop, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, s, hi, hl, hc⟩ := walk_mem _ _ _ _ _ _ _ h
      refine ⟨s.rvd, ?_, hcand s _ hc⟩
      rw [hl, Nat.zero_add]
      simp [hi]
    · obtain ⟨r, hr, hP⟩ := ih _ h
      rw [walk_keeps _ _ _ hupd] at hr
      exact ⟨r, hr, hP⟩

/-- The input of the procedure for a PUSCH with UL-SCH. -/
structure MuxIn where
  /-- For each OFDM symbol, whether it carries DM-RS and its data subcarriers. -/
  symbols : List (Bool × List Nat)
  /-- One hop, or two with frequency hopping. -/
  hops : List Hop
  /-- Number of HARQ-ACK information bits. -/
  oAck : Nat
  /-- Whether CG-UCI is multiplexed. -/
  hasCgUci : Bool := false

/-- A HARQ-ACK of at most two bits without CG-UCI punctures; otherwise it is rate matched. -/
def MuxIn.punctures (m : MuxIn) : Bool := decide (m.oAck ≤ 2) && !m.hasCgUci

/-- Step 1: reserve elements for a possible HARQ-ACK of at most two bits. -/
@[req "REQ-38212-6.2.7-069" "REQ-38212-6.2.7-078" "REQ-38212-6.2.7-079"
  "REQ-38212-6.2.7-080"]
def MuxIn.step1 (m : MuxIn) : List Sym :=
  let init := m.symbols.map fun s => Sym.init s.1 s.2
  if m.punctures then (perHop (·.uci) reserve (·.l) (·.ackRvd) m.hops init).1 else init

/-- Step 2: HARQ-ACK of more than two bits, or HARQ-ACK with CG-UCI. -/
@[req "REQ-38212-6.2.7-099" "REQ-38212-6.2.7-103" "REQ-38212-6.2.7-104"
  "REQ-38212-6.2.7-105"]
def MuxIn.step2 (m : MuxIn) : List Sym × List (Nat × Nat) :=
  if m.punctures then (m.step1, []) else perHop (·.uci) occupy (·.l) (·.ack) m.hops m.step1

/-- Step 2A: CG-UCI without HARQ-ACK (the hop's own count, see `cgUciLiteral_collides`). -/
@[req "REQ-38212-6.2.7-128"]
def MuxIn.step2A (m : MuxIn) : List Sym × List (Nat × Nat) :=
  perHop (·.uci) occupy (·.l) (·.cgUci) m.hops m.step2.1

/-- Step 3, CSI part 1: not on reserved elements. -/
@[req "REQ-38212-6.2.7-166" "REQ-38212-6.2.7-171" "REQ-38212-6.2.7-172"
  "REQ-38212-6.2.7-175"]
def MuxIn.step3a (m : MuxIn) : List Sym × List (Nat × Nat) :=
  perHop (fun s => s.uci.filter (· ∉ s.rvd)) occupy (·.lCsi) (·.csi1) m.hops m.step2A.1

/-- Step 3, CSI part 2: reserved elements are allowed. -/
@[req "REQ-38212-6.2.7-199" "REQ-38212-6.2.7-200" "REQ-38212-6.2.7-204"]
def MuxIn.step3b (m : MuxIn) : List Sym × List (Nat × Nat) :=
  perHop (·.uci) occupy (·.lCsi) (·.csi2) m.hops m.step3a.1

/-- The `(symbol, subcarrier)` pairs of the elements still free for UL-SCH. -/
def dataElems : Nat → List Sym → List (Nat × Nat)
  | _, [] => []
  | l, s :: ss => s.data.map (Prod.mk l) ++ dataElems (l + 1) ss

/-- Step 4: UL-SCH fills the remaining elements in symbol order. -/
@[req "REQ-38212-6.2.7-227" "REQ-38212-6.2.7-229" "REQ-38212-6.2.7-232"]
def MuxIn.step4 (m : MuxIn) : List (Nat × Nat) := dataElems 0 m.step3b.1

/-- Step 5: a HARQ-ACK of at most two bits overwrites reserved elements. -/
@[req "REQ-38212-6.2.7-241" "REQ-38212-6.2.7-245" "REQ-38212-6.2.7-246"
  "REQ-38212-6.2.7-247"]
def MuxIn.step5 (m : MuxIn) : List (Nat × Nat) :=
  if m.punctures then (perHop (·.rvd) keep (·.l) (·.ack) m.hops m.step3b.1).2 else []

/-- All placements in the order in which the clause writes them; a later one overwrites. -/
def MuxIn.writes (m : MuxIn) : List ((Nat × Nat) × Src) :=
  m.step2.2.map (·, .ack) ++ m.step2A.2.map (·, .cgUci) ++ m.step3a.2.map (·, .csi1) ++
    m.step3b.2.map (·, .csi2) ++ m.step4.map (·, .ulsch) ++ m.step5.map (·, .ack)

/-- What the element `p` finally carries. -/
def MuxIn.sourceAt (m : MuxIn) (p : Nat × Nat) : Option Src :=
  (m.writes.reverse.find? (·.1 == p)).map (·.2)

/-- Step 6: the sources of the multiplexed sequence, symbol by symbol and in increasing
subcarrier order. -/
@[req "REQ-38212-6.2.7-267" "REQ-38212-6.2.7-269" "REQ-38212-6.2.7-270"
  "REQ-38212-6.2.7-272"]
def MuxIn.output (m : MuxIn) : List (Option Src) :=
  m.symbols.zipIdx.flatMap fun (s, l) => s.2.map fun k => m.sourceAt (l, k)

/-! ## CSI part 1 is never punctured -/

theorem step3a_not_reserved (m : MuxIn) (p : Nat × Nat) (h : p ∈ m.step3a.2) :
    ∃ r, (m.step2A.1.map (·.rvd))[p.1]? = some r ∧ p.2 ∉ r :=
  perHop_mem_of_rvd _ occupy (fun _ _ => rfl) (fun k r => k ∉ r)
    (fun s k hk => by simpa using (List.mem_filter.mp hk).2) _ _ _ _ p h

theorem step3b_rvd (m : MuxIn) : m.step3b.1.map (·.rvd) = m.step2A.1.map (·.rvd) := by
  unfold MuxIn.step3b MuxIn.step3a
  rw [perHop_keeps (·.rvd) _ occupy (fun _ _ => rfl),
    perHop_keeps (·.rvd) _ occupy (fun _ _ => rfl)]

/-- No element of CSI part 1 is overwritten by the puncturing HARQ-ACK. -/
theorem csi1_not_punctured (m : MuxIn) (p : Nat × Nat) (h : p ∈ m.step3a.2) : p ∉ m.step5 := by
  intro h5
  unfold MuxIn.step5 at h5
  split at h5
  · obtain ⟨r, hr, hk⟩ := step3a_not_reserved m p h
    obtain ⟨r', hr', hk'⟩ := perHop_mem_of_rvd (·.rvd) keep (fun _ _ => rfl) (fun k r => k ∈ r)
      (fun _ _ hk => hk) _ _ _ _ p h5
    rw [step3b_rvd, hr] at hr'
    cases hr'
    exact hk hk'
  · simp at h5

/-! ## Every element is filled -/

/-- Each subcarrier of each symbol is either still free for UL-SCH or already written. -/
def Covered (res : List (List Nat)) (syms : List Sym) (log : List (Nat × Nat)) : Prop :=
  ∀ l r k, res[l]? = some r → k ∈ r → (∃ s, syms[l]? = some s ∧ k ∈ s.data) ∨ (l, k) ∈ log

theorem walk_getElem (cand : Sym → List Nat) (start l need : Nat) (syms : List Sym) (i : Nat)
    (s : Sym) (k : Nat) (hs : syms[i]? = some s) (hk : k ∈ s.data) :
    (∃ s', (walk cand occupy start l syms need).1[i]? = some s' ∧ k ∈ s'.data) ∨
      (l + i, k) ∈ (walk cand occupy start l syms need).2 := by
  induction syms generalizing l need i with
  | nil => simp at hs
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      simp only [walk, Nat.add_zero, List.getElem?_cons_zero, List.mem_append]
      by_cases h : k ∈ (if l < start then [] else (pick (cand x) need).1)
      · exact Or.inr (Or.inl (List.mem_map.mpr ⟨k, h, rfl⟩))
      · exact Or.inl ⟨_, rfl, List.mem_filter.mpr ⟨hk, decide_eq_true h⟩⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hs
      simp only [walk, List.getElem?_cons_succ, List.mem_append]
      rcases ih (l + 1) (need - (if l < start then [] else (pick (cand x) need).1).length) i hs
        with h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr ?_)
        have e : l + (i + 1) = l + 1 + i := by omega
        rw [e]
        exact h

theorem covered_perHop (res : List (List Nat)) (cand : Sym → List Nat) (start need : Hop → Nat)
    (hops : List Hop) (syms : List Sym) (log : List (Nat × Nat))
    (h : Covered res syms log) :
    Covered res (perHop cand occupy start need hops syms).1
      (log ++ (perHop cand occupy start need hops syms).2) := by
  induction hops generalizing syms log with
  | nil => simpa [perHop] using h
  | cons x xs ih =>
    simp only [perHop]
    rw [← List.append_assoc]
    refine ih _ _ fun l r k hr hk => ?_
    rcases h l r k hr hk with ⟨s, hs, hks⟩ | hlog
    · rcases walk_getElem cand (start x) 0 (need x) syms l s k hs hks with hw | hw
      · exact Or.inl hw
      · rw [Nat.zero_add] at hw
        exact Or.inr (List.mem_append_right _ hw)
    · exact Or.inr (List.mem_append_left _ hlog)

theorem mem_dataElems (l : Nat) (syms : List Sym) (i : Nat) (s : Sym) (k : Nat)
    (hs : syms[i]? = some s) (hk : k ∈ s.data) : (l + i, k) ∈ dataElems l syms := by
  induction syms generalizing l i with
  | nil => simp at hs
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    | succ i =>
      simp only [List.getElem?_cons_succ] at hs
      have e : l + (i + 1) = l + 1 + i := by omega
      rw [e]
      exact List.mem_append_right _ (ih _ _ hs)

theorem step1_data (m : MuxIn) : m.step1.map (·.data) = m.symbols.map (·.2) := by
  unfold MuxIn.step1
  split
  · rw [perHop_keeps (·.data) _ reserve (fun _ _ => rfl)]
    simp [Sym.init]
  · simp [Sym.init]

theorem covered_step1 (m : MuxIn) : Covered (m.symbols.map (·.2)) m.step1 [] := by
  intro l r k hr hk
  rw [← step1_data, List.getElem?_map] at hr
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact Or.inl ⟨s, hs, hk⟩

/-- Every data subcarrier of every PUSCH symbol carries something. -/
theorem sourceAt_isSome (m : MuxIn) (l k : Nat) (r : List Nat)
    (hr : (m.symbols.map (·.2))[l]? = some r) (hk : k ∈ r) : (m.sourceAt (l, k)).isSome := by
  have c2 : Covered (m.symbols.map (·.2)) m.step2.1 m.step2.2 := by
    unfold MuxIn.step2
    split
    · exact covered_step1 m
    · simpa using covered_perHop _ _ _ _ _ _ _ (covered_step1 m)
  have c2A := covered_perHop _ (·.uci) (·.l) (·.cgUci) m.hops _ _ c2
  have c3a := covered_perHop _ (fun s => s.uci.filter (· ∉ s.rvd)) (·.lCsi) (·.csi1) m.hops _ _ c2A
  have c3b := covered_perHop _ (·.uci) (·.lCsi) (·.csi2) m.hops _ _ c3a
  have hw : ∃ src, ((l, k), src) ∈ m.writes := by
    simp only [MuxIn.writes, List.mem_append, List.mem_map]
    rcases c3b l r k hr hk with ⟨s, hs, hks⟩ | hlog
    · have := mem_dataElems 0 _ l s k hs hks
      rw [Nat.zero_add] at this
      exact ⟨.ulsch, Or.inl (Or.inr ⟨_, this, rfl⟩)⟩
    · simp only [List.mem_append] at hlog
      rcases hlog with ((h | h) | h) | h
      · exact ⟨.ack, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, h, rfl⟩))))⟩
      · exact ⟨.cgUci, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, h, rfl⟩))))⟩
      · exact ⟨.csi1, Or.inl (Or.inl (Or.inl (Or.inr ⟨_, h, rfl⟩)))⟩
      · exact ⟨.csi2, Or.inl (Or.inl (Or.inr ⟨_, h, rfl⟩))⟩
  obtain ⟨src, hsrc⟩ := hw
  unfold MuxIn.sourceAt
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨_, List.mem_reverse.mpr hsrc, by simp⟩

/-! ## Frequency hopping splits -/

/-- With frequency hopping, `G(1) = ⌊G / 2⌋` and `G(2) = ⌈G / 2⌉` (in elements). -/
@[req "REQ-38212-6.2.7-029" "REQ-38212-6.2.7-031" "REQ-38212-6.2.7-032"]
def hopSplit (g : Nat) : Nat × Nat := (g / 2, (g + 1) / 2)

theorem hopSplit_sum (g : Nat) : (hopSplit g).1 + (hopSplit g).2 = g := by
  simp only [hopSplit]
  omega

/-! ## The CG-UCI rule as written -/

/-- Step 2A as written in V19.4.0: the subcarrier indices `j · d` of one symbol of hop `i` with
`M` free elements, `g` elements for the hop, `mi` of them already placed, and `m1` placed in
the first hop, which the clause tests instead of `mi`. -/
def cgUciLiteral (M g mi m1 : Nat) : List Nat :=
  if M + m1 ≤ g then List.range M else (List.range (g - mi)).map (· * (M / (g - mi)))

/-- With 12 free subcarriers and 24 elements for each hop, the second hop puts 24 modulation
symbols on subcarrier 0, because hop 1 has already placed `m(1) = 24`. -/
@[req "REQ-38212-6.2.7-128"]
theorem cgUciLiteral_collides : cgUciLiteral 12 24 0 24 = List.replicate 24 0 := by
  decide +kernel

/-- With the hop's own count, as `pick` does, the same symbol takes its 12 elements once. -/
theorem cgUci_pick_ok : (pick (List.range 12) 24).1 = List.range 12 := by
  decide +kernel

/-! ## Example -/

/-- One DM-RS symbol of 6 subcarriers and two data symbols of 12, a 2-bit HARQ-ACK with 4
reserved elements, 3 of them used, and 6 elements of CSI part 1: the HARQ-ACK punctures
reserved elements and CSI part 1 keeps all of its 6. -/
example :
    let m : MuxIn :=
      { symbols := [(true, List.range 6), (false, List.range 12), (false, List.range 12)]
        hops := [{ l := 1, lCsi := 1, ackRvd := 4, ack := 3, csi1 := 6 }]
        oAck := 2 }
    m.step5 = [(1, 0), (1, 3), (1, 6)] ∧ m.output.count (some .csi1) = 6 ∧
      m.output.count (some .ack) = 3 ∧ m.output.count none = 0 := by
  decide +kernel

end FiveGLean.TS38212.UlschMux
