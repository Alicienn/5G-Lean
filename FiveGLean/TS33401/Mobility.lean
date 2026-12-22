/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.KeyHierarchy

/-!
# TS 33.401 clauses 7.2.6.2, 7.2.8 and 7.2.9: AS key handling at setup and handover

The MME derives K_eNB and a chain of NH values from K_ASME; the NH chain has index `i` and
its NCC is `i mod 8`. The key K_eNB itself plays the part of the virtual NH with index 0.
At each handover the source eNB derives K_eNB* from the unused NH (vertical derivation) or
from the current K_eNB (horizontal derivation) with the target PCI and EARFCN-DL (A.5).

The model keeps the chain position as a natural number `idx` so that the 3-bit NCC wrap
around is explicit. `Inv` states what the three parties (MME, eNB, UE) must satisfy, and the
theorems below show that every intra-eNB, X2 and S1 handover preserves it. With the
invariant, the key the UE derives from the NCC in the handover command is exactly the key of
the eNB, so the radio keys agree after any number of handovers.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps

/-- The NH with index `i`: index 0 is K_eNB, index `i + 1` is derived from index `i` (A.4). -/
def nhAt (kasme k0 : Octets) : Nat → Octets
  | 0 => k0
  | i + 1 => nextHopEps kasme (nhAt kasme k0 i)

/-- NCC is the three least significant bits of the NH index (clause 7.2.2). -/
@[req "REQ-33401-7.2.8.1.1-001"]
def ncc (idx : Nat) : Fin 8 := ⟨idx % 8, Nat.mod_lt _ (by omega)⟩

/-- Constants of the context: K_ASME and the initial K_eNB. -/
structure Ctx where
  kasme : Octets
  k0 : Octets

/-- The target cell: PCI and EARFCN-DL. -/
structure Cell where
  pci : Nat
  earfcn : Nat

/-- The MME keeps the index of its latest NH. -/
structure Mme where
  idx : Nat

/-- The eNB keeps its current K_eNB, the NH index associated with it, and the unused NH. -/
structure Enb where
  key : Octets
  idx : Nat
  unused : Option Nat

/-- The UE keeps its current K_eNB and the NH index associated with it. -/
structure Ue where
  key : Octets
  idx : Nat

/-- The three parties. -/
structure State where
  mme : Mme
  enb : Enb
  ue : Ue

/-! ## Initial setup (clauses 7.2.6.2 and 7.2.8.1.1) -/

/-- At initial setup the MME derives K_eNB from K_ASME and the uplink NAS COUNT, then NH from
K_ASME and that K_eNB; K_eNB is associated with NCC 0, this first NH with NCC 1. The MME
sends only K_eNB to the eNB. -/
@[req "REQ-33401-7.2.6.2-003" "REQ-33401-7.2.6.2-004" "REQ-33401-7.2.6.2-005" "REQ-33401-7.2.6.2-006"]
def initialState (kasme : Octets) (ulCount : UInt32) : Ctx × State :=
  let k0 := keNB kasme ulCount
  ({ kasme, k0 },
   { mme := ⟨1⟩, enb := ⟨k0, 0, none⟩, ue := ⟨k0, 0⟩ })

/-- The first NH is derived from K_eNB (the SYNC input of the first derivation). -/
theorem first_nh (c : Ctx) : nhAt c.kasme c.k0 1 = nextHopEps c.kasme c.k0 := rfl

/-- The eNB gets no NH at initial setup and starts with NCC 0 (clause 7.2.8.1.1). -/
@[req "REQ-33401-7.2.8.1.1-002" "REQ-33401-7.2.8.1.1-003" "REQ-33401-7.2.8.1.1-001"]
theorem initial_enb (kasme : Octets) (ul : UInt32) :
    (initialState kasme ul).2.enb.unused = none ∧ (initialState kasme ul).2.enb.idx = 0 :=
  ⟨rfl, rfl⟩

/-- At initial setup the UE derives K_eNB from the K_ASME of its current context in the same
way as the MME (clause 7.2.6.2). -/
@[req "REQ-33401-7.2.6.2-008" "REQ-33401-7.2.6.2-009" "REQ-33401-7.2.6.2-010" "REQ-33401-7.2.6.2-011"]
theorem initial_ue_agrees (kasme : Octets) (ul : UInt32) :
    (initialState kasme ul).2.ue.key = (initialState kasme ul).2.enb.key := rfl

/-! ## Derivation at the source eNB and at the UE -/

/-- Basis of the derivation at the source eNB: the unused NH if there is one (vertical
derivation), else the current K_eNB (horizontal derivation) (clause 7.2.8.4.1). -/
def Enb.base (c : Ctx) (e : Enb) : Octets :=
  match e.unused with
  | some n => nhAt c.kasme c.k0 n
  | none => e.key

/-- The NH index whose NCC the source eNB sends in the handover command: the unused NH's,
or the one associated with the current K_eNB. -/
def Enb.sentIdx (e : Enb) : Nat := e.unused.getD e.idx

/-- K_eNB* derived at the source eNB. -/
@[req "REQ-33401-7.2.8.4.1-001" "REQ-33401-7.2.8.4.2-002" "REQ-33401-7.2.8.4.2-001"]
def Enb.star (c : Ctx) (e : Enb) (cell : Cell) : Octets :=
  keNBStar (e.base c) cell.pci cell.earfcn

/-- The first index at or after `cur` whose NCC is `r`: the UE iterates A.4 until the NCC
matches (clause 7.2.8.4.4). -/
def ueSyncIdx (cur : Nat) (r : Nat) : Nat := cur + (r + 8 - cur % 8) % 8

theorem ueSyncIdx_eq {cur n : Nat} (h1 : cur ≤ n) (h2 : n < cur + 8) :
    ueSyncIdx cur (n % 8) = n := by
  unfold ueSyncIdx
  omega

/-- UE behaviour at a handover, whatever its type (clause 7.2.8.4.4): with an NCC equal to the
one of its current K_eNB it derives horizontally; otherwise it first synchronises its NH. -/
@[req "REQ-33401-7.2.8.4.4-002" "REQ-33401-7.2.8.4.4-003" "REQ-33401-7.2.8.4.4-004" "REQ-33401-7.2.8.4.4-005"]
def Ue.handover (c : Ctx) (u : Ue) (r : Fin 8) (cell : Cell) : Ue :=
  if r.val = u.idx % 8 then
    { key := keNBStar u.key cell.pci cell.earfcn, idx := u.idx }
  else
    let j := ueSyncIdx u.idx r.val
    { key := keNBStar (nhAt c.kasme c.k0 j) cell.pci cell.earfcn, idx := j }

/-! ## The three handover types -/

/-- Intra-eNB handover (clause 7.2.8.4.1): K_eNB* becomes K_eNB, the NCC used is sent to the
UE, the MME takes no part. A used NH is consumed. -/
@[req "REQ-33401-7.2.8.4.1-002" "REQ-33401-7.2.8.4.1-003" "REQ-33401-7.2.8.4.1-001"]
def intraEnb (c : Ctx) (s : State) (cell : Cell) : State :=
  { mme := s.mme,
    enb := ⟨s.enb.star c cell, s.enb.sentIdx, none⟩,
    ue := s.ue.handover c (ncc s.enb.sentIdx) cell }

/-- X2 handover (clause 7.2.8.4.2): the source eNB forwards {K_eNB*, NCC} to the target eNB,
which uses K_eNB* directly. After the path switch the MME increases NCC, computes the next
NH from its stored NH and sends the new pair, which the target eNB stores. -/
@[req "REQ-33401-7.2.8.4.2-003" "REQ-33401-7.2.8.4.2-004" "REQ-33401-7.2.8.4.2-005" "REQ-33401-7.2.8.4.2-006"]
def x2Handover (c : Ctx) (s : State) (cell : Cell) : State :=
  let m := s.mme.idx + 1
  { mme := ⟨m⟩,
    enb := ⟨s.enb.star c cell, s.enb.sentIdx, some m⟩,
    ue := s.ue.handover c (ncc s.enb.sentIdx) cell }

/-- S1 handover (clause 7.2.8.4.3): the source MME increases its NCC and computes a fresh NH,
which reaches the target eNB in the handover request; the target eNB derives K_eNB* from it
(always vertical) and removes unused pairs. -/
@[req "REQ-33401-7.2.8.4.3-001" "REQ-33401-7.2.8.4.3-004" "REQ-33401-7.2.8.4.3-005" "REQ-33401-7.2.8.4.3-006"]
def s1Handover (c : Ctx) (s : State) (cell : Cell) : State :=
  let m := s.mme.idx + 1
  { mme := ⟨m⟩,
    enb := ⟨keNBStar (nhAt c.kasme c.k0 m) cell.pci cell.earfcn, m, none⟩,
    ue := s.ue.handover c (ncc m) cell }

/-- The new NH is computed by the MME from K_ASME and its stored NH (X2 path switch and S1
handover). -/
@[req "REQ-33401-7.2.8.4.2-008" "REQ-33401-7.2.8.4.2-009" "REQ-33401-7.2.8.4.3-002" "REQ-33401-7.2.8.4.3-003"]
theorem mme_next_nh (c : Ctx) (m : Nat) :
    nhAt c.kasme c.k0 (m + 1) = nextHopEps c.kasme (nhAt c.kasme c.k0 m) := rfl

/-- The target eNB stores the received pair and removes the other unused pairs. -/
@[req "REQ-33401-7.2.8.4.2-010" "REQ-33401-7.2.8.4.3-007" "REQ-33401-7.2.8.4.3-008"]
theorem x2_target_unused (c : Ctx) (s : State) (cell : Cell) :
    (x2Handover c s cell).enb.unused = some (s.mme.idx + 1) := rfl

/-! ## The invariant and its preservation -/

/-- The three parties are in step:
* the UE and the eNB hold the same K_eNB and the same associated index;
* the MME is at most two hops ahead of the eNB's index;
* an unused NH of the eNB is the MME's latest NH and is ahead of the current key;
* without an unused NH the MME is at most one hop ahead;
* the first NH (index 1) is never an unused NH of an eNB: it only seeds the chain. -/
def Inv (s : State) : Prop :=
  s.ue.key = s.enb.key ∧ s.ue.idx = s.enb.idx ∧
  s.enb.idx ≤ s.mme.idx ∧ s.mme.idx ≤ s.enb.idx + 2 ∧
  (∀ n, s.enb.unused = some n → n = s.mme.idx ∧ s.enb.idx < n) ∧
  (s.enb.unused = none → s.mme.idx ≤ s.enb.idx + 1) ∧
  1 ≤ s.mme.idx ∧ (∀ n, s.enb.unused = some n → 2 ≤ n)

/-- The initial state satisfies the invariant. -/
theorem initial_inv (kasme : Octets) (ul : UInt32) : Inv (initialState kasme ul).2 := by
  simp [initialState, Inv]

/-- The UE's derivation lands on the eNB's: when the UE's index is behind the sent index by
less than eight hops, the synchronisation reaches the sent index. -/
theorem ue_handover_vertical (c : Ctx) (u : Ue) (n : Nat) (cell : Cell)
    (h1 : u.idx < n) (h2 : n < u.idx + 8) :
    u.handover c (ncc n) cell =
      { key := keNBStar (nhAt c.kasme c.k0 n) cell.pci cell.earfcn, idx := n } := by
  have hne : (ncc n).val ≠ u.idx % 8 := by
    simp only [ncc]
    omega
  have hs : ueSyncIdx u.idx (ncc n).val = n := by
    simp only [ncc]
    exact ueSyncIdx_eq (by omega) h2
  simp only [Ue.handover, hne, ite_false, hs]

/-- A UE at the index of the sent NCC derives horizontally. -/
theorem ue_handover_horizontal (c : Ctx) (u : Ue) (cell : Cell) :
    u.handover c (ncc u.idx) cell = { key := keNBStar u.key cell.pci cell.earfcn, idx := u.idx } := by
  simp [Ue.handover, ncc]

/-- Intra-eNB handover preserves the invariant. -/
theorem intra_preserves (c : Ctx) (s : State) (cell : Cell) (h : Inv s) :
    Inv (intraEnb c s cell) := by
  obtain ⟨hk, hi, h1, h2, h3, h4, h5, h6⟩ := h
  rcases hu : s.enb.unused with _ | n
  · have := h4 hu
    have hs : s.enb.sentIdx = s.enb.idx := by simp [Enb.sentIdx, hu]
    have hb : s.enb.base c = s.enb.key := by simp [Enb.base, hu]
    have hv : s.ue.handover c (ncc s.enb.idx) cell =
        { key := keNBStar s.ue.key cell.pci cell.earfcn, idx := s.ue.idx } := by
      rw [← hi]; exact ue_handover_horizontal c s.ue cell
    simp only [Inv, intraEnb, Enb.star, hs, hb, hv]
    refine ⟨by simp [hk], by simp [hi], h1, h2, by simp, fun _ => this, h5, by simp⟩
  · obtain ⟨hn, hlt⟩ := h3 n hu
    have hs : s.enb.sentIdx = n := by simp [Enb.sentIdx, hu]
    have hb : s.enb.base c = nhAt c.kasme c.k0 n := by simp [Enb.base, hu]
    have hv := ue_handover_vertical c s.ue n cell (by omega) (by omega)
    simp only [Inv, intraEnb, Enb.star, hs, hb, hv]
    refine ⟨trivial, trivial, by omega, by omega, by simp, fun _ => by omega, h5, by simp⟩

/-- X2 handover preserves the invariant. -/
theorem x2_preserves (c : Ctx) (s : State) (cell : Cell) (h : Inv s) :
    Inv (x2Handover c s cell) := by
  obtain ⟨hk, hi, h1, h2, h3, h4, h5, h6⟩ := h
  rcases hu : s.enb.unused with _ | n
  · have := h4 hu
    have hs : s.enb.sentIdx = s.enb.idx := by simp [Enb.sentIdx, hu]
    have hb : s.enb.base c = s.enb.key := by simp [Enb.base, hu]
    have hv : s.ue.handover c (ncc s.enb.idx) cell =
        { key := keNBStar s.ue.key cell.pci cell.earfcn, idx := s.ue.idx } := by
      rw [← hi]; exact ue_handover_horizontal c s.ue cell
    simp only [Inv, x2Handover, Enb.star, hs, hb, hv]
    refine ⟨by simp [hk], by simp [hi], by omega, by omega, ?_, by simp, by omega, ?_⟩
    · intro n' hn'
      simp at hn'
      omega
    · intro n' hn'
      simp at hn'
      omega
  · obtain ⟨hn, hlt⟩ := h3 n hu
    have hs : s.enb.sentIdx = n := by simp [Enb.sentIdx, hu]
    have hb : s.enb.base c = nhAt c.kasme c.k0 n := by simp [Enb.base, hu]
    have hv := ue_handover_vertical c s.ue n cell (by omega) (by omega)
    simp only [Inv, x2Handover, Enb.star, hs, hb, hv]
    refine ⟨trivial, trivial, by omega, by omega, ?_, by simp, by omega, ?_⟩
    · intro n' hn'
      simp at hn'
      omega
    · intro n' hn'
      simp at hn'
      omega

/-- S1 handover preserves the invariant. -/
theorem s1_preserves (c : Ctx) (s : State) (cell : Cell) (h : Inv s) :
    Inv (s1Handover c s cell) := by
  obtain ⟨hk, hi, h1, h2, h3, h4, h5, h6⟩ := h
  have hv := ue_handover_vertical c s.ue (s.mme.idx + 1) cell (by omega) (by omega)
  simp only [Inv, s1Handover, hv]
  refine ⟨trivial, trivial, by omega, by omega, by simp, fun _ => by omega, by omega, by simp⟩

/-- A handover of any type. -/
inductive HoType
  | intra
  | x2
  | s1
  deriving DecidableEq, Repr

def handover (c : Ctx) (t : HoType) (s : State) (cell : Cell) : State :=
  match t with
  | .intra => intraEnb c s cell
  | .x2 => x2Handover c s cell
  | .s1 => s1Handover c s cell

/-- Any handover preserves the invariant. -/
theorem handover_preserves (c : Ctx) (t : HoType) (s : State) (cell : Cell) (h : Inv s) :
    Inv (handover c t s cell) := by
  cases t
  · exact intra_preserves c s cell h
  · exact x2_preserves c s cell h
  · exact s1_preserves c s cell h

/-- Run a sequence of handovers. -/
def run (c : Ctx) (s : State) : List (HoType × Cell) → State
  | [] => s
  | (t, cell) :: r => run c (handover c t s cell) r

/-- After any sequence of handovers from the initial state, the UE and the eNB share the same
K_eNB: the UE catches up with the NH chain from the NCC alone. -/
@[req "REQ-33401-7.2.8.3-003" "REQ-33401-7.2.8.4.4-001" "REQ-33401-7.2.8.4.4-005"]
theorem ue_enb_keys_agree (kasme : Octets) (ul : UInt32) (hos : List (HoType × Cell)) :
    let r := initialState kasme ul
    (run r.1 r.2 hos).ue.key = (run r.1 r.2 hos).enb.key := by
  intro r
  have gen : ∀ (hos : List (HoType × Cell)) (s : State), Inv s →
      (run r.1 s hos).ue.key = (run r.1 s hos).enb.key ∧ Inv (run r.1 s hos) := by
    intro hos
    induction hos with
    | nil => intro s h; exact ⟨h.1, h⟩
    | cons x rest ih =>
      intro s h
      exact ih _ (handover_preserves r.1 x.1 s x.2 h)
  exact (gen hos r.2 (initial_inv kasme ul)).1

/-- The first {NH, NCC = 1} pair, derived at the initial setup, is never used to derive a K_eNB*:
whenever an eNB holds an unused NH, its index is at least 2 (notes of clauses 7.2.8.1.1 and
7.2.8.3). -/
theorem first_nh_never_used (kasme : Octets) (ul : UInt32) (hos : List (HoType × Cell)) :
    let r := initialState kasme ul
    ∀ n, (run r.1 r.2 hos).enb.unused = some n → 2 ≤ n := by
  intro r
  have gen : ∀ (hos : List (HoType × Cell)) (s : State), Inv s →
      Inv (run r.1 s hos) := by
    intro hos
    induction hos with
    | nil => intro s h; exact h
    | cons x rest ih =>
      intro s h
      exact ih _ (handover_preserves r.1 x.1 s x.2 h)
  exact (gen hos r.2 (initial_inv kasme ul)).2.2.2.2.2.2.2

/-! ## Two-hop forward security: the NH counters -/

/-- The NCC the eNB sends is the 3 least significant bits of the index it uses. -/
theorem sent_ncc (e : Enb) : (ncc e.sentIdx).val = e.sentIdx % 8 := rfl

/-- The NCC wraps around after eight steps: the UE can only synchronise when it is less than
eight NH steps behind (clause 7.2.2: NCC is the three least significant bits of the counter). -/
theorem ncc_wrap (i : Nat) : ncc (i + 8) = ncc i := by
  apply Fin.ext
  simp only [ncc]
  omega

/-! ## Key change on the fly (clauses 7.2.9 and 7.2.8.3) -/

/-- Re-keying: the MME derives a fresh K_eNB from K_ASME and the uplink NAS COUNT of the most
recent NAS Security Mode Complete, and the chain restarts: the new K_eNB has NCC 0 and the new
NH, derived from it, NCC 1. Old NH values are deleted. -/
@[req "REQ-33401-7.2.8.3-001" "REQ-33401-7.2.8.3-002" "REQ-33401-7.2.9.2-017" "REQ-33401-7.2.9.2-016"]
def rekey (kasme : Octets) (ulCount : UInt32) : Ctx × State :=
  initialState kasme ulCount

/-- The UE derives the temporary K_eNB from the same inputs, then K_eNB* as in a handover
(clause 7.2.9.2). The eNB takes the K_eNB it received from the MME as the basis. -/
@[req "REQ-33401-7.2.9.2-008" "REQ-33401-7.2.9.2-009" "REQ-33401-7.2.9.2-010" "REQ-33401-7.2.9.2-007"]
theorem rekey_agree (kasme : Octets) (ul : UInt32) (cell : Cell) :
    keNBStar (keNB kasme ul) cell.pci cell.earfcn =
      ((rekey kasme ul).2.enb.star (rekey kasme ul).1 cell) := rfl

/-- After re-keying, the invariant holds again, so handovers work as before. -/
theorem rekey_inv (kasme : Octets) (ul : UInt32) : Inv (rekey kasme ul).2 :=
  initial_inv kasme ul

/-- A re-keying with a different uplink NAS COUNT uses different K_eNB inputs (the COUNT is
four octets, injective). -/
theorem rekey_count_input_injective {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : inputString [fcKenb] [natBE 4 a] = inputString [fcKenb] [natBE 4 b]) : a = b := by
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; subst hp; simp [natBE])
    (by intro p hp; simp at hp; subst hp; simp [natBE]) h
  simp only [List.cons.injEq, and_true] at this
  exact natBE4_injective ha hb this

end FiveGLean.TS33401
