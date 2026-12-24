/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Pbch
import FiveGLean.TS38212.Bch

/-!
# End to end: the PBCH, from the MIB bits to the SS/PBCH block and back

The transmitter composes the BCH coding of TS 38.212 clause 7.1 with the PBCH scrambling,
modulation and mapping of TS 38.211 clauses 7.3.3 and 7.4.3. The receiver reads the block
back without noise: hard QPSK decisions, descrambling, inversion of the rate matching and
of the polar transform, CRC check, and the two payload steps of TS 38.212.

`receive_transmit` proves that the receiver gets back the MIB bits, the SFN bits, the half
frame bit and the other timing bits, for every cell, block index and payload.

The receiver is not a model of a UE: it decodes a noiseless block, and it takes the SS/PBCH
block index as known (a UE detects it from the reference signals, checked on vectors in
`FiveGLean/E2E/PbchVectors.lean`).
-/

namespace FiveGLean.E2E.Pbch

open TS38212 (Bits BchParams)
open TS38211.Pbch TS38211.Modulation TS38211.Sync

/-- The SS/PBCH block carrying the BCH transport block `abar`, for the block of index
`iSsb`. The cell identity, `L̄max` and the half frame come from the coding parameters. -/
def transmit (p : BchParams) (iSsb : Nat) (abar : Bits) (β : Scaling) :
    Option (List (List Pt)) :=
  (TS38211.Channels.pbchV p.Lmax iSsb).map fun v =>
    ssbGrid p.nid β (pbchSymbols p.nid v (TS38212.bchEncode p abar))
      (dmrsSymbols p.Lmax iSsb p.hrf.toNat p.nid)

/-! ## Receiver -/

/-- Hard decisions on QPSK points: a negative component is a one. -/
def demapQpsk (pts : List Pt) : Bits :=
  pts.flatMap fun p => [decide (p.re < 0), decide (p.im < 0)]

/-- The elements carrying the PBCH, in the order of the mapping. -/
def pbchElements (nCell : Nat) (grid : List (List Pt)) : List Pt :=
  (positions (dmrsShift nCell) .pbch).map fun e => (grid.getD e.1 []).getD e.2 ⟨0, 0⟩

/-- The order `J(n)` of the sub-block interleaver for `N = 512`. -/
def jList : List Nat := (List.range 512).map (TS38212.subBlockJ 512)

/-- Inverse of the rate matching for `E = 864 ≥ N = 512` (repetition): the first 512 bits
are one copy of the sub-block interleaved word. -/
def unRateMatch (e : Bits) : Bits :=
  let y := e.take 512
  (List.range 512).map fun j => y.getD (jList.idxOf j) false

/-- One stage of the polar transform: add the upper half of each block of `2 · len` bits to
the lower half. -/
def stage (len : Nat) (x : Array Bool) : Array Bool :=
  x.mapIdx fun i b => if (i / len) % 2 == 0 then xor b (x.getD (i + len) false) else b

/-- The inverse of the polar transform: the stages of `polarTransform` in reverse order. -/
def untransform (n : Nat) (d : Array Bool) : Array Bool :=
  (List.range n).reverse.foldl (fun x s => stage (2 ^ s) x) d

/-- The information bit positions of the BCH code (`K = 56`, `E = 864`, `N = 512`). -/
def infoSet : List Nat := TS38212.polarQI 56 864 0 512

/-- The order of the input bit interleaver for 56 bits. -/
def inputOrder : List Nat :=
  ((List.range 164).filter fun m => TS38212.Tables.polarIntlMax.getD m 0 ≥ 164 - 56).map
    fun m => TS38212.Tables.polarIntlMax.getD m 0 - (164 - 56)

/-- Noiseless decoding of the polar code word `d`: invert the transform, require the frozen
bits to be zero, read the information bits and undo the input interleaver. -/
def polarDecode (d : Bits) : Option Bits :=
  let u := untransform 9 d.toArray
  if (List.range 512).all fun i => infoSet.contains i || !(u.getD i false) then
    let c' := ((List.range 512).filter infoSet.contains).map fun i => u.getD i false
    some ((List.range 56).map fun k => c'.getD (inputOrder.idxOf k) false)
  else none

/-- Inverse of the payload interleaver of clause 7.1.1 for a 24 bit transport block: bit `i`
of the sequence before interleaving. The entries are the indices `j` of the pattern `G(j)`
used for the bits `i = 0, …, 31`. -/
def payloadOrder : List Nat :=
  [14, 0, 1, 2, 3, 4, 5] ++ (List.range 17).map (· + 15) ++ [6, 7, 8, 9, 10, 11, 12, 13]

def dePayload (a : Bits) : Bits :=
  payloadOrder.map fun j => a.getD (TS38212.Tables.pbchInterleaver.getD j 0) false

/-- What the receiver gets out of the block. -/
structure Received where
  /-- The BCH transport block `ā` (the MIB). -/
  mib : Bits
  /-- The 4th, 3rd, 2nd and 1st least significant bits of the SFN. -/
  sfnLsb : Bits
  /-- The half frame bit. -/
  hrf : Bool
  /-- `ā_{Ā+5}, ā_{Ā+6}, ā_{Ā+7}`. -/
  extra : Bits
  deriving DecidableEq, Repr

/-- Receive the SS/PBCH block of cell `nCell` with block index `iSsb`. -/
def receive (lMax iSsb nCell : Nat) (grid : List (List Pt)) : Option Received := do
  let v ← TS38211.Channels.pbchV lMax iSsb
  let e := scramble nCell v (demapQpsk (pbchElements nCell grid))
  let c ← polarDecode (unRateMatch e)
  if TS38212.crcAttach TS38212.gCRC24C (c.take 32) = c then
    let p : BchParams :=
      { Lmax := lMax, sfn := 0, hrf := false, extra := [], nid := nCell }
    let full := dePayload (TS38212.pbchScramble p (c.take 32))
    some { mib := full.take 24, sfnLsb := (full.drop 24).take 4,
           hrf := full.getD 28 false, extra := full.drop 29 }
  else none

/-! ## Each step of the receiver undoes a step of the transmitter -/

theorem demap_qpsk (β : Int) (h : 0 < β) :
    ∀ b : Bits, b.length % 2 = 0 → demapQpsk ((qpskPairs b).map (scaled β)) = b
  | [], _ => rfl
  | [_], h1 => by simp at h1
  | b0 :: b1 :: rest, h2 => by
    have ih := demap_qpsk β h rest (by simp only [List.length_cons] at h2; omega)
    have bit : ∀ x : Bool, decide (β * sgn x.toNat < 0) = x := by
      intro x
      cases x
      · simp [sgn]; omega
      · simpa [sgn] using h
    simp only [demapQpsk] at ih ⊢
    simp [qpskPairs, scaled, qpsk, bit, ih]

theorem qpskPairs_length : ∀ b : Bits, (qpskPairs b).length = b.length / 2
  | [] => rfl
  | [_] => by simp [qpskPairs]
  | _ :: _ :: rest => by
    simp only [qpskPairs, List.length_cons, qpskPairs_length rest]
    omega

theorem dmrsShift_mem (nCell : Nat) : dmrsShift nCell ∈ [0, 1, 2, 3] := by
  have : nCell % 4 < 4 := Nat.mod_lt _ (by omega)
  simp only [dmrsShift, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Reading the PBCH elements of the block gives back the scaled symbols. -/
theorem pbchElements_ssbGrid (nCell : Nat) (β : Scaling) (d r : List Pt) (h : d.length = 432) :
    pbchElements nCell (ssbGrid nCell β d r) = d.map (scaled β.pbch) := by
  have hlen := (positions_length _ (dmrsShift_mem nCell)).1
  have key : pbchElements nCell (ssbGrid nCell β d r) =
      (positions (dmrsShift nCell) .pbch).map
        (scaled β.pbch ∘ mappedValue (positions (dmrsShift nCell) .pbch) d) := by
    refine List.map_congr_left fun e he => ?_
    simp only [positions, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map] at he
    obtain ⟨⟨l, hl, k, hk, rfl⟩, hkind⟩ := he
    simp only [beq_iff_eq] at hkind
    simp [ssbGrid, List.getD_eq_getElem?_getD, hl, hk, ssbValue, hkind, pbchValue]
  rw [key, ← List.map_map, map_mappedValue _ _ (positions_nodup _ _) (by omega)]

theorem jList_perm : ∀ j ∈ List.range 512, jList.getD (jList.idxOf j) 512 = j := by
  decide +kernel

theorem jList_idx : ∀ j ∈ List.range 512, jList.idxOf j < 512 := by decide +kernel

theorem unRateMatch_rateMatch (d : Bits) (h : d.length = 512) :
    unRateMatch (TS38212.polarRateMatch 56 864 false d) = d := by
  have hy : (TS38212.polarRateMatch 56 864 false d).take 512 =
      (List.range 512).map fun n => d.getD (TS38212.subBlockJ 512 n) false := by
    simp only [TS38212.polarRateMatch, TS38212.polarBitInterleave, Bool.false_eq_true,
      ite_false, TS38212.polarBitSelect, TS38212.subBlockInterleave, List.length_map,
      List.length_range, h]
    rw [ite_eq_left (by omega), ← List.map_take, List.take_range]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < 512 := by simpa using hk
    simp [List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hk', hk']
  apply List.ext_getElem
  · simp [unRateMatch, h]
  · intro j h1 h2
    have hj : j ∈ List.range 512 := by
      simp only [List.mem_range]
      omega
    have hi := jList_idx j hj
    have hp := jList_perm j hj
    have hJ : TS38212.subBlockJ 512 (jList.idxOf j) = j := by
      have hl : jList.idxOf j < jList.length := by simpa [jList] using hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hp
      have hget : jList[jList.idxOf j] = TS38212.subBlockJ 512 (jList.idxOf j) := by
        simp only [jList, List.getElem_map, List.getElem_range]
      exact hget.symm.trans hp
    simp only [unRateMatch, List.getElem_map, List.getElem_range, hy]
    simp [List.getD_eq_getElem?_getD, hi, hJ, h2]

theorem stage_size (len : Nat) (x : Array Bool) : (stage len x).size = x.size := by
  simp [stage]

theorem stage_stage (len : Nat) (hlen : 0 < len) (x : Array Bool) :
    stage len (stage len x) = x := by
  apply Array.ext
  · simp [stage_size]
  · intro i h1 h2
    simp only [stage, Array.getElem_mapIdx]
    by_cases hb : (i / len) % 2 = 0
    · have hu : ((i + len) / len) % 2 = 1 := by
        rw [Nat.add_div_right _ hlen]
        omega
      have hget : (stage len x).getD (i + len) false = x.getD (i + len) false := by
        by_cases hs : i + len < x.size
        · simp [stage, hs, hu]
        · simp [stage, hs]
      simp only [stage] at hget
      simp only [hb, beq_self_eq_true, ite_true, hget, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
    · simp [hb]

/-- The loops of `polarTransform` are a fold of the stages. -/
theorem inner_loop (len : Nat) (x : Array Bool) (m : Nat) :
    (List.range m).foldl (fun y i => if (i / len) % 2 == 0 then
        y.set! i (xor (y.getD i false) (y.getD (i + len) false)) else y) x =
      x.mapIdx fun i b => if i < m ∧ (i / len) % 2 = 0 then xor b (x.getD (i + len) false)
        else b := by
  induction m with
  | zero =>
    apply Array.ext
    · simp
    · intro i h1 h2
      simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hb : (m / len) % 2 = 0
    · simp only [hb, beq_self_eq_true, ite_true]
      apply Array.ext
      · simp
      · intro i h1 h2
        have hi : i < x.size := by simpa using h2
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem_setIfInBounds (by simpa using hi)]
        by_cases him : m = i
        · subst him
          have hup : ∀ y : Array Bool, (y = x.mapIdx fun i b =>
              if i < m ∧ (i / len) % 2 = 0 then xor b (x.getD (i + len) false) else b) →
              y.getD (m + len) false = x.getD (m + len) false := by
            intro y hy
            subst hy
            have hn : ¬ m + len < m := by omega
            by_cases hs : m + len < x.size
            · simp [hs, hn]
            · simp [hs]
          rw [ite_eq_left rfl, hup _ rfl]
          simp [hi, hb]
        · rw [ite_eq_right him]
          have : (i < m + 1) = (i < m) := by
            apply propext
            omega
          simp [this]
    · have hbf : ((m / len) % 2 == 0) = false := by simpa using hb
      simp only [hbf, Bool.false_eq_true, ite_false]
      apply Array.ext
      · simp
      · intro i h1 h2
        simp only [Array.getElem_mapIdx]
        by_cases him : i = m
        · subst him
          simp [hb]
        · have : (i < m + 1) = (i < m) := by
            apply propext
            omega
          simp [this]

theorem stage_eq_loop (len : Nat) (x : Array Bool) :
    (List.range x.size).foldl (fun y i => if (i / len) % 2 == 0 then
        y.set! i (xor (y.getD i false) (y.getD (i + len) false)) else y) x = stage len x := by
  rw [inner_loop]
  apply Array.ext
  · simp [stage]
  · intro i h1 h2
    have hi : i < x.size := by simpa using h1
    simp [stage, hi]

theorem polarTransform_eq (n : Nat) (u : Array Bool) :
    TS38212.polarTransform n u = (List.range n).foldl (fun x s => stage (2 ^ s) x) u := by
  have step : ∀ (l : List Nat) (x : Array Bool), x.size = u.size →
      l.foldl (fun x s => (List.range u.size).foldl (fun y i => if (i / 2 ^ s) % 2 == 0 then
        y.set! i (xor (y.getD i false) (y.getD (i + 2 ^ s) false)) else y) x) x =
      l.foldl (fun x s => stage (2 ^ s) x) x := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons s t ih =>
      intro x hx
      simp only [List.foldl_cons]
      rw [← hx, stage_eq_loop, hx]
      exact ih _ (by rw [stage_size, hx])
  rw [← step _ u rfl]
  unfold TS38212.polarTransform
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl, ← apply_ite]
  rfl

theorem untransform_polarTransform (n : Nat) (u : Array Bool) :
    untransform n (TS38212.polarTransform n u) = u := by
  have h : ∀ (l : List Nat) (x : Array Bool),
      l.reverse.foldl (fun x s => stage (2 ^ s) x)
        (l.foldl (fun x s => stage (2 ^ s) x) x) = x := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons s t ih =>
      intro x
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil, ih]
      exact stage_stage _ (Nat.two_pow_pos s) x
  rw [polarTransform_eq]
  exact h _ u

/-- The word `u` of the polar encoder: the bits of `cp` on the positions of `q`, in
increasing order, and zeros elsewhere. -/
def place (q : Nat → Bool) (cp : Bits) (n : Nat) : Bits :=
  (List.range n).map fun i => q i && cp.getD ((List.range i).countP q) false

theorem place_length (q : Nat → Bool) (cp : Bits) (n : Nat) : (place q cp n).length = n := by
  simp [place]

/-- Reading the positions of `q` gives back the placed bits. -/
theorem read_place (q : Nat → Bool) (cp : Bits) (n : Nat)
    (h : (List.range n).countP q ≤ cp.length) :
    ((List.range n).filter q).map (fun i => (place q cp n).getD i false) =
      cp.take ((List.range n).countP q) := by
  have key : ∀ m ≤ n, ((List.range m).filter q).map (fun i => (place q cp n).getD i false) =
      cp.take ((List.range m).countP q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hmono : (List.range (m + 1)).countP q ≤ (List.range n).countP q :=
        (List.range_sublist.2 hm).countP_le
      rw [List.range_succ, List.filter_append, List.map_append, ih (by omega),
        List.countP_append]
      cases hq : q m
      · simp [hq]
      · have hlt : (List.range m).countP q < cp.length := by
          rw [List.range_succ, List.countP_append] at hmono
          simp [hq] at hmono
          omega
        have hm' : m < n := by omega
        have hv : (place q cp n).getD m false = cp[(List.range m).countP q] := by
          simp only [place, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hm', Option.map_some, Option.getD_some, hq, Bool.true_and,
            List.getElem?_eq_getElem hlt]
        have hf : [m].filter q = [m] := by simp [hq]
        have hc : [m].countP q = 1 := by simp [hq]
        rw [hf, hc, List.map_cons, List.map_nil, hv, List.take_add_one,
          List.getElem?_eq_getElem hlt, Option.toList_some]
  exact key n (Nat.le_refl n)

/-- Without parity check bits the encoder is the transform of the placed bits. -/
theorem polarEncodeCore_place (p : TS38212.PolarParams) (N : Nat) (cp : Bits) (h : p.nPC = 0) :
    TS38212.polarEncodeCore p N cp = (TS38212.polarTransform (Nat.log2 N)
      (place (TS38212.polarQI p.K p.E 0 N).contains cp N).toArray).toList := by
  have go : ∀ (QPC : List Nat) (q : List Nat) (fuel i : Nat) (y u : Array Bool),
      i + fuel = N + 1 → i ≤ N → u.toList = (place q.contains cp N).take i →
      TS38212.polarEncodeCore.go p N cp q QPC i ((List.range i).countP q.contains) y u fuel =
        (place q.contains cp N).toArray := by
    intro QPC q fuel
    induction fuel with
    | zero => intros; omega
    | succ fuel ih =>
      intro i y u hf hi hu
      unfold TS38212.polarEncodeCore.go
      by_cases hN : i ≥ N
      · have : i = N := by omega
        rw [ite_eq_left hN]
        rw [this, List.take_of_length_le (by rw [place_length])] at hu
        rw [← hu]
      · rw [ite_eq_right hN, ite_eq_right (show ¬ p.nPC > 0 by omega)]
        have hi' : i < N := by omega
        have next : ∀ b : Bool, b = (q.contains i && cp.getD ((List.range i).countP q.contains) false) →
            (u.push b).toList = (place q.contains cp N).take (i + 1) := by
          intro b hb
          rw [Array.toList_push, hu, List.take_add_one, hb]
          simp [place, hi']
        have count : (List.range (i + 1)).countP q.contains =
            (List.range i).countP q.contains + if q.contains i then 1 else 0 := by
          rw [List.range_succ, List.countP_append]
          simp [List.countP_cons]
        by_cases hq : q.contains i = true
        · rw [ite_eq_left hq]
          have := ih (i + 1) y (u.push (cp.getD ((List.range i).countP q.contains) false))
            (by omega) (by omega) (next _ (by rw [hq, Bool.true_and]))
          rwa [count, ite_eq_left hq] at this
        · rw [ite_eq_right hq]
          have hqf : q.contains i = false := by simpa using hq
          have := ih (i + 1) y (u.push false) (by omega) (by omega)
            (next _ (by rw [hqf, Bool.false_and]))
          rwa [count, ite_eq_right hq, Nat.add_zero] at this
  unfold TS38212.polarEncodeCore
  simp only [h]
  have g := go (TS38212.polarQPC (TS38212.polarQI p.K p.E 0 N) 0 p.nPCwm)
    (TS38212.polarQI p.K p.E 0 N) (N + 1) 0 (Array.replicate 5 false) #[] (by omega)
    (by omega) (by simp)
  simp only [List.range_zero, List.countP_nil] at g
  rw [g]

theorem info_count : (List.range 512).countP infoSet.contains = 56 := by decide +kernel

theorem inputOrder_idx : ∀ k ∈ List.range 56,
    inputOrder.idxOf k < 56 ∧ inputOrder.getD (inputOrder.idxOf k) 56 = k := by
  decide +kernel

theorem inputOrder_length : inputOrder.length = 56 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Decoding the code word of 56 bits gives them back. -/
theorem polarDecode_encode (c : Bits) (h : c.length = 56) :
    polarDecode (TS38212.polarEncode
      { K := 56, E := 864, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 } c) = some c := by
  have hN : TS38212.polarN
      { K := 56, E := 864, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 } = 9 := by
    decide +kernel
  have hint : TS38212.polarInterleave true c = inputOrder.map fun k => c.getD k false := by
    simp only [TS38212.polarInterleave, ite_true, h, inputOrder]
  unfold TS38212.polarEncode
  rw [polarEncodeCore_place _ _ _ rfl, hN, hint]
  have hlog : Nat.log2 (2 ^ 9) = 9 := by decide +kernel
  have h512 : (2 : Nat) ^ 9 = 512 := rfl
  rw [hlog, h512]
  have hq : TS38212.polarQI 56 864 0 512 = infoSet := rfl
  rw [hq]
  unfold polarDecode
  simp only [Array.toArray_toList, untransform_polarTransform]
  have hget : ∀ (l : Bits) (i : Nat), l.toArray.getD i false = l.getD i false := by
    intro l i
    simp [List.getD_eq_getElem?_getD]
  simp only [hget]
  have hfrozen : ((List.range 512).all fun i => infoSet.contains i ||
      !((place infoSet.contains (inputOrder.map fun k => c.getD k false) 512).getD i false)) =
      true := by
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < 512 := by simpa using hi
    cases hqi : infoSet.contains i
    · simp only [place, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi', Option.map_some, Option.getD_some, hqi, Bool.false_and,
        Bool.not_false, Bool.or_true]
    · rw [Bool.true_or]
  rw [ite_eq_left hfrozen]
  have hread := read_place infoSet.contains (inputOrder.map fun k => c.getD k false) 512
    (by rw [info_count, List.length_map, inputOrder_length])
  rw [hread, info_count, List.take_of_length_le (by rw [List.length_map, inputOrder_length])]
  apply congrArg some
  apply List.ext_getElem
  · simp [h]
  · intro k h1 h2
    have hk : k ∈ List.range 56 := by
      simp only [List.mem_range]
      omega
    obtain ⟨hi, hp⟩ := inputOrder_idx k hk
    have hl : inputOrder.idxOf k < inputOrder.length := by
      rw [inputOrder_length]
      exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hp
    simp [List.getD_eq_getElem?_getD, hl, hp, h2]

/-- The bits of the interleaved payload that the scrambling of TS 38.212 leaves alone. -/
def clearBits (lMax : Nat) : List Nat :=
  let G := fun j => TS38212.Tables.pbchInterleaver.getD j 0
  [G 7, G 8, G 10] ++ match lMax with
    | 64 => [G 11, G 12, G 13]
    | 20 => [G 12, G 13]
    | 10 => [G 13]
    | _ => []

/-- The value `v` that chooses the part of the sequence, read in the payload itself. -/
def payloadV (a : Bits) : Nat :=
  (if a.getD (TS38212.Tables.pbchInterleaver.getD 7 0) false then 2 else 0) +
    (if a.getD (TS38212.Tables.pbchInterleaver.getD 8 0) false then 1 else 0)

/-- The number `M` of scrambled bits for a payload of `A` bits. -/
def scrambledCount (lMax A : Nat) : Nat :=
  match lMax with
  | 10 => A - 4 | 20 => A - 5 | 64 => A - 6 | _ => A - 3

theorem pbchScramble_go (p : BchParams) (a : Bits) :
    TS38212.pbchScramble p a = TS38212.pbchScramble.go a a.length
      (scrambledCount p.Lmax a.length) (payloadV a) (clearBits p.Lmax)
      (TS38212.goldSeq p.nid (payloadV a * scrambledCount p.Lmax a.length + a.length))
      0 0 (a.length + 1) := by
  unfold TS38212.pbchScramble
  rfl

theorem go_eq (a : Bits) (A M v : Nat) (zero : List Nat) (c : Bits) (fuel i j : Nat)
    (h : A - i < fuel) :
    TS38212.pbchScramble.go a A M v zero c i j fuel = (List.range' i (A - i)).map fun k =>
      if zero.contains k then a.getD k false else
        xor (a.getD k false)
          (c.getD (j + (List.range' i (k - i)).countP (fun x => !zero.contains x) + v * M)
            false) := by
  induction fuel generalizing i j with
  | zero => omega
  | succ fuel ih =>
    unfold TS38212.pbchScramble.go
    by_cases hi : i ≥ A
    · have h0 : A - i = 0 := by omega
      rw [ite_eq_left hi, h0]
      rfl
    · have hA : A - i = (A - (i + 1)) + 1 := by omega
      have count : ∀ k, i + 1 ≤ k → (List.range' i (k - i)).countP (fun x => !zero.contains x) =
          (List.range' (i + 1) (k - (i + 1))).countP (fun x => !zero.contains x) +
            if zero.contains i then 0 else 1 := by
        intro k hk
        have : k - i = (k - (i + 1)) + 1 := by omega
        rw [this, List.range'_succ, List.countP_cons]
        cases zero.contains i <;> simp
      rw [ite_eq_right hi, hA, List.range'_succ, List.map_cons]
      by_cases hz : zero.contains i = true
      · rw [ite_eq_left hz, ite_eq_left hz, ih (i + 1) j (by omega)]
        congr 1
        refine List.map_congr_left fun k hk => ?_
        have hk' : i + 1 ≤ k := (List.mem_range'_1.1 hk).1
        rw [count k hk', ite_eq_left hz]
        rfl
      · rw [ite_eq_right hz, ite_eq_right hz, ih (i + 1) (j + 1) (by omega)]
        congr 1
        · simp
        · refine List.map_congr_left fun k hk => ?_
          have hk' : i + 1 ≤ k := (List.mem_range'_1.1 hk).1
          rw [count k hk', ite_eq_right hz]
          congr 3
          omega

theorem pbchScramble_length (p : BchParams) (a : Bits) :
    (TS38212.pbchScramble p a).length = a.length := by
  rw [pbchScramble_go, go_eq _ _ _ _ _ _ _ _ _ (by omega), List.length_map, List.length_range',
    Nat.sub_zero]

theorem clearBits_v (lMax : Nat) :
    (clearBits lMax).contains (TS38212.Tables.pbchInterleaver.getD 7 0) = true ∧
      (clearBits lMax).contains (TS38212.Tables.pbchInterleaver.getD 8 0) = true := by
  constructor <;> simp [clearBits]

/-- Scrambling the payload twice gives it back: the bits that choose the sequence are not
scrambled. -/
theorem pbchScramble_twice (p : BchParams) (a : Bits) (h : a.length = 32) :
    TS38212.pbchScramble p (TS38212.pbchScramble p a) = a := by
  have hb : ∀ k < a.length, (TS38212.pbchScramble p a).getD k false =
      if (clearBits p.Lmax).contains k then a.getD k false else
        xor (a.getD k false)
          ((TS38212.goldSeq p.nid
              (payloadV a * scrambledCount p.Lmax a.length + a.length)).getD
            ((List.range' 0 k).countP (fun x => !(clearBits p.Lmax).contains x) +
              payloadV a * scrambledCount p.Lmax a.length) false) := by
    intro k hk
    rw [pbchScramble_go, go_eq _ _ _ _ _ _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_map, Nat.sub_zero, List.getElem?_range' hk]
    simp only [Nat.one_mul, Nat.zero_add, Option.map_some, Option.getD_some, Nat.sub_zero]
  have hv : payloadV (TS38212.pbchScramble p a) = payloadV a := by
    have h7 : TS38212.Tables.pbchInterleaver.getD 7 0 < a.length := by
      rw [h]; decide
    have h8 : TS38212.Tables.pbchInterleaver.getD 8 0 < a.length := by
      rw [h]; decide
    unfold payloadV
    rw [hb _ h7, hb _ h8, ite_eq_left (clearBits_v _).1, ite_eq_left (clearBits_v _).2]
  apply List.ext_getElem
  · rw [pbchScramble_length, pbchScramble_length]
  · intro k h1 h2
    rw [List.getElem_eq_getD false, pbchScramble_go p (TS38212.pbchScramble p a),
      go_eq _ _ _ _ _ _ _ _ _ (by omega), hv, pbchScramble_length, List.getD_eq_getElem?_getD,
      List.getElem?_map, Nat.sub_zero, List.getElem?_range' h2]
    simp only [Nat.one_mul, Nat.zero_add, Option.map_some, Option.getD_some, Nat.sub_zero,
      hb k h2]
    cases hz : (clearBits p.Lmax).contains k
    · simp [h2]
    · simp [h2]

theorem pbchPayload_length (p : BchParams) (abar : Bits) (_h : abar.length = 24)
    (_he : p.extra.length = 3) : (TS38212.pbchPayload p abar).length = 32 := by
  unfold TS38212.pbchPayload
  have : ∀ (l : List Nat) (f : Array Bool × Nat × Nat × Nat → Nat → Array Bool × Nat × Nat × Nat),
      (∀ st i, (f st i).1.size = st.1.size) → ∀ st, (l.foldl f st).1.size = st.1.size := by
    intro l f hf
    induction l with
    | nil => intros; rfl
    | cons x t ih =>
      intro st
      rw [List.foldl_cons, ih, hf]
  simp only [Array.length_toList]
  rw [this]
  · simp
  · intro st i
    obtain ⟨a, j1, j2, j3⟩ := st
    dsimp only
    split
    · simp
    · split
      · simp
      · split <;> simp

/-- The receiver puts the interleaved payload back in order. -/
theorem dePayload_pbchPayload (p : BchParams) (abar : Bits) (h : abar.length = 24)
    (he : p.extra.length = 3) :
    dePayload (TS38212.pbchPayload p abar) = abar ++
      [(p.sfn / 2 ^ 3) % 2 == 1, (p.sfn / 2 ^ 2) % 2 == 1, (p.sfn / 2 ^ 1) % 2 == 1,
        (p.sfn / 2 ^ 0) % 2 == 1, p.hrf] ++ p.extra := by
  obtain ⟨lMax, sfn, hrf, extra, nid⟩ := p
  match extra, he, abar, h with
  | [e0, e1, e2], _, [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23], _ =>
    simp [dePayload, payloadOrder, TS38212.pbchPayload, TS38212.pbchSfnPos,
      TS38212.Tables.pbchInterleaver, List.range_succ]

/-! ## The round trip -/

/-- A receiver gets back, from the block of any cell, the MIB, the four low bits of the SFN,
the half frame bit and the other timing bits that were sent. -/
theorem receive_transmit (p : BchParams) (iSsb : Nat) (abar : Bits) (β : Scaling)
    (h : abar.length = 24) (he : p.extra.length = 3) (hβ : 0 < β.pbch)
    (grid : List (List Pt)) (ht : transmit p iSsb abar β = some grid) :
    receive p.Lmax iSsb p.nid grid = some
      { mib := abar
        sfnLsb := [(p.sfn / 2 ^ 3) % 2 == 1, (p.sfn / 2 ^ 2) % 2 == 1,
          (p.sfn / 2 ^ 1) % 2 == 1, (p.sfn / 2 ^ 0) % 2 == 1]
        hrf := p.hrf
        extra := p.extra } := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ht
  have hpl := pbchPayload_length p abar h he
  have hsl := (pbchScramble_length p (TS38212.pbchPayload p abar)).trans hpl
  generalize hs : TS38212.pbchScramble p (TS38212.pbchPayload p abar) = s at hsl
  have hcl : (TS38212.crcAttach TS38212.gCRC24C s).length = 56 := by
    have hg : TS38212.gCRC24C.length = 24 := by decide +kernel
    simp only [TS38212.crcAttach, List.length_append, TS38212.crcParity_length, hsl, hg]
  generalize hc : TS38212.crcAttach TS38212.gCRC24C s = c at hcl
  have henc : TS38212.bchEncode p abar = TS38212.polarRateMatch 56 864 false
      (TS38212.polarEncode
        { K := 56, E := 864, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 } c) := by
    simp only [TS38212.bchEncode, hs, hc, hcl]
  have hdl : (TS38212.polarEncode
      { K := 56, E := 864, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 } c).length = 512 := by
    have hN : TS38212.polarN
        { K := 56, E := 864, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 } = 9 := by
      decide +kernel
    have hlog : Nat.log2 (2 ^ 9) = 9 := by decide +kernel
    unfold TS38212.polarEncode
    rw [polarEncodeCore_place _ _ _ rfl, hN, hlog, polarTransform_eq]
    have size : ∀ (l : List Nat) (x : Array Bool),
        (l.foldl (fun x s => stage (2 ^ s) x) x).size = x.size := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons s t ih => intro x; rw [List.foldl_cons, ih, stage_size]
    rw [Array.length_toList, size, List.size_toArray, place_length]
  have hel : (TS38212.bchEncode p abar).length = 864 := by
    rw [henc]
    simp only [TS38212.polarRateMatch, TS38212.polarBitInterleave, Bool.false_eq_true,
      ite_false, TS38212.polarBitSelect, TS38212.subBlockInterleave, List.length_map,
      List.length_range, hdl]
    rw [ite_eq_left (by omega), List.length_map, List.length_range]
  have hsym : (pbchSymbols p.nid v (TS38212.bchEncode p abar)).length = 432 := by
    simp only [pbchSymbols, qpskPairs_length, scramble_length, hel]
  unfold receive
  rw [hv]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [pbchElements_ssbGrid _ _ _ _ hsym, pbchSymbols,
    demap_qpsk _ hβ _ (by rw [scramble_length, hel]), scramble_scramble, henc,
    unRateMatch_rateMatch _ hdl, polarDecode_encode c hcl]
  have htake : c.take 32 = s := by
    rw [← hc, TS38212.crcAttach, List.take_left' hsl]
  simp only [Option.bind_some]
  rw [htake, ite_eq_left hc]
  have hde : TS38212.pbchScramble
      { Lmax := p.Lmax, sfn := 0, hrf := false, extra := [], nid := p.nid } s =
        TS38212.pbchPayload p abar := by
    have same : TS38212.pbchScramble
        { Lmax := p.Lmax, sfn := 0, hrf := false, extra := [], nid := p.nid } s =
          TS38212.pbchScramble p s := rfl
    rw [same, ← hs, pbchScramble_twice p _ hpl]
  rw [hde, dePayload_pbchPayload p abar h he]
  match abar, h, p.extra, he with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23], _, [e0, e1, e2], _ => rfl

end FiveGLean.E2E.Pbch
