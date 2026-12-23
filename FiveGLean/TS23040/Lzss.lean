/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 23.040: LZSS compression of EMS extended objects (clause 9.2.3.24.10.1.15)

The compressed stream is a sequence of literal blocks (bit 7 set, up to 127 octets) and of
two octet slice descriptors (bit 7 clear, a length of up to 63 octets and an offset of up
to 511 octets back). Main theorem: decompressing a compressed buffer gives the buffer back.
-/

namespace FiveGLean.TS23040.Lzss

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Tokens -/

inductive Token where
  | literal (data : Bytes)
  | slice (length : Fin 64) (offset : Fin 512)
  deriving DecidableEq, Repr

namespace Token

def wf : Token → Prop
  | .literal d => d.length ≤ 127
  | .slice _ _ => True

/-- A literal block has bit 7 set and its length in bits 6 to 0; a slice descriptor has
bit 7 clear, the length in bits 14 to 9 and the offset in bits 8 to 0. -/
@[req "REQ-23040-9.2.3.24.10.1.15.1-001"]
def encode : Token → Bytes
  | .literal d => UInt8.ofNat (128 + d.length) :: d
  | .slice n off => [UInt8.ofNat (2 * n.val + off.val / 256), UInt8.ofNat (off.val % 256)]

end Token

/-- Reads a compressed stream of at most `fuel` tokens. -/
def parseAux : Nat → Bytes → Option (List Token)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: r =>
    if 128 ≤ b.toNat then
      if b.toNat - 128 ≤ r.length then
        (parseAux fuel (r.drop (b.toNat - 128))).map (.literal (r.take (b.toNat - 128)) :: ·)
      else none
    else
      match r with
      | c :: r' =>
        (parseAux fuel r').map
          (.slice ⟨b.toNat / 2 % 64, Nat.mod_lt _ (by decide)⟩
            ⟨(b.toNat % 2 * 256 + c.toNat) % 512, Nat.mod_lt _ (by decide)⟩ :: ·)
      | [] => none

/-- Reads a whole compressed stream: every token takes at least one octet. -/
def parse (s : Bytes) : Option (List Token) := parseAux s.length s

theorem parseAux_encode {l : List Token} (h : ∀ t ∈ l, t.wf) {fuel : Nat}
    (hf : (l.flatMap Token.encode).length ≤ fuel) :
    parseAux fuel (l.flatMap Token.encode) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons t l ih =>
    have ih := @ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | literal d =>
      have hd : d.length ≤ 127 := ht
      have hb : (UInt8.ofNat (128 + d.length)).toNat = 128 + d.length := by
        rw [UInt8.toNat_ofNat']; omega
      have h1 : 128 ≤ 128 + d.length := by omega
      have h2 : 128 + d.length - 128 = d.length := by omega
      simp only [List.flatMap_cons, Token.encode, List.cons_append, List.length_cons,
        List.length_append] at hf ⊢
      cases fuel with
      | zero => omega
      | succ fuel =>
        have h3 : d.length ≤ (d ++ l.flatMap Token.encode).length := by simp
        simp only [parseAux, hb, h2, ite_eq_left h1, ite_eq_left h3, List.drop_left,
          List.take_left, ih (by omega : (l.flatMap Token.encode).length ≤ fuel),
          Option.map_some]
    | slice n off =>
      have hn := n.isLt
      have ho := off.isLt
      have hb : (UInt8.ofNat (2 * n.val + off.val / 256)).toNat
          = 2 * n.val + off.val / 256 := by
        rw [UInt8.toNat_ofNat']; omega
      have hc : (UInt8.ofNat (off.val % 256)).toNat = off.val % 256 := by
        rw [UInt8.toNat_ofNat']; omega
      have h1 : ¬ 128 ≤ 2 * n.val + off.val / 256 := by omega
      have e1 : (2 * n.val + off.val / 256) / 2 % 64 = n.val := by omega
      have e2 : ((2 * n.val + off.val / 256) % 2 * 256 + off.val % 256) % 512 = off.val := by
        omega
      simp only [List.flatMap_cons, Token.encode, List.cons_append, List.nil_append,
        List.length_cons] at hf ⊢
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [parseAux, hb, ite_eq_right h1,
          ih (by omega : (l.flatMap Token.encode).length ≤ fuel), Option.map_some, hc, e1, e2,
          Fin.eta]

theorem parse_encode {l : List Token} (h : ∀ t ∈ l, t.wf) :
    parse (l.flatMap Token.encode) = some l :=
  parseAux_encode h (Nat.le_refl _)

/-! ## Expansion -/

/-- Copies `n` octets starting `off` octets back from the end of the output, one at a time,
so that a slice may overlap the position it writes. -/
def copy : Nat → Nat → Bytes → Option Bytes
  | 0, _, out => some out
  | n + 1, off, out =>
    if 0 < off ∧ off ≤ out.length then
      match out[out.length - off]? with
      | some b => copy n off (out ++ [b])
      | none => none
    else none

/-- Writes one token at the end of the output buffer. -/
def step (out : Bytes) : Token → Option Bytes
  | .literal d => some (out ++ d)
  | .slice n off => copy n.val off.val out

/-- Decompression of a token stream. -/
def expand : List Token → Bytes → Option Bytes
  | [], out => some out
  | t :: l, out => (step out t).bind (expand l)

/-- Parses then expands a compressed buffer. -/
def decompress (s : Bytes) : Option Bytes := (parse s).bind (expand · [])

/-! ## Compression -/

/-- A slice descriptor may be used here: the `n` octets starting `off` back reproduce the
next `n` octets of the input. -/
def Matches (done rest : Bytes) (n off : Nat) : Prop :=
  0 < off ∧ off ≤ done.length ∧ n ≤ rest.length
    ∧ ∀ k < n, (done ++ rest)[done.length - off + k]? = rest[k]?

instance (done rest : Bytes) (n off : Nat) : Decidable (Matches done rest n off) := by
  unfold Matches; infer_instance

theorem copy_of_matches {n off : Nat} {done rest : Bytes} (h : Matches done rest n off) :
    copy n off done = some (done ++ rest.take n) := by
  induction n generalizing done rest with
  | zero => simp [copy]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := h
    cases rest with
    | nil => simp at h2
    | cons r rest =>
      have h2' : n ≤ rest.length := by simpa using h2
      have hb : done[done.length - off]? = some r := by
        have := h3 0 (by omega)
        rwa [Nat.add_zero, List.getElem?_append_left (by omega),
          List.getElem?_cons_zero] at this
      have hm : Matches (done ++ [r]) rest n off := by
        refine ⟨h0, by simp; omega, h2', fun k hk => ?_⟩
        have := h3 (k + 1) (by omega)
        rw [List.getElem?_cons_succ] at this
        rw [List.append_assoc, List.singleton_append, ← this]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [copy, ite_eq_left ⟨h0, h1⟩, hb]
      simp only [ih hm, List.append_assoc, List.singleton_append, List.take_succ_cons]

/-- Number of matching octets at offset `off`, at most `limit`. -/
def matchLength (done rest : Bytes) (off : Nat) : Nat → Nat
  | 0 => 0
  | limit + 1 =>
    match rest, (done ++ rest)[done.length - off]? with
    | r :: rest', some b => if r = b then matchLength (done ++ [r]) rest' off limit + 1 else 0
    | _, _ => 0

/-- The longest match in the window of 511 octets, at most 63 long, the furthest back
among the longest ones; `none` if no match is longer than two octets. -/
@[req "REQ-23040-9.2.3.24.10.1.15.1-002"]
def best (done rest : Bytes) : Option (Nat × Nat) :=
  let candidates := (List.range (min 511 done.length)).map fun i =>
    (matchLength done rest (i + 1) 63, i + 1)
  let found := candidates.foldl
    (fun acc c => if acc.1 ≤ c.1 then c else acc) (0, 0)
  if 3 ≤ found.1 ∧ found.1 < 64 ∧ found.2 < 512 ∧ Matches done rest found.1 found.2 then
    some found
  else none

theorem best_spec {done rest : Bytes} {n off : Nat} (h : best done rest = some (n, off)) :
    3 ≤ n ∧ n < 64 ∧ off < 512 ∧ Matches done rest n off := by
  unfold best at h
  simp only [] at h
  split at h
  · rename_i hc
    have e := Option.some.inj h
    rw [e] at hc
    exact hc
  · cases h

/-- The compressed tokens of `rest`, the octets `done` being already in the window. -/
def compressTokens (done rest : Bytes) : List Token :=
  match rest with
  | [] => []
  | r :: rest' =>
    match h : best done (r :: rest') with
    | some (n, off) =>
      .slice ⟨n % 64, Nat.mod_lt _ (by decide)⟩ ⟨off % 512, Nat.mod_lt _ (by decide)⟩
        :: compressTokens (done ++ (r :: rest').take n) ((r :: rest').drop n)
    | none => .literal [r] :: compressTokens (done ++ [r]) rest'
  termination_by rest.length
  decreasing_by
    · have := (best_spec h).1
      simp only [List.length_drop, List.length_cons]
      omega
    · simp

theorem expand_compressTokens (done rest : Bytes) :
    expand (compressTokens done rest) done = some (done ++ rest) := by
  induction done, rest using compressTokens.induct with
  | case1 done => simp [compressTokens, expand]
  | case2 done r rest' n off h ih =>
    obtain ⟨_, hn, ho, hm⟩ := best_spec h
    have e : compressTokens done (r :: rest')
        = .slice ⟨n % 64, Nat.mod_lt _ (by decide)⟩ ⟨off % 512, Nat.mod_lt _ (by decide)⟩
          :: compressTokens (done ++ (r :: rest').take n) ((r :: rest').drop n) := by
      rw [compressTokens]
      split
      · rename_i n' off' h'
        rw [h] at h'
        cases h'
        rfl
      · rename_i h'
        rw [h] at h'
        cases h'
    rw [e, expand, step]
    simp only [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ho, copy_of_matches hm,
      Option.bind_some, ih, List.append_assoc, List.take_append_drop]
  | case3 done r rest' h ih =>
    have e : compressTokens done (r :: rest')
        = .literal [r] :: compressTokens (done ++ [r]) rest' := by
      rw [compressTokens]
      split
      · rename_i h'
        rw [h] at h'
        cases h'
      · rfl
    simp only [e, expand, step, Option.bind_some, ih, List.append_assoc, List.singleton_append]

/-- Adjacent literals are gathered in blocks of at most 127 octets; longer runs take
several blocks. -/
def merge : List Token → List Token
  | [] => []
  | t :: l =>
    match t, merge l with
    | .literal a, .literal b :: l' =>
      if a.length + b.length ≤ 127 then .literal (a ++ b) :: l' else t :: .literal b :: l'
    | _, l' => t :: l'

theorem expand_merge (l : List Token) (out : Bytes) : expand (merge l) out = expand l out := by
  induction l generalizing out with
  | nil => rfl
  | cons t l ih =>
    have keep : expand (t :: merge l) out = expand (t :: l) out := by
      simp only [expand]
      cases step out t with
      | none => rfl
      | some o => exact ih o
    unfold merge
    split
    · rename_i a b l' hm
      split
      · simp only [expand, step, Option.bind_some, ← ih, hm, List.append_assoc]
      · rw [← hm]; exact keep
    · exact keep

theorem wf_merge {l : List Token} (h : ∀ t ∈ l, t.wf) : ∀ t ∈ merge l, t.wf := by
  induction l with
  | nil => simp [merge]
  | cons t l ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ht := h t (List.mem_cons_self ..)
    intro u hu
    unfold merge at hu
    split at hu
    · rename_i a b l' hm
      split at hu
      · rename_i hle
        rcases List.mem_cons.mp hu with rfl | hu
        · simpa [Token.wf] using hle
        · exact ih u (hm ▸ List.mem_cons_of_mem _ hu)
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact ht
        · exact ih u (hm ▸ hu)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact ih u hu

theorem wf_compressTokens (done rest : Bytes) : ∀ t ∈ compressTokens done rest, t.wf := by
  induction done, rest using compressTokens.induct with
  | case1 done => simp [compressTokens]
  | case2 done r rest' n off h ih =>
    rw [compressTokens]
    split
    · rename_i n' off' h'
      rw [h] at h'
      cases h'
      exact List.forall_mem_cons.mpr ⟨trivial, ih⟩
    · rename_i h'
      rw [h] at h'
      cases h'
  | case3 done r rest' h ih =>
    rw [compressTokens]
    split
    · rename_i h'
      rw [h] at h'
      cases h'
    · exact List.forall_mem_cons.mpr ⟨by simp [Token.wf], ih⟩

/-- The compressed form of a buffer. -/
def compress (x : Bytes) : Bytes := (merge (compressTokens [] x)).flatMap Token.encode

/-- **Compression is lossless.** -/
theorem decompress_compress (x : Bytes) : decompress (compress x) = some x := by
  unfold decompress compress
  rw [parse_encode (wf_merge (wf_compressTokens [] x))]
  simp only [Option.bind_some, expand_merge]
  simpa using expand_compressTokens [] x

end FiveGLean.TS23040.Lzss
