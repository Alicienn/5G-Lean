/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec

/-!
# Bit layouts of MAC control elements and subheaders (TS 38.321 clause 6)

Every figure of clause 6 is a stack of octets cut into bit fields, written
most significant bit first (6.1.1: "the bit string is to be read from left to
right and then in the reading order of the lines"). This module gives the
generic machinery used by every MAC codec:

* a `Layout` is the list of fields of a bit string, from the first (most
  significant) bit to the last; a field is a value field `v w` or a reserved
  field `r w` of `w` bits (reserved bits are written 0 and ignored on receipt,
  6.1.1);
* `Layout.pack` / `Layout.unpack` convert between the list of the values of
  the value fields and the integer that holds the bit string;
* `encodeFixed` / `takeFixed` write and read a layout whose width is a multiple
  of 8 (a MAC CE, a subheader and every other MAC structure is octet aligned,
  6.1.1);
* `Fmt` describes a whole MAC CE as a header layout, an optional block present
  when one header field is non-zero, and a repeated item layout that runs to
  the end of the CE (the length of a variable-sized MAC CE is given by the L
  field of its subheader, 6.2.1);
* `Fmt.decode_encode` is the round-trip theorem for every `Fmt`.

A field spanning an octet boundary in a figure (for example the 4-bit
CORESET ID of figure 6.1.3.15-1) is simply a field of the layout whose bits
continue in the next octet, which is how 3GPP reads such figures.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A field of a bit layout: a value field or a reserved field of `w` bits. -/
inductive Fld where
  | v (w : Nat)
  | r (w : Nat)
  /-- An absent value field: it takes no bit, its value is always 0. It stands for a field of an
  octet that is not present under a condition of the figure. -/
  | z
  deriving Repr, DecidableEq

/-- A bit layout, first field = most significant bits. -/
abbrev Layout := List Fld

namespace Layout

/-- Width in bits of a field. -/
def Fld.width : Fld → Nat
  | .v w => w
  | .r w => w
  | .z => 0

/-- Total width in bits. -/
def width : Layout → Nat
  | [] => 0
  | f :: fs => Fld.width f + width fs

/-- Number of value fields. -/
def nvals : Layout → Nat
  | [] => 0
  | .v _ :: fs => nvals fs + 1
  | .r _ :: fs => nvals fs
  | .z :: fs => nvals fs + 1

/-- The integer holding the bit string: values are taken modulo the field
width, missing values are 0, reserved fields are 0. -/
def pack : Layout → List Nat → Nat
  | [], _ => 0
  | .v w :: fs, [] => 0 * 2 ^ width fs + pack fs []
  | .v w :: fs, x :: xs => x % 2 ^ w * 2 ^ width fs + pack fs xs
  | .r _ :: fs, xs => pack fs xs
  | .z :: fs, [] => pack fs []
  | .z :: fs, _ :: xs => pack fs xs

open FiveGLean.Spec in
/-- The values of the value fields of the bit string `n`: reserved bits are
ignored (6.1.1, "the MAC entity shall ignore the value of the Reserved bits"). -/
@[req "REQ-38321-6.1.1-001"]
def unpack : Layout → Nat → List Nat
  | [], _ => []
  | .v w :: fs, n => (n / 2 ^ width fs % 2 ^ w) :: unpack fs (n % 2 ^ width fs)
  | .r _ :: fs, n => unpack fs (n % 2 ^ width fs)
  | .z :: fs, n => 0 :: unpack fs n

/-- The values fit their fields and there is one value per value field. -/
def Fits : Layout → List Nat → Prop
  | [], xs => xs = []
  | .v w :: fs, [] => False
  | .v w :: fs, x :: xs => x < 2 ^ w ∧ Fits fs xs
  | .r _ :: fs, xs => Fits fs xs
  | .z :: fs, [] => False
  | .z :: fs, x :: xs => x = 0 ∧ Fits fs xs

theorem pack_lt (l : Layout) (xs : List Nat) : pack l xs < 2 ^ width l := by
  induction l generalizing xs with
  | nil => simp [pack, width]
  | cons f fs ih =>
    have hp : 0 < 2 ^ width fs := Nat.two_pow_pos _
    cases f with
    | v w =>
      have hw : 0 < 2 ^ w := Nat.two_pow_pos _
      cases xs with
      | nil =>
        have := ih []
        simp only [pack, width, Fld.width, Nat.pow_add, Nat.zero_mul, Nat.zero_add]
        have : 2 ^ width fs ≤ 2 ^ w * 2 ^ width fs := Nat.le_mul_of_pos_left _ hw
        omega
      | cons x xs =>
        have h1 := ih xs
        have h2 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ hw
        simp only [pack, width, Fld.width, Nat.pow_add]
        have h3 : (x % 2 ^ w + 1) * 2 ^ width fs ≤ 2 ^ w * 2 ^ width fs :=
          Nat.mul_le_mul_right _ h2
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
    | r w =>
      have hw : 0 < 2 ^ w := Nat.two_pow_pos _
      have := ih xs
      simp only [pack, width, Fld.width, Nat.pow_add]
      have : 2 ^ width fs ≤ 2 ^ w * 2 ^ width fs := Nat.le_mul_of_pos_left _ hw
      omega
    | z =>
      cases xs with
      | nil => simpa [pack, width, Fld.width] using ih []
      | cons x xs => simpa [pack, width, Fld.width] using ih xs

theorem unpack_pack (l : Layout) (xs : List Nat) (h : Fits l xs) :
    unpack l (pack l xs) = xs := by
  induction l generalizing xs with
  | nil => simp only [Fits] at h; subst h; rfl
  | cons f fs ih =>
    cases f with
    | v w =>
      cases xs with
      | nil => exact absurd h (by simp [Fits])
      | cons x xs =>
        obtain ⟨hx, hxs⟩ := h
        have hp := pack_lt fs xs
        have hm : x % 2 ^ w = x := Nat.mod_eq_of_lt hx
        have e1 : (x * 2 ^ width fs + pack fs xs) / 2 ^ width fs = x := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hp, Nat.zero_add]
        have e2 : (x * 2 ^ width fs + pack fs xs) % 2 ^ width fs = pack fs xs := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
        simp only [pack, unpack, hm, e1, e2, Nat.mod_eq_of_lt hx, ih xs hxs]
    | r w =>
      have hp := pack_lt fs xs
      simp only [pack, unpack, Nat.mod_eq_of_lt hp]
      exact ih xs h
    | z =>
      cases xs with
      | nil => exact absurd h (by simp [Fits])
      | cons x xs =>
        obtain ⟨hx, hxs⟩ := h
        simp only [pack, unpack, hx, ih xs hxs]

end Layout

open Layout in
/-- Encodes the values of a layout whose width is `8 * k` as `k` octets. -/
def encodeFixed (l : Layout) (xs : List Nat) : Bytes :=
  beEncode (l.width / 8) (l.pack xs)

open Layout in
/-- Reads a layout from the front of a byte string. -/
def takeFixed (l : Layout) (bs : Bytes) : Except DecodeError (List Nat × Bytes) :=
  if l.width / 8 ≤ bs.length then
    .ok (l.unpack (beDecode (bs.take (l.width / 8))), bs.drop (l.width / 8))
  else .error (.truncated (l.width / 8) bs.length)

theorem length_encodeFixed (l : Layout) (xs : List Nat) :
    (encodeFixed l xs).length = l.width / 8 := by
  simp [encodeFixed]

theorem takeFixed_encodeFixed (l : Layout) (xs : List Nat) (r : Bytes)
    (hw : l.width % 8 = 0) (h : l.Fits xs) :
    takeFixed l (encodeFixed l xs ++ r) = .ok (xs, r) := by
  have hl := length_encodeFixed l xs
  have hlt : l.pack xs < 256 ^ (l.width / 8) := by
    have := Layout.pack_lt l xs
    have e : 2 ^ l.width = 256 ^ (l.width / 8) := by
      have h8 : l.width = 8 * (l.width / 8) := by omega
      calc 2 ^ l.width = 2 ^ (8 * (l.width / 8)) := by rw [← h8]
        _ = 256 ^ (l.width / 8) := by rw [Nat.pow_mul]
    omega
  unfold takeFixed
  rw [if_pos (by simp [hl])]
  have h1 : (encodeFixed l xs ++ r).take (l.width / 8) = encodeFixed l xs := by
    rw [← hl]; exact List.take_left'  rfl
  have h2 : (encodeFixed l xs ++ r).drop (l.width / 8) = r := by
    rw [← hl]; exact List.drop_left' rfl
  rw [h1, h2]
  simp only [encodeFixed, beDecode_beEncode_of_lt hlt, Layout.unpack_pack l xs h]

/-! ## Whole control elements -/

/-- The absent version of a layout: every value field becomes an absent field `.z`
(no bit, value 0) and reserved fields disappear. -/
def Layout.absent (l : Layout) : Layout :=
  l.filterMap fun
    | .v _ => some .z
    | .z => some .z
    | .r _ => none

theorem Layout.width_append (a b : Layout) : (a ++ b).width = a.width + b.width := by
  induction a with
  | nil => simp [Layout.width]
  | cons x xs ih => simp [Layout.width, ih]; omega

theorem Layout.width_absent (l : Layout) : l.absent.width = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [Layout.absent, Layout.width, Layout.Fld.width]

/-- Where the flag that decides whether the optional octets of an item are present is read:
a field of the header, a field of the item itself (in its always-present part), or a field of
the first item of the control element. -/
inductive FlagSrc where
  | hdr
  | own
  | first
  deriving Repr, DecidableEq

/-- Items made of an always-present part (the `item` layout of the format), optional octets
(`opt`, present when the flag is non-zero) and a final always-present part (`post`). When the
optional octets are absent, their value fields are absent fields (value 0). `idx` is the index of
the flag among the value fields of the header (`hdr`) or of the always-present part (`own`,
`first`). -/
structure ItemCond where
  src : FlagSrc
  idx : Nat
  opt : Layout
  post : Layout := []
  deriving Repr

namespace ItemCond

/-- The layout that follows the always-present part of an item, given the flag. -/
def rest (c : ItemCond) (fl : Bool) : Layout := (if fl then c.opt else c.opt.absent) ++ c.post

/-- The flag of an item: `h` header values, `first` the always-present values of the first item
(none while the first item is read), `pv` the always-present values of this item. -/
def flag (c : ItemCond) (h : List Nat) (first : Option (List Nat)) (pv : List Nat) : Bool :=
  match c.src with
  | .hdr => h.getD c.idx 0 != 0
  | .own => pv.getD c.idx 0 != 0
  | .first => (first.getD pv).getD c.idx 0 != 0

theorem post_le_width (c : ItemCond) (fl : Bool) : c.post.width ≤ (c.rest fl).width := by
  cases fl <;> simp [rest, Layout.width_append, Layout.width_absent]

end ItemCond

/-- The format of a MAC control element: a header layout, an optional block
present when value field `guard` of the header is non-zero, and an item layout
repeated up to the end of the control element (empty for a fixed-size CE). When `cond` is
given, the items are variable: see `ItemCond`. -/
structure Fmt where
  hdr : Layout
  /-- Index (among the value fields of the header) of the presence flag and the
  layout of the block it guards. -/
  opt : Option (Nat × Layout) := none
  item : Layout := []
  cond : Option ItemCond := none
  deriving Repr

/-- The values of a control element. -/
structure Val where
  hdr : List Nat
  opt : Option (List Nat) := none
  items : List (List Nat) := []
  deriving Repr, DecidableEq

namespace Fmt

/-- All widths are whole octets, and an item has at least one octet. -/
def Valid (f : Fmt) : Prop :=
  f.hdr.width % 8 = 0 ∧ f.item.width % 8 = 0 ∧
  (match f.opt with | some (_, l) => l.width % 8 = 0 ∧ 0 < l.width | none => True) ∧
  (match f.cond with
   | some c => c.opt.width % 8 = 0 ∧ c.post.width % 8 = 0 ∧ 0 < f.item.width + c.post.width
   | none => True)

/-- Encodes one item of a format with variable items. -/
def encItem (f : Fmt) (c : ItemCond) (h : List Nat) (first : Option (List Nat))
    (it : List Nat) : Bytes :=
  encodeFixed f.item (it.take f.item.nvals) ++
    encodeFixed (c.rest (c.flag h first (it.take f.item.nvals))) (it.drop f.item.nvals)

/-- Encodes the items of a format with variable items. -/
def encItems (f : Fmt) (c : ItemCond) (h : List Nat) :
    Option (List Nat) → List (List Nat) → Bytes
  | _, [] => []
  | first, it :: its =>
    encItem f c h first it ++
      encItems f c h (some (first.getD (it.take f.item.nvals))) its

/-- Decodes the items of a format with variable items (`fuel` bounds the number of items). -/
def decItems (f : Fmt) (c : ItemCond) (h : List Nat) :
    Nat → Option (List Nat) → Bytes → Except DecodeError (List (List Nat))
  | 0, _, bs => if bs = [] then .ok [] else .error (.invalid "too many items in a MAC CE")
  | fuel + 1, first, bs =>
    if bs = [] then .ok [] else
    match takeFixed f.item bs with
    | .error e => .error e
    | .ok (pv, r1) =>
      match takeFixed (c.rest (c.flag h first pv)) r1 with
      | .error e => .error e
      | .ok (rv, r2) =>
        match decItems f c h fuel (some (first.getD pv)) r2 with
        | .error e => .error e
        | .ok l => .ok ((pv ++ rv) :: l)

/-- The items of the values of a format with variable items are consistent with the flags. -/
def ItemsWf (f : Fmt) (c : ItemCond) (h : List Nat) :
    Option (List Nat) → List (List Nat) → Prop
  | _, [] => True
  | first, it :: its =>
    f.item.Fits (it.take f.item.nvals) ∧
    (c.rest (c.flag h first (it.take f.item.nvals))).Fits (it.drop f.item.nvals) ∧
    ItemsWf f c h (some (first.getD (it.take f.item.nvals))) its

/-- The items fit their layout. -/
def ItemsOk (f : Fmt) (h : List Nat) (items : List (List Nat)) : Prop :=
  match f.cond with
  | none => (∀ it ∈ items, f.item.Fits it) ∧ (f.item.width = 0 → items = [])
  | some c => ItemsWf f c h none items

/-- The item part of the encoding. -/
def encodeTail (f : Fmt) (h : List Nat) (items : List (List Nat)) : Bytes :=
  match f.cond with
  | none => (items.map (encodeFixed f.item)).flatten
  | some c => encItems f c h none items

/-- Encoder. -/
def encode (f : Fmt) (v : Val) : Bytes :=
  encodeFixed f.hdr v.hdr ++
  (match f.opt, v.opt with
   | some (_, l), some xs => encodeFixed l xs
   | _, _ => []) ++
  encodeTail f v.hdr v.items

/-- Reads `n` items of `k` octets. -/
def decodeItems (l : Layout) (k : Nat) : Nat → Bytes → List (List Nat)
  | 0, _ => []
  | n + 1, bs => l.unpack (beDecode (bs.take k)) :: decodeItems l k n (bs.drop k)

/-- The item part of a control element: whole items up to the end. -/
def decodeTail (f : Fmt) (h : List Nat) (o : Option (List Nat)) (r2 : Bytes) :
    Except DecodeError Val :=
  match f.cond with
  | some c =>
    match decItems f c h r2.length none r2 with
    | .ok l => .ok { hdr := h, opt := o, items := l }
    | .error e => .error e
  | none =>
    let k := f.item.width / 8
    if k = 0 then
      if r2 = [] then .ok { hdr := h, opt := o, items := [] }
      else .error (.invalid "trailing octets in a fixed-size MAC CE")
    else if r2.length % k = 0 then
      .ok { hdr := h, opt := o, items := decodeItems f.item k (r2.length / k) r2 }
    else .error (.invalid "length of a MAC CE is not a whole number of items")

/-- The optional block of a control element. -/
def decodeOpt (f : Fmt) (h : List Nat) (r1 : Bytes) :
    Except DecodeError (Option (List Nat) × Bytes) :=
  match f.opt with
  | none => .ok (none, r1)
  | some (i, l) =>
    if h.getD i 0 ≠ 0 then
      match takeFixed l r1 with
      | .ok (xs, r2) => .ok (some xs, r2)
      | .error e => .error e
    else .ok (none, r1)

/-- Decoder of a whole control element (the length is known from the subheader). -/
def decode (f : Fmt) (bs : Bytes) : Except DecodeError Val :=
  match takeFixed f.hdr bs with
  | .error e => .error e
  | .ok (h, r1) =>
    match decodeOpt f h r1 with
    | .error e => .error e
    | .ok (o, r2) => decodeTail f h o r2

/-- Well-formed values: the values fit, the optional block is present exactly
when its flag is set, items exist only when the format has an item layout. -/
def Wf (f : Fmt) (v : Val) : Prop :=
  f.hdr.Fits v.hdr ∧
  (match f.opt with
   | none => v.opt = none
   | some (i, l) =>
     (v.hdr.getD i 0 ≠ 0 → ∃ xs, v.opt = some xs ∧ l.Fits xs) ∧
     (v.hdr.getD i 0 = 0 → v.opt = none)) ∧
  f.ItemsOk v.hdr v.items

theorem encode_items_length (f : Fmt) (items : List (List Nat)) :
    ((items.map (encodeFixed f.item)).flatten).length = items.length * (f.item.width / 8) := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatten_cons, ih, length_encodeFixed, Nat.succ_mul]
    omega

theorem decodeItems_encode (l : Layout) (hv : l.width % 8 = 0) (items : List (List Nat))
    (hf : ∀ it ∈ items, l.Fits it) :
    decodeItems l (l.width / 8) items.length ((items.map (encodeFixed l)).flatten) = items := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    have hx := hf x (by simp)
    have hxs : ∀ it ∈ xs, l.Fits it := fun it h => hf it (by simp [h])
    have := takeFixed_encodeFixed l x ((xs.map (encodeFixed l)).flatten) hv hx
    unfold takeFixed at this
    split at this
    · simp only [Except.ok.injEq, Prod.mk.injEq] at this
      simp only [List.map_cons, List.flatten_cons, List.length_cons, decodeItems]
      rw [this.1, this.2, ih hxs]
    · simp at this

/-- Every item of a format with variable items takes at least one octet. -/
theorem encItem_length_pos (f : Fmt) (c : ItemCond) (h : List Nat) (first : Option (List Nat))
    (it : List Nat) (hv : f.Valid) (hc : f.cond = some c) : 0 < (encItem f c h first it).length := by
  obtain ⟨_, hiw, _, hcv⟩ := hv
  rw [hc] at hcv
  obtain ⟨hco, hcp, hpos⟩ := hcv
  have hr := c.post_le_width (c.flag h first (it.take f.item.nvals))
  have hrw : (c.rest (c.flag h first (it.take f.item.nvals))).width % 8 = 0 := by
    unfold ItemCond.rest
    split <;> simp [Layout.width_append, Layout.width_absent] <;> omega
  simp only [encItem, List.length_append, length_encodeFixed]
  omega

theorem length_encItems_ge (f : Fmt) (c : ItemCond) (h : List Nat) (hv : f.Valid)
    (hc : f.cond = some c) (items : List (List Nat)) (first : Option (List Nat)) :
    items.length ≤ (encItems f c h first items).length := by
  induction items generalizing first with
  | nil => simp [encItems]
  | cons it its ih =>
    have := encItem_length_pos f c h first it hv hc
    have := ih (some (first.getD (it.take f.item.nvals)))
    simp only [encItems, List.length_append, List.length_cons]
    omega

theorem decItems_encItems (f : Fmt) (c : ItemCond) (h : List Nat) (hv : f.Valid)
    (hc : f.cond = some c) (items : List (List Nat)) :
    ∀ (fuel : Nat) (first : Option (List Nat)), items.length ≤ fuel →
      ItemsWf f c h first items →
      decItems f c h fuel first (encItems f c h first items) = .ok items := by
  induction items with
  | nil =>
    intro fuel first _ _
    cases fuel <;> simp [encItems, decItems]
  | cons it its ih =>
    intro fuel first hlen hw
    obtain ⟨hw1, hw2, hw3⟩ := hw
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hlen' : its.length ≤ fuel := by simpa using hlen
      have hpos := encItem_length_pos f c h first it hv hc
      obtain ⟨_, hiw, _, hcv⟩ := hv
      rw [hc] at hcv
      obtain ⟨hco, hcp, _⟩ := hcv
      have hrw : (c.rest (c.flag h first (it.take f.item.nvals))).width % 8 = 0 := by
        unfold ItemCond.rest
        split <;> simp [Layout.width_append, Layout.width_absent] <;> omega
      have hne : encItems f c h first (it :: its) ≠ [] := by
        intro he
        simp only [encItems, encItem, List.append_assoc, List.append_eq_nil_iff] at he
        have h1 := he.1
        have h2 := he.2.1
        simp [encItem, h1, h2] at hpos
      simp only [decItems, hne, if_false]
      simp only [encItems, encItem, List.append_assoc]
      rw [takeFixed_encodeFixed _ _ _ hiw hw1]
      simp only
      rw [takeFixed_encodeFixed _ _ _ hrw hw2]
      simp only
      rw [ih fuel _ hlen' hw3]
      simp [List.take_append_drop]

theorem decodeTail_encode (f : Fmt) (hv : f.Valid) (h : List Nat)
    (o : Option (List Nat)) (items : List (List Nat))
    (hf : f.ItemsOk h items) :
    decodeTail f h o (encodeTail f h items) =
      .ok { hdr := h, opt := o, items := items } := by
  unfold decodeTail encodeTail
  cases hc : f.cond with
  | some c =>
    simp only [ItemsOk, hc] at hf
    have hge := length_encItems_ge f c h hv hc items none
    simp only
    rw [decItems_encItems f c h hv hc items _ none hge hf]
  | none =>
    simp only [ItemsOk, hc] at hf
    obtain ⟨hf, h0⟩ := hf
    obtain ⟨_, hiw, _⟩ := hv
    simp only
    by_cases hk : f.item.width / 8 = 0
    · have : f.item.width = 0 := by omega
      have hi := h0 this
      subst hi
      simp [hk]
    · have hl := encode_items_length f items
      have hmod : ((items.map (encodeFixed f.item)).flatten).length % (f.item.width / 8) = 0 := by
        rw [hl]; exact Nat.mul_mod_left _ _
      have hdiv : ((items.map (encodeFixed f.item)).flatten).length / (f.item.width / 8)
          = items.length := by
        rw [hl]; exact Nat.mul_div_cancel _ (by omega)
      simp only [hk, ite_false, hmod, hdiv]
      simp [decodeItems_encode f.item hiw items hf]

theorem decode_encode (f : Fmt) (hv : f.Valid) (v : Val) (hw : f.Wf v) :
    f.decode (f.encode v) = .ok v := by
  obtain ⟨hh, ho, hit⟩ := hw
  have hv' := hv
  obtain ⟨hhw, hiw, how, _⟩ := hv'
  have hdr := takeFixed_encodeFixed f.hdr v.hdr
  unfold decode encode
  rw [List.append_assoc]
  cases hopt : f.opt with
  | none =>
    rw [hopt] at ho
    have hn := ho
    rw [hopt] at how
    rw [hdr _ hhw hh]
    simp only [decodeOpt, hopt, hn, List.nil_append]
    rw [decodeTail_encode f hv v.hdr none v.items hit]
    cases v; simp_all
  | some p =>
    obtain ⟨i, l⟩ := p
    rw [hopt] at ho how
    simp only at how
    obtain ⟨hl8, _⟩ := how
    obtain ⟨ho1, ho2⟩ := ho
    rw [hdr _ hhw hh]
    by_cases hg : v.hdr.getD i 0 ≠ 0
    · obtain ⟨xs, hx, hfx⟩ := ho1 hg
      simp only [hx, decodeOpt, hopt, hg, ne_eq, not_false_eq_true, if_true]
      rw [takeFixed_encodeFixed l xs _ hl8 hfx]
      simp only
      rw [decodeTail_encode f hv v.hdr (some xs) v.items hit]
      cases v; simp_all
    · have hz : v.hdr.getD i 0 = 0 := by simpa using hg
      have hn := ho2 hz
      simp only [hn, decodeOpt, hopt, hz, ne_eq, not_true_eq_false, ite_false, List.nil_append]
      rw [decodeTail_encode f hv v.hdr none v.items hit]
      cases v; simp_all

end Fmt

end FiveGLean.TS38321
