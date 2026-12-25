/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Header

/-!
# TS 29.244 information element value layouts (clause 8.2)

A clause 8.2 IE value is a sequence of octet fields, some of which are present
only when a flag decoded earlier in the same value says so. This module gives
that shape a single computable codec, proves the round trip once (including the
trailing octets that a legacy receiver ignores in an extendable IE) and proves
that spare bits are ignored on receipt. Each concrete IE is then a `Layout`.
-/

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-- Value of one field of an IE. -/
inductive Val where
  /-- Unsigned binary integer, or a bit field. -/
  | num (n : Nat)
  /-- OctetString. -/
  | bytes (b : List UInt8)
  /-- Counted list of length-prefixed OctetStrings. -/
  | items (l : List (List UInt8))
  deriving DecidableEq, Repr

/-- Wire shape of one field. -/
inductive Field where
  /-- `w` octets, big endian; bits outside `mask` are spare. -/
  | num (w mask : Nat)
  /-- Exactly `n` octets. -/
  | fixed (n : Nat)
  /-- A length on `w` octets followed by that many octets. -/
  | lv (w : Nat)
  /-- All remaining octets (only meaningful as the last field). -/
  | rest
  /-- A count on `cw` octets, then that many strings with `lw`-octet lengths. -/
  | list (cw lw : Nat)
  /-- A count on `cw` octets, then that many strings of exactly `n` octets. -/
  | reps (cw n : Nat)
  deriving DecidableEq, Repr

/-- Whether a value can be carried by a field. -/
def Field.fits : Field → Val → Bool
  | .num w mask, .num n => decide (n < 256 ^ w) && (n &&& mask == n)
  | .fixed k, .bytes b => b.length == k
  | .lv w, .bytes b => decide (b.length < 256 ^ w)
  | .rest, .bytes _ => true
  | .list cw lw, .items l =>
    decide (l.length < 256 ^ cw) && l.all (fun x => decide (x.length < 256 ^ lw))
  | .reps cw n, .items l => decide (l.length < 256 ^ cw) && l.all (fun x => x.length == n)
  | _, _ => false

/-- Encode one length-prefixed string. -/
def encodeLv (w : Nat) (b : List UInt8) : List UInt8 := Bytes.beEncode w b.length ++ b

/-- Decode one length-prefixed string. -/
def decodeLv (w : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match readNat w bs with
  | none => none
  | some (n, r) => if r.length < n then none else some (r.take n, r.drop n)

/-- Decode `n` length-prefixed strings. -/
def decodeLvs (w : Nat) : Nat → List UInt8 → Option (List (List UInt8) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decodeLv w bs with
    | none => none
    | some (x, r) =>
      match decodeLvs w n r with
      | none => none
      | some (xs, r') => some (x :: xs, r')

/-- Decode `n` strings of `k` octets. -/
def decodeChunks (k : Nat) : Nat → List UInt8 → Option (List (List UInt8) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    if bs.length < k then none
    else
      match decodeChunks k n (bs.drop k) with
      | none => none
      | some (xs, r) => some (bs.take k :: xs, r)

/-- Encode one field value. -/
def Field.encode : Field → Val → List UInt8
  | .num w _, .num n => Bytes.beEncode w n
  | .fixed _, .bytes b => b
  | .lv w, .bytes b => encodeLv w b
  | .rest, .bytes b => b
  | .list cw lw, .items l => Bytes.beEncode cw l.length ++ l.flatMap (encodeLv lw)
  | .reps cw _, .items l => Bytes.beEncode cw l.length ++ l.flatten
  | _, _ => []

/-- Decode one field; spare bits are cleared. -/
def Field.decode : Field → List UInt8 → Option (Val × List UInt8)
  | .num w mask, bs => (readNat w bs).map (fun p => (.num (p.1 &&& mask), p.2))
  | .fixed k, bs => if bs.length < k then none else some (.bytes (bs.take k), bs.drop k)
  | .lv w, bs => (decodeLv w bs).map (fun p => (.bytes p.1, p.2))
  | .rest, bs => some (.bytes bs, [])
  | .list cw lw, bs =>
    match readNat cw bs with
    | none => none
    | some (n, r) => (decodeLvs lw n r).map (fun p => (.items p.1, p.2))
  | .reps cw k, bs =>
    match readNat cw bs with
    | none => none
    | some (n, r) => (decodeChunks k n r).map (fun p => (.items p.1, p.2))

theorem decodeLv_encodeLv (w : Nat) (b rest : List UInt8) (h : b.length < 256 ^ w) :
    decodeLv w (encodeLv w b ++ rest) = some (b, rest) := by
  unfold decodeLv encodeLv
  rw [List.append_assoc, readNat_beEncode_append _ h]
  simp

theorem decodeLvs_encode (w : Nat) (l : List (List UInt8)) (rest : List UInt8)
    (h : ∀ x ∈ l, x.length < 256 ^ w) :
    decodeLvs w l.length (l.flatMap (encodeLv w) ++ rest) = some (l, rest) := by
  induction l with
  | nil => simp [decodeLvs]
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeLvs]
    rw [decodeLv_encodeLv w x _ (h x (by simp))]
    simp only
    rw [ih (fun y hy => h y (by simp [hy]))]

theorem decodeChunks_flatten (k : Nat) (l : List (List UInt8)) (rest : List UInt8)
    (h : ∀ x ∈ l, x.length = k) :
    decodeChunks k l.length (l.flatten ++ rest) = some (l, rest) := by
  induction l with
  | nil => simp [decodeChunks]
  | cons x xs ih =>
    have hx : x.length = k := h x (by simp)
    subst hx
    simp only [List.length_cons, List.flatten_cons, List.append_assoc, decodeChunks]
    rw [ite_eq_right (by simp), List.drop_left, List.take_left, ih (fun y hy => h y (by simp [hy]))]

/-- Round trip of one field: `rest` fields need an empty suffix. -/
theorem Field.decode_encode (f : Field) (v : Val) (tail : List UInt8)
    (h : f.fits v = true) (ht : f = .rest → tail = []) :
    f.decode (f.encode v ++ tail) = some (v, tail) := by
  cases f <;> cases v <;> simp only [Field.fits, Bool.false_eq_true] at h
  case num.num w mask n =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp [Field.decode, Field.encode, readNat_beEncode_append tail h.1, h.2]
  case fixed.bytes k b =>
    simp only [beq_iff_eq] at h
    subst h
    simp [Field.decode, Field.encode]
  case lv.bytes w b =>
    simp only [decide_eq_true_eq] at h
    simp [Field.decode, Field.encode, decodeLv_encodeLv w b tail h]
  case rest.bytes b => simp [Field.decode, Field.encode, ht rfl]
  case list.items cw lw l =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simp [Field.decode, Field.encode, List.append_assoc, readNat_beEncode_append _ h.1,
      decodeLvs_encode lw l tail h.2]
  case reps.items cw k l =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    simp only [Field.decode, Field.encode, List.append_assoc, readNat_beEncode_append _ h.1,
      decodeChunks_flatten k l tail h.2, Option.map_some]

/-- A value a sender may encode in a bit field goes on the wire with all its spare bits at
zero: the octets read back as they are already have them cleared. -/
@[req "REQ-29244-8.1.2-011"]
theorem Field.encode_num_spare_zero (w mask n : Nat) (tail : List UInt8)
    (h : (Field.num w mask).fits (.num n) = true) :
    readNat w ((Field.num w mask).encode (.num n) ++ tail) = some (n &&& mask, tail) := by
  simp only [Field.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp [Field.encode, readNat_beEncode_append tail h.1, h.2]

/-- Spare bits of a bit field are not evaluated by the receiver: they are
cleared, whatever the sender put there. -/
@[req "REQ-29244-8.1.2-012"]
theorem Field.decode_num_ignores_spare (w mask r : Nat) (tail : List UInt8) (h : r < 256 ^ w) :
    (Field.num w mask).decode (Bytes.beEncode w r ++ tail) = some (.num (r &&& mask), tail) := by
  simp [Field.decode, readNat_beEncode_append tail h]

/-- Field values decoded so far, in layout order (`none` = field absent). -/
abbrev Env := List (Option Val)

/-- A field together with its presence condition. -/
structure Slot where
  /-- Wire shape. -/
  field : Field
  /-- Presence, as a function of the fields preceding this one. -/
  present : Env → Bool := fun _ => true

/-- An IE value layout. -/
abbrev Layout := List Slot

/-- Well-formedness of values against a layout: a field is carried exactly when
its presence condition holds, and fits its wire shape. -/
def wfFrom : Env → Layout → Env → Bool
  | _, [], [] => true
  | env, s :: ss, v :: vs =>
    (match v with
      | some x => s.present env && s.field.fits x && (s.field != .rest || ss.isEmpty)
      | none => !s.present env) && wfFrom (env ++ [v]) ss vs
  | _, _, _ => false

/-- Encode values according to a layout. -/
def encodeVals : Layout → Env → List UInt8
  | s :: ss, some x :: vs => s.field.encode x ++ encodeVals ss vs
  | _ :: ss, none :: vs => encodeVals ss vs
  | _, _ => []

/-- Decode a layout, returning the unconsumed octets. -/
def decodeFrom : Env → Layout → List UInt8 → Option (Env × List UInt8)
  | _, [], bs => some ([], bs)
  | env, s :: ss, bs =>
    if s.present env then
      match s.field.decode bs with
      | none => none
      | some (x, r) =>
        match decodeFrom (env ++ [some x]) ss r with
        | none => none
        | some (vs, r') => some (some x :: vs, r')
    else
      match decodeFrom (env ++ [none]) ss bs with
      | none => none
      | some (vs, r') => some (none :: vs, r')

theorem decodeFrom_encode (l : Layout) (env vs : Env) (tail : List UInt8)
    (h : wfFrom env l vs = true) (ht : tail = [] ∨ l.all (fun s => s.field != .rest) = true) :
    decodeFrom env l (encodeVals l vs ++ tail) = some (vs, tail) := by
  induction l generalizing env vs with
  | nil => cases vs <;> simp [wfFrom] at h; simp [decodeFrom, encodeVals]
  | cons s ss ih =>
    cases vs with
    | nil => simp [wfFrom] at h
    | cons v vs =>
      simp only [wfFrom, Bool.and_eq_true] at h
      obtain ⟨hv, hvs⟩ := h
      have ht' : tail = [] ∨ ss.all (fun s => s.field != .rest) = true := by
        cases ht with
        | inl h => exact .inl h
        | inr h => simp only [List.all_cons, Bool.and_eq_true] at h; exact .inr h.2
      cases v with
      | none =>
        have hp : s.present env = false := by simpa using hv
        simp only [encodeVals, decodeFrom, hp, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ hvs ht']
      | some x =>
        simp only [Bool.and_eq_true] at hv
        obtain ⟨⟨hp, hf⟩, hr⟩ := hv
        simp only [encodeVals, decodeFrom, hp, ↓reduceIte, List.append_assoc]
        rw [Field.decode_encode s.field x (encodeVals ss vs ++ tail) hf ?side]
        case side =>
          intro hrest
          have hss : ss = [] := by
            cases ss with
            | nil => rfl
            | cons _ _ => simp [hrest] at hr
          subst hss
          cases ht with
          | inl h => cases vs <;> simp [encodeVals, h]
          | inr h => simp [hrest] at h
        simp only
        rw [ih _ _ hvs ht']

/-- A field is carried exactly when its presence condition holds on the fields
before it. -/
theorem wfFrom_isSome (l : Layout) (env vs : Env) (h : wfFrom env l vs = true)
    (i : Nat) (s : Slot) (v : Option Val) (hs : l[i]? = some s) (hv : vs[i]? = some v) :
    v.isSome = s.present (env ++ vs.take i) := by
  induction l generalizing env vs i with
  | nil => simp at hs
  | cons s0 ss ih =>
    cases vs with
    | nil => simp at hv
    | cons v0 vs =>
      simp only [wfFrom, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hv
        subst hs hv
        cases v0 with
        | none => have := h.1; simpa using this
        | some x =>
          have := h.1
          simp only [Bool.and_eq_true] at this
          simp [this.1.1]
      | succ n =>
        simp only [List.getElem?_cons_succ] at hs hv
        have := ih (env ++ [v0]) vs h.2 n hs hv
        simpa using this

/-- A present value of a well formed IE fits the field of its slot. -/
theorem wfFrom_fits (l : Layout) (env vs : Env) (h : wfFrom env l vs = true)
    (i : Nat) (s : Slot) (x : Val) (hs : l[i]? = some s) (hv : vs[i]? = some (some x)) :
    s.field.fits x = true := by
  induction l generalizing env vs i with
  | nil => simp at hs
  | cons s0 ss ih =>
    cases vs with
    | nil => simp at hv
    | cons v0 vs =>
      simp only [wfFrom, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hv
        subst hs hv
        have := h.1
        simp only [Bool.and_eq_true] at this
        exact this.1.2
      | succ n =>
        simp only [List.getElem?_cons_succ] at hs hv
        exact ih (env ++ [v0]) vs h.2 n hs hv

/-! ## Flag accessors -/

/-- Integer value of field `i`, `0` when absent. -/
def numAt (env : Env) (i : Nat) : Nat :=
  match env[i]? with
  | some (some (.num n)) => n
  | _ => 0

/-- Bit `b` (1 = least significant, as in the 3GPP figures) of field `i`. -/
def bitAt (env : Env) (i b : Nat) : Bool := (numAt env i).testBit (b - 1)

/-- A one-octet flag or bit field whose meaningful bits are `mask`. -/
def flags (mask : Nat := 255) : Slot := { field := .num 1 mask }
/-- An Unsigned integer on `w` octets. -/
def uint (w : Nat) : Slot := { field := .num w (256 ^ w - 1) }
/-- A field present only when `p` holds. -/
def Slot.when (s : Slot) (p : Env → Bool) : Slot := { s with present := p }
/-- A field present when bit `b` of field `i` is set. -/
def Slot.ifBit (s : Slot) (i b : Nat) : Slot := s.when (bitAt · i b)
/-- A fixed-size OctetString. -/
def octets (n : Nat) : Slot := { field := .fixed n }
/-- A length-prefixed OctetString. -/
def sized (w : Nat) : Slot := { field := .lv w }
/-- A counted list of fixed-size strings. -/
def counted (cw n : Nat) : Slot := { field := .reps cw n }
/-- The remaining octets. -/
def tailOctets : Slot := { field := .rest }

/-! ## IE definitions -/

/-- A concrete clause 8.2 IE: its type, value layout and value constraint. -/
structure IeDef where
  /-- IE type (Table 8.1.2-1). -/
  type : Nat
  /-- Value layout. -/
  layout : Layout
  /-- Cross-field constraint stated by the IE clause. -/
  valid : Env → Bool := fun _ => true

/-- A value is well formed for an IE when it matches the layout, satisfies the
constraint and fits the 2-octet length. -/
def IeDef.wf (d : IeDef) (vs : Env) : Bool :=
  wfFrom [] d.layout vs && d.valid vs && decide ((encodeVals d.layout vs).length < 2 ^ 16)

/-- Build the TLV IE carrying a value. -/
def IeDef.encode (d : IeDef) (vs : Env) : IE :=
  { kind := d.type, content := encodeVals d.layout vs }

/-- Read the value of a received IE; unknown trailing octets are ignored. -/
def IeDef.decode (d : IeDef) (ie : IE) : Option Env :=
  if ie.kind != d.type then none
  else
    match decodeFrom [] d.layout ie.content with
    | none => none
    | some (vs, _) => if d.valid vs then some vs else none

/-- Round trip of every IE defined by a layout. -/
theorem IeDef.decode_encode (d : IeDef) (vs : Env) (h : d.wf vs = true) :
    d.decode (d.encode vs) = some vs := by
  simp only [IeDef.wf, Bool.and_eq_true] at h
  have := decodeFrom_encode d.layout [] vs [] h.1.1 (.inl rfl)
  simp only [List.append_nil] at this
  simp [IeDef.decode, IeDef.encode, this, h.1.2]

/-- A receiver ignores octets appended to an extendable IE by a later release. -/
@[req "REQ-29244-8.1.2-004"]
theorem IeDef.decode_ignores_unknown_octets (d : IeDef) (vs : Env) (extra : List UInt8)
    (h : d.wf vs = true) (hr : d.layout.all (fun s => s.field != .rest) = true) :
    d.decode { d.encode vs with content := (d.encode vs).content ++ extra } = some vs := by
  simp only [IeDef.wf, Bool.and_eq_true] at h
  have := decodeFrom_encode d.layout [] vs extra h.1.1 (.inr hr)
  simp [IeDef.decode, IeDef.encode, this, h.1.2]

end FiveGLean.TS29244.Ie
