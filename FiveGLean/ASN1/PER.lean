/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.Schema
import FiveGLean.ASN1.Bits

/-!
# Generic PER codec (ITU-T X.691), ALIGNED and UNALIGNED variants

One encoder and one decoder for every schema `Ty` (see `Schema.lean`). The
flag `al` selects the ALIGNED variant (APER, used by NGAP, F1AP, E1AP, XnAP)
when `true` and the UNALIGNED variant (UPER, used by RRC) when `false`.
BASIC-PER is implemented: DEFAULT components are encoded when present in the
value, and SET OF values are encoded in the given order (X.691 clauses 19.5
and 22.2).

`fuel` bounds the nesting depth of the value and the number of fragments of
each length determinant; encoder and decoder consume it identically, so a
successful encoding is always decodable (`FiveGLean.ASN1.PER.roundTrip`).

Not supported (the encoder returns `none`): SEQUENCE preambles of 64K bits or
more (X.691 clause 19.3), REAL, OBJECT IDENTIFIER, time and embedded types,
none of which occurs in the 3GPP RAN protocols.
-/

namespace FiveGLean.ASN1.PER

open FiveGLean.ASN1

/-- 16K, the fragment unit of X.691 clause 11.9.3.8. -/
def k16 : Nat := 16384
/-- 64K. -/
def k64 : Nat := 65536

/-! ## Constrained whole numbers (X.691 clause 11.5) -/

/-- For a range `r`, whether the field is octet-aligned and its width in bits;
`none` for the ALIGNED indefinite length case (`r > 64K`, X.691 clause
11.5.7.4). -/
def cwnLayout (al : Bool) (r : Nat) : Option (Bool × Nat) :=
  if r ≤ 1 then some (false, 0)                    -- 11.5.4
  else if !al then some (false, bitLen (r - 1))    -- 11.5.6
  else if r ≤ 255 then some (false, bitLen (r - 1)) -- 11.5.7.1
  else if r = 256 then some (true, 8)               -- 11.5.7.2
  else if r ≤ k64 then some (true, 16)              -- 11.5.7.3
  else none

/-- Constrained whole number `n` with `lb ≤ n ≤ ub` (X.691 clause 11.5). -/
def encCWN (al : Bool) (lb ub n : Nat) : Enc :=
  match cwnLayout al (ub + 1 - lb) with
  | none => Enc.fail
  | some (a, w) => Enc.guard (lb ≤ n && n ≤ ub) (Enc.align (al && a) ++ Enc.nat w (n - lb))

/-- Decoder of `encCWN`. -/
def decCWN (al : Bool) (lb ub : Nat) : Dec Nat :=
  match cwnLayout al (ub + 1 - lb) with
  | none => Dec.fail
  | some (a, w) => do
    Dec.align (al && a)
    let x ← Dec.nat w
    Dec.guard (lb + x ≤ ub)
    pure (lb + x)

/-! ## Length determinants (X.691 clause 11.9) -/

/-- Unconstrained length determinant followed by the items, with the
fragmentation procedure of X.691 clauses 11.9.3.5 to 11.9.3.8.4 (also used by
the UNALIGNED variant, clause 11.9.4.2). `eI` encodes a block of items. -/
def encFrag {β : Type} (al : Bool) (eI : List β → Enc) : Nat → List β → Enc
  | 0, _ => Enc.fail
  | g + 1, xs =>
    let n := xs.length
    if n < 128 then
      Enc.align al ++ (Enc.bit false ++ (Enc.nat 7 n ++ eI xs))                 -- 11.9.3.6
    else if n < k16 then
      Enc.align al ++ (Enc.bit true ++ (Enc.bit false ++ (Enc.nat 14 n ++ eI xs)))  -- 11.9.3.7
    else
      let m := min 4 (n / k16)                                                  -- 11.9.3.8.1
      let k := m * k16
      Enc.guard ((xs.take k).length == k && 1 ≤ m && m ≤ 4)
        (Enc.align al ++ (Enc.bit true ++ (Enc.bit true ++ (Enc.nat 6 m ++
          (eI (xs.take k) ++ encFrag al eI g (xs.drop k))))))                   -- 11.9.3.8.3

/-- Decoder of `encFrag`; `dI n` decodes a block of `n` items. -/
def decFrag {β : Type} (al : Bool) (dI : Nat → Dec (List β)) : Nat → Dec (List β)
  | 0 => Dec.fail
  | g + 1 => do
    Dec.align al
    let b ← Dec.bit
    match b with
    | false => do
      let n ← Dec.nat 7
      dI n
    | true => do
      let b2 ← Dec.bit
      match b2 with
      | false => do
        let n ← Dec.nat 14
        dI n
      | true => do
        let m ← Dec.nat 6
        Dec.guard (1 ≤ m && m ≤ 4)
        let xs ← dI (m * k16)
        let ys ← decFrag al dI g
        pure (xs ++ ys)

/-- Constrained length `lb ≤ n ≤ ub < 64K` followed by the items, which are
octet-aligned when `al && alC` and `n > 0` (X.691 clauses 11.9.3.3, 11.9.4.1). -/
def encLenC {β : Type} (al : Bool) (lb ub : Nat) (alC : Bool) (eI : List β → Enc)
    (xs : List β) : Enc :=
  encCWN al lb ub xs.length ++
    (match xs.length with
     | 0 => Enc.emit []
     | _ + 1 => Enc.align (al && alC) ++ eI xs)

/-- Decoder of `encLenC`. -/
def decLenC {β : Type} (al : Bool) (lb ub : Nat) (alC : Bool) (dI : Nat → Dec (List β)) :
    Dec (List β) := do
  let n ← decCWN al lb ub
  match n with
  | 0 => pure []
  | k + 1 => do
    Dec.align (al && alC)
    dI (k + 1)

/-- Normally small length followed by the items (X.691 clause 11.9.3.4), used
for the extension bitmap of SEQUENCE. -/
def encNSLen {β : Type} (al : Bool) (g : Nat) (eI : List β → Enc) (xs : List β) : Enc :=
  if 1 ≤ xs.length && xs.length ≤ 64 then
    Enc.bit false ++ (Enc.nat 6 (xs.length - 1) ++ eI xs)
  else
    Enc.bit true ++ encFrag al eI g xs

/-- Decoder of `encNSLen`. -/
def decNSLen {β : Type} (al : Bool) (g : Nat) (dI : Nat → Dec (List β)) : Dec (List β) := do
  let b ← Dec.bit
  match b with
  | false => do
    let k ← Dec.nat 6
    dI (k + 1)
  | true => decFrag al dI g

/-- Items with a PER-visible size constraint (X.691 clauses 16, 17, 20, 30.5):
fixed sizes below 64K have no length determinant, the field being octet-aligned
when `fixAl`; other sizes below 64K use a constrained length, the field being
octet-aligned when `varAl`; otherwise an unconstrained length. An extensible
constraint adds one bit, and sizes outside the root use an unconstrained
length. -/
def encSized {β : Type} (al : Bool) (g : Nat) (sz : SizeC) (fixAl varAl : Bool)
    (eI : List β → Enc) (xs : List β) : Enc :=
  let n := xs.length
  let inRoot := sz.lb ≤ n && (match sz.ub with | some u => n ≤ u | none => true)
  let root : Enc :=
    match sz.ub with
    | some u =>
      if sz.lb == u && u < k64 then Enc.align (al && fixAl) ++ eI xs
      else if u < k64 then encLenC al sz.lb u varAl eI xs
      else encFrag al eI g xs
    | none => encFrag al eI g xs
  if sz.ext then
    (if inRoot then Enc.bit false ++ root else Enc.bit true ++ encFrag al eI g xs)
  else Enc.guard inRoot root

/-- Decoder of `encSized`. -/
def decSized {β : Type} (al : Bool) (g : Nat) (sz : SizeC) (fixAl varAl : Bool)
    (dI : Nat → Dec (List β)) : Dec (List β) :=
  let root : Dec (List β) :=
    match sz.ub with
    | some u =>
      if sz.lb == u && u < k64 then do
        Dec.align (al && fixAl)
        dI u
      else if u < k64 then decLenC al sz.lb u varAl dI
      else decFrag al dI g
    | none => decFrag al dI g
  if sz.ext then do
    let b ← Dec.bit
    match b with
    | false => root
    | true => decFrag al dI g
  else root

/-! ## Whole numbers with a length (X.691 clauses 11.6 to 11.8) -/

/-- Octets with an unconstrained length (open types, UTF8String). -/
def encOctetsU (al : Bool) (g : Nat) (os : List UInt8) : Enc := encFrag al Enc.octets g os

/-- Decoder of `encOctetsU`. -/
def decOctetsU (al : Bool) (g : Nat) : Dec (List UInt8) := decFrag al Dec.octets g

/-- Semi-constrained whole number `n - lb` with its length (X.691 clauses 11.7
and 11.9); here `n - lb` is given. -/
def encSemi (al : Bool) (g : Nat) (x : Nat) : Enc :=
  let os := natOctets x
  Enc.guard (ofOctets os == x) (encOctetsU al g os)

/-- Decoder of `encSemi`. -/
def decSemi (al : Bool) (g : Nat) : Dec Nat := do
  let os ← decOctetsU al g
  pure (ofOctets os)

/-- Unconstrained whole number with its length (X.691 clauses 11.8 and 11.9). -/
def encUnc (al : Bool) (g : Nat) (i : Int) : Enc :=
  let os := intOctets i
  Enc.guard (ofOctetsInt os == i) (encOctetsU al g os)

/-- Decoder of `encUnc`. -/
def decUnc (al : Bool) (g : Nat) : Dec Int := do
  let os ← decOctetsU al g
  pure (ofOctetsInt os)

/-- Normally small non-negative whole number (X.691 clause 11.6). -/
def encNSN (al : Bool) (g : Nat) (n : Nat) : Enc :=
  if n ≤ 63 then Enc.bit false ++ Enc.nat 6 n else Enc.bit true ++ encSemi al g n

/-- Decoder of `encNSN`. -/
def decNSN (al : Bool) (g : Nat) : Dec Nat := do
  let b ← Dec.bit
  match b with
  | false => Dec.nat 6
  | true => decSemi al g

/-! ## INTEGER (X.691 clause 13) -/

/-- Whether `i` satisfies the root constraint. -/
def _root_.FiveGLean.ASN1.IntC.inRoot (c : IntC) (i : Int) : Bool :=
  (match c.lb with | some lb => decide (lb ≤ i) | none => true) &&
  (match c.ub with | some ub => decide (i ≤ ub) | none => true)

/-- Root encoding of an INTEGER value (X.691 clause 13.2). -/
def encIntRoot (al : Bool) (g : Nat) (c : IntC) (i : Int) : Enc :=
  match c.lb, c.ub with
  | some lb, some ub =>
    let x := (i - lb).toNat
    if lb ≤ ub && (!al || (ub - lb + 1).toNat ≤ k64) then
      Enc.guard (lb + x == i) (encCWN al 0 (ub - lb).toNat x)          -- 13.2.2, 13.2.5
    else if lb ≤ ub then                                                 -- 13.2.6 a)
      let os := natOctets x
      Enc.guard (lb + ofOctets os == i)
        (encCWN al 1 (natOctets (ub - lb).toNat).length os.length ++
          (Enc.align al ++ Enc.octets os))
    else Enc.fail
  | some lb, none =>                                                     -- 13.2.3
    let x := (i - lb).toNat
    Enc.guard (lb + x == i) (encSemi al g x)
  | none, _ => encUnc al g i                                             -- 13.2.4

/-- Decoder of `encIntRoot`. -/
def decIntRoot (al : Bool) (g : Nat) (c : IntC) : Dec Int :=
  match c.lb, c.ub with
  | some lb, some ub =>
    if lb ≤ ub && (!al || (ub - lb + 1).toNat ≤ k64) then do
      let x ← decCWN al 0 (ub - lb).toNat
      pure (lb + x)
    else if lb ≤ ub then do
      let len ← decCWN al 1 (natOctets (ub - lb).toNat).length
      Dec.align al
      let os ← Dec.octets len
      pure (lb + ofOctets os)
    else Dec.fail
  | some lb, none => do
    let x ← decSemi al g
    pure (lb + x)
  | none, _ => decUnc al g

/-- INTEGER (X.691 clause 13, with the extension bit of clause 13.1). -/
def encInt (al : Bool) (g : Nat) (c : IntC) (i : Int) : Enc :=
  if c.ext then
    (if c.inRoot i then Enc.bit false ++ encIntRoot al g c i else Enc.bit true ++ encUnc al g i)
  else Enc.guard (c.inRoot i) (encIntRoot al g c i)

/-- Decoder of `encInt`. -/
def decInt (al : Bool) (g : Nat) (c : IntC) : Dec Int :=
  if c.ext then do
    let b ← Dec.bit
    match b with
    | false => decIntRoot al g c
    | true => decUnc al g
  else decIntRoot al g c

/-! ## ENUMERATED (X.691 clause 14) and choice indices (clause 23) -/

/-- An index among `r` root values, possibly extensible: indices `≥ r` are
extension indices `idx - r`, encoded as normally small numbers. -/
def encIndex (al : Bool) (g : Nat) (r : Nat) (ext : Bool) (idx : Nat) : Enc :=
  if ext then
    (if idx < r then Enc.bit false ++ encCWN al 0 (r - 1) idx
     else Enc.bit true ++ encNSN al g (idx - r))
  else encCWN al 0 (r - 1) idx

/-- Decoder of `encIndex`. -/
def decIndex (al : Bool) (g : Nat) (r : Nat) (ext : Bool) : Dec Nat :=
  if ext then do
    let b ← Dec.bit
    match b with
    | false => decCWN al 0 (r - 1)
    | true => do
      let k ← decNSN al g
      pure (r + k)
  else decCWN al 0 (r - 1)

/-! ## Known-multiplier character strings (X.691 clause 30.5) -/

/-- Number of characters of an alphabet. -/
def alphaSize (a : Alphabet) : Nat := a.foldl (fun acc r => acc + (r.2 + 1 - r.1)) 0

/-- Largest character value of an alphabet. -/
def alphaMax (a : Alphabet) : Nat := a.foldl (fun m r => max m r.2) 0

/-- Whether `c` is in the alphabet. -/
def alphaMem (a : Alphabet) (c : Nat) : Bool := a.any fun r => r.1 ≤ c && c ≤ r.2

/-- Position of `c` in the canonical order of the alphabet. -/
def alphaIndex (a : Alphabet) (c : Nat) : Option Nat :=
  go a 0
where
  go : Alphabet → Nat → Option Nat
    | [], _ => none
    | (lo, hi) :: rs, acc => if lo ≤ c && c ≤ hi then some (acc + (c - lo)) else go rs (acc + (hi + 1 - lo))

/-- The character at position `i` of the canonical order. -/
def alphaChar (a : Alphabet) (i : Nat) : Option Nat :=
  match a with
  | [] => none
  | (lo, hi) :: rs => if i < hi + 1 - lo then some (lo + i) else alphaChar rs (i - (hi + 1 - lo))

/-- Smallest power of two greater than or equal to `b`. -/
def pow2Ceil (b : Nat) : Nat := if b ≤ 1 then 1 else if b ≤ 2 then 2 else if b ≤ 4 then 4
  else if b ≤ 8 then 8 else if b ≤ 16 then 16 else 32

/-- Bits per character, "b" of X.691 clause 30.5.2. -/
def charBits (al : Bool) (a : Alphabet) : Nat :=
  let bB := bitLen (alphaSize a - 1)
  if al then pow2Ceil bB else bB

/-- Whether characters are encoded by their own value (X.691 clause 30.5.4 a)). -/
def charDirect (al : Bool) (a : Alphabet) : Bool := alphaMax a < 2 ^ charBits al a

/-- One character (X.691 clause 30.5.4). -/
def encChar (al : Bool) (a : Alphabet) (c : Nat) : Enc :=
  if charDirect al a then Enc.guard (alphaMem a c) (Enc.nat (charBits al a) c)
  else
    match alphaIndex a c with
    | some i => Enc.guard (alphaChar a i == some c) (Enc.nat (charBits al a) i)
    | none => Enc.fail

/-- Decoder of `encChar`. -/
def decChar (al : Bool) (a : Alphabet) : Dec Nat :=
  if charDirect al a then Dec.nat (charBits al a)
  else do
    let i ← Dec.nat (charBits al a)
    Dec.ofOption (alphaChar a i)

/-- Alignment flags of a character string: fixed size, variable size
(X.691 clauses 30.5.6 and 30.5.7). -/
def charAlign (al : Bool) (a : Alphabet) (sz : SizeC) : Bool × Bool :=
  match sz.ub with
  | some u => (decide (u * charBits al a > 16), decide (u * charBits al a ≥ 16))
  | none => (true, true)

/-- The transmitted value of a BIT STRING defined with a NamedBitList
(X.691 clauses 16.2 and 16.3): trailing zero bits removed, then zero bits
added up to the lower bound of the size constraint. Schema generators map such
types to `Ty.bitString`; applications apply this function to the abstract
value before encoding. -/
def namedBitsValue (sz : SizeC) (bs : Bits) : Bits :=
  let t := (bs.reverse.dropWhile (· == false)).reverse
  t ++ List.replicate (sz.lb - t.length) false

/-! ## Open types (X.691 clauses 11.1 and 11.2) -/

/-- Padding of a complete encoding (X.691 clause 11.1): an empty encoding
becomes one zero octet, others are padded with zero bits to an octet
boundary. -/
def padZeros (bs : Bits) : Bits :=
  if bs.isEmpty then List.replicate 8 false else List.replicate ((8 - bs.length % 8) % 8) false

/-- The value of `inner`, encoded as a complete encoding (starting at position
0), in an open type field. -/
def encOpen (al : Bool) (g : Nat) (inner : Enc) : Enc := fun p =>
  match inner 0 with
  | none => none
  | some ib =>
    let cb := ib ++ padZeros ib
    let os := bitsToOctets cb
    if octetsToBits os == cb then encOctetsU al g os p else none

/-- Decoder of `encOpen`: the trailing padding of the content must be zero. -/
def decOpen {α : Type} (al : Bool) (g : Nat) (inner : Dec α) : Dec α := do
  let os ← decOctetsU al g
  match inner.run 0 (octetsToBits os) with
  | some (v, _, rest) => if rest.all (· == false) then pure v else Dec.fail
  | none => Dec.fail

/-! ## SEQUENCE (X.691 clause 19) -/

/-- Whether a component is OPTIONAL or DEFAULT. -/
def _root_.FiveGLean.ASN1.Presence.isOpt : Presence → Bool
  | .mandatory => false
  | _ => true

/-- A root component list. -/
abbrev Comps := List (String × Ty × Presence)

/-- The preamble bit-map (X.691 clause 19.2). -/
def preamble : Comps → List (Option Val) → Bits
  | (_, _, pr) :: fs, ov :: vs => if pr.isOpt then ov.isSome :: preamble fs vs else preamble fs vs
  | _, _ => []

/-- Number of OPTIONAL and DEFAULT components. -/
def numOpt (fs : Comps) : Nat := (fs.filter fun f => f.2.2.isOpt).length

/-- Whether a present value may be encoded for a component: a DEFAULT
component equal to its default value is absent from the encoding (X.691
clause 19.5, applied to every type, which is the CANONICAL-PER choice and one
of the choices BASIC-PER allows); such a value must be given as `none`. -/
def _root_.FiveGLean.ASN1.Presence.allows : Presence → Val → Bool
  | .default d, v => !(v == d)
  | _, _ => true

/-- The fields of the present root components (X.691 clause 19.4). -/
def encComps (rec : Ty → Val → Enc) : Comps → List (Option Val) → Enc
  | [], [] => Enc.emit []
  | (_, t, pr) :: fs, some v :: vs => Enc.guard (pr.allows v) (rec t v ++ encComps rec fs vs)
  | (_, _, pr) :: fs, none :: vs => Enc.guard pr.isOpt (encComps rec fs vs)
  | _, _ => Enc.fail

/-- Decoder of `encComps`, given the preamble bits. -/
def decComps (rec : Ty → Dec Val) : Comps → Bits → Dec (List (Option Val))
  | [], _ => pure []
  | (_, t, pr) :: fs, bs =>
    if pr.isOpt then
      match bs with
      | true :: bs => do
        let v ← rec t
        let vs ← decComps rec fs bs
        pure (some v :: vs)
      | false :: bs => do
        let vs ← decComps rec fs bs
        pure (none :: vs)
      | [] => Dec.fail
    else do
      let v ← rec t
      let vs ← decComps rec fs bs
      pure (some v :: vs)

/-- Preamble and root components (X.691 clauses 19.2 to 19.4). -/
def encRoot (rec : Ty → Val → Enc) (fs : Comps) (vs : List (Option Val)) : Enc :=
  let pre := preamble fs vs
  Enc.guard (pre.length == numOpt fs && pre.length < k64) (Enc.emit pre ++ encComps rec fs vs)

/-- Decoder of `encRoot`. -/
def decRoot (rec : Ty → Dec Val) (fs : Comps) : Dec (List (Option Val)) := do
  let pre ← Dec.bits (numOpt fs)
  decComps rec fs pre

/-- One present extension addition at index `i` (X.691 clause 19.9). -/
def encAdd (al : Bool) (g : Nat) (rec : Ty → Val → Enc) (adds : List ExtAdd) (i : Nat)
    (v : Val) : Enc :=
  match adds[i]?, v with
  | some (.single _ t _), v => encOpen al g (rec t v)
  | some (.group comps), .seq vs [] =>
    Enc.guard (vs.any Option.isSome) (encOpen al g (encRoot rec comps vs))
  | none, .open os => encOctetsU al g os
  | _, _ => Enc.fail

/-- Decoder of `encAdd`. -/
def decAdd (al : Bool) (g : Nat) (rec : Ty → Dec Val) (adds : List ExtAdd) (i : Nat) :
    Dec Val :=
  match adds[i]? with
  | some (.single _ t _) => decOpen al g (rec t)
  | some (.group comps) => decOpen al g (do
      let vs ← decRoot rec comps
      pure (Val.seq vs []))
  | none => do
    let os ← decOctetsU al g
    pure (Val.open os)

/-- The present extension additions, from index `i`. -/
def encAdds (al : Bool) (g : Nat) (rec : Ty → Val → Enc) (adds : List ExtAdd) :
    Nat → List (Option Val) → Enc
  | _, [] => Enc.emit []
  | i, some v :: vs => encAdd al g rec adds i v ++ encAdds al g rec adds (i + 1) vs
  | i, none :: vs => encAdds al g rec adds (i + 1) vs

/-- Decoder of `encAdds`, given the extension bitmap. -/
def decAdds (al : Bool) (g : Nat) (rec : Ty → Dec Val) (adds : List ExtAdd) :
    Nat → Bits → Dec (List (Option Val))
  | _, [] => pure []
  | i, true :: bs => do
    let v ← decAdd al g rec adds i
    let vs ← decAdds al g rec adds (i + 1) bs
    pure (some v :: vs)
  | i, false :: bs => do
    let vs ← decAdds al g rec adds (i + 1) bs
    pure (none :: vs)

/-- SEQUENCE (X.691 clause 19). -/
def encSeq (al : Bool) (g : Nat) (rec : Ty → Val → Enc) (fs : Comps)
    (ext : Option (List ExtAdd)) (root extv : List (Option Val)) : Enc :=
  match ext with
  | none => Enc.guard extv.isEmpty (encRoot rec fs root)
  | some adds =>
    let eb := extv.any Option.isSome
    -- 19.7: the bitmap has one bit per extension addition of the type; values
    -- received from a newer version may carry more (kept as open types).
    Enc.guard ((eb && adds.length ≤ extv.length) || extv.isEmpty)
      (Enc.bit eb ++ (encRoot rec fs root ++
        (match eb with
         | false => Enc.emit []
         | true => encNSLen al g Enc.emit (extv.map Option.isSome) ++
             encAdds al g rec adds 0 extv)))

/-- Decoder of `encSeq`. -/
def decSeq (al : Bool) (g : Nat) (rec : Ty → Dec Val) (fs : Comps)
    (ext : Option (List ExtAdd)) : Dec Val :=
  match ext with
  | none => do
    let root ← decRoot rec fs
    pure (Val.seq root [])
  | some adds => do
    let eb ← Dec.bit
    let root ← decRoot rec fs
    match eb with
    | false => pure (Val.seq root [])
    | true => do
      let bm ← decNSLen al g Dec.bits
      let extv ← decAdds al g rec adds 0 bm
      pure (Val.seq root extv)

/-! ## CHOICE (X.691 clause 23) -/

/-- The chosen alternative (X.691 clauses 23.6 to 23.8). -/
def encChoice (al : Bool) (g : Nat) (rec : Ty → Val → Enc) (root : List (String × Ty))
    (ext : Option (List (String × Ty))) (idx : Nat) (v : Val) : Enc :=
  let r := root.length
  encIndex al g r ext.isSome idx ++
    (if idx < r then
      (match root[idx]? with
       | some (_, t) => rec t v
       | none => Enc.fail)
     else
      (match (ext.getD [])[idx - r]?, v with
       | some (_, t), v => encOpen al g (rec t v)
       | none, .open os => encOctetsU al g os
       | _, _ => Enc.fail))

/-- Decoder of `encChoice`. -/
def decChoice (al : Bool) (g : Nat) (rec : Ty → Dec Val) (root : List (String × Ty))
    (ext : Option (List (String × Ty))) : Dec Val := do
  let r := root.length
  let idx ← decIndex al g r ext.isSome
  if idx < r then
    match root[idx]? with
    | some (_, t) => do
      let v ← rec t
      pure (Val.choice idx v)
    | none => Dec.fail
  else
    match (ext.getD [])[idx - r]? with
    | some (_, t) => do
      let v ← decOpen al g (rec t)
      pure (Val.choice idx v)
    | none => do
      let os ← decOctetsU al g
      pure (Val.choice idx (Val.open os))

/-! ## The codec -/

/-- One level of the encoder; `rec` encodes the components. -/
def encodeStep (env : Env) (al : Bool) (g : Nat) (rec : Ty → Val → Enc) : Ty → Val → Enc
  | .boolean, .bool b => Enc.bit b                                           -- 12
  | .null, .null => Enc.emit []                                              -- 18
  | .integer c, .int i => encInt al g c i                                    -- 13
  | .enumerated r e, .enum i => encIndex al g r.length e.isSome i            -- 14
  | .bitString sz, .bits bs =>                                               -- 16
    encSized al g sz (match sz.ub with | some u => decide (u > 16) | none => true) true
      Enc.emit bs
  | .octetString sz, .octets os =>                                           -- 17
    encSized al g sz (match sz.ub with | some u => decide (u > 2) | none => true) true
      Enc.octets os
  | .charString _ a sz, .chars cs =>                                         -- 30.5
    encSized al g sz (charAlign al a sz).1 (charAlign al a sz).2
      (Enc.list (encChar al a)) cs
  | .utf8String, .octets os => encOctetsU al g os                            -- 30.6
  | .sequence fs ext, .seq root extv => encSeq al g rec fs ext root extv     -- 19, 21
  | .sequenceOf t sz, .seqOf vs => encSized al g sz false false (Enc.list (rec t)) vs  -- 20, 22
  | .choice root ext, .choice idx v => encChoice al g rec root ext idx v     -- 23
  | .openType, .open os => encOctetsU al g os                                -- 11.2
  | .ref i, v =>
    match env.get? i with
    | some t => rec t v
    | none => Enc.fail
  | _, _ => Enc.fail

/-- One level of the decoder; `rec` decodes the components. -/
def decodeStep (env : Env) (al : Bool) (g : Nat) (rec : Ty → Dec Val) : Ty → Dec Val
  | .boolean => do
    let b ← Dec.bit
    pure (Val.bool b)
  | .null => pure Val.null
  | .integer c => do
    let i ← decInt al g c
    pure (Val.int i)
  | .enumerated r e => do
    let i ← decIndex al g r.length e.isSome
    pure (Val.enum i)
  | .bitString sz => do
    let bs ← decSized al g sz (match sz.ub with | some u => decide (u > 16) | none => true) true
      Dec.bits
    pure (Val.bits bs)
  | .octetString sz => do
    let os ← decSized al g sz (match sz.ub with | some u => decide (u > 2) | none => true) true
      Dec.octets
    pure (Val.octets os)
  | .charString _ a sz => do
    let cs ← decSized al g sz (charAlign al a sz).1 (charAlign al a sz).2
      (Dec.list (decChar al a))
    pure (Val.chars cs)
  | .utf8String => do
    let os ← decOctetsU al g
    pure (Val.octets os)
  | .sequence fs ext => decSeq al g rec fs ext
  | .sequenceOf t sz => do
    let vs ← decSized al g sz false false (Dec.list (rec t))
    pure (Val.seqOf vs)
  | .choice root ext => decChoice al g rec root ext
  | .openType => do
    let os ← decOctetsU al g
    pure (Val.open os)
  | .ref i =>
    match env.get? i with
    | some t => rec t
    | none => Dec.fail

/-- The PER encoder: the field-list of `v` as a value of `t`, starting at bit
position `p` of the outermost encoding. -/
def encode (env : Env) (al : Bool) : Nat → Ty → Val → Enc
  | 0, _, _ => Enc.fail
  | f + 1, t, v => encodeStep env al (f + 1) (encode env al f) t v

/-- The PER decoder. -/
def decode (env : Env) (al : Bool) : Nat → Ty → Dec Val
  | 0, _ => Dec.fail
  | f + 1, t => decodeStep env al (f + 1) (decode env al f) t

/-- Complete encoding of a value of an outermost type (X.691 clause 11.1), as
octets. -/
def encodeBytes (env : Env) (al : Bool) (fuel : Nat) (t : Ty) (v : Val) : Option (List UInt8) :=
  match encode env al fuel t v 0 with
  | none => none
  | some bs =>
    let cb := bs ++ padZeros bs
    let os := bitsToOctets cb
    if octetsToBits os == cb then some os else none

/-- Decoding of a complete encoding: the trailing padding must be zero. -/
def decodeBytes (env : Env) (al : Bool) (fuel : Nat) (t : Ty) (os : List UInt8) : Option Val :=
  match (decode env al fuel t).run 0 (octetsToBits os) with
  | some (v, _, rest) => if rest.all (· == false) then some v else none
  | none => none

/-- Default fuel, ample for 3GPP messages. -/
def defaultFuel : Nat := 256

/-- UNALIGNED PER (RRC). -/
def uperEncode (env : Env) (t : Ty) (v : Val) : Option (List UInt8) :=
  encodeBytes env false defaultFuel t v

/-- UNALIGNED PER decoding. -/
def uperDecode (env : Env) (t : Ty) (os : List UInt8) : Option Val :=
  decodeBytes env false defaultFuel t os

/-- ALIGNED PER (NGAP, F1AP, E1AP, XnAP). -/
def aperEncode (env : Env) (t : Ty) (v : Val) : Option (List UInt8) :=
  encodeBytes env true defaultFuel t v

/-- ALIGNED PER decoding. -/
def aperDecode (env : Env) (t : Ty) (os : List UInt8) : Option Val :=
  decodeBytes env true defaultFuel t os

end FiveGLean.ASN1.PER
