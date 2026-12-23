/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Elements
import FiveGLean.TS23040.Lzss

/-!
# TS 23.040: Enhanced Messaging Service elements (clauses 9.2.3.24.10 and 10.3)

Text formatting, sounds, pictures and animations, variable pictures, the user prompt
indicator, extended objects and their reuse, compression control, object distribution,
reply address and the data format request.
-/

namespace FiveGLean.TS23040.Ems

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec FiveGLean.TS23040

/-! ## Text formatting (clause 9.2.3.24.10.1.1) -/

/-- Octet 3 of the text formatting element. -/
structure Style where
  alignment : Fin 4
  fontSize : Fin 4
  bold : Bool
  italic : Bool
  underline : Bool
  strikethrough : Bool
  deriving DecidableEq, Repr

namespace Style

def toOctet (s : Style) : UInt8 :=
  UInt8.ofNat (s.alignment.val + 4 * s.fontSize.val + 16 * s.bold.toNat
    + 32 * s.italic.toNat + 64 * s.underline.toNat + 128 * s.strikethrough.toNat)

def ofOctet (o : UInt8) : Style :=
  let v := o.toNat
  ⟨⟨v % 4, Nat.mod_lt _ (by decide)⟩, ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩, v / 16 % 2 == 1,
    v / 32 % 2 == 1, v / 64 % 2 == 1, 128 ≤ v⟩

theorem ofOctet_toOctet (s : Style) : ofOctet s.toOctet = s := by
  obtain ⟨a, f, b, i, u, t⟩ := s
  revert a f b i u t
  decide

/-- Formatted text on the same line as other text takes the alignment of the previous
formatted object. -/
@[req "REQ-23040-9.2.3.24.10.1.1-009"]
def inheritAlignment (previous : Fin 4) (sameLine : Bool) (s : Style) : Style :=
  if sameLine then { s with alignment := previous } else s

end Style

structure TextFormat where
  /-- Character position from the start of the segment data. -/
  start : UInt8
  /-- Number of formatted characters; 0 sets the default format. -/
  length : UInt8
  mode : UInt8
  /-- Text colour octet, which may be omitted. -/
  colour : Option UInt8
  deriving DecidableEq, Repr

namespace TextFormat

/-- Start position, length, mode and the optional colour octet. -/
@[req "REQ-23040-9.2.3.24.10.1.1-001" "REQ-23040-9.2.3.24.10.1.1-002"
  "REQ-23040-9.2.3.24.10.1.1-003" "REQ-23040-9.2.3.24.10.1.1-004"]
def toIE (f : TextFormat) : IE := ⟨0x0A, [f.start, f.length, f.mode] ++ f.colour.toList⟩

/-- The colour octet may be omitted by the length of the element. -/
@[req "REQ-23040-9.2.3.24.10.1.1-011"]
def ofIE (i : IE) : Option TextFormat :=
  match i.iei.toNat, i.data with
  | 0x0A, [s, l, m] => some ⟨s, l, m, none⟩
  | 0x0A, [s, l, m, c] => some ⟨s, l, m, some c⟩
  | _, _ => none

theorem ofIE_toIE (f : TextFormat) : ofIE f.toIE = some f := by
  obtain ⟨s, l, m, c⟩ := f
  cases c <;> rfl

/-- Whether the element formats character `i` as a range. -/
def covers (f : TextFormat) (i : Nat) : Bool :=
  f.length != 0 && f.start.toNat ≤ i && i < f.start.toNat + f.length.toNat

end TextFormat

/-- The default mode in force at character `i`: a zero length element sets the default
for all the following text, later ones redefining it. -/
@[req "REQ-23040-9.2.3.24.10.1.1-005" "REQ-23040-9.2.3.24.10.1.1-007"]
def defaultModeAt (initial : UInt8) (l : List TextFormat) (i : Nat) : UInt8 :=
  l.foldl (fun m f => if f.length == 0 && f.start.toNat ≤ i then f.mode else m) initial

/-- The mode of character `i`: the elements are applied in their sequential order over
the default, so that a later one resolves an overlap. -/
@[req "REQ-23040-9.2.3.24.10.1.1-006" "REQ-23040-9.2.3.24.10.1.1-008"]
def modeAt (initial : UInt8) (l : List TextFormat) (i : Nat) : UInt8 :=
  l.foldl (fun m f => if f.covers i then f.mode else m) (defaultModeAt initial l i)

theorem modeAt_append_covering {initial : UInt8} {l : List TextFormat} {f : TextFormat}
    {i : Nat} (h : f.covers i = true) : modeAt initial (l ++ [f]) i = f.mode := by
  simp [modeAt, List.foldl_append, h]

theorem modeAt_uncovered {initial : UInt8} {l : List TextFormat} {i : Nat}
    (h : ∀ f ∈ l, f.covers i = false) : modeAt initial l i = defaultModeAt initial l i := by
  unfold modeAt
  generalize defaultModeAt initial l i = d
  induction l generalizing d with
  | nil => rfl
  | cons f l ih =>
    simp only [List.foldl_cons, h f (List.mem_cons_self ..), Bool.false_eq_true, ite_false]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) d

/-- A formatting that does not fit in one segment is repeated in each segment in which it
applies, with positions within that segment. -/
@[req "REQ-23040-9.2.3.24.10.2.3-002" "REQ-23040-9.2.3.24.10.2.3-003"]
def splitFormat (start length : Nat) (segmentLengths : List Nat) :
    List (Option (Nat × Nat)) :=
  (segmentLengths.foldl
    (fun (acc : Nat × List (Option (Nat × Nat))) n =>
      let lo := max start acc.1
      let hi := min (start + length) (acc.1 + n)
      (acc.1 + n, acc.2 ++ [if lo < hi then some (lo - acc.1, hi - lo) else none]))
    (0, [])).2

/-! ## Sounds, animations and pictures (clauses 9.2.3.24.10.1.2 to 9.2.3.24.10.1.8) -/

/-- The elements that place an object after a character of the segment. -/
inductive MediaKind where
  | predefinedSound
  | userSound
  | predefinedAnimation
  | largeAnimation
  | smallAnimation
  | largePicture
  | smallPicture
  deriving DecidableEq, Repr

namespace MediaKind

def iei : MediaKind → UInt8
  | .predefinedSound => 0x0B
  | .userSound => 0x0C
  | .predefinedAnimation => 0x0D
  | .largeAnimation => 0x0E
  | .smallAnimation => 0x0F
  | .largePicture => 0x10
  | .smallPicture => 0x11

def ofIei (n : UInt8) : Option MediaKind :=
  match n.toNat with
  | 0x0B => some .predefinedSound
  | 0x0C => some .userSound
  | 0x0D => some .predefinedAnimation
  | 0x0E => some .largeAnimation
  | 0x0F => some .smallAnimation
  | 0x10 => some .largePicture
  | 0x11 => some .smallPicture
  | _ => none

theorem ofIei_iei (k : MediaKind) : ofIei k.iei = some k := by cases k <;> rfl

/-- The size of the data after the position: a number for predefined objects, at most 128
octets for an iMelody sound, four 16 by 16 or 8 by 8 pictures for animations, 32 by 32
and 16 by 16 pictures. -/
@[req "REQ-23040-9.2.3.24.10.1.3-003" "REQ-23040-9.2.3.24.10.1.6-003"
  "REQ-23040-9.2.3.24.10.1.7-005" "REQ-23040-9.2.3.24.10.1.8-003"]
def sizeOk : MediaKind → Nat → Bool
  | .predefinedSound, n => n == 1
  | .userSound, n => n ≤ 128
  | .predefinedAnimation, n => n == 1
  | .largeAnimation, n => n == 128
  | .smallAnimation, n => n == 32
  | .largePicture, n => n == 128
  | .smallPicture, n => n == 32

end MediaKind

structure Media where
  kind : MediaKind
  /-- Number of characters of the segment after which the object is played or shown. -/
  position : UInt8
  data : Bytes
  deriving DecidableEq, Repr

namespace Media

def wf (m : Media) : Prop := m.kind.sizeOk m.data.length = true

/-- Octet 1 the position, then the object. -/
@[req "REQ-23040-9.2.3.24.10.1.2-001" "REQ-23040-9.2.3.24.10.1.2-002"
  "REQ-23040-9.2.3.24.10.1.2-003" "REQ-23040-9.2.3.24.10.1.2-005"]
def toIE (m : Media) : IE := ⟨m.kind.iei, m.position :: m.data⟩

/-- Sounds, animations and pictures share the layout: the position in the first octet, then
the protocol data unit. -/
@[req "REQ-23040-9.2.3.24.10.1.3-001" "REQ-23040-9.2.3.24.10.1.3-002"
  "REQ-23040-9.2.3.24.10.1.5-001" "REQ-23040-9.2.3.24.10.1.5-002"]
theorem toIE_data (m : Media) : m.toIE.data = m.position :: m.data := rfl

/-- The data after the position of a large or small animation has the size of its pictures;
the same holds for the other kinds. -/
@[req "REQ-23040-9.2.3.24.10.1.5-003" "REQ-23040-9.2.3.24.10.1.6-001"
  "REQ-23040-9.2.3.24.10.1.6-002" "REQ-23040-9.2.3.24.10.1.8-002"]
theorem sizeOk_of_ofIE {i : IE} {m : Media} (h : (MediaKind.ofIei i.iei).bind (fun k =>
    match i.data with
    | p :: d => if k.sizeOk d.length then some (⟨k, p, d⟩ : Media) else none
    | [] => none) = some m) : m.kind.sizeOk m.data.length = true := by
  cases hk : MediaKind.ofIei i.iei with
  | none => simp [hk] at h
  | some k =>
    cases hd : i.data with
    | nil => simp [hk, hd] at h
    | cons p d =>
      simp only [hk, hd, Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨hs, rfl⟩ := h
      exact hs

/-- Each element identifies one object of the segment. -/
@[req "REQ-23040-9.2.3.24.10.1-001" "REQ-23040-9.2.3.24.10.1.4-001"
  "REQ-23040-9.2.3.24.10.1.7-001" "REQ-23040-9.2.3.24.10.1.8-001"]
def ofIE (i : IE) : Option Media :=
  match MediaKind.ofIei i.iei, i.data with
  | some k, p :: d => if k.sizeOk d.length then some ⟨k, p, d⟩ else none
  | _, _ => none

theorem ofIE_toIE {m : Media} (h : m.wf) : ofIE m.toIE = some m := by
  obtain ⟨k, p, d⟩ := m
  unfold wf at h
  simp only at h
  simp [ofIE, toIE, MediaKind.ofIei_iei, h]

/-- A position cannot point beyond the characters of its own segment. -/
@[req "REQ-23040-9.2.3.24.10.1.2-004" "REQ-23040-9.2.3.24.10.1.4-004"
  "REQ-23040-9.2.3.24.10.1.7-004" "REQ-23040-9.2.3.24.10.2.3-001"]
def positionOk (segmentCharacters : Nat) (m : Media) : Bool :=
  m.position.toNat ≤ segmentCharacters

/-- The object is inserted after the given number of characters. -/
@[req "REQ-23040-9.2.3.24.10.1.4-002" "REQ-23040-9.2.3.24.10.1.4-003"
  "REQ-23040-9.2.3.24.10.1.7-002" "REQ-23040-9.2.3.24.10.1.7-003"]
def splitText {α : Type} (text : List α) (m : Media) : List α × List α :=
  (text.take m.position.toNat, text.drop m.position.toNat)

end Media

/-- The objects of a segment, in order: an element type may occur several times. -/
@[req "REQ-23040-9.2.3.24.10.1-002" "REQ-23040-9.2.3.24.10.2.2-001"]
def mediaOf (ies : List IE) : List Media := ies.filterMap Media.ofIE

theorem mediaOf_toIE {l : List Media} (h : ∀ m ∈ l, m.wf) :
    mediaOf (l.map Media.toIE) = l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold mediaOf at ih ⊢
    rw [List.map_cons, List.filterMap_cons, Media.ofIE_toIE (h m (List.mem_cons_self ..))]
    simp only [ih]

/-! ## Variable picture (clause 9.2.3.24.10.1.9) -/

structure VariablePicture where
  position : UInt8
  /-- Horizontal dimension in units of 8 pixels. -/
  widthOctets : UInt8
  /-- Vertical number of pixels. -/
  height : UInt8
  data : Bytes
  deriving DecidableEq, Repr

namespace VariablePicture

@[req "REQ-23040-9.2.3.24.10.1.9-003" "REQ-23040-9.2.3.24.10.1.9-004"]
def width (p : VariablePicture) : Nat := 8 * p.widthOctets.toNat

def wf (p : VariablePicture) : Prop := p.data.length = p.widthOctets.toNat * p.height.toNat

@[req "REQ-23040-9.2.3.24.10.1.9-001" "REQ-23040-9.2.3.24.10.1.9-002"]
def toIE (p : VariablePicture) : IE :=
  ⟨0x12, p.position :: p.widthOctets :: p.height :: p.data⟩

/-- A picture whose calculated size does not fit in the element is discarded. -/
@[req "REQ-23040-9.2.3.24.10.1.9-006"]
def ofIE (i : IE) : Option VariablePicture :=
  match i.iei.toNat, i.data with
  | 0x12, p :: w :: h :: d =>
    if d.length = w.toNat * h.toNat then some ⟨p, w, h, d⟩ else none
  | _, _ => none

theorem ofIE_toIE {p : VariablePicture} (h : p.wf) : ofIE p.toIE = some p := by
  obtain ⟨pos, w, ht, d⟩ := p
  unfold wf at h
  simp only at h
  simp [ofIE, toIE, h]

/-- The lines of the picture, from top to bottom. -/
@[req "REQ-23040-9.2.3.24.10.1.9-005"]
def lines (p : VariablePicture) : List Bytes :=
  (List.range p.height.toNat).map fun y =>
    (p.data.drop (y * p.widthOctets.toNat)).take p.widthOctets.toNat

end VariablePicture

/-! ## User prompt indicator (clause 9.2.3.24.10.1.10) -/

/-- Whether an element carries an object. -/
def isObjectIE (i : IE) : Bool := (0x0B ≤ i.iei && i.iei ≤ 0x12) || i.iei == 0x14

/-- Octet 1: the number of corresponding objects. -/
@[req "REQ-23040-9.2.3.24.10.1.10-007" "REQ-23040-9.2.3.24.10.1.10-008"]
def userPromptIE (count : UInt8) : IE := ⟨0x13, [count]⟩

/-- The objects prompted for: they immediately follow the indicator, which is discarded
when they do not. -/
@[req "REQ-23040-9.2.3.24.10.1.10-005" "REQ-23040-9.2.3.24.10.1.10-006"
  "REQ-23040-9.2.3.24.10.1.10-009"]
def prompted (count : Nat) (following : List IE) : Option (List IE) :=
  let objects := following.take count
  if count ≠ 0 ∧ objects.length = count ∧ objects.all isObjectIE then some objects else none

/-- After the user has accepted or discarded the objects, the message may be dropped. -/
@[req "REQ-23040-9.2.3.24.10.1.10-003" "REQ-23040-9.2.3.24.10.1.10-004"]
def answerPrompt (objects : List IE) (accept : Bool) : List IE × Bool :=
  (if accept then objects else [], true)

/-- Pictures (small, large, variable) or sounds, all of one kind, are stitched. -/
@[req "REQ-23040-9.2.3.24.10.1.10-010"]
def stitchable (objects : List IE) : Bool :=
  objects.all (fun i => i.iei == 0x10 || i.iei == 0x11 || i.iei == 0x12)
    || objects.all (fun i => i.iei == 0x0C)

/-- Sounds are stitched by concatenating their data into one melody. -/
@[req "REQ-23040-9.2.3.24.10.1.10-011"]
def stitchSounds (sounds : List Bytes) : Bytes := sounds.flatten

/-- A bitmap as its lines of pixels. -/
abbrev Bitmap := List (List Bool)

/-- Two pictures joined along their vertical edges. -/
def joinTwo (a b : Bitmap) : Bitmap := a.zipWith (· ++ ·) b

/-- Pictures are joined into one wide picture. -/
@[req "REQ-23040-9.2.3.24.10.1.10-012"]
def joinImages : List Bitmap → Bitmap
  | [] => []
  | [a] => a
  | a :: l => joinTwo a (joinImages l)

/-- The width of the joined picture is the sum of the widths. -/
theorem width_joinTwo {a b : Bitmap} {w1 w2 : Nat} (ha : ∀ r ∈ a, r.length = w1)
    (hb : ∀ r ∈ b, r.length = w2) : ∀ r ∈ joinTwo a b, r.length = w1 + w2 := by
  induction a generalizing b with
  | nil => simp [joinTwo]
  | cons x a ih =>
    cases b with
    | nil => simp [joinTwo]
    | cons y b =>
      intro r hr
      simp only [joinTwo, List.zipWith_cons_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [List.length_append, ha x (List.mem_cons_self ..), hb y (List.mem_cons_self ..)]
      · exact ih (fun r h => ha r (List.mem_cons_of_mem _ h))
          (fun r h => hb r (List.mem_cons_of_mem _ h)) r hr

/-! ## Reply address and data format request (clauses 9.2.3.24.10.1.17 and .18) -/

/-- The element holds an address field. -/
def replyIE (a : Address) : IE := ⟨0x22, a.encode⟩

def replyOfIE (i : IE) : Option Address :=
  if i.iei == 0x22 then (Decoder.runAll Address.decode i.data).toOption else none

theorem replyOfIE_replyIE {a : Address} (h : a.wf) : replyOfIE (replyIE a) = some a := by
  have := Address.decode_encode h []
  rw [List.append_nil] at this
  simp [replyOfIE, replyIE, Decoder.runAll, this, Except.toOption]

/-- Replies go by default to the address of the element rather than to TP-OA; it is
read in the first segment only. -/
@[req "REQ-23040-9.2.3.24.10.1.17-001" "REQ-23040-9.2.3.24.10.1.17-002"]
def replyAddress (originator : Address) (segments : List (List IE)) : Address :=
  ((segments.headD []).findSome? replyOfIE).getD originator

/-- The data request command has no data. -/
def dataRequestIE : IE := ⟨0x1A, []⟩

/-- A mobile supporting the request answers with a delivery report that contains a Data
Format Delivery Request (extended object type `0xFF`); the request itself may be
discarded. -/
@[req "REQ-23040-9.2.3.24.10.1.18-001" "REQ-23040-9.2.3.24.10.1.18-002"]
def formatRequestReply (supports : Bool) (ies : List IE) : Option UInt8 :=
  if supports && ies.any (fun i => i.iei == 0x1A) then some 0xFF else none

/-! ## Object distribution indicator (clause 9.2.3.24.10.1.16) -/

structure Distribution where
  /-- Number of following elements it applies to; 0 for all of them. -/
  count : UInt8
  /-- Bit 0 of the attributes: the objects shall not be forwarded by SMS. -/
  noForward : Bool
  deriving DecidableEq, Repr

namespace Distribution

@[req "REQ-23040-9.2.3.24.10.1.16-004" "REQ-23040-9.2.3.24.10.1.16-008"]
def toIE (d : Distribution) : IE := ⟨0x17, [d.count, UInt8.ofNat d.noForward.toNat]⟩

/-- The reserved bits of the attributes are ignored. -/
def ofIE (i : IE) : Option Distribution :=
  match i.iei.toNat, i.data with
  | 0x17, [c, a] => some ⟨c, a.toNat % 2 == 1⟩
  | _, _ => none

theorem ofIE_toIE (d : Distribution) : ofIE d.toIE = some d := by
  obtain ⟨c, f⟩ := d
  cases f <;> rfl

end Distribution

/-- Marks each following element as forwardable or not. The state is `none` with no
indicator in force, else the remaining count (0 for unlimited) and the attribute. -/
@[req "REQ-23040-9.2.3.24.10.1.16-005" "REQ-23040-9.2.3.24.10.1.16-007"
  "REQ-23040-9.2.3.24.10.1.16-009"]
def distribute : Option (Nat × Bool) → List IE → List (IE × Bool)
  | _, [] => []
  | st, i :: l =>
    match Distribution.ofIE i with
    | some d => distribute (some (d.count.toNat, d.noForward)) l
    | none =>
      match st with
      | none => (i, true) :: distribute none l
      | some (0, nf) => (i, !nf) :: distribute st l
      | some (n + 1, nf) => (i, !nf) :: distribute (if n = 0 then none else some (n, nf)) l

/-- Without an indicator every object may be distributed. -/
@[req "REQ-23040-9.2.3.24.10.1.16-001"]
theorem distribute_free {l : List IE} (h : ∀ i ∈ l, Distribution.ofIE i = none) :
    distribute none l = l.map fun i => (i, true) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [distribute, h i (List.mem_cons_self ..), List.map_cons]
    rw [ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- Modifying objects keeps their distribution attributes. -/
@[req "REQ-23040-9.2.3.24.10.1.16-002"]
def modify (f : IE → IE) (l : List (IE × Bool)) : List (IE × Bool) :=
  l.map fun p => (f p.1, p.2)

theorem modify_attributes (f : IE → IE) (l : List (IE × Bool)) :
    (modify f l).map (·.2) = l.map (·.2) := by
  simp [modify]

/-- The indicator precedes the object elements and the elements controlling them, and
counts all of them. -/
@[req "REQ-23040-9.2.3.24.10.1.16-003" "REQ-23040-9.2.3.24.10.1.16-006"]
def restrict (noForward : Bool) (elements : List IE) : List IE :=
  Distribution.toIE ⟨UInt8.ofNat elements.length, noForward⟩ :: elements

theorem distribute_counted {nf : Bool} {l : List IE}
    (h : ∀ i ∈ l, Distribution.ofIE i = none) (hl : l ≠ []) :
    distribute (some (l.length, nf)) l = l.map fun i => (i, !nf) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    simp only [List.length_cons, List.map_cons, distribute, h i (List.mem_cons_self ..)]
    cases l with
    | nil => rfl
    | cons j l =>
      rw [ite_eq_right (by simp), ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) (by simp)]

/-- What a sender restricts is exactly what a receiver restricts. -/
theorem distribute_restrict {nf : Bool} {l : List IE}
    (h : ∀ i ∈ l, Distribution.ofIE i = none) (hl : l ≠ []) (hn : l.length ≤ 255) :
    distribute none (restrict nf l) = l.map fun i => (i, !nf) := by
  have hc : (UInt8.ofNat l.length).toNat = l.length := by rw [UInt8.toNat_ofNat']; omega
  simp only [restrict, distribute, Distribution.ofIE_toIE, hc]
  exact distribute_counted h hl

/-! ## Extended objects (clauses 9.2.3.24.10.1.13 and .14) -/

structure ExtendedObject where
  /-- Reference number, distinct for the objects of one message. -/
  ref : UInt8
  /-- Control data bit 0: not to be forwarded by SMS. -/
  noForward : Bool
  /-- Control data bit 1: handled as a user prompt. -/
  userPrompt : Bool
  format : UInt8
  /-- Absolute character position in the whole message, numbered from 1. -/
  position : Nat
  data : Bytes
  deriving DecidableEq, Repr

namespace ExtendedObject

/-- Object distribution and user prompt bits; reserved bits are sent as 0. -/
@[req "REQ-23040-9.2.3.24.10.1.13-010" "REQ-23040-9.2.3.24.10.1.13-011"
  "REQ-23040-9.2.3.24.10.1.13-012" "REQ-23040-9.2.3.24.10.1.13-014"]
def controlOctet (noForward userPrompt : Bool) : UInt8 :=
  UInt8.ofNat (noForward.toNat + 2 * userPrompt.toNat)

/-- The formats of the table: annex E formats 0 to `0x0C` and the data format delivery
request. A receiver ignores a reserved value. -/
@[req "REQ-23040-9.2.3.24.10.1.13-015"]
def knownFormat (t : UInt8) : Bool := t ≤ 0x0C || t == 0xFF

def wf (o : ExtendedObject) : Prop :=
  o.data.length < 65536 ∧ o.position < 65536 ∧ knownFormat o.format = true

/-- Octets 1 to 7: reference number, length, control data, format and position. -/
def header (o : ExtendedObject) : Bytes :=
  [o.ref, UInt8.ofNat (o.data.length / 256), UInt8.ofNat (o.data.length % 256),
    controlOctet o.noForward o.userPrompt, o.format,
    UInt8.ofNat (o.position / 256), UInt8.ofNat (o.position % 256)]

/-- The elements of an object cut into chunks, possibly in several segments: the first
holds the whole header, the following ones only data. -/
@[req "REQ-23040-9.2.3.24.10.1.13-001" "REQ-23040-9.2.3.24.10.1.13-002"
  "REQ-23040-9.2.3.24.10.1.13-008" "REQ-23040-9.2.3.24.10.1.13-016"]
def toIEs (o : ExtendedObject) (first : Bytes) (rest : List Bytes) : List IE :=
  ⟨0x14, o.header ++ first⟩ :: rest.map fun c => ⟨0x14, c⟩

/-- Reassembly from the elements of one object taken in segment sequence order; `none`
while data is missing or for a reserved format. -/
@[req "REQ-23040-9.2.3.24.10.1.13-005" "REQ-23040-9.2.3.24.10.1.13-013"]
def assemble : List IE → Option ExtendedObject
  | [] => none
  | i :: l =>
    match i.data with
    | r :: lh :: ll :: c :: t :: ph :: pl :: d =>
      let length := 256 * lh.toNat + ll.toNat
      let body := d ++ l.flatMap (·.data)
      if length ≤ body.length ∧ knownFormat t then
        some ⟨r, c.toNat % 2 == 1, c.toNat / 2 % 2 == 1, t, 256 * ph.toNat + pl.toNat,
          body.take length⟩
      else none
    | _ => none

/-- **Extended object round trip**, however the data are cut over the segments. -/
theorem assemble_toIEs {o : ExtendedObject} (h : o.wf) (first : Bytes) (rest : List Bytes)
    (hd : first ++ rest.flatten = o.data) : assemble (o.toIEs first rest) = some o := by
  obtain ⟨r, nf, up, t, p, d⟩ := o
  obtain ⟨hl, hp, ht⟩ := h
  simp only at hl hp ht hd
  have b : ∀ n, n < 65536 → (UInt8.ofNat (n / 256)).toNat = n / 256
      ∧ (UInt8.ofNat (n % 256)).toNat = n % 256 := by
    intro n hn
    constructor <;> rw [UInt8.toNat_ofNat'] <;> omega
  have hdata : (rest.map fun c => (⟨0x14, c⟩ : IE)).flatMap (·.data) = rest.flatten := by
    rw [List.flatMap_map, List.flatMap_id']
  have e : 256 * (d.length / 256) + d.length % 256 = d.length := by omega
  have ep : 256 * (p / 256) + p % 256 = p := by omega
  have c1 : ((controlOctet nf up).toNat % 2 == 1) = nf := by cases nf <;> cases up <;> rfl
  have c2 : ((controlOctet nf up).toNat / 2 % 2 == 1) = up := by cases nf <;> cases up <;> rfl
  simp only [toIEs, header, assemble, List.cons_append, List.nil_append, hdata, hd,
    (b _ hl).1, (b _ hl).2, (b _ hp).1, (b _ hp).2, e, ep]
  rw [ite_eq_left ⟨Nat.le_refl _, ht⟩, List.take_length, c1, c2]

/-- The reference numbers of the objects of one message are distinct. -/
@[req "REQ-23040-9.2.3.24.10.1.13-009"]
def distinctRefs (objects : List ExtendedObject) : Bool :=
  decide ((objects.map (·.ref)).Nodup)

/-- A message with an extended object uses the 16 bit concatenation reference. -/
@[req "REQ-23040-9.2.3.24.10.1.13-004"]
def concatWide (ies : List IE) : Bool := ies.any fun i => i.iei == 0x14

/-- Objects at one character position are played together or in order. -/
@[req "REQ-23040-9.2.3.24.10.1.13-017"]
def atPosition (n : Nat) (objects : List ExtendedObject) : List ExtendedObject :=
  objects.filter fun o => o.position == n

/-- An implementation receives at least this many segments of uncompressed extended
objects. -/
@[req "REQ-23040-9.2.3.24.10.1.13-007"]
def minSegments : Nat := 8

end ExtendedObject

/-- The reused extended object element: reference number and position. -/
@[req "REQ-23040-9.2.3.24.10.1.14-001"]
def reuseIE (ref : UInt8) (position : Nat) : IE := ⟨0x15, ref :: intEncode 2 position⟩

def reuseOfIE (i : IE) : Option (UInt8 × Nat) :=
  match i.iei.toNat, i.data with
  | 0x15, [r, a, b] => some (r, 256 * a.toNat + b.toNat)
  | _, _ => none

theorem reuseOfIE_reuseIE (r : UInt8) {p : Nat} (h : p < 65536) :
    reuseOfIE (reuseIE r p) = some (r, p) := by
  have a : (UInt8.ofNat (p / 256)).toNat = p / 256 := by rw [UInt8.toNat_ofNat']; omega
  have b : (UInt8.ofNat (p % 256)).toNat = p % 256 := by rw [UInt8.toNat_ofNat']; omega
  have e : 256 * (p / 256) + p % 256 = p := by omega
  simp [reuseOfIE, reuseIE, intEncode_two h, a, b, e]

/-- The object shown again: the one of the message with that reference number. -/
def resolveReuse (objects : List ExtendedObject) (ref : UInt8) (position : Nat) :
    Option ExtendedObject :=
  (objects.find? fun o => o.ref == ref).map fun o => { o with position := position }

/-! ## Compression control (clause 9.2.3.24.10.1.15) -/

/-- Compression information: algorithm in bits 0 to 3 (0 is LZSS), bits 4 to 7 zero. -/
def lzssInfo : UInt8 := 0

/-- The first element of a compressed sequence has the compression information and the
two octet length of the compressed data; further elements continue the data. -/
@[req "REQ-23040-9.2.3.24.10.1.15-005" "REQ-23040-9.2.3.24.10.1.15-006"
  "REQ-23040-9.2.3.24.10.1.15-008"]
def compressionIEs (length : Nat) (first : Bytes) (rest : List Bytes) : List IE :=
  ⟨0x16, lzssInfo :: intEncode 2 length ++ first⟩ :: rest.map fun c => ⟨0x16, c⟩

/-- Recovers the uncompressed octets; a reserved algorithm is ignored. -/
@[req "REQ-23040-9.2.3.24.10.1.15-002" "REQ-23040-9.2.3.24.10.1.15-003"
  "REQ-23040-9.2.3.24.10.1.15-004"]
def decompressIEs : List IE → Option Bytes
  | [] => none
  | i :: l =>
    match i.data with
    | info :: lh :: ll :: d =>
      let length := 256 * lh.toNat + ll.toNat
      let body := d ++ l.flatMap (·.data)
      if info.toNat % 16 = 0 ∧ length ≤ body.length then
        Lzss.decompress (body.take length)
      else none
    | _ => none

/-- The compressed data hold the concatenated elements of the objects, each preceded by
its IEI. -/
@[req "REQ-23040-9.2.3.24.10.1.15-007"]
def objectStream (elements : List IE) : Bytes := ieOctets elements

/-- **Compressed objects round trip**: what a sender compresses and cuts over several
elements, the receiver decompresses. -/
@[req "REQ-23040-9.2.3.24.10.1.15-001"]
theorem decompressIEs_compressionIEs (x first : Bytes) (rest : List Bytes)
    (hd : first ++ rest.flatten = Lzss.compress x) (hl : (Lzss.compress x).length < 65536) :
    decompressIEs (compressionIEs (Lzss.compress x).length first rest) = some x := by
  have hdata : (rest.map fun c => (⟨0x16, c⟩ : IE)).flatMap (·.data) = rest.flatten := by
    rw [List.flatMap_map, List.flatMap_id']
  have a : (UInt8.ofNat ((Lzss.compress x).length / 256)).toNat
      = (Lzss.compress x).length / 256 := by rw [UInt8.toNat_ofNat']; omega
  have b : (UInt8.ofNat ((Lzss.compress x).length % 256)).toNat
      = (Lzss.compress x).length % 256 := by rw [UInt8.toNat_ofNat']; omega
  have e : 256 * ((Lzss.compress x).length / 256) + (Lzss.compress x).length % 256
      = (Lzss.compress x).length := by omega
  have h0 : lzssInfo.toNat % 16 = 0 := rfl
  simp only [compressionIEs, decompressIEs, intEncode_two hl, List.cons_append,
    List.nil_append, hdata, hd, a, b, e]
  rw [ite_eq_left ⟨h0, Nat.le_refl _⟩, List.take_length, Lzss.decompress_compress]

/-! ## WVG objects (clauses 9.2.3.24.10.1.11 and .12) -/

/-- A standard (IEI `0x18`) or character size (IEI `0x19`) WVG object: the position, then
the bit stream of annex G. -/
structure WvgObject where
  characterSize : Bool
  position : UInt8
  stream : Bytes
  deriving DecidableEq, Repr

namespace WvgObject

@[req "REQ-23040-9.2.3.24.10.1.11-001" "REQ-23040-9.2.3.24.10.1.12-001"]
def toIE (o : WvgObject) : IE :=
  ⟨if o.characterSize then 0x19 else 0x18, o.position :: o.stream⟩

def ofIE (i : IE) : Option WvgObject :=
  match i.iei.toNat, i.data with
  | 0x18, p :: s => some ⟨false, p, s⟩
  | 0x19, p :: s => some ⟨true, p, s⟩
  | _, _ => none

theorem ofIE_toIE (o : WvgObject) : ofIE o.toIE = some o := by
  obtain ⟨c, p, s⟩ := o
  cases c <;> rfl

end WvgObject

end FiveGLean.TS23040.Ems
