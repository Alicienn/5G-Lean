/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.IE.Basic
import FiveGLean.TS24501.IE.Common2A

/-!
# TS 24.501 clauses 9.11.3.61 to 9.11.3.81: typed information elements

Value parts of the IEs (no IEI, no length indicator; the half octet for type 1
IEs). Clauses 9.11.3.61 to 9.11.3.67 and 9.11.3.78 are empty in the
specification text; 9.11.3.71, 9.11.3.76 and 9.11.3.79 only refer to other
specifications and are modelled as opaque octet strings.

* 9.11.3.68 UE radio capability ID
* 9.11.3.69 UE radio capability ID deletion indication
* 9.11.3.70 Truncated 5G-S-TMSI configuration
* 9.11.3.71, 9.11.3.76, 9.11.3.79 referenced IEs (opaque)
* 9.11.3.72 N5GC indication
* 9.11.3.73 NB-N1 mode DRX parameters
* 9.11.3.74 Additional configuration indication
* 9.11.3.75 Extended rejected NSSAI
* 9.11.3.77 Paging restriction
* 9.11.3.80 PEIPS assistance information
* 9.11.3.81 5GS additional request result
-/

namespace FiveGLean.TS24501.IE.Mm3

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE

/-! ## Parsing combinators -/

/-- Parse consecutive items with `p` until the input is exhausted, using at most
`n` items (fuel). -/
def parseMany {α : Type} (p : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: bs => do
    let (a, r) ← p (b :: bs)
    let as ← parseMany p n r
    pure (a :: as)

theorem parseMany_flatMap {α : Type} (p : Bytes → Option (α × Bytes)) (enc : α → Bytes)
    (P : α → Prop) (hne : ∀ a, P a → enc a ≠ [])
    (hp : ∀ a r, P a → p (enc a ++ r) = some (a, r)) :
    ∀ (as : List α) (n : Nat), (∀ a ∈ as, P a) → as.length ≤ n →
      parseMany p n (as.flatMap enc) = some as := by
  intro as
  induction as with
  | nil => intro n _ _; cases n <;> rfl
  | cons a as ih =>
    intro n hP hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ha := hP a (by simp)
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (hne a ha)
    have hfm : (a :: as).flatMap enc = x :: (xs ++ as.flatMap enc) := by
      simp [List.flatMap_cons, hx]
    have h1 := hp a (as.flatMap enc) ha
    rw [hx] at h1
    rw [hfm]
    simp only [parseMany]
    have h2 : p (x :: (xs ++ as.flatMap enc)) = some (a, as.flatMap enc) := by
      simpa [hx] using h1
    rw [h2]
    have := ih k (fun b hb => hP b (by simp [hb])) (by simp at hn; omega)
    simp [this]

/-- Parse exactly `n` items with `p`. -/
def parseN {α : Type} (p : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (a, r) ← p bs
    let (as, r') ← parseN p n r
    pure (a :: as, r')

theorem parseN_flatMap {α : Type} (p : Bytes → Option (α × Bytes)) (enc : α → Bytes)
    (P : α → Prop) (hp : ∀ a r, P a → p (enc a ++ r) = some (a, r)) :
    ∀ (as : List α) (r : Bytes), (∀ a ∈ as, P a) →
      parseN p as.length (as.flatMap enc ++ r) = some (as, r) := by
  intro as
  induction as with
  | nil => intro r _; rfl
  | cons a as ih =>
    intro r hP
    simp only [List.length_cons, parseN, List.flatMap_cons, List.append_assoc]
    rw [hp a _ (hP a (by simp))]
    simp [ih r (fun b hb => hP b (by simp [hb]))]

/-! ## UE radio capability ID (9.11.3.68) -/

/-- Hexadecimal digits of the UE radio capability ID (TS 23.003), each a half octet. -/
abbrev HexDigits := List (Fin 16)

namespace UeRadioCapabilityId

/-- First digit in bits 4 to 1 of an octet, the second in bits 8 to 5. An odd number of
digits ends with the filler `1111` in bits 8 to 5 of the last octet. -/
@[req "REQ-24501-9.11.3.68-001"]
def encode : HexDigits → Bytes
  | [] => []
  | [a] => [ofNibbles 15 a]
  | a :: b :: r => ofNibbles b a :: encode r

/-- A last octet whose bits 8 to 5 are `1111` carries one digit. -/
def decode : Bytes → HexDigits
  | [] => []
  | [x] => if hi x = 15 then [lo x] else [lo x, hi x]
  | x :: y :: r => lo x :: hi x :: decode (y :: r)

/-- The digit string is recovered unambiguously unless it has an even length and ends
with the digit `F` (the final octet would look like one with a filler). -/
def WellFormed : HexDigits → Prop
  | [] => True
  | [_] => True
  | [_, b] => b ≠ 15
  | _ :: _ :: c :: r => WellFormed (c :: r)

theorem decode_encode : ∀ ds : HexDigits, WellFormed ds → decode (encode ds) = ds
  | [], _ => rfl
  | [a], _ => by simp [encode, decode]
  | [a, b], h => by
    have : b ≠ 15 := h
    simp [encode, decode, this]
  | a :: b :: c :: r, h => by
    have ih := decode_encode (c :: r) h
    cases r with
    | nil => simp_all [encode, decode]
    | cons d r' => simp_all [encode, decode]

/-- Example: ID `1 2 3` (hex digits) is `21 F3`. -/
example : encode [1, 2, 3] = [0x21, 0xF3] := by decide +kernel
example : decode [0x21, 0xF3] = [1, 2, 3] := by decide +kernel

end UeRadioCapabilityId

/-! ## UE radio capability ID deletion indication (9.11.3.69), half octet -/

/-- Deletion request, bits 3 to 1; bit 4 is spare. -/
inductive UeRadioCapabilityIdDeletion where
  | notRequested
  | networkAssignedDeletionRequested
  deriving Repr, DecidableEq

namespace UeRadioCapabilityIdDeletion

def encode : UeRadioCapabilityIdDeletion → Fin 16
  | notRequested => 0
  | networkAssignedDeletionRequested => 1

/-- "All other values are unused and shall be interpreted as 'UE radio capability ID
deletion not requested', if received by the UE." -/
@[req "REQ-24501-9.11.3.69-001"]
def decode (n : Fin 16) : UeRadioCapabilityIdDeletion :=
  if n.val % 8 = 1 then networkAssignedDeletionRequested else notRequested

theorem decode_encode (x : UeRadioCapabilityIdDeletion) : decode (encode x) = x := by
  cases x <;> decide

example : decode 1 = networkAssignedDeletionRequested := by decide
example : decode 5 = notRequested := by decide

end UeRadioCapabilityIdDeletion

/-! ## Truncated 5G-S-TMSI configuration (9.11.3.70), one octet -/

/-- Sizes (numbers of least significant bits) of the AMF Set ID (1 to 10) and of the
AMF Pointer (1 to 6) kept in the truncated 5G-S-TMSI. -/
structure Truncated5GSTmsiConfig where
  amfSetIdBits : Nat
  amfPointerBits : Nat
  deriving Repr, DecidableEq

namespace Truncated5GSTmsiConfig

def WellFormed (c : Truncated5GSTmsiConfig) : Prop :=
  1 ≤ c.amfSetIdBits ∧ c.amfSetIdBits ≤ 10 ∧ 1 ≤ c.amfPointerBits ∧ c.amfPointerBits ≤ 6

/-- Octet 3: AMF Set ID value in bits 8 to 5, AMF Pointer value in bits 4 to 1. -/
def encode (c : Truncated5GSTmsiConfig) : Bytes :=
  [octet (c.amfSetIdBits * 16 + c.amfPointerBits)]

/-- Pointer size: "All other values shall be interpreted as '6 least significant bits of
the AMF Pointer'" (the value 0 is marked reserved and is treated like the other values). -/
@[req "REQ-24501-9.11.3.70-001"]
def pointerBits (v : Nat) : Nat := if 1 ≤ v ∧ v ≤ 6 then v else 6

/-- Set ID size: "All other values shall be interpreted as '10 least significant bits of
the AMF Set ID'" (the value 0 is marked reserved and is treated like the other values). -/
@[req "REQ-24501-9.11.3.70-002"]
def setIdBits (v : Nat) : Nat := if 1 ≤ v ∧ v ≤ 10 then v else 10

def decode : Bytes → Option Truncated5GSTmsiConfig
  | [b] => some ⟨setIdBits (hi b).val, pointerBits (lo b).val⟩
  | _ => none

theorem decode_encode (c : Truncated5GSTmsiConfig) (h : c.WellFormed) :
    decode (encode c) = some c := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  simp only [encode, decode]
  have hn : (octet (c1 * 16 + c2)).toNat = c1 * 16 + c2 := toNat_octet (by omega)
  have hh : (hi (octet (c1 * 16 + c2))).val = c1 := by
    simp only [hi, hn]; omega
  have hl : (lo (octet (c1 * 16 + c2))).val = c2 := by
    simp only [lo, hn]; omega
  simp [hh, hl, setIdBits, pointerBits, h1, h2, h3, h4]

/-- 4 bits of AMF Set ID and 3 bits of AMF Pointer: octet `0x43`. -/
example : encode ⟨4, 3⟩ = [0x43] := by decide +kernel
example : decode [0x0F] = some ⟨10, 6⟩ := by decide +kernel

end Truncated5GSTmsiConfig

/-! ## IEs defined by reference to other specifications (9.11.3.71, 9.11.3.76, 9.11.3.79) -/

/-- Clause 9.11.3.71 refers to clause 9.9.3.62 of TS 24.301, clause 9.11.3.76 to clause
9.9.3.65 of TS 24.301 and clause 9.11.3.79 to clause 9.2.7 of TS 24.502. Their value parts
are not described in TS 24.501 and are kept as octet strings. -/
structure ReferencedIe where
  value : Bytes
  deriving Repr, DecidableEq

namespace ReferencedIe

def encode (x : ReferencedIe) : Bytes := x.value
def decode (bs : Bytes) : Option ReferencedIe := some ⟨bs⟩
theorem decode_encode (x : ReferencedIe) : decode (encode x) = some x := rfl

end ReferencedIe

/-! ## N5GC indication (9.11.3.72), half octet -/

/-- N5GCREG in bit 1 of the half octet; bits 2 to 4 are spare. -/
structure N5gcIndication where
  registrationRequested : Bool
  deriving Repr, DecidableEq

namespace N5gcIndication

/-- "Bits 2 to 4 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.72-001"]
def encode (x : N5gcIndication) : Fin 16 := if x.registrationRequested then 1 else 0

def decode (n : Fin 16) : N5gcIndication := ⟨n.val % 2 = 1⟩

theorem decode_encode (x : N5gcIndication) : decode (encode x) = x := by
  obtain ⟨b⟩ := x; cases b <;> decide

example : encode ⟨true⟩ = 1 := by decide

end N5gcIndication

/-! ## NB-N1 mode DRX parameters (9.11.3.73), one octet -/

/-- DRX cycle parameter T for NB-N1 mode, bits 4 to 1 of octet 3. -/
inductive NbN1DrxValue where
  | notSpecified | t32 | t64 | t128 | t256 | t512 | t1024
  deriving Repr, DecidableEq

namespace NbN1DrxValue

def toBits : NbN1DrxValue → Nat
  | notSpecified => 0 | t32 => 1 | t64 => 2 | t128 => 3 | t256 => 4 | t512 => 5 | t1024 => 7

/-- "All other values shall be interpreted as 'DRX value not specified'." -/
@[req "REQ-24501-9.11.3.73-001"]
def ofBits : Nat → NbN1DrxValue
  | 1 => t32 | 2 => t64 | 3 => t128 | 4 => t256 | 5 => t512 | 7 => t1024
  | _ => notSpecified

theorem ofBits_toBits (v : NbN1DrxValue) : ofBits v.toBits = v := by cases v <;> rfl

end NbN1DrxValue

/-- NB-N1 mode DRX parameters: one octet. -/
structure NbN1DrxParameters where
  drx : NbN1DrxValue
  deriving Repr, DecidableEq

namespace NbN1DrxParameters

/-- "Bits 5 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.73-002"]
def encode (x : NbN1DrxParameters) : Bytes := [octet x.drx.toBits]

def decode : Bytes → Option NbN1DrxParameters
  | [b] => some ⟨NbN1DrxValue.ofBits (lo b).val⟩
  | _ => none

theorem decode_encode (x : NbN1DrxParameters) : decode (encode x) = some x := by
  obtain ⟨v⟩ := x
  cases v <;> decide +kernel

/-- T = 256 is `0100`. -/
example : encode ⟨.t256⟩ = [4] := by decide +kernel
/-- Value 6 is not defined and read as "not specified". -/
example : decode [6] = some ⟨.notSpecified⟩ := by decide +kernel

end NbN1DrxParameters

/-! ## Additional configuration indication (9.11.3.74), half octet -/

/-- SCMR in bit 1: release of the N1 NAS signalling connection not required. -/
structure AdditionalConfigIndication where
  scmr : Bool
  deriving Repr, DecidableEq

namespace AdditionalConfigIndication

/-- "Bits 2 to 4 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.74-001"]
def encode (x : AdditionalConfigIndication) : Fin 16 := if x.scmr then 1 else 0

def decode (n : Fin 16) : AdditionalConfigIndication := ⟨n.val % 2 = 1⟩

theorem decode_encode (x : AdditionalConfigIndication) : decode (encode x) = x := by
  obtain ⟨b⟩ := x; cases b <;> decide

example : encode ⟨true⟩ = 1 := by decide

end AdditionalConfigIndication

/-! ## Extended rejected NSSAI (9.11.3.75) -/

/-- Cause value of a rejected S-NSSAI, bits 4 to 1 (other values are reserved). -/
inductive RejectCause where
  | notAvailableInPlmnOrSnpn
  | notAvailableInRegistrationArea
  | nssaaFailedOrRevoked
  | maxUesReached
  deriving Repr, DecidableEq

namespace RejectCause

def toBits : RejectCause → Fin 16
  | notAvailableInPlmnOrSnpn => 0 | notAvailableInRegistrationArea => 1
  | nssaaFailedOrRevoked => 2 | maxUesReached => 3

/-- The reserved values are rejected. -/
def ofBits : Fin 16 → Option RejectCause
  | 0 => some notAvailableInPlmnOrSnpn | 1 => some notAvailableInRegistrationArea
  | 2 => some nssaaFailedOrRevoked | 3 => some maxUesReached
  | _ => none

theorem ofBits_toBits (c : RejectCause) : ofBits c.toBits = some c := by cases c <;> rfl

end RejectCause

/-- A rejected S-NSSAI (figure 9.11.3.75.4): a cause and SST, optionally SD, mapped HPLMN
SST and mapped HPLMN SD, as the S-NSSAI value shapes without the SST-and-mapped-SST shape
(notes 2 to 4 of the table: the SD octets come as a group, so a mapped HPLMN SST needs the
SD, set to "no SD value associated with the SST" (0xFFFFFF) if there is none). -/
structure RejectedSnssai where
  cause : RejectCause
  slice : SNssai
  deriving Repr, DecidableEq

namespace RejectedSnssai

/-- Notes 5 and 6 of the table: with the cause "failed or revoked NSSAA", octets x+5 to x+8
(the mapped HPLMN values) shall not be included. -/
def hasMapped : SNssai → Bool
  | .sstSdMapped .. => true
  | .full .. => true
  | .sstMapped .. => true
  | _ => false

def WellFormed (r : RejectedSnssai) : Prop :=
  (match r.slice with | .sstMapped .. => False | _ => True) ∧
  (r.cause = .nssaaFailedOrRevoked → hasMapped r.slice = false)

/-- Octet x: length of the rejected S-NSSAI in bits 8 to 5 (the number of octets that
follow, 1, 4, 5 or 8) and the cause in bits 4 to 1. -/
def encode (r : RejectedSnssai) : Bytes :=
  let body := r.slice.encode
  ofNibbles ⟨body.length % 16, by omega⟩ r.cause.toBits :: body

def decode : Bytes → Option (RejectedSnssai × Bytes)
  | [] => none
  | x :: rest =>
    match RejectCause.ofBits (lo x) with
    | none => none
    | some c =>
      if (hi x).val ≤ rest.length then
        match SNssai.decode (rest.take (hi x).val) with
        | some _s@(.sstMapped ..) => none
        | some s => some (⟨c, s⟩, rest.drop (hi x).val)
        | none => none
      else none

theorem length_encode_slice (s : SNssai) : s.encode.length < 16 := by
  cases s <;> (try rename_i d) <;> (try obtain ⟨a, b, c⟩ := d) <;> simp [SNssai.encode]
  all_goals (try rename_i md; obtain ⟨x, y, z⟩ := md) <;> simp

theorem decode_encode (r : RejectedSnssai) (rest : Bytes) (h : r.WellFormed) :
    decode (r.encode ++ rest) = some (r, rest) := by
  obtain ⟨c, s⟩ := r
  obtain ⟨h1, _⟩ := h
  dsimp only at h1
  have hl := length_encode_slice s
  simp only [encode, decode, List.cons_append, hi_ofNibbles, lo_ofNibbles,
    RejectCause.ofBits_toBits, Nat.mod_eq_of_lt hl]
  rw [ite_eq_left (by simp)]
  rw [List.take_left, List.drop_left, SNssai.decode_encode]
  cases s <;> simp_all

end RejectedSnssai

/-- A partial extended rejected NSSAI list (figures 9.11.3.75.2 and 9.11.3.75.3): type of
list 000 (no back-off timer) or 001 (one back-off timer for all entries; GPRS timer 3 value
part of TS 24.008, kept as an octet). -/
structure PartialRejectedList where
  timer : Option UInt8
  items : List RejectedSnssai
  deriving Repr, DecidableEq

namespace PartialRejectedList

/-- Note 0 and the number-of-elements field: 1 to 8 elements; note 7: a list with a timer
is only for the cause "maximum number of UEs reached". -/
def WellFormed (l : PartialRejectedList) : Prop :=
  1 ≤ l.items.length ∧ l.items.length ≤ 8 ∧ (∀ i ∈ l.items, i.WellFormed) ∧
  (l.timer.isSome → ∀ i ∈ l.items, i.cause = .maxUesReached)

/-- Octet 3: spare bit 8 coded as zero, type of list in bits 7 to 5, number of elements
minus one in bits 4 to 1. -/
@[req "REQ-24501-9.11.3.75-004"]
def encode (l : PartialRejectedList) : Bytes :=
  octet ((match l.timer with | none => 0 | some _ => 1) * 16 + (l.items.length - 1)) ::
    (match l.timer with | none => [] | some t => [t]) ++ l.items.flatMap RejectedSnssai.encode

/-- Number of elements: "All other values are unused and shall be interpreted as 8, if
received by the UE." -/
@[req "REQ-24501-9.11.3.75-003"]
def numElements (v : Nat) : Nat := if v ≤ 7 then v + 1 else 8

/-- Types of list other than 000 and 001 are reserved and rejected. -/
def decode : Bytes → Option (PartialRejectedList × Bytes)
  | [] => none
  | x :: rest =>
    let n := numElements (x.toNat % 16)
    match x.toNat / 16 % 8 with
    | 0 => (parseN RejectedSnssai.decode n rest).map fun (is, r) => (⟨none, is⟩, r)
    | 1 =>
      match rest with
      | [] => none
      | t :: rest' =>
        (parseN RejectedSnssai.decode n rest').map fun (is, r) => (⟨some t, is⟩, r)
    | _ => none

theorem decode_encode (l : PartialRejectedList) (r : Bytes) (h : l.WellFormed) :
    decode (l.encode ++ r) = some (l, r) := by
  obtain ⟨t, is⟩ := l
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have hh : ∀ a ∈ is, RejectedSnssai.WellFormed a := h3
  have hn : numElements (is.length - 1) = is.length := by
    simp only [numElements]; rw [ite_eq_left (by omega)]; omega
  have key := parseN_flatMap RejectedSnssai.decode RejectedSnssai.encode _
    (fun a r h => RejectedSnssai.decode_encode a r h) is r hh
  cases t with
  | none =>
    have hn' : (octet (0 * 16 + (is.length - 1))).toNat = 0 * 16 + (is.length - 1) :=
      toNat_octet (by omega)
    have e1 : (0 * 16 + (is.length - 1)) % 16 = is.length - 1 := by omega
    have e2 : (0 * 16 + (is.length - 1)) / 16 % 8 = 0 := by omega
    simp only [encode, List.cons_append, List.nil_append, decode, hn', e1, e2, hn]
    simp [key]
  | some t =>
    have hn' : (octet (1 * 16 + (is.length - 1))).toNat = 1 * 16 + (is.length - 1) :=
      toNat_octet (by omega)
    have e1 : (1 * 16 + (is.length - 1)) % 16 = is.length - 1 := by omega
    have e2 : (1 * 16 + (is.length - 1)) / 16 % 8 = 1 := by omega
    simp only [encode, List.cons_append, List.nil_append, decode, hn', e1, e2, hn]
    simp [key]

end PartialRejectedList

namespace ExtendedRejectedNssai

/-- The value part: one or more partial lists. Note 0: at most eight rejected S-NSSAIs in
total; the whole IE is 5 to 90 octets long (value part 3 to 88 octets). -/
abbrev T := List PartialRejectedList

def encode (x : T) : Bytes := x.flatMap PartialRejectedList.encode

def WellFormed (x : T) : Prop :=
  (∀ l ∈ x, l.WellFormed) ∧ (x.flatMap (·.items)).length ≤ 8 ∧
  3 ≤ (encode x).length ∧ (encode x).length ≤ 88

/-- Parses partial lists until 8 rejected S-NSSAIs are parsed (`c` counts them); the
remaining octets are ignored without being parsed. -/
def parseCapped : Nat → Nat → Bytes → Option T
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, c, b@(_ :: _) =>
    if 8 ≤ c then some []
    else
      match PartialRejectedList.decode b with
      | none => none
      | some (x, r) => (parseCapped n (c + x.items.length) r).map (x :: ·)

/-- "If more than 8 rejected S-NSSAIs are included in this information element, the UE
shall store the first 8 rejected S-NSSAIs and ignore the remaining octets": once 8
rejected S-NSSAIs are parsed, the rest is not parsed, so malformed octets after them do
not reject the IE. A value part longer than the 88 octets of a maximal IE is for the same reason
not rejected. -/
def decode (bs : Bytes) : Option T :=
  if bs.length < 3 then none
  else parseCapped bs.length 0 bs

theorem parseCapped_flatMap :
    ∀ (xs : T) (n c : Nat), (∀ x ∈ xs, x.WellFormed) →
      c + (xs.flatMap (·.items)).length ≤ 8 → xs.length ≤ n →
      parseCapped n c (xs.flatMap PartialRejectedList.encode) = some xs
  | [], n, c, _, _, _ => by cases n <;> simp [parseCapped]
  | x :: xs, n, c, hw, hc, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hx := hw x (by simp)
    have hpos : 1 ≤ x.items.length := hx.1
    simp only [List.flatMap_cons, List.length_append] at hc
    have ih := parseCapped_flatMap xs m (c + x.items.length)
      (fun y hy => hw y (by simp [hy])) (by omega) (by simp at hn; omega)
    obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil (by simp [PartialRejectedList.encode] : PartialRejectedList.encode x ≠ [])
    have key := PartialRejectedList.decode_encode x (xs.flatMap PartialRejectedList.encode) hx
    rw [List.flatMap_cons]
    rw [he] at key ⊢
    rw [List.cons_append] at key ⊢
    simp only [parseCapped, key]
    have h8 : ¬ 8 ≤ c := by omega
    simp [h8, ih]

theorem encode_ne_nil (l : PartialRejectedList) : l.encode ≠ [] := by
  simp [PartialRejectedList.encode]

theorem length_le_encode (x : T) : x.length ≤ (encode x).length := by
  induction x with
  | nil => simp
  | cons l ls ih =>
    have : 1 ≤ l.encode.length := List.length_pos_iff.mpr (encode_ne_nil l)
    unfold encode at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem decode_encode (x : T) (h : WellFormed x) : decode (encode x) = some x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold decode
  rw [ite_eq_right (by omega)]
  have hlen : x.length ≤ (encode x).length := length_le_encode x
  exact parseCapped_flatMap x _ 0 h1 (by omega) hlen

/-- "If more than 8 rejected S-NSSAIs are included in this information element, the UE
shall store the first 8 rejected S-NSSAIs and ignore the remaining octets." The result
is the stored sequence (timer, rejected S-NSSAI) in order of reception. -/
@[req "REQ-24501-9.11.3.75-001" "REQ-24501-9.11.3.75-002"]
def stored (x : T) : List (Option UInt8 × RejectedSnssai) :=
  ((x.flatMap fun l => l.items.map fun i => (l.timer, i))).take 8

/-- The SD value "no SD value associated with the SST": `0xFFFFFF`, the value of
TS 23.003 to which clause 9.11.2.8 refers for the coding of the SD (it is not part of the
raw text of this repository). -/
abbrev noSd : SD := FiveGLean.TS24501.IE.Common2.noSd

/-- The SD of an S-NSSAI, if it has one. -/
def sdOf : SNssai → Option SD
  | .sstSd _ d => some d
  | .sstSdMapped _ d _ => some d
  | .full _ d _ _ => some d
  | _ => none

/-- "If the SST is not associated with a valid SD value, and the sender needs to include a
mapped HPLMN SST and a mapped HPLMN SD, then the sender shall set the SD value to 'no SD
value associated with the SST'". `sdValid` tells whether the SST has a valid SD. -/
@[req "REQ-24501-9.11.3.75-005"]
def NoSdRule (sdValid : Bool) (r : RejectedSnssai) : Prop :=
  (match r.slice with | .full .. => True | _ => False) → sdValid = false → sdOf r.slice = some noSd

/-- Builds a rejected S-NSSAI with a mapped HPLMN SST and SD; an SST without a valid SD
(`none`) gets the "no SD" value. -/
def RejectedSnssai.withMapped (c : RejectCause) (s : UInt8) (sd : Option SD) (m : UInt8)
    (md : SD) : RejectedSnssai :=
  ⟨c, Common2.SNssai.withMapped s sd m md⟩

theorem RejectedSnssai.withMapped_noSdRule (c : RejectCause) (s : UInt8) (sd : Option SD)
    (m : UInt8) (md : SD) : NoSdRule sd.isSome (RejectedSnssai.withMapped c s sd m md) := by
  cases sd <;> simp [NoSdRule, RejectedSnssai.withMapped, Common2.SNssai.withMapped, sdOf]

/-- A list with one rejected S-NSSAI with cause 0 (not available in the PLMN): SST 1.
Partial list header `0x00`, rejected S-NSSAI `0x10 0x00`... the first octet holds length 1 in
bits 8 to 5 and the cause in bits 4 to 1. -/
example : encode [⟨none, [⟨.notAvailableInPlmnOrSnpn, .sst 1⟩]⟩] = [0x00, 0x10, 0x01] := by
  decide +kernel

/-- Two S-NSSAIs with a common back-off timer (type of list 001, 2 elements) and cause 3. -/
example : encode [⟨some 0x21, [⟨.maxUesReached, .sstSd 1 (0, 0, 5)⟩, ⟨.maxUesReached, .sst 2⟩]⟩] =
    [0x11, 0x21, 0x43, 0x01, 0x00, 0x00, 0x05, 0x13, 0x02] := by decide +kernel

example : decode [0x00, 0x10, 0x01] = some [⟨none, [⟨.notAvailableInPlmnOrSnpn, .sst 1⟩]⟩] := by
  decide +kernel

/-- Malformed octets after the first 8 rejected S-NSSAIs are ignored. -/
example : (decode ([0x07] ++ (List.replicate 8 [0x10, 0x01]).flatten ++ [0xFF, 0xFF])).isSome := by
  decide +kernel

/-- A value part longer than 88 octets is not rejected: only the first 8 rejected S-NSSAIs
are kept. -/
example : (decode ([0x07] ++ (List.replicate 8 [0x10, 0x01]).flatten ++
    List.replicate 100 0xFF)).map (fun x => (x.flatMap (·.items)).length) = some 8 := by
  decide +kernel

/-- A mapped HPLMN SST and SD with no valid SD: the SD octets are 0xFFFFFF. -/
example : (RejectedSnssai.withMapped .notAvailableInPlmnOrSnpn 1 none 2 (0, 0, 7)).encode =
    [0x80, 1, 0xFF, 0xFF, 0xFF, 2, 0, 0, 7] := by decide +kernel

end ExtendedRejectedNssai

/-! ## Paging restriction (9.11.3.77) -/

/-- Paging restriction type, bits 4 to 1 of octet 3 (0 and values above 4 are reserved). -/
inductive PagingRestrictionType where
  | allPaging
  | allExceptVoice
  | allExceptPduSessions
  | allExceptVoiceAndPduSessions
  deriving Repr, DecidableEq

namespace PagingRestrictionType

def toBits : PagingRestrictionType → Nat
  | allPaging => 1 | allExceptVoice => 2 | allExceptPduSessions => 3
  | allExceptVoiceAndPduSessions => 4

def ofBits : Nat → Option PagingRestrictionType
  | 1 => some allPaging | 2 => some allExceptVoice | 3 => some allExceptPduSessions
  | 4 => some allExceptVoiceAndPduSessions | _ => none

theorem ofBits_toBits (t : PagingRestrictionType) : ofBits t.toBits = some t := by
  cases t <;> rfl

def hasPsi : PagingRestrictionType → Bool
  | allPaging | allExceptVoice => false
  | _ => true

end PagingRestrictionType

/-- Paging restriction. For the two types with specified PDU sessions the PSI bitmap is
carried in octets 4 and 5 (`psi0to7` is octet 4 with PSI(0) in bit 1, `psi8to15` is octet 5
with PSI(8) in bit 1); a bit set to 1 means that paging is not restricted for that PDU
session. -/
structure PagingRestriction where
  type : PagingRestrictionType
  psi0to7 : UInt8
  psi8to15 : UInt8
  deriving Repr, DecidableEq

namespace PagingRestriction

/-- The bitmap fields are only meaningful for the PDU session types; PSI(0) is spare. -/
def WellFormed (p : PagingRestriction) : Prop :=
  (p.type.hasPsi = false → p.psi0to7 = 0 ∧ p.psi8to15 = 0) ∧ p.psi0to7.toNat % 2 = 0

/-- Paging is not restricted for PDU session `i` (1 to 15). -/
def unrestricted (p : PagingRestriction) (i : Nat) : Bool :=
  if i < 8 then Bytes.bit p.psi0to7 (i + 1) else Bytes.bit p.psi8to15 (i - 7)

/-- Spare bits 5 to 8 of octet 3 and PSI(0) are zero; no octets 6 to 35 are sent. -/
@[req "REQ-24501-9.11.3.77-001" "REQ-24501-9.11.3.77-002"]
def encode (p : PagingRestriction) : Bytes :=
  octet p.type.toBits ::
    (if p.type.hasPsi then [p.psi0to7 &&& 0xFE, p.psi8to15] else [])

/-- Octets 6 to 35 (at most 30 octets) are spare: they are accepted and ignored; PSI(0) is
spare and ignored too. -/
def decode : Bytes → Option PagingRestriction
  | [] => none
  | x :: rest =>
    match PagingRestrictionType.ofBits (lo x).val with
    | none => none
    | some t =>
      if t.hasPsi then
        match rest with
        | p4 :: p5 :: spare => if spare.length ≤ 30 then some ⟨t, p4 &&& 0xFE, p5⟩ else none
        | _ => none
      else if rest.length ≤ 32 then some ⟨t, 0, 0⟩ else none

theorem mask_even (a : UInt8) (h : a.toNat % 2 = 0) : a &&& 0xFE = a := by
  revert h; revert a; decide +kernel

theorem decode_encode (p : PagingRestriction) (h : p.WellFormed) : decode (encode p) = some p := by
  obtain ⟨t, a, b⟩ := p
  obtain ⟨h1, h2⟩ := h
  have hm := mask_even a h2
  have hm2 : a &&& 254 = a := hm
  have hlo : (lo (octet t.toBits)).val = t.toBits := by
    have : t.toBits < 16 := by cases t <;> decide
    simp only [lo, toNat_octet (by omega : t.toBits < 256)]; omega
  cases t <;> simp_all [encode, decode, PagingRestrictionType.hasPsi, PagingRestrictionType.toBits,
    PagingRestrictionType.ofBits]

/-- "All paging is restricted except for specified PDU session(s)": PSI(1) and PSI(3)
unrestricted is octet 4 `0b00001010` and octet 5 `0`. -/
example : encode ⟨.allExceptPduSessions, 0x0A, 0x00⟩ = [0x03, 0x0A, 0x00] := by decide +kernel
example : encode ⟨.allPaging, 0, 0⟩ = [0x01] := by decide +kernel
example : (decode [0x03, 0x0A, 0x00]).map (·.unrestricted 3) = some true := by decide +kernel
example : (decode [0x03, 0x0A, 0x00]).map (·.unrestricted 2) = some false := by decide +kernel

end PagingRestriction

/-! ## PEIPS assistance information (9.11.3.80), one octet -/

/-- Type of information in bits 8 to 6 (000 paging subgroup ID, 001 UE paging probability;
other values are reserved) and a 5-bit value in bits 5 to 1. -/
inductive PeipsAssistanceInformation where
  /-- Paging subgroup ID, 0 to 7. -/
  | pagingSubgroupId (id : Fin 8)
  /-- UE paging probability `p`: `5 * p` percent, 0 to 20 (p00 to p100). -/
  | pagingProbability (p : Fin 21)
  deriving Repr, DecidableEq

namespace PeipsAssistanceInformation

def encode : PeipsAssistanceInformation → Bytes
  | pagingSubgroupId i => [octet i.val]
  | pagingProbability p => [octet (32 + p.val)]

/-- Paging subgroup ID: "All other values are unused and shall be interpreted as 0".
Probability: "All other values shall be interpreted as 10100". Reserved types are rejected. -/
@[req "REQ-24501-9.11.3.80-001" "REQ-24501-9.11.3.80-002"]
def decode : Bytes → Option PeipsAssistanceInformation
  | [b] =>
    let v := b.toNat % 32
    match b.toNat / 32 with
    | 0 => some (pagingSubgroupId (if h : v < 8 then ⟨v, h⟩ else 0))
    | 1 => some (pagingProbability (if h : v < 21 then ⟨v, h⟩ else 20))
    | _ => none
  | _ => none

theorem decode_encode (x : PeipsAssistanceInformation) : decode (encode x) = some x := by
  cases x with
  | pagingSubgroupId i =>
    revert i; decide +kernel
  | pagingProbability p =>
    revert p; decide +kernel

/-- Paging subgroup 5 is `0x05`; probability p50 (`01010`) is `0x2A`. -/
example : encode (pagingSubgroupId 5) = [0x05] := by decide +kernel
example : encode (pagingProbability 10) = [0x2A] := by decide +kernel
example : decode [0x3F] = some (pagingProbability 20) := by decide +kernel
example : decode [0x0F] = some (pagingSubgroupId 0) := by decide +kernel

end PeipsAssistanceInformation

/-! ## 5GS additional request result (9.11.3.81), one octet -/

/-- Paging restriction decision (PRD), bits 2 to 1; the value 3 is reserved. -/
inductive PagingRestrictionDecision where
  | noAdditionalInformation | accepted | rejected
  deriving Repr, DecidableEq

namespace PagingRestrictionDecision

def toBits : PagingRestrictionDecision → Nat
  | noAdditionalInformation => 0 | accepted => 1 | rejected => 2

end PagingRestrictionDecision

structure AdditionalRequestResult where
  prd : PagingRestrictionDecision
  deriving Repr, DecidableEq

namespace AdditionalRequestResult

/-- "Bits 3 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.81-001"]
def encode (x : AdditionalRequestResult) : Bytes := [octet x.prd.toBits]

def decode : Bytes → Option AdditionalRequestResult
  | [b] =>
    match b.toNat % 4 with
    | 0 => some ⟨.noAdditionalInformation⟩
    | 1 => some ⟨.accepted⟩
    | 2 => some ⟨.rejected⟩
    | _ => none
  | _ => none

theorem decode_encode (x : AdditionalRequestResult) : decode (encode x) = some x := by
  obtain ⟨v⟩ := x; cases v <;> decide +kernel

example : encode ⟨.rejected⟩ = [2] := by decide +kernel

end AdditionalRequestResult

-- waived: (none; every requirement of 9.11.3.68 to 9.11.3.81 is linked above)

end FiveGLean.TS24501.IE.Mm3
