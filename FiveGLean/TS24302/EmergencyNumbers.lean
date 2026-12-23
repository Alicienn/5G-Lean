/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clause 4.7 and annexes I, J and K: local emergency numbers over non-3GPP access

When a UE may use the numbers it got over Wi-Fi, when it forgets them, how the DNS and IKEv2
ways of getting them behave, and the mapping of the emergency number URN to the 24.008 format.
-/

namespace FiveGLean.TS24302.EmergencyNumbers

open FiveGLean.Spec

/-! ## Using the numbers (4.7) -/

structure Context where
  /-- The indicator of the policies received over 3GPP access; `none` when none came. -/
  permitted : Option Bool
  /-- Country of the PLMN registered over 3GPP access, `none` when not registered. -/
  threeGppCountry : Option Nat
  /-- Country of the PLMN connected through non-3GPP access, `none` when not connected. -/
  wlanCountry : Option Nat
  /-- In limited service on an acceptable cell. -/
  limitedCamp : Bool
  /-- The UE can tell which country it is in, and it is that of the numbers. -/
  countryMatches : Bool
  deriving DecidableEq, Repr

inductive Use where
  /-- Given to upper layers to detect emergency calls. -/
  | detect
  | ignore
  /-- Given to upper layers as an implementation option. -/
  | optional
  deriving DecidableEq, Repr

/-- Whether the stored numbers detect UE initiated emergency calls. -/
@[req "REQ-24302-4.7-001" "REQ-24302-4.7-002"]
def use (c : Context) : Use :=
  match c.wlanCountry with
  | none => .ignore
  | some w =>
    match c.threeGppCountry with
    | some g =>
      if c.permitted == some true then (if g == w then .detect else .ignore) else .ignore
    | none => if !c.limitedCamp && c.countryMatches then .optional else .ignore

/-- Over 3GPP access nothing from the Wi-Fi is used unless the network permitted it. -/
theorem not_permitted_ignored (c : Context) (g w : Nat) (hw : c.wlanCountry = some w)
    (hg : c.threeGppCountry = some g) (hp : c.permitted ≠ some true) : use c = .ignore := by
  simp [use, hw, hg, hp]

/-- Registered in another country, the numbers are not used. -/
theorem other_country_ignored (c : Context) (g w : Nat) (hw : c.wlanCountry = some w)
    (hg : c.threeGppCountry = some g) (hne : g ≠ w) : use c = .ignore := by
  simp [use, hw, hg, hne]

@[req "REQ-24302-4.7-003" "REQ-24302-4.7-004" "REQ-24302-4.7-005" "REQ-24302-4.7-006"]
theorem optional_iff (c : Context) :
    use c = .optional ↔ c.wlanCountry.isSome = true ∧ c.threeGppCountry = none ∧
      c.limitedCamp = false ∧ c.countryMatches = true := by
  unfold use
  cases hw : c.wlanCountry with
  | none => simp
  | some w =>
    cases hg : c.threeGppCountry with
    | none => cases hl : c.limitedCamp <;> cases hm : c.countryMatches <;> simp
    | some g =>
      simp only [Option.isSome_some, reduceCtorEq, false_and, and_false, iff_false]
      split
      · split <;> simp
      · simp

/-- Stored numbers, with the country where they were provided. -/
structure Stored where
  country : Nat
  numbers : List String
  deriving DecidableEq, Repr

inductive Event where
  /-- Numbers received over non-3GPP access. -/
  | received (country : Nat) (numbers : List String)
  | movedTo (country : Nat)
  | switchOff
  | usimRemoved
  deriving DecidableEq, Repr

/-- The numbers received replace those received over non-3GPP access only; they are deleted on
a change of country, at switch off or removal of the USIM. -/
@[req "REQ-24302-4.7-007"]
def step (s : Option Stored) : Event → Option Stored
  | .received c n => some ⟨c, n⟩
  | .movedTo c => s.filter (·.country == c)
  | .switchOff => none
  | .usimRemoved => none

theorem stays_in_its_country (s : Option Stored) (c : Nat) (t : Stored)
    (h : step s (.movedTo c) = some t) : t.country = c ∧ s = some t := by
  simp only [step, Option.filter_eq_some_iff] at h
  exact ⟨by simpa using h.2, h.1⟩

/-! ## DNS (annex J) -/

/-- A NAPTR replacement field of the emergency numbers form. -/
structure SosRecord where
  number : String
  kind : String
  deriving DecidableEq, Repr

/-- The UE queries the country based emergency numbers FQDN of the country the MCC names. -/
@[req "REQ-24302-J.2-001" "REQ-24302-J.2-002"]
def queryName (countryFqdn : Nat → String) (mcc : Nat) : String := countryFqdn mcc

/-- With matching records they become additional numbers; with none the list received over
WLAN is replaced by an empty one. -/
@[req "REQ-24302-J.2-003" "REQ-24302-J.2-004"]
def afterDns (_previous matching : List SosRecord) : List SosRecord := matching

theorem no_record_empties (l : List SosRecord) : afterDns l [] = [] := rfl

/-! ## IKEv2 (annex K) -/

/-- The EMERGENCY_CALL_NUMBERS Notify payload: absent fields are `none`. -/
structure Payload where
  mcc : Option Nat
  length : Option Nat
  numbers : Option (List String)
  deriving DecidableEq, Repr

/-- The UE's request carries the payload with no field at all. -/
@[req "REQ-24302-K.1-002" "REQ-24302-K.2.1-001"]
def requestPayload (supports : Bool) : Option Payload :=
  if supports then some ⟨none, none, none⟩ else none

/-- A payload with an MCC field and a list of non-zero length. -/
def Payload.complete (p : Payload) : Bool :=
  p.mcc.isSome && p.length.isSome && (p.length == some 0 || p.numbers.isSome)

/-- A complete payload with numbers replaces the stored ones; an incomplete one keeps them. -/
@[req "REQ-24302-K.2.1-002" "REQ-24302-K.2.1-003" "REQ-24302-K.2.1-004"]
def onPayload (stored : Option Stored) (p : Payload) : Option Stored :=
  if p.complete then
    match p.mcc, p.numbers with
    | some m, some n => some ⟨m, n⟩
    | _, _ => stored
  else stored

theorem incomplete_keeps (s : Option Stored) (p : Payload)
    (h : p.mcc = none ∨ p.length = none ∨ (p.length ≠ some 0 ∧ p.numbers = none)) :
    onPayload s p = s := by
  unfold onPayload Payload.complete
  rcases h with h | h | ⟨h1, h2⟩
  · simp [h]
  · simp [h]
  · simp [h1, h2]

/-- The operator's configuration of the ePDG. -/
structure EPdg where
  supports : Bool
  numbersOf : Nat → Option (List String)
  /-- Send even to UEs that did not indicate support. -/
  always : Bool

/-- The ePDG adds the numbers of the country the UE's outer IP address is in to the final
IKE_AUTH response. -/
@[req "REQ-24302-K.2.2-001" "REQ-24302-K.2.2-002" "REQ-24302-K.2.2-003" "REQ-24302-K.2.2-004"]
def answer (g : EPdg) (country : Nat) (ueIndicated : Bool) : Option (List String) :=
  if g.supports && (g.always || ueIndicated) then g.numbersOf country else none

@[req "REQ-24302-K.2.2-005" "REQ-24302-K.2.2-006" "REQ-24302-K.2.2-007"]
theorem answer_always (g : EPdg) (c : Nat) (hs : g.supports = true) (ha : g.always = true) :
    answer g c false = g.numbersOf c := by simp [answer, hs, ha]

@[req "REQ-24302-K.1-001"]
theorem unsupported_sends_nothing (g : EPdg) (c : Nat) (u : Bool) (h : g.supports = false) :
    answer g c u = none := by simp [answer, h]

/-! ## The URN of an emergency number (annex I) -/

/-- The labels of `urn:3gpp:sos-anqp`. -/
inductive Label where
  | sos | police | ambulance | fire | marine | mountain
  deriving DecidableEq, Repr

/-- The bit of the Emergency Service Category Value (1 to 5) a label sets. -/
@[req "REQ-24302-I.2.4-001" "REQ-24302-I.2.4-004"]
def categoryBit : Label → Option Nat
  | .sos => none
  | .police => some 1
  | .ambulance => some 2
  | .fire => some 3
  | .marine => some 4
  | .mountain => some 5

/-- Different services never set the same bit. -/
theorem categoryBit_injective (a b : Label) (n : Nat) (ha : categoryBit a = some n)
    (hb : categoryBit b = some n) : a = b := by
  cases a <;> cases b <;> simp_all [categoryBit] <;> omega

def categoryValue (labels : List Label) : Nat :=
  (labels.filterMap categoryBit).eraseDups.foldl (fun v b => v + 2 ^ (b - 1)) 0

/-- The digits of the number part of the URN, one 4-bit digit each. -/
@[req "REQ-24302-I.2.4-003"]
def digits (number : List Char) : List Nat := number.map fun c => c.toNat - '0'.toNat

/-- Decimal digits fit in four bits. -/
theorem digits_fit (n : List Char) (h : ∀ c ∈ n, c.isDigit = true) : ∀ d ∈ digits n, d < 16 := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  have := h c hc
  simp [Char.isDigit, UInt32.le_iff_toNat_le] at this
  have e : c.toNat = c.val.toNat := rfl
  have z : '0'.toNat = 48 := rfl
  omega

/-- The WLAN list is used only when the contents are considered valid. -/
@[req "REQ-24302-I.2.4-002"]
def usableList (considerValid : Bool) (list : List String) : List String :=
  if considerValid then list else []

/-- The namespace of the emergency number URN. -/
@[req "REQ-24302-I.2.1-001"]
def urn (nss : String) : String := "urn:3gpp:" ++ nss

end FiveGLean.TS24302.EmergencyNumbers
