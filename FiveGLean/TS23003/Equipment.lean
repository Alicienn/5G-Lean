/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic

/-!
# TS 23.003 clause 6 and annex B: equipment identities

* 6.2.1 IMEI = TAC (8 digits) || SNR (6 digits) || CD/SD (1 digit).
* 6.2.2 IMEISV = TAC (8) || SNR (6) || SVN (2).
* 6.3 allocation principles for SNR and SVN.
* 6.4 PEI types: IMEI, IMEISV, MAC address, EUI-64.
* Annex B: the Luhn check digit of the IMEI, with the theorem that a valid
  IMEI detects any single digit error.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Equipment

open FiveGLean.Spec

/-! ## Luhn formula (annex B) -/

theorem reverse_set_eq {α} (l : List α) (e : α) : ∀ i, i < l.length →
    (l.set i e).reverse = l.reverse.set (l.length - 1 - i) e := by
  induction l with
  | nil => intro i h; simp at h
  | cons a t ih =>
    intro i h
    cases i with
    | zero =>
      simp
    | succ k =>
      simp at h
      simp [ih k (by omega)]
      have hl : t.length - (k + 1) < t.reverse.length := by simp; omega
      rw [List.set_append_left _ _ hl, Nat.sub_sub, Nat.add_comm 1 k]

/-- Contribution of a digit to the Luhn sum: a doubled digit contributes the
sum of the digits of its double (annex B, steps 1 and 2). -/
def contrib (dbl : Bool) (d : Digit) : Nat :=
  if dbl then (2 * d.val) / 10 + (2 * d.val) % 10 else d.val

/-- Luhn sum of a digit list given least significant digit first: the flag says
whether the head is doubled, and it alternates along the list. -/
def lsum : Bool → List Digit → Nat
  | _, [] => 0
  | b, d :: ds => contrib b d + lsum (!b) ds

/-- The contribution of a digit is injective modulo 10, doubled or not. -/
theorem contrib_inj : ∀ (b : Bool) (d e : Digit),
    contrib b d % 10 = contrib b e % 10 → d = e := by decide

/-- Replacing one digit by a different one changes the Luhn sum modulo 10. -/
theorem lsum_set_ne : ∀ (ds : List Digit) (b : Bool) (i : Nat) (d e : Digit),
    ds[i]? = some d → d ≠ e → lsum b (ds.set i e) % 10 ≠ lsum b ds % 10 := by
  intro ds
  induction ds with
  | nil => intro b i d e h; simp at h
  | cons x t ih =>
    intro b i d e h hne
    cases i with
    | zero =>
      simp at h
      subst h
      simp only [List.set_cons_zero, lsum]
      intro heq
      apply hne
      exact (contrib_inj b _ _ (by omega)).symm
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, lsum]
      have := ih (!b) k d e h hne
      omega

/-- A digit string (most significant first) passes the Luhn check: the sum,
doubling every second digit from the right with the last digit not doubled, is
a multiple of 10. -/
def luhnValid (x : List Digit) : Prop := lsum false x.reverse % 10 = 0

instance (x : List Digit) : Decidable (luhnValid x) := by unfold luhnValid; infer_instance

/-- The Luhn check detects every single digit error. -/
theorem luhnValid_single_error (x : List Digit) (hv : luhnValid x) (i : Nat) (hi : i < x.length)
    (e : Digit) (hne : x[i] ≠ e) : ¬ luhnValid (x.set i e) := by
  intro hv'
  unfold luhnValid at hv hv'
  rw [reverse_set_eq x e i hi] at hv'
  have hget : x.reverse[x.length - 1 - i]? = some x[i] := by
    rw [List.getElem?_reverse (by omega)]
    have : x.length - 1 - (x.length - 1 - i) = i := by omega
    rw [this]; simp [hi]
  have := lsum_set_ne x.reverse false (x.length - 1 - i) x[i] e hget hne
  omega

/-- Annex B step 3: the check digit of a payload (most significant first).
The digits at odd positions from the right (D1, D3, ...) are doubled. -/
def checkDigitOf (payload : List Digit) : Digit :=
  ⟨(10 - lsum true payload.reverse % 10) % 10, by omega⟩

theorem checkDigitOf_valid (p : List Digit) : luhnValid (p ++ [checkDigitOf p]) := by
  simp only [luhnValid, List.reverse_append, List.reverse_singleton, List.singleton_append,
    lsum, contrib, checkDigitOf]
  simp
  omega

/-- A payload followed by a digit is Luhn valid exactly when the digit is the
check digit. -/
theorem luhnValid_iff (p : List Digit) (c : Digit) :
    luhnValid (p ++ [c]) ↔ c = checkDigitOf p := by
  simp only [luhnValid, List.reverse_append, List.reverse_singleton, List.singleton_append,
    lsum, contrib, checkDigitOf]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  constructor
  · intro h; apply Fin.ext; simp; have := c.isLt; omega
  · intro h; subst h; simp; omega

/-! ## IMEI (clause 6.2.1) -/

theorem split3 {α : Type} (A B C : List α) (a b : Nat) (ha : A.length = a) (hb : B.length = b) :
    (A ++ B ++ C).take a = A ∧ ((A ++ B ++ C).drop a).take b = B ∧
    (A ++ B ++ C).drop (a + b) = C := by
  subst ha hb
  rw [List.append_assoc]
  refine ⟨List.take_left' rfl, ?_, ?_⟩
  · rw [List.drop_left' rfl]; exact List.take_left' rfl
  · rw [← List.drop_drop, List.drop_left' rfl, List.drop_left' rfl]


/-- Last digit of the IMEI: either the Luhn check digit or a spare digit. -/
inductive LastDigitMode where
  | checkDigit
  | spareDigit
  deriving DecidableEq

/-- The International Mobile station Equipment Identity: TAC (8 digits), SNR
(6 digits) and the Check Digit / Spare Digit. Each element consists of
decimal digits only. -/
@[req "REQ-23003-6.2.1-001" "REQ-23003-6.2.1-002" "REQ-23003-6.2.1-003"
  "REQ-23003-6.2.1-005"]
structure Imei where
  /-- Type Allocation Code, 8 digits. -/
  tac : Fin (10 ^ 8)
  /-- Serial Number, 6 digits. -/
  snr : Fin (10 ^ 6)
  /-- Check Digit or Spare Digit. -/
  cdsd : Digit
  deriving DecidableEq, Repr

/-- The 14 digits TAC || SNR (the digits covered by the check digit). -/
def payload (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) : List Digit :=
  toFixed 10 8 tac.val ++ toFixed 10 6 snr.val

theorem payload_length (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) :
    (payload tac snr).length = 14 := by simp [payload]

/-- The Luhn check digit of a TAC and SNR. -/
def checkDigit (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) : Digit :=
  checkDigitOf (payload tac snr)

namespace Imei

/-- The 15 digits of the IMEI. -/
def digits (i : Imei) : List Digit := payload i.tac i.snr ++ [i.cdsd]

/-- The IMEI as 15 decimal characters. -/
def toChars (i : Imei) : List Char :=
  decFixed 8 i.tac.val ++ decFixed 6 i.snr.val ++ [i.cdsd.toChar]

/-- Length 8 of the TAC and 6 of the SNR, 15 characters in total. -/
theorem toChars_length (i : Imei) : i.toChars.length = 15 := by simp [toChars]

theorem toChars_eq_digits (i : Imei) : i.toChars = digitsToChars i.digits := by
  simp [toChars, digits, payload, decFixed, digitsToChars]

/-- Reads an IMEI from 15 decimal characters. -/
def parse? (cs : List Char) : Option Imei :=
  if cs.length = 15 then
    match parseDecFixed 8 (cs.take 8), parseDecFixed 6 ((cs.drop 8).take 6),
        Digit.ofChar? (cs.getD 14 ' ') with
    | some t, some s, some c =>
      if h : t < 10 ^ 8 ∧ s < 10 ^ 6 then some ⟨⟨t, h.1⟩, ⟨s, h.2⟩, c⟩ else none
    | _, _, _ => none
  else none

theorem parse?_toChars (i : Imei) : parse? i.toChars = some i := by
  obtain ⟨tac, snr, c⟩ := i
  have hl : (Imei.toChars ⟨tac, snr, c⟩).length = 15 := toChars_length _
  have hs := split3 (decFixed 8 tac.val) (decFixed 6 snr.val) [c.toChar] 8 6 (by simp) (by simp)
  have e1 : (Imei.toChars ⟨tac, snr, c⟩).take 8 = decFixed 8 tac.val := hs.1
  have e2 : ((Imei.toChars ⟨tac, snr, c⟩).drop 8).take 6 = decFixed 6 snr.val := hs.2.1
  have e3 : (Imei.toChars ⟨tac, snr, c⟩).getD 14 ' ' = c.toChar := by
    have h3 : (Imei.toChars ⟨tac, snr, c⟩).drop 14 = [c.toChar] := hs.2.2
    have := congrArg (fun l => l.getD 0 ' ') h3
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this
  simp only [parse?, hl, e1, e2, e3, parseDecFixed_decFixed _ _ tac.isLt,
    parseDecFixed_decFixed _ _ snr.isLt, Digit.ofChar?_toChar]
  simp [tac.isLt, snr.isLt]

theorem toChars_injective : Function.Injective toChars := by
  intro a b h
  have := parse?_toChars a
  rw [h, parse?_toChars] at this
  exact (Option.some.inj this).symm

/-- The IMEI is in check digit form: the last digit is the Luhn check digit. -/
def CheckDigitValid (i : Imei) : Prop := i.cdsd = checkDigit i.tac i.snr

/-- The IMEI is in spare digit form: the last digit is zero. -/
def SpareDigitValid (i : Imei) : Prop := i.cdsd = 0

/-- Well-formedness of the last digit when transmitted by the MS: the check
digit if it is the check digit, zero if it is a spare digit. -/
def WellFormed (m : LastDigitMode) (i : Imei) : Prop :=
  match m with
  | .checkDigit => i.CheckDigitValid
  | .spareDigit => i.SpareDigitValid

/-- Builds the IMEI with its check digit. -/
def ofTacSnr (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) : Imei :=
  ⟨tac, snr, checkDigit tac snr⟩

/-- Builds the IMEI with the spare digit set to zero, as transmitted by the MS. -/
def withSpare (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) : Imei := ⟨tac, snr, 0⟩

/-- Clause 6.2.1: the IMEI as the MS transmits it: a spare digit is set to zero, a
check digit is left as it is. -/
@[req "REQ-23003-6.2.1-006"]
def sentByMs (mode : LastDigitMode) (i : Imei) : Imei :=
  match mode with
  | .spareDigit => { i with cdsd := 0 }
  | .checkDigit => i

theorem withSpare_wellFormed (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) :
    (withSpare tac snr).WellFormed .spareDigit := rfl

theorem ofTacSnr_wellFormed (tac : Fin (10 ^ 8)) (snr : Fin (10 ^ 6)) :
    (ofTacSnr tac snr).WellFormed .checkDigit := rfl

/-- Annex B: the check digit form is exactly the Luhn validity of the 15 digits. -/
theorem checkDigitValid_iff_luhn (i : Imei) : i.CheckDigitValid ↔ luhnValid i.digits :=
  (luhnValid_iff _ _).symm

/-- The check digit is a function of TAC and SNR: within a TAC, the serial
number identifies the equipment, also among IMEIs in check digit form. -/
theorem eq_of_tac_snr {a b : Imei} (ha : a.CheckDigitValid) (hb : b.CheckDigitValid)
    (ht : a.tac = b.tac) (hs : a.snr = b.snr) : a = b := by
  obtain ⟨t, s, c⟩ := a
  obtain ⟨t', s', c'⟩ := b
  simp only at ht hs
  subst ht hs
  simp only [CheckDigitValid] at ha hb
  simp [ha, hb]

/-- Within one TAC, distinct serial numbers give distinct IMEIs. -/
theorem ofTacSnr_injective (tac : Fin (10 ^ 8)) : Function.Injective (ofTacSnr tac) := by
  intro s s' h
  simp only [ofTacSnr, Imei.mk.injEq] at h
  exact h.2.1

/-- Annex B: any single digit error in an IMEI in check digit form is detected
by the Luhn check. -/
theorem single_error_detected (i : Imei) (h : i.CheckDigitValid) (k : Nat) (hk : k < 15)
    (e : Digit) (hne : i.digits[k]'(by simp [digits, payload]; omega) ≠ e) :
    ¬ luhnValid (i.digits.set k e) := by
  apply luhnValid_single_error i.digits ((checkDigitValid_iff_luhn i).1 h) k _ e hne

/-- No other IMEI differs from a valid one by one digit and is also valid. -/
theorem no_single_digit_confusion (i j : Imei) (hi : i.CheckDigitValid) (hj : j.CheckDigitValid)
    (k : Nat) (hk : k < 15) (e : Digit)
    (hne : i.digits[k]'(by simp [digits, payload]; omega) ≠ e)
    (hset : j.digits = i.digits.set k e) : False :=
  single_error_detected i hi k hk e hne
    (hset ▸ (checkDigitValid_iff_luhn j).1 hj)

end Imei

/-- The SNR uniquely identifies each equipment within the TAC, over a
population `equipment` whose IMEI is given by `imei`. -/
@[req "REQ-23003-6.2.1-004"]
def SnrUniqueWithinTac {E : Type} (equipment : List E) (imei : E → Imei) : Prop :=
  ∀ a ∈ equipment, ∀ b ∈ equipment, (imei a).tac = (imei b).tac →
    (imei a).snr = (imei b).snr → a = b

/-! ## IMEISV (clause 6.2.2) -/

/-- The IMEISV: TAC (8 digits), SNR (6 digits), SVN (2 digits). -/
@[req "REQ-23003-6.2.2-001" "REQ-23003-6.2.2-002" "REQ-23003-6.2.2-003"
  "REQ-23003-6.2.2-005" "REQ-23003-6.2.2-006" "REQ-23003-6.2.2-007"]
structure Imeisv where
  tac : Fin (10 ^ 8)
  snr : Fin (10 ^ 6)
  svn : Fin (10 ^ 2)
  deriving DecidableEq, Repr

namespace Imeisv

/-- The IMEISV as 16 decimal characters. -/
def toChars (v : Imeisv) : List Char :=
  decFixed 8 v.tac.val ++ decFixed 6 v.snr.val ++ decFixed 2 v.svn.val

/-- Lengths 8, 6 and 2 digits. -/
theorem toChars_length (v : Imeisv) : v.toChars.length = 16 := by simp [toChars]

/-- Reads an IMEISV from 16 decimal characters. -/
def parse? (cs : List Char) : Option Imeisv :=
  if cs.length = 16 then
    match parseDecFixed 8 (cs.take 8), parseDecFixed 6 ((cs.drop 8).take 6),
        parseDecFixed 2 (cs.drop 14) with
    | some t, some s, some n =>
      if h : t < 10 ^ 8 ∧ s < 10 ^ 6 ∧ n < 10 ^ 2 then some ⟨⟨t, h.1⟩, ⟨s, h.2.1⟩, ⟨n, h.2.2⟩⟩
      else none
    | _, _, _ => none
  else none

theorem parse?_toChars (v : Imeisv) : parse? v.toChars = some v := by
  obtain ⟨tac, snr, svn⟩ := v
  have hl : (Imeisv.toChars ⟨tac, snr, svn⟩).length = 16 := toChars_length _
  have hs := split3 (decFixed 8 tac.val) (decFixed 6 snr.val) (decFixed 2 svn.val) 8 6
    (by simp) (by simp)
  have e1 : (Imeisv.toChars ⟨tac, snr, svn⟩).take 8 = decFixed 8 tac.val := hs.1
  have e2 : ((Imeisv.toChars ⟨tac, snr, svn⟩).drop 8).take 6 = decFixed 6 snr.val := hs.2.1
  have e3 : (Imeisv.toChars ⟨tac, snr, svn⟩).drop 14 = decFixed 2 svn.val := hs.2.2
  simp only [parse?, hl, e1, e2, e3, parseDecFixed_decFixed _ _ tac.isLt,
    parseDecFixed_decFixed _ _ snr.isLt, parseDecFixed_decFixed _ _ svn.isLt]
  simp [tac.isLt, snr.isLt, svn.isLt]

theorem toChars_injective : Function.Injective toChars := by
  intro a b h
  have := parse?_toChars a
  rw [h, parse?_toChars] at this
  exact (Option.some.inj this).symm

/-- The check digit of the IMEISV: computed on the 14 most significant digits,
the SVN is ignored. -/
def checkDigit (v : Imeisv) : Digit := Equipment.checkDigit v.tac v.snr

/-- The check digit is not applied to the SVN. -/
theorem checkDigit_indep_svn (v : Imeisv) (n : Fin (10 ^ 2)) :
    checkDigit { v with svn := n } = checkDigit v := rfl

/-- Software Version Number 99 is reserved for future use. -/
def svnReserved : Fin (10 ^ 2) := ⟨99, by decide⟩

/-- An SVN that a manufacturer may allocate. -/
def SvnAllocatable (v : Imeisv) : Prop := v.svn ≠ svnReserved

/-- The same ME seen as an IMEI. -/
def toImei (v : Imeisv) : Imei := Imei.ofTacSnr v.tac v.snr

/-- Clause 6.3: for a given ME, the combination of TAC and SNR of the IMEI is
the same as the one of the IMEISV. -/
@[req "REQ-23003-6.3-002"]
def SameEquipment (i : Imei) (v : Imeisv) : Prop := i.tac = v.tac ∧ i.snr = v.snr

end Imeisv

/-- The SNR uniquely identifies each equipment within each TAC, over a
population `equipment` whose IMEISV is given by `imeisv`. -/
@[req "REQ-23003-6.2.2-004"]
def SvSnrUniqueWithinTac {E : Type} (equipment : List E) (imeisv : E → Imeisv) : Prop :=
  ∀ a ∈ equipment, ∀ b ∈ equipment, (imeisv a).tac = (imeisv b).tac →
    (imeisv a).snr = (imeisv b).snr → a = b

/-- The IMEISV of an ME with the given IMEI and software version. -/
@[req "REQ-23003-6.3-002"]
def Imei.withSvn (i : Imei) (n : Fin (10 ^ 2)) : Imeisv := ⟨i.tac, i.snr, n⟩

theorem Imei.withSvn_sameEquipment (i : Imei) (n : Fin (10 ^ 2)) :
    Imeisv.SameEquipment i (i.withSvn n) := ⟨rfl, rfl⟩

theorem Imeisv.toImei_sameEquipment (v : Imeisv) : Imeisv.SameEquipment v.toImei v := ⟨rfl, rfl⟩

/-! ## Allocation principles (clause 6.3) -/

/-- Serial numbers are allocated in sequential order: each one follows the
previous one. -/
@[req "REQ-23003-6.3-001"]
def SequentialAllocation : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b = a + 1 ∧ SequentialAllocation (b :: t)

theorem SequentialAllocation.lt_of_mem : ∀ (a : Nat) (t : List Nat),
    SequentialAllocation (a :: t) → ∀ x ∈ t, a < x
  | _, [], _, x, hx => by simp at hx
  | a, b :: t, ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := SequentialAllocation.lt_of_mem b t h2 x hx
      omega

/-- Sequential allocation never repeats a serial number. -/
theorem SequentialAllocation.nodup : ∀ (l : List Nat), SequentialAllocation l → l.Nodup
  | [] , _ => List.nodup_nil
  | a :: t, h => by
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · have := SequentialAllocation.lt_of_mem a t h a hm
      omega
    · cases t with
      | nil => exact List.nodup_nil
      | cons b t' => exact SequentialAllocation.nodup _ h.2

/-! ## Permanent Equipment Identifier (clause 6.4) -/

/-- The PEI type: in this release an IMEI or IMEISV, a MAC address or an IEEE
EUI-64. -/
@[req "REQ-23003-6.4-001"]
inductive PeiType where
  | imei
  | imeisv
  | macAddress
  | eui64
  deriving DecidableEq, Repr

/-- The PEI: a type and a value that depends on the type. The MAC address is a
48-bit identifier (RFC 7042) and the EUI-64 a 64-bit identifier. -/
@[req "REQ-23003-6.4-001"]
inductive Pei where
  | imei (i : Imei)
  | imeisv (v : Imeisv)
  | macAddress (m : Fin (2 ^ 48))
  | eui64 (e : Fin (2 ^ 64))
  deriving DecidableEq, Repr

/-- The type of a PEI. -/
def Pei.type : Pei → PeiType
  | .imei _ => .imei
  | .imeisv _ => .imeisv
  | .macAddress _ => .macAddress
  | .eui64 _ => .eui64

/-- The type of a PEI determines the kind of its value: PEIs of different
types are different. -/
theorem Pei.type_injective_on_constructors (i : Imei) (v : Imeisv) :
    Pei.imei i ≠ Pei.imeisv v := by intro h; cases h

/-! ## Examples and tests (annex B) -/

/-- The annex B worked example: TAC 26053179, SNR 311383. -/
def exampleTac : Fin (10 ^ 8) := ⟨26053179, by decide⟩
def exampleSnr : Fin (10 ^ 6) := ⟨311383, by decide⟩

example : (checkDigit exampleTac exampleSnr).val = 7 := by decide

example : String.ofList (Imei.ofTacSnr exampleTac exampleSnr).toChars = "260531793113837" := by
  decide

example : (Imei.ofTacSnr exampleTac exampleSnr).CheckDigitValid := rfl

example : luhnValid (Imei.ofTacSnr exampleTac exampleSnr).digits := by decide

example : Imei.parse? "260531793113837".toList = some (Imei.ofTacSnr exampleTac exampleSnr) := by
  decide

example : String.ofList (Imei.ofTacSnr exampleTac exampleSnr |>.withSvn ⟨1, by decide⟩).toChars =
    "2605317931138301" := by decide

#guard (Imei.ofTacSnr exampleTac exampleSnr).toChars.length == 15
#guard (checkDigit exampleTac exampleSnr).val == 7
#guard (Imei.withSpare exampleTac exampleSnr).cdsd.val == 0

end FiveGLean.TS23003.Equipment
