import FiveGLean.ASN1.Schema

/-!
# Decidable equality of ASN.1 values

`Val` is a nested inductive type, for which `deriving DecidableEq` is not available. The
structural comparison below is proved to decide equality, so that states holding decoded messages
can be compared by `decide`.
-/

namespace FiveGLean.ASN1.Val

mutual

/-- Structural comparison of two values. -/
def eqb : Val → Val → Bool
  | .bool a, .bool b => decide (a = b)
  | .null, .null => true
  | .int a, .int b => decide (a = b)
  | .enum a, .enum b => decide (a = b)
  | .bits a, .bits b => decide (a = b)
  | .octets a, .octets b => decide (a = b)
  | .chars a, .chars b => decide (a = b)
  | .seq a c, .seq b d => eqbOpts a b && eqbOpts c d
  | .seqOf a, .seqOf b => eqbList a b
  | .choice i a, .choice j b => decide (i = j) && eqb a b
  | .open a, .open b => decide (a = b)
  | _, _ => false

/-- `eqb` on lists. -/
def eqbList : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => eqb a b && eqbList as bs
  | _, _ => false

/-- `eqb` on lists of optional values. -/
def eqbOpts : List (Option Val) → List (Option Val) → Bool
  | [], [] => true
  | none :: as, none :: bs => eqbOpts as bs
  | some a :: as, some b :: bs => eqb a b && eqbOpts as bs
  | _, _ => false

end

mutual

theorem eq_of_eqb : ∀ a b : Val, eqb a b = true → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp [eqb] at h
    case bool => rw [h]
    case null => rfl
    case int => rw [h]
    case enum => rw [h]
    case bits => rw [h]
    case octets => rw [h]
    case chars => rw [h]
    case seq a c b d => rw [eq_of_eqbOpts a b h.1, eq_of_eqbOpts c d h.2]
    case seqOf a b => rw [eq_of_eqbList a b h]
    case choice i a j b => rw [h.1, eq_of_eqb a b h.2]
    case «open» => rw [h]

theorem eq_of_eqbList : ∀ a b : List Val, eqbList a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp [eqbList] at h
    rw [eq_of_eqb a b h.1, eq_of_eqbList as bs h.2]
  | [], _ :: _, h => by simp [eqbList] at h
  | _ :: _, [], h => by simp [eqbList] at h

theorem eq_of_eqbOpts : ∀ a b : List (Option Val), eqbOpts a b = true → a = b
  | [], [], _ => rfl
  | none :: as, none :: bs, h => by
    simp [eqbOpts] at h
    rw [eq_of_eqbOpts as bs h]
  | some a :: as, some b :: bs, h => by
    simp [eqbOpts] at h
    rw [eq_of_eqb a b h.1, eq_of_eqbOpts as bs h.2]
  | [], _ :: _, h => by simp [eqbOpts] at h
  | _ :: _, [], h => by simp [eqbOpts] at h
  | none :: _, some _ :: _, h => by simp [eqbOpts] at h
  | some _ :: _, none :: _, h => by simp [eqbOpts] at h

end

mutual

theorem eqb_refl : ∀ a : Val, eqb a a = true
  | .bool _ => by simp [eqb]
  | .null => by simp [eqb]
  | .int _ => by simp [eqb]
  | .enum _ => by simp [eqb]
  | .bits _ => by simp [eqb]
  | .octets _ => by simp [eqb]
  | .chars _ => by simp [eqb]
  | .seq a c => by simp [eqb, eqbOpts_refl a, eqbOpts_refl c]
  | .seqOf a => by simp [eqb, eqbList_refl a]
  | .choice _ a => by simp [eqb, eqb_refl a]
  | .open _ => by simp [eqb]

theorem eqbList_refl : ∀ a : List Val, eqbList a a = true
  | [] => by simp [eqbList]
  | a :: as => by simp [eqbList, eqb_refl a, eqbList_refl as]

theorem eqbOpts_refl : ∀ a : List (Option Val), eqbOpts a a = true
  | [] => by simp [eqbOpts]
  | none :: as => by simp [eqbOpts, eqbOpts_refl as]
  | some a :: as => by simp [eqbOpts, eqb_refl a, eqbOpts_refl as]

end

instance : DecidableEq Val := fun a b =>
  decidable_of_iff (eqb a b = true) ⟨eq_of_eqb a b, fun h => h ▸ eqb_refl a⟩

end FiveGLean.ASN1.Val
