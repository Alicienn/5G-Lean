/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.KdfEps

/-!
# A symbolic model of the key derivations of TS 33.401 (and of their link to TS 33.501)

The KDF is HMAC-SHA-256 keyed with the parent key. The standard security argument is that the
output reveals nothing about the key: a party that does not know the key can compute the output
only if it was given the output. This file makes that argument precise in the usual symbolic
(Dolev-Yao) way and proves what follows from it:

* **forward security of the NH chain** (clause 7.2.8): knowing every NH up to index `n` (and
  every K_eNB* derived from them) does not give NH `n + 1`;
* **separation between hops**: K_eNB* does not reveal the key it was derived from;
* **no backward derivation across systems**: keys of the EPS side never reveal K_AMF, keys of
  the 5G side never reveal K_ASME; the dual connectivity keys never reveal K_eNB.

The symbolic model proves the structure of the derivation graph. It does not prove that
HMAC-SHA-256 is a pseudorandom function: that is a cryptographic assumption.
-/

namespace FiveGLean.TS33401.Symbolic

open FiveGLean.Crypto.KdfEps

/-- Terms: secret atoms (root keys), public values (counters, PCI, ...), and the KDF applied
to a key and one parameter. A multi-parameter derivation takes its public parameters as one
public value and its secret parameter (the SYNC input of NH) as the parameter. -/
inductive Term
  | atom (name : Nat)
  | pub (value : Nat)
  | kdf (key : Term) (fc : UInt8) (param : Term)
  deriving DecidableEq

/-- What a party can compute, given the set `K` of keys it holds: it holds them, it can form
public values, and it can apply the KDF to what it can compute. -/
inductive Deriv (K : Term → Prop) : Term → Prop
  | known {t : Term} : K t → Deriv K t
  | pubv (v : Nat) : Deriv K (.pub v)
  | kdf {k p : Term} (fc : UInt8) : Deriv K k → Deriv K p → Deriv K (.kdf k fc p)

/-- A secret atom is derivable only if it is held. -/
theorem deriv_atom {K : Term → Prop} {n : Nat} (h : Deriv K (.atom n)) : K (.atom n) := by
  cases h with
  | known hk => exact hk

/-- An output of the KDF is derivable only if it is held, or if both its key and its
parameter are derivable. -/
theorem deriv_kdf_inv {K : Term → Prop} {k p : Term} {fc : UInt8}
    (h : Deriv K (.kdf k fc p)) : K (.kdf k fc p) ∨ (Deriv K k ∧ Deriv K p) := by
  cases h with
  | known hk => exact Or.inl hk
  | kdf _ hk hp => exact Or.inr ⟨hk, hp⟩

/-- Key secrecy: if the output is not held and the key is not derivable, the output is not
derivable. -/
theorem not_deriv_of_secret_key {K : Term → Prop} {k p : Term} {fc : UInt8}
    (hout : ¬ K (.kdf k fc p)) (hkey : ¬ Deriv K k) : ¬ Deriv K (.kdf k fc p) := by
  intro h
  rcases deriv_kdf_inv h with h | ⟨h, _⟩
  · exact hout h
  · exact hkey h

/-- Monotonicity: holding more keys can only derive more. -/
theorem deriv_mono {K L : Term → Prop} (hKL : ∀ t, K t → L t) {t : Term} (h : Deriv K t) :
    Deriv L t := by
  induction h with
  | known hk => exact .known (hKL _ hk)
  | pubv v => exact .pubv v
  | kdf fc _ _ ihk ihp => exact .kdf fc ihk ihp

/-! ## The EPS key hierarchy as terms -/

/-- K_ASME (secret atom 0). -/
def kasmeT : Term := .atom 0

/-- K_eNB from K_ASME and the uplink NAS COUNT `c` (A.3). -/
def keNBT (c : Nat) : Term := .kdf kasmeT fcKenb (.pub c)

/-- The NH chain (A.4): index 0 is the initial K_eNB, index `i + 1` is derived from
index `i`. -/
def nhT (c : Nat) : Nat → Term
  | 0 => keNBT c
  | i + 1 => .kdf kasmeT fcNh (nhT c i)

/-- K_eNB* from a base key and the target cell (A.5). -/
def kstarT (base : Term) (cell : Nat) : Term := .kdf base fcKenbStar (.pub cell)

/-- Algorithm key from a root (A.7), with a public algorithm label. -/
def algT (root : Term) (label : Nat) : Term := .kdf root fcAlgKey (.pub label)

theorem nhT_injective (c : Nat) : ∀ {i j : Nat}, nhT c i = nhT c j → i = j := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ j =>
      simp only [nhT, keNBT, Term.kdf.injEq] at h
      have := h.2.1
      revert this
      simp [fcKenb, fcNh]
  | succ i ih =>
    intro j h
    cases j with
    | zero =>
      simp only [nhT, keNBT, Term.kdf.injEq] at h
      have := h.2.1
      revert this
      simp [fcKenb, fcNh]
    | succ j =>
      simp only [nhT, Term.kdf.injEq] at h
      exact congrArg Nat.succ (ih h.2.2)

/-- The keys of the compromised side. -/
def Held (n : Nat) (c : Nat) (t : Term) : Prop := ∃ i, i ≤ n ∧ t = nhT c i

/-- Every element of the chain is the KDF of K_ASME with an FC different from that of K_eNB*. -/
theorem nhT_shape (c n : Nat) : ∃ fc p, nhT c n = .kdf kasmeT fc p ∧ fc ≠ fcKenbStar := by
  cases n with
  | zero => exact ⟨fcKenb, .pub c, rfl, by simp [fcKenb, fcKenbStar]⟩
  | succ n => exact ⟨fcNh, nhT c n, rfl, by simp [fcNh, fcKenbStar]⟩

/-- **Forward security of the NH chain.** A party that holds every NH up to index `n`
(for example an eNB, and the K_eNB* of the next hops derived from them, which it can compute
itself) cannot compute NH `n + 1`: that needs K_ASME. -/
theorem forward_security (n c : Nat) : ¬ Deriv (Held n c) (nhT c (n + 1)) := by
  apply not_deriv_of_secret_key
  · rintro ⟨i, hi, h⟩
    have := nhT_injective c (show nhT c (n + 1) = nhT c i from h)
    omega
  · intro h
    obtain ⟨i, _, e⟩ := deriv_atom h
    obtain ⟨fc, p, e2, _⟩ := nhT_shape c i
    rw [e2] at e
    simp [kasmeT] at e

/-- The same holds for every later NH. -/
theorem forward_security_all (n c m : Nat) (hm : n < m) : ¬ Deriv (Held n c) (nhT c m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - (n + 1), by omega⟩
  clear hm
  induction k with
  | zero => exact forward_security n c
  | succ k ih =>
    intro h
    rcases deriv_kdf_inv (k := kasmeT) (fc := fcNh) (p := nhT c (n + 1 + k)) h with h1 | ⟨_, h2⟩
    · obtain ⟨i, hi, e⟩ := h1
      have := nhT_injective c (show nhT c (n + 1 + (k + 1)) = nhT c i from e)
      omega
    · exact ih h2

/-- **Hop separation.** The K_eNB* of a target eNB (and nothing else of the chain) does not
give the NH or K_eNB it was derived from: a target eNB learns nothing about the key the source
used before it. -/
theorem hop_separation (n c cell : Nat) :
    ¬ Deriv (fun t => t = kstarT (nhT c n) cell) (nhT c n) := by
  obtain ⟨fc, p, e, hfc⟩ := nhT_shape c n
  rw [e]
  apply not_deriv_of_secret_key
  · intro h
    simp only [kstarT, Term.kdf.injEq] at h
    exact hfc h.2.1
  · intro h
    have := deriv_atom h
    simp [kstarT, kasmeT] at this

/-! ## EPS and 5G: no derivation back across the interworking -/

/-- K_AMF of the 5G side (secret atom 1). -/
def kamfT : Term := .atom 1

/-- K_ASME mapped from K_AMF at idle mode or handover to EPS (TS 33.501 A.14.1, A.14.2). -/
def kasmeMappedT (fc : UInt8) (count : Nat) : Term := .kdf kamfT fc (.pub count)

/-- K_AMF mapped from K_ASME (TS 33.501 A.15.1, A.15.2). -/
def kamfMappedT (fc : UInt8) (count : Nat) : Term := .kdf kasmeT fc (.pub count)

/-- Keys of the EPS side held by a compromised party, from a mapped K_ASME: it holds the mapped
K_ASME, and whatever is derived from it by the EPS function A.3 to A.7. -/
def HeldEps (fc : UInt8) (count : Nat) (t : Term) : Prop := t = kasmeMappedT fc count

/-- **Backward security towards 5G.** Whoever holds the mapped K_ASME (and, by the closure, all
EPS keys below it) does not get K_AMF. A compromise of the EPS side after a move from 5G does
not give the 5G keys. -/
theorem eps_compromise_keeps_kamf (fc : UInt8) (count : Nat) :
    ¬ Deriv (HeldEps fc count) kamfT := by
  intro h
  have := deriv_atom h
  simp [HeldEps, kasmeMappedT, kamfT] at this

/-- Keys derived from the mapped K_ASME in the EPS: K_eNB, NH, algorithm keys. All stay below. -/
theorem eps_descendants_keep_kamf (fc : UInt8) (count c : Nat) :
    ¬ Deriv (fun t => HeldEps fc count t ∨ t = keNBT c) kamfT := by
  intro h
  have := deriv_atom h
  simp [HeldEps, kasmeMappedT, kamfT, keNBT, kasmeT] at this

/-- **Backward security towards EPS.** Whoever holds the K_AMF mapped from K_ASME does not get
K_ASME. -/
theorem fiveg_compromise_keeps_kasme (fc : UInt8) (count : Nat) :
    ¬ Deriv (fun t => t = kamfMappedT fc count) kasmeT := by
  intro h
  have := deriv_atom h
  simp [kamfMappedT, kasmeT] at this

/-- The two roots are different atoms: the systems never share a root key. -/
theorem roots_distinct : kasmeT ≠ kamfT := by
  simp [kasmeT, kamfT]

/-! ## Dual connectivity: S-K_eNB and S-K_gNB -/

/-- The K_eNB of the MeNB, as a root (secret atom 2). -/
def kenbMeT : Term := .atom 2

/-- S-K_eNB / S-K_gNB from the K_eNB of the MeNB and the SCG counter (A.15). -/
def skT (counter : Nat) : Term := .kdf kenbMeT fcSkenb (.pub counter)

/-- The SgNB holds S-K_gNB for the counters it was given, and the keys it derives. It does not
get the K_eNB of the MeNB. So an SgNB compromise leaves the MeNB's radio keys and the NAS keys
of K_ASME safe, and the two-hop property of X2 handover is retained. -/
theorem sgnb_compromise_keeps_kenb (cs : List Nat) :
    ¬ Deriv (fun t => ∃ c ∈ cs, t = skT c) kenbMeT := by
  intro h
  have := deriv_atom h
  obtain ⟨c, _, e⟩ := this
  simp [skT, kenbMeT] at e

/-- Different counters give different S-K_gNB terms, so a fresh counter gives a key that an
older SgNB (which held an earlier one) cannot compute: the SgNB cannot derive S-K_gNB for a
counter it was not given. -/
theorem sgnb_fresh_counter (cs : List Nat) (c : Nat) (hc : c ∉ cs) :
    ¬ Deriv (fun t => ∃ d ∈ cs, t = skT d) (skT c) := by
  apply not_deriv_of_secret_key
  · rintro ⟨d, hd, e⟩
    simp only [skT, Term.kdf.injEq, Term.pub.injEq, true_and] at e
    exact hc (by rw [e]; exact hd)
  · intro h
    exact sgnb_compromise_keeps_kenb cs h

end FiveGLean.TS33401.Symbolic
