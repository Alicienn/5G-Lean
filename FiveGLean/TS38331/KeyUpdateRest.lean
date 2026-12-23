/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.7: which key feeds which

The derivations themselves belong to TS 33.501 and are modelled as abstract
functions; what is fixed here is which key feeds which.
-/

namespace FiveGLean.TS38331.KeyUpdateRest

open FiveGLean.Spec

/-- Keys as the chain of derivations that produced them. -/
inductive Key where
  | root (n : Nat)
  | derived (from_ : Key) (parameter : Nat) (label : String)
  deriving Repr, DecidableEq

structure Algorithms where
  ciphering : Nat
  integrity : Nat
  deriving Repr, DecidableEq

structure AsKeys where
  kgnb : Key
  ncc : Nat
  rrcEnc : Key
  upEnc : Key
  rrcInt : Key
  upInt : Key
  deriving Repr, DecidableEq

/-- `KgNB` from the current one or the next hop, and the NCC it replaces. -/
@[req "REQ-38331-5.3.5.7-013" "REQ-38331-5.3.5.7-014" "REQ-38331-5.3.5.7-015"
  "REQ-38331-5.3.5.7-016"]
def update (base : Key) (ncc : Nat) (a : Algorithms) : AsKeys :=
  let kgnb := Key.derived base ncc "KgNB"
  { kgnb, ncc
    rrcEnc := .derived kgnb a.ciphering "KRRCenc"
    upEnc := .derived kgnb a.ciphering "KUPenc"
    rrcInt := .derived kgnb a.integrity "KRRCint"
    upInt := .derived kgnb a.integrity "KUPint" }

structure SecondaryKeys where
  skgnb : Key
  rrcEnc : Key
  upEnc : Key
  rrcInt : Key
  upInt : Key
  deriving Repr, DecidableEq

/-- The secondary key from `KgNB` and `sk-Counter`, with the algorithms of the
bearers it protects. -/
@[req "REQ-38331-5.3.5.7-017" "REQ-38331-5.3.5.7-018" "REQ-38331-5.3.5.7-019"]
def secondary (kgnb : Key) (skCounter : Nat) (a : Algorithms) : SecondaryKeys :=
  let sk := Key.derived kgnb skCounter "S-KgNB"
  { skgnb := sk
    rrcEnc := .derived sk a.ciphering "KRRCenc"
    upEnc := .derived sk a.ciphering "KUPenc"
    rrcInt := .derived sk a.integrity "KRRCint"
    upInt := .derived sk a.integrity "KUPint" }

/-- A new counter value gives a new secondary key. -/
theorem secondary_key_changes_with_counter (k : Key) (a : Algorithms) (m n : Nat) (h : m ≠ n) :
    (secondary k m a).skgnb ≠ (secondary k n a).skgnb := by
  simp [secondary, h]

/-! ## Examples -/

#guard (update (.root 1) 2 ⟨1, 2⟩).ncc = 2

end FiveGLean.TS38331.KeyUpdateRest
