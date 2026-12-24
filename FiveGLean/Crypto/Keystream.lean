/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Aes
import FiveGLean.Crypto.Snow3G
import FiveGLean.Crypto.Zuc

/-!
# The LENGTH input of the ciphering algorithms

TS 33.501 clause D.2.1.1: the LENGTH input only sets how much keystream is produced. This is
stated for the generators of NEA0, 128-NEA1 (SNOW 3G), 128-NEA2 (AES in counter mode) and
128-NEA3 (ZUC).
-/

namespace FiveGLean.Crypto

theorem snow3g_words_prefix (m n : Nat) (h : m ≤ n) (st : Snow3G.State) :
    Snow3G.words m st = (Snow3G.words n st).take m := by
  induction m generalizing n st with
  | zero => simp [Snow3G.words]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [Snow3G.words, ← ih n (by omega)]

/-- LENGTH affects only the length of the keystream, not the bits in it: for every ciphering
algorithm a shorter keystream is a prefix of a longer one with the same inputs. -/
@[req "REQ-33501-D.2.1.1-003"]
theorem keystream_length_prefix (m n : Nat) (h : m ≤ n) :
    Zuc.nea0Keystream m = (Zuc.nea0Keystream n).take m ∧
      (∀ key iv, Snow3G.keystream key iv m = (Snow3G.keystream key iv n).take m) ∧
      (∀ key ctr, Aes.ctrKeystream key ctr m = (Aes.ctrKeystream key ctr n).take m) ∧
      (∀ key iv, Zuc.keystreamBytes key iv m = (Zuc.keystreamBytes key iv n).take m) := by
  refine ⟨?_, fun key iv => ?_, fun key ctr => Aes.ctrKeystream_prefix key ctr m n h,
    fun key iv => Zuc.keystreamBytes_prefix key iv m n h⟩
  · simp [Zuc.nea0Keystream, Nat.min_eq_left h]
  · exact snow3g_words_prefix m n h _

end FiveGLean.Crypto
