/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Kdf

/-!
# TS 33.501 clause 6.1.1: serving network name and anchor key binding

The serving network name is the service code `5G`, the separator `:` and the
SN Id (the home-network format of the SN Id is that of TS 24.501 clause
9.12.1 and is an input here). The theorems show that the name is what binds the
anchor key K_SEAF to the serving network: two different names always give two
different KDF input strings for K_SEAF.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto FiveGLean.Crypto.Kdf

/-- The service code of the serving network name. -/
def serviceCode : String := "5G"

/-- The serving network name as built by the UE, from the SN Id of the network it
is authenticating to. -/
@[req "REQ-33501-6.1.1.4.2-001" "REQ-33501-6.1.1.4.2-003" "REQ-33501-6.1.1.4.2-004"
  "REQ-33501-6.1.1.4.2-002"]
def ueServingNetworkName (snId : String) : String := serviceCode ++ ":" ++ snId

/-- The serving network name as built by the SEAF, from the SN Id of the serving
network to which the AUSF sends the authentication data. -/
@[req "REQ-33501-6.1.1.4.3-001" "REQ-33501-6.1.1.4.3-003" "REQ-33501-6.1.1.4.3-004"
  "REQ-33501-6.1.1.4.3-002"]
def seafServingNetworkName (snId : String) : String := serviceCode ++ ":" ++ snId

/-- UE and SEAF build the same name from the same SN Id. -/
theorem ue_seaf_same_name (snId : String) :
    ueServingNetworkName snId = seafServingNetworkName snId := rfl

/-- The name determines the SN Id. -/
theorem servingNetworkName_injective {a b : String}
    (h : seafServingNetworkName a = seafServingNetworkName b) : a = b := by
  unfold seafServingNetworkName at h
  exact String.append_right_inj _ |>.mp h

/-- With one parameter, the KDF input string determines the parameter. -/
theorem inputString_single_inj (fc p q : List UInt8)
    (h : inputString fc [p] = inputString fc [q]) : p = q := by
  simp only [inputString, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_cancel_left_eq] at h
  exact (List.append_inj' h (by simp [len16])).1

private theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    rw [ih]
    have h' : i < bs.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons h']
    simp [ByteArray.get!]
    exact getElem!_pos bs.data i h
  | case2 i r h =>
    have : bs.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le this]

/-- The UTF-8 octets determine the string. -/
theorem utf8_inj {a b : String} (h : utf8 a = utf8 b) : a = b := by
  have ht : ∀ x y : ByteArray, x.toList = y.toList → x = y := by
    intro x y e
    simp only [ByteArray.toList, toList_loop, List.reverse_nil, List.nil_append,
      List.drop_zero] at e
    exact ByteArray.ext (Array.ext' e)
  exact String.toByteArray_inj.mp (ht _ _ h)

/-- K_AUSF with the serving network name of clause 6.1.1.4 built from the SN Id (A.2). -/
@[req "REQ-33501-A.2-008"]
def kausfForSnId (ck ik : List UInt8) (snId : String) (sqnXorAk : List UInt8) : List UInt8 :=
  kausf ck ik (utf8 (ueServingNetworkName snId)) sqnXorAk

/-- RES* with the serving network name of clause 6.1.1.4 (A.4). -/
@[req "REQ-33501-A.4-003"]
def resStarForSnId (ck ik : List UInt8) (snId : String) (rand res : List UInt8) : List UInt8 :=
  resStar ck ik (utf8 (seafServingNetworkName snId)) rand res

/-- K_SEAF with the serving network name of clause 6.1.1.4 (A.6). -/
@[req "REQ-33501-A.6-006"]
def kseafForSnId (kAusf : List UInt8) (snId : String) : List UInt8 :=
  kseaf kAusf (utf8 (seafServingNetworkName snId))

/-- Implicit key authentication of the serving network identifier: the UE takes the identifier
as authenticated when what the network protects (`verifiesUnder`) verifies under the K_SEAF
that the UE derives with that identifier. -/
@[req "REQ-33501-5.1.2-003"]
def ueAuthenticatesServingNetwork (verifiesUnder : List UInt8 → Bool) (kAusf : List UInt8)
    (snId : String) : Bool :=
  verifiesUnder (kseafForSnId kAusf snId)

/-- Anchor key binding: two different serving network names give different KDF
input strings for K_SEAF, so K_SEAF is specific to the serving network (up to
collisions of HMAC-SHA-256). -/
theorem kseaf_input_binds_name (a b : String)
    (h : inputString [0x6C] [utf8 a] = inputString [0x6C] [utf8 b]) : a = b :=
  utf8_inj (inputString_single_inj _ _ _ h)

/-- K_SEAF is derived with the serving network name in the KDF input, and that input
determines the name. -/
@[req "REQ-33501-6.1.1.3-001" "REQ-33501-6.1.1.3-004"]
theorem kseaf_binds_name (kausfKey : List UInt8) (a b : String) :
    kseaf kausfKey (utf8 a) = kdf kausfKey [fcKseaf] [utf8 a] ∧
      (inputString [fcKseaf] [utf8 a] = inputString [fcKseaf] [utf8 b] → a = b) :=
  ⟨rfl, fun h => kseaf_input_binds_name a b h⟩

/-- A parameter block `P || L` determines `P`: the total lengths fix the length of `P`,
so no bound on the parameter length is needed. -/
theorem block_inj {p q : List UInt8} (h : p ++ len16 p.length = q ++ len16 q.length) : p = q := by
  have hl := congrArg List.length h
  simp only [List.length_append, len16, List.length_cons, List.length_nil] at hl
  exact (List.append_inj h (by omega)).1

/-- The first parameter of the KDF input string is determined by the string when the other
parameters are fixed. -/
theorem inputString_first_inj (fc p q : List UInt8) (rest : List (List UInt8))
    (h : inputString fc (p :: rest) = inputString fc (q :: rest)) : p = q := by
  simp only [inputString, List.flatMap_cons, List.append_cancel_left_eq,
    List.append_cancel_right_eq] at h
  exact block_inj h

/-- K_AUSF is bound to the serving network name as K_SEAF is (clause A.2: the name is the
first parameter): different names give different KDF input strings. -/
theorem kausf_input_binds_name (a b : String) (sqnXorAk : List UInt8)
    (h : inputString [fcKausf] [utf8 a, sqnXorAk] = inputString [fcKausf] [utf8 b, sqnXorAk]) :
    a = b :=
  utf8_inj (inputString_first_inj _ _ _ _ h)

/-- RES* is bound to the serving network name (clause A.4). -/
theorem resStar_input_binds_name (a b : String) (rand res : List UInt8)
    (h : inputString [fcResStar] [utf8 a, rand, res] =
      inputString [fcResStar] [utf8 b, rand, res]) : a = b :=
  utf8_inj (inputString_first_inj _ _ _ _ h)

/-- From the SN Id to the K_AUSF input: different SN Ids of the serving network give
different inputs for the three serving network bound values. -/
theorem snId_binds_kausf (a b : String) (sqnXorAk : List UInt8)
    (h : inputString [fcKausf] [utf8 (ueServingNetworkName a), sqnXorAk] =
      inputString [fcKausf] [utf8 (ueServingNetworkName b), sqnXorAk]) : a = b :=
  servingNetworkName_injective (utf8_inj (inputString_first_inj _ _ _ _ h))

end FiveGLean.TS33501
