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
@[req "REQ-33501-6.1.1.4.2-002" "REQ-33501-6.1.1.4.3-002"]
def serviceCode : String := "5G"

/-- The serving network name as built by the UE, from the SN Id of the network it
is authenticating to. -/
@[req "REQ-33501-6.1.1.4.2-001" "REQ-33501-6.1.1.4.2-003" "REQ-33501-6.1.1.4.2-004"]
def ueServingNetworkName (snId : String) : String := serviceCode ++ ":" ++ snId

/-- The serving network name as built by the SEAF, from the SN Id of the serving
network to which the AUSF sends the authentication data. -/
@[req "REQ-33501-6.1.1.4.3-001" "REQ-33501-6.1.1.4.3-003" "REQ-33501-6.1.1.4.3-004"]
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

/-- Anchor key binding: two different serving network names give different KDF
input strings for K_SEAF, so K_SEAF is specific to the serving network (up to
collisions of HMAC-SHA-256). -/
@[req "REQ-33501-6.1.1.3-001" "REQ-33501-6.1.1.3-004"]
theorem kseaf_input_binds_name (a b : String)
    (h : inputString [0x6C] [utf8 a] = inputString [0x6C] [utf8 b]) : a = b := by
  have h' := inputString_single_inj _ _ _ h
  have ht : ∀ x y : ByteArray, x.toList = y.toList → x = y := by
    intro x y e
    simp only [ByteArray.toList, toList_loop, List.reverse_nil, List.nil_append,
      List.drop_zero] at e
    exact ByteArray.ext (Array.ext' e)
  exact String.toByteArray_inj.mp (ht _ _ h')

end FiveGLean.TS33501
