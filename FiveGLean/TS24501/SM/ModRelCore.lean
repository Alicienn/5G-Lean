/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.Core
import Mathlib.Data.List.Nodup

/-!
# TS 24.501 clauses 6.4.2 and 6.4.3: shared vocabulary

Common definitions of the UE-requested PDU session modification procedure (clause 6.4.2) and
of the UE-requested PDU session release procedure (clause 6.4.3):

* procedure transaction identities (PTI): `allocPti` picks a value that is not in use;
* the 5GSM cause values that the two clauses mention (`Cause`);
* the accesses of a PDU session (`Access`), the retransmission bound of T3581 and T3582;
* the identification of a PDU session towards the back-off timers (`SessKey`): the S-NSSAI and
  the DNN that the UE provided during the PDU session establishment, and whether the request
  type was an emergency one.

Clause map of the other modules:
`ModRelRequest` (6.4.2.1, 6.4.2.2), `ModRelBackoff` (6.4.2.4.2, 6.4.2.4.3), `ModRelUe`
(UE side of 6.4.2.4.1, 6.4.2.5, 6.4.3.4, 6.4.3.5), `ModRelRelUe` (UE side of 6.4.3),
`ModRelSmf` (SMF side of 6.4.2.2, 6.4.2.3, 6.4.2.4.1, 6.4.2.6, 6.4.3.3, 6.4.3.4, 6.4.3.6).
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM

/-- A procedure transaction identity. `0` is "no procedure transaction identity assigned" and
`255` is reserved (TS 24.007), so the assignable values are `1` to `254`. -/
abbrev Pti := Nat

/-- The PTI values the UE can allocate. -/
def Pti.assignable (p : Pti) : Prop := 1 ≤ p ∧ p ≤ 254

/-- Allocate a PTI value currently not used: the smallest assignable value that is not in
`used` (the choice among the free values is implementation dependent, the smallest is one
valid instance). `none` when all 254 values are in use. -/
def allocPti (used : List Pti) : Option Pti :=
  (List.range' 1 254).find? (fun p => decide (p ∉ used))

theorem allocPti_assignable {used : List Pti} {p : Nat} (h : allocPti used = some p) :
    Pti.assignable p := by
  have hm := List.mem_of_find?_eq_some h
  rw [List.mem_range'_1] at hm
  show 1 ≤ p ∧ p ≤ 254
  omega

theorem allocPti_fresh {used : List Pti} {p : Pti} (h : allocPti used = some p) : p ∉ used := by
  have := List.find?_some h
  simpa using this

theorem allocPti_isSome {used : List Pti} (h : used.length < 254) : (allocPti used).isSome := by
  cases hc : allocPti used with
  | some p => rfl
  | none =>
    exfalso
    unfold allocPti at hc
    rw [List.find?_eq_none] at hc
    have hsub : ∀ p ∈ List.range' 1 254, p ∈ used := by
      intro p hp
      have := hc p hp
      simpa using this
    have hnd : (List.range' 1 254).Nodup := List.nodup_range'
    have := hnd.length_le_of_subset hsub
    simp at this
    omega

/-- The access of a PDU session. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- The number of retransmissions of a request on T3581 and T3582 expiry: the message is sent
again on the first four expiries and the procedure is aborted on the fifth. -/
def maxRetransmissions : Nat := 4

-- The 5GSM cause values of clauses 6.4.2 and 6.4.3 (table 9.11.4.2.1).
namespace Cause
def insufficientResources : Nat := 26
def authFailed : Nat := 29
def requestRejectedUnspecified : Nat := 31
def serviceOptionNotSupported : Nat := 32
def serviceOptionNotSubscribed : Nat := 33
def ptiAlreadyInUse : Nat := 35
def regularDeactivation : Nat := 36
def qosNotAccepted : Nat := 37
def reactivationRequested : Nat := 39
def invalidPsi : Nat := 43
def semanticPacketFilter : Nat := 44
def syntacticalPacketFilter : Nat := 45
def outOfLadnArea : Nat := 46
def unsupported5qi : Nat := 59
def insufficientResourcesSliceDnn : Nat := 67
def insufficientResourcesSlice : Nat := 69
def semanticQosOperation : Nat := 83
def syntacticalQosOperation : Nat := 84
def non3gppDeviceNotAvailable : Nat := 87
def semanticallyIncorrect : Nat := 95
def invalidMandatoryInfo : Nat := 96
def protocolErrorUnspecified : Nat := 111
/-- The causes 41, 42, 44, 45, 83, 84 and 85 that an emergency PDU session modification
may carry (clause 6.4.2.6, item a). -/
def emergencyModAllowed : List Nat := [41, 42, 44, 45, 83, 84, 85]
/-- A protocol error cause: 95 to 111. -/
def isProtocolError (c : Nat) : Prop := 95 ≤ c ∧ c ≤ 111
instance (c : Nat) : Decidable (isProtocolError c) := by unfold isProtocolError; infer_instance
end Cause

/-- How the back-off timers identify a PDU session: the S-NSSAI and the DNN that the UE
provided during the PDU session establishment (`none` when not provided), and whether the
request type of the establishment was "initial emergency request" or "existing emergency PDU
session". -/
structure SessKey where
  snssai : Option Nat := none
  dnn : Option Nat := none
  emergency : Bool := false
  deriving DecidableEq, Repr

end FiveGLean.TS24501.SM.ModRel
