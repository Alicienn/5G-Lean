/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModUeRecv

/-!
# TS 24.501 clause 6.3.2.3: re-establishment after the cause #39 "reactivation requested"

After the completion of the procedure, for an SSC mode 3 PDU session the UE should re-initiate the
UE-requested PDU session establishment procedure (clause 6.4.1) on a new PDU session ID, on the
access (or accesses) of the PDU session, with the parameters of the present PDU session, and
send the PDU session ID of the old PDU session in the Old PDU session ID IE.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The PDU session being replaced. -/
structure OldSession where
  psi : Nat
  ma : Bool := false
  /-- An MA PDU session established over both accesses. -/
  bothAccesses : Bool := false
  /-- The UE is registered over both accesses in the same PLMN. -/
  samePlmn : Bool := true
  /-- The access over which the (first) command was received. -/
  rxAccess : Access := .threeGpp
  /-- The access on which the user plane resources were established (MA, single access). -/
  upAccess : Access := .threeGpp
  /-- The access a single access PDU session is associated with. -/
  assocAccess : Access := .threeGpp
  pduType : Nat := 0
  sscMode : Nat := 3
  dnn : Option Nat := none
  snssai : Nat := 0
  mappedSnssai : Option Nat := none
  /-- The S-NSSAI received in the PDU SESSION ESTABLISHMENT ACCEPT of the existing session. -/
  acceptedSnssai : Nat := 0
  deriving DecidableEq, Repr

def otherAccess : Access → Access
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

/-- The accesses over which the UE should re-initiate the establishment, in order. -/
@[req "REQ-24501-6.3.2.3-048" "REQ-24501-6.3.2.3-049" "REQ-24501-6.3.2.3-050"
  "REQ-24501-6.3.2.3-051" "REQ-24501-6.3.2.3-052"]
def reestablishAccesses (o : OldSession) : List Access :=
  if o.ma then
    if o.bothAccesses then
      if o.samePlmn then [o.rxAccess] else [o.rxAccess, otherAccess o.rxAccess]
    else [o.upAccess]
  else [o.assocAccess]

/-- The parameters of one re-initiated establishment. -/
structure NewEstablishment where
  psi : Nat
  pduType : Nat
  sscMode : Nat
  dnn : Option Nat
  snssai : Nat
  mappedSnssai : Option Nat
  alternative : Option Nat
  /-- The mapped S-NSSAI of the alternative S-NSSAI. -/
  alternativeMapped : Option Nat
  oldPsi : Nat
  deriving DecidableEq, Repr

/-- A PDU session ID different from the present one (and from the ones in use): the smallest free
value among 1 to 15; the choice is implementation dependent. -/
def freshPsi (used : List Nat) : Option Nat :=
  (List.range' 1 15).find? fun p => !used.contains p

/-- The establishment: new PDU session ID, same PDU session type, SSC mode and DNN; the S-NSSAI
depends on the Alternative S-NSSAI IE (none: that of the present session; alternative S-NSSAI:
the S-NSSAI of the existing session's accept; replaced S-NSSAI: the replaced S-NSSAI with its
mapped S-NSSAI), and the alternative S-NSSAI, with its mapped S-NSSAI, is the one of the IE if
received. The old PDU session ID is sent in the UL NAS TRANSPORT. -/
@[req "REQ-24501-6.3.2.3-053" "REQ-24501-6.3.2.3-054" "REQ-24501-6.3.2.3-055"
  "REQ-24501-6.3.2.3-056" "REQ-24501-6.3.2.3-057" "REQ-24501-6.3.2.3-058"
  "REQ-24501-6.3.2.3-059" "REQ-24501-6.3.2.3-060" "REQ-24501-6.3.2.3-065"]
def reestablish (usedPsis : List Nat) (o : OldSession) (alt : Option AltIe) :
    Option NewEstablishment :=
  (freshPsi (o.psi :: usedPsis)).map fun p =>
    { psi := p, pduType := o.pduType, sscMode := o.sscMode, dnn := o.dnn,
      snssai := match alt with
        | none => o.snssai
        | some a => if a.kind == .alternative then o.acceptedSnssai else a.value
      mappedSnssai := match alt with
        | some a => if a.kind == .replaced then a.mapped else o.mappedSnssai
        | none => o.mappedSnssai
      alternative := match alt with
        | some a => if a.kind == .alternative then some a.value else none
        | none => none
      alternativeMapped := match alt with
        | some a => if a.kind == .alternative then a.mapped else none
        | none => none
      oldPsi := o.psi }

end FiveGLean.TS24501.SM.NetMod
