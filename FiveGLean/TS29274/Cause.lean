/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Tlv

/-!
# TS 29.274 Cause IE (clause 8.4)

Cause values and their classes (Table 8.4-1) and the Cause IE codec,
including the offending IE field.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec

namespace CauseValue

def requestAccepted : Nat := 16
def requestAcceptedPartially : Nat := 17
def newPdnTypeNetworkPreference : Nat := 18
def newPdnTypeSingleAddressBearer : Nat := 19
def contextNotFound : Nat := 64
def invalidMessageFormat : Nat := 65
def versionNotSupportedByNextPeer : Nat := 66
def invalidLength : Nat := 67
def serviceNotSupported : Nat := 68
def mandatoryIeIncorrect : Nat := 69
def mandatoryIeMissing : Nat := 70
def systemFailure : Nat := 72
def noResourcesAvailable : Nat := 73
def semanticErrorInTft : Nat := 74
def syntacticErrorInTft : Nat := 75
def semanticErrorInPacketFilter : Nat := 76
def syntacticErrorInPacketFilter : Nat := 77
def missingOrUnknownApn : Nat := 78
def preferredPdnTypeNotSupported : Nat := 83
def requestRejected : Nat := 94
def semanticErrorInTad : Nat := 97
def syntacticErrorInTad : Nat := 98
def conditionalIeMissing : Nat := 103
def invalidOverallLength : Nat := 105
def invalidReplyFromRemotePeer : Nat := 107
def targetAccessRestricted : Nat := 117

end CauseValue

/-- Meaning class of a cause value (Table 8.4-1). -/
inductive CauseClass where
  | reserved
  /-- Reason carried by a request or initial message. -/
  | request
  | acceptance
  | rejection
  deriving DecidableEq, Repr

/-- Values the table marks "shall not be used", kept from earlier versions. -/
def CauseValue.retired (v : Nat) : Bool := v == 71 || v == 79 || v == 99 || v == 118

/-- Class of a received cause value. -/
@[req "REQ-29274-8.4-027"]
def CauseValue.cls (v : Nat) : CauseClass :=
  if v = 0 then .reserved
  else if v < 16 ∨ 240 ≤ v then .request
  else if v < 64 then .acceptance
  else .rejection

/-- Highest rejection cause value assigned by this release. -/
def CauseValue.lastAssigned : Nat := 131

/-- Unrecognised and retired rejection causes are treated as
"Request rejected (reason not specified)". -/
def CauseValue.interpret (v : Nat) : Nat :=
  if CauseValue.cls v = .rejection ∧ (CauseValue.retired v ∨ CauseValue.lastAssigned < v)
  then CauseValue.requestRejected else v

/-- Contents of a Cause IE. -/
structure Cause where
  value : Nat
  /-- PDN Connection IE Error. -/
  pce : Bool := false
  /-- Bearer Context IE Error. -/
  bce : Bool := false
  /-- Cause Source: the cause comes from the remote node. -/
  cs : Bool := false
  /-- Type and instance of the offending IE. -/
  offending : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Field widths; value 0 is reserved and shall not be sent. -/
def Cause.wf (c : Cause) : Bool :=
  decide (0 < c.value) && decide (c.value < 256) &&
    (match c.offending with | none => true | some (t, i) => decide (t < 256) && decide (i < 16))

/-- Flags octet (octet 6). -/
def Cause.flagOctet (c : Cause) : Nat :=
  (if c.pce then 4 else 0) + (if c.bce then 2 else 0) + (if c.cs then 1 else 0)

/-- Value part: 2 octets, or 6 octets when an offending IE is reported. Only its
type and instance are meaningful; its length and spare bits are zero. -/
@[req "REQ-29274-8.4-001" "REQ-29274-8.4-003" "REQ-29274-8.4-011" "REQ-29274-8.4-012"]
def Cause.encodeValue (c : Cause) : List UInt8 :=
  [Bytes.octet c.value, Bytes.octet c.flagOctet] ++
    match c.offending with
    | none => []
    | some (t, i) => [Bytes.octet t, 0, 0, Bytes.octet i]

/-- Decode the value part, ignoring spare bits and unknown trailing octets.
The reserved value 0 makes the IE invalid. -/
@[req "REQ-29274-8.4-026"]
def Cause.decodeValue : List UInt8 → Option Cause
  | v :: f :: r =>
    if v = 0 then none
    else
      some { value := v.toNat
             pce := f.toNat / 4 % 2 == 1
             bce := f.toNat / 2 % 2 == 1
             cs := f.toNat % 2 == 1
             offending := match r with
               | t :: _ :: _ :: i :: _ => some (t.toNat, i.toNat % 16)
               | _ => none }
  | _ => none

theorem Cause.decodeValue_encodeValue (c : Cause) (h : c.wf = true) :
    Cause.decodeValue c.encodeValue = some c := by
  obtain ⟨v, pce, bce, cs, off⟩ := c
  simp only [Cause.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hv⟩, ho⟩ := h
  have hne : Bytes.octet v ≠ 0 := by
    intro e
    have := congrArg UInt8.toNat e
    rw [Bytes.toNat_octet hv] at this
    simp at this; omega
  have hf : (Bytes.octet (Cause.flagOctet ⟨v, pce, bce, cs, off⟩)).toNat =
      Cause.flagOctet ⟨v, pce, bce, cs, off⟩ :=
    Bytes.toNat_octet (by unfold Cause.flagOctet; cases pce <;> cases bce <;> cases cs <;> simp)
  cases off with
  | none =>
    simp only [Cause.encodeValue, List.append_nil, Cause.decodeValue, ite_eq_right hne, hf,
      Bytes.toNat_octet hv]
    cases pce <;> cases bce <;> cases cs <;> simp [Cause.flagOctet]
  | some p =>
    obtain ⟨t, i⟩ := p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    simp only [Cause.encodeValue, List.cons_append, List.nil_append, Cause.decodeValue,
      ite_eq_right hne, hf, Bytes.toNat_octet hv, Bytes.toNat_octet ho.1,
      Bytes.toNat_octet (show i < 256 by omega), Nat.mod_eq_of_lt ho.2]
    cases pce <;> cases bce <;> cases cs <;> simp [Cause.flagOctet]

/-- IE type of Cause. -/
def causeIeType : Nat := 2

/-- The Cause IE. -/
@[req "REQ-29274-8.4-002"]
def Cause.toIe (c : Cause) (inst : Nat := 0) : Ie :=
  { type := causeIeType, inst, content := c.encodeValue }

/-- The value of a received Cause IE. In an accepting response the BCE and PCE
flags are discarded. -/
def Cause.ofIe (ie : Ie) : Option Cause :=
  if ie.type ≠ causeIeType then none
  else
    (Cause.decodeValue ie.content).map fun c =>
      if CauseValue.cls c.value = .acceptance then { c with pce := false, bce := false } else c

end FiveGLean.TS29274
