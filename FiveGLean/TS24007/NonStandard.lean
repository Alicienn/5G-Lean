/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Codec

/-!
# TS 24.007 clause 11.3: non-standard L3 messages

Two structures used by GSM radio resource messages:

* messages with an L2 pseudo length octet in front (clause 11.3.1), for SAPs
  with fixed-length messages;
* messages with the short header format (clause 11.3.2), where the first bits
  of octet 1 are a protocol discriminator and bits 2 and 1 the link layer
  header.
-/

namespace FiveGLean.TS24007.NonStandard

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Outcome of the analysis of the L2 pseudo length octet. -/
inductive PseudoLengthOutcome where
  /-- Analyse these octets as a standard L3 message; the rest octets follow. -/
  | analyse (l3 restOctets : Bytes)
  /-- Skip the indicated number of octets and do not analyse the standard L3
  message part (L2 pseudo length 0 or 1 on AGCH/PCH). -/
  | skip (n : Nat)
  /-- Abandon the analysis of the message. -/
  | abandon
  deriving Repr, DecidableEq

/-- Clause 11.3.1.1: the L2 pseudo length is in bits 8 to 3 of octet 1, bit 2
is `0` and bit 1 is `1`. A message whose bit 1 is `1` and bit 2 is not `0` is
abandoned; on AGCH/PCH a pseudo length of 0 or 1 is skipped, and a pseudo
length beyond the SAP capability (`maxLength`) is abandoned. -/
@[req "REQ-24007-11.3.1.1-001" "REQ-24007-11.3.1.1-002" "REQ-24007-11.3.1.1-003"]
def analysePseudoLength (onAgchPch : Bool) (maxLength : Nat) (msg : Bytes) :
    PseudoLengthOutcome :=
  match msg with
  | [] => .abandon
  | o :: r =>
    if bit o 1 && bit o 2 then .abandon
    else
      let l := field o 3 6
      if onAgchPch && l ≤ 1 then .skip l
      else if onAgchPch && maxLength < l then .abandon
      else if l ≤ r.length then .analyse (r.take l) (r.drop l)
      else .abandon

/-- Encodes the L2 pseudo length octet (bit 2 = 0, bit 1 = 1). -/
def pseudoLengthOctet (l : Fin 64) : UInt8 := octet (l.val * 4 + 1)

/-- Outcome of the analysis of a short header message (clause 11.3.2.1). -/
inductive ShortHeaderOutcome where
  /-- Protocol discriminator `0`: RR; the remaining six bits of octet 1 and the
  following octets are left to the RR protocol. -/
  | rr (octet1 : UInt8) (rest : Bytes)
  /-- Bit 8 of octet 1 is `1`: unknown PD, the message is ignored. -/
  | unknownPD
  deriving Repr, DecidableEq

/-- Clause 11.3.2.1: the protocol discriminator starts at bit 8 of octet 1;
`0` is RR, and every other PD defined for this structure starts with `1`, so a
receiver diagnoses bit 8 = `1` as an unknown PD and ignores the message. The
PD field length and the message type field are fixed by the protocol (TS
44.018). -/
@[req "REQ-24007-11.3.2.1-001" "REQ-24007-11.3.2.1-002" "REQ-24007-11.3.2.1-003"]
def analyseShortHeader (msg : Bytes) : Option ShortHeaderOutcome :=
  match msg with
  | [] => none
  | o :: r => if bit o 8 then some .unknownPD else some (.rr o r)

end FiveGLean.TS24007.NonStandard
