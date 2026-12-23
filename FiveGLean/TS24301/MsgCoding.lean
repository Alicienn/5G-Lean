/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 9 and 10: message coding rules and timer notes
-/

namespace FiveGLean.TS24301.Coding

open FiveGLean.Spec

/-! ## Message organisation and headers (9.1 to 9.7) -/

/-- Octets of a plain message before its information elements. -/
inductive HeaderOctet where
  | discriminatorOctet
  | ptiOctet
  | messageType
  deriving DecidableEq, Repr

/-- Only ESM messages have the procedure transaction identity octet. -/
@[req "REQ-24301-9.1-001"]
def headerOctets (esm : Bool) : List HeaderOctet :=
  [.discriminatorOctet] ++ (if esm then [.ptiOctet] else []) ++ [.messageType]

/-- No information element occurs twice unless the message description allows it. -/
@[req "REQ-24301-9.1-002"]
def wellRepeated (repeatable : List Nat) (ies : List Nat) : Bool :=
  decide (ies.filter (· ∉ repeatable)).Nodup

/-- The values 1101 to 1111 of the security header type are read as 1100. -/
@[req "REQ-24301-9.3.1-001"]
def interpretHeader (h : Nat) : Nat := if 13 ≤ h ∧ h ≤ 15 then 12 else h

/-- Whether a header value is a plain message. -/
@[req "REQ-24301-9.3.1-002",
  req "REQ-24301-9.3.1-003"]
def isPlainHeader (h : Nat) : Bool := h == 0

/-- The EPS bearer identity the MME may select when one side lacks 15 bearers. -/
@[req "REQ-24301-9.3.2-001"]
def selectableEbi (both15 : Bool) (ebi : Nat) : Bool :=
  if both15 then ebi == 0 || (1 ≤ ebi && ebi ≤ 15) else ebi == 0 || (5 ≤ ebi && ebi ≤ 15)

/-- A message authentication code is carried by protected and transport messages once a valid
context is in use. -/
@[req "REQ-24301-9.5-001"]
def carriesMac (protectedOrTransport validContext securityStarted : Bool) : Bool :=
  protectedOrTransport && validContext && securityStarted

/-- Messages that are not plain NAS messages. -/
inductive NasKind where
  | plain
  | securityProtected
  | serviceRequest
  | emmTransport
  deriving DecidableEq, Repr

/-- The NAS message container carries plain messages only. -/
@[req "REQ-24301-9.7-001"]
def allowedInContainer : NasKind → Bool
  | .plain => true
  | .securityProtected | .serviceRequest | .emmTransport => false

/-! ## Spare bits (9.9.2) -/

/-- Octet 2 of the NAS security parameters from E-UTRA: bits 5 to 8 are spare. -/
@[req "REQ-24301-9.9.2.6-001"]
def fromEutraOctet2 (dlCount : BitVec 4) : BitVec 8 := dlCount.zeroExtend 8

/-- Octet 6 of the parameters to E-UTRA: bits 4 and 8 are spare. -/
@[req "REQ-24301-9.9.2.7-001"]
def toEutraOctet6 (ciphering integrity : BitVec 3) : BitVec 8 :=
  (ciphering.zeroExtend 8 <<< 4) ||| integrity.zeroExtend 8

/-- Octet 7 of the parameters to E-UTRA: bits 5 to 8 are spare. -/
@[req "REQ-24301-9.9.2.7-002"]
def toEutraOctet7 (tsc : Bool) (ksi : BitVec 3) : BitVec 8 :=
  (if tsc then 8 else 0) ||| ksi.zeroExtend 8

/-- The spare bits of octet 6 are always zero. -/
theorem octet6_spare (c i : BitVec 3) : toEutraOctet6 c i &&& 0x88#8 = 0 := by
  unfold toEutraOctet6; bv_decide

/-! ## Timers (10.2) -/

/-- On the first expiry of the timer the network is considered false unless the UE is attached
for emergency services or RLOS. -/
@[req "REQ-24301-10.2-001",
  req "REQ-24301-10.2-002"]
def consideredFalseOnExpiry (emergencyOrRlos : Bool) (firstExpiry : Bool) : Bool :=
  firstExpiry && !emergencyOrRlos

end FiveGLean.TS24301.Coding
