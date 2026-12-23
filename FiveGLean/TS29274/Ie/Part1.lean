/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Def
import FiveGLean.TS23003.Apn

/-!
# TS 29.274 information elements, clauses 8.3 to 8.35

Each IE is a value layout. Bit fields keep their 3GPP positions; spare bits are
cleared on receipt. Reserved values make a value invalid.
-/

namespace FiveGLean.TS29274.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29274

/-- Octet string value of field `i`. -/
def bytesAt (env : Env) (i : Nat) : List UInt8 :=
  match env[i]? with
  | some (some (.bytes b)) => b
  | _ => []

/-- TBCD digits, at most `max` of them, the filler only in the last high nibble. -/
def tbcdValid (max : Nat) (b : List UInt8) : Bool :=
  (Bytes.bcdDecode b).any fun d => decide (d.length ≤ max)

/-- IMSI (clause 8.3): at most 15 TBCD digits. -/
def imsi : IeDef := { type := 1, layout := [tailOctets], valid := fun v => tbcdValid 15 (bytesAt v 0) }

/-- MSISDN (clause 8.11): TBCD digits of the international number. -/
def msisdn : IeDef := { type := 76, layout := [tailOctets], valid := fun v => tbcdValid 15 (bytesAt v 0) }

/-- MEI (clause 8.10): a 15 digit IMEI with an end mark, or a 16 digit IMEISV. -/
@[req "REQ-29274-8.10-001"]
def mei : IeDef :=
  { type := 75, layout := [tailOctets],
    valid := fun v => (Bytes.bcdDecode (bytesAt v 0)).any fun d =>
      d.length == 15 || d.length == 16 }

/-- Recovery, the restart counter (clause 8.5). -/
def recovery : IeDef := { type := 3, layout := [uint 1] }

/-- APN (clause 8.6): the full APN, network and operator identifiers, encoded as
in TS 23.003 clause 9.1. -/
def apn : IeDef :=
  { type := 71, layout := [tailOctets],
    valid := fun v => (TS23003.Apn.decode? ((bytesAt v 0).map UInt8.toNat)).isSome }

/-- APN-AMBR (clause 8.7): uplink then downlink, Unsigned32 kbit/s. -/
@[req "REQ-29274-8.7-001"]
def ambr : IeDef := { type := 72, layout := [uint 4, uint 4] }

/-- Conversion from bit/s to the kbit/s of AMBR and QoS fields, rounding up. -/
@[req "REQ-29274-8.7-002" "REQ-29274-8.7-003" "REQ-29274-8.15-001" "REQ-29274-8.15-002"]
def kbpsOfBps (bps : Nat) : Nat := (bps + 999) / 1000

theorem kbpsOfBps_ceil (bps : Nat) : bps ≤ kbpsOfBps bps * 1000 ∧
    kbpsOfBps bps * 1000 < bps + 1000 := by
  unfold kbpsOfBps; omega

/-- A conversion that leaves a fraction is rounded upwards. -/
@[req "REQ-29274-8.38-003"]
theorem kbpsOfBps_fraction (bps : Nat) (h : bps % 1000 ≠ 0) :
    kbpsOfBps bps = bps / 1000 + 1 := by
  unfold kbpsOfBps; omega

/-- EPS Bearer ID (clause 8.8): 4 bits, the other bits spare. -/
@[req "REQ-29274-8.8-002" "REQ-29274-8.8-003" "REQ-29274-8.8-004"]
def ebi : IeDef := { type := 73, layout := [flags 0x0F] }

/-- An EBI between 1 and 4 is sent only to a peer known to support 15 bearers. -/
@[req "REQ-29274-8.8-005"]
def ebiSendable (peerSupports15 : Bool) (e : Nat) : Bool :=
  decide (e < 16) && (peerSupports15 || decide (e == 0 ∨ 5 ≤ e))

/-- IP Address (clause 8.9): 4 or 16 octets. -/
@[req "REQ-29274-8.9-001"]
def ipAddress : IeDef :=
  { type := 74, layout := [tailOctets],
    valid := fun v => (bytesAt v 0).length == 4 || (bytesAt v 0).length == 16 }

/-- PCO (clause 8.13), the TS 24.008 value copied transparently. -/
def pco : IeDef := { type := 78, layout := [tailOctets] }

/-- PDN type values of clauses 8.14 and 8.34. -/
inductive PdnType where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

/-- Wire value of a PDN type. -/
def PdnType.code : PdnType → Nat
  | .ipv4 => 1 | .ipv6 => 2 | .ipv4v6 => 3 | .nonIp => 4 | .ethernet => 5

/-- PDN type of a wire value; all other values are reserved. -/
def PdnType.ofCode? : Nat → Option PdnType
  | 1 => some .ipv4 | 2 => some .ipv6 | 3 => some .ipv4v6 | 4 => some .nonIp
  | 5 => some .ethernet | _ => none

theorem PdnType.ofCode?_code (t : PdnType) : PdnType.ofCode? t.code = some t := by
  cases t <;> rfl

/-- PDN Type (clause 8.34). -/
@[req "REQ-29274-8.34-001"]
def pdnType : IeDef :=
  { type := 99, layout := [flags 0x07], valid := fun v => (PdnType.ofCode? (numAt v 0)).isSome }

/-- PDN Address Allocation (clause 8.14): the PDN type selects the addresses
that follow. Non-IP and Ethernet carry none. -/
@[req "REQ-29274-8.14-001" "REQ-29274-8.14-002"]
def paa : IeDef :=
  { type := 79,
    layout :=
      [flags 0x07,
       (uint 1).when (fun v => numAt v 0 == 2 || numAt v 0 == 3),
       (octets 16).when (fun v => numAt v 0 == 2 || numAt v 0 == 3),
       (octets 4).when (fun v => numAt v 0 == 1 || numAt v 0 == 3)],
    valid := fun v => (PdnType.ofCode? (numAt v 0)).isSome }

/-- Bearer QoS (clause 8.15): ARP flags, QCI and four 5-octet rates. -/
def bearerQos : IeDef :=
  { type := 80, layout := [flags 0x7D, uint 1, uint 5, uint 5, uint 5, uint 5] }

/-- Flow QoS (clause 8.16): QCI and four 5-octet rates. -/
def flowQos : IeDef := { type := 81, layout := [uint 1, uint 5, uint 5, uint 5, uint 5] }

/-- For non-GBR bearers the MBR and GBR should be zero. -/
@[req "REQ-29274-8.15-003" "REQ-29274-8.16-001"]
def nonGbrRates (mbrUl mbrDl gbrUl gbrDl : Nat) : Bool :=
  mbrUl == 0 && mbrDl == 0 && gbrUl == 0 && gbrDl == 0

/-- RAT Type (clause 8.17); values 1 to 22 are assigned. -/
def ratType : IeDef :=
  { type := 82, layout := [uint 1],
    valid := fun v => decide (0 < numAt v 0) && decide (numAt v 0 ≤ 22) }

/-- Serving Network (clause 8.18): a PLMN identity on 3 octets. -/
def servingNetwork : IeDef := { type := 83, layout := [octets 3] }

/-- Bearer TFT (clause 8.19), the TS 24.008 value. -/
def bearerTft : IeDef := { type := 84, layout := [tailOctets] }

/-- Traffic Aggregate Description (clause 8.20), the TS 24.008 value. -/
def tad : IeDef := { type := 85, layout := [tailOctets] }

/-- F-TEID (clause 8.22): V4, V6 and interface type, TEID or GRE key, then the
addresses announced by the flags. One TEID serves both addresses. -/
@[req "REQ-29274-8.22-001" "REQ-29274-8.22-003"]
def fTeid : IeDef :=
  { type := 87,
    layout := [flags, uint 4, (octets 4).ifBit 0 8, (octets 16).ifBit 0 7],
    valid := fun v => bitAt v 0 8 || bitAt v 0 7 }

/-- Interface type of an F-TEID. -/
def fTeidInterface (v : Env) : Nat := numAt v 0 % 64

/-- Interface types with bit 6 set are only used between Release 10 or later
nodes. -/
@[req "REQ-29274-8.22-002"]
def interfaceTypeAllowed (peerIsRel10 : Bool) (ifType : Nat) : Bool :=
  peerIsRel10 || decide (ifType < 32)

/-- TMSI (clause 8.23). -/
def tmsi : IeDef := { type := 88, layout := [tailOctets] }

/-- Global CN-Id (clause 8.24): PLMN then CN identifier. -/
def globalCnId : IeDef := { type := 89, layout := [octets 3, tailOctets] }

/-- S103 PDN Data Forwarding Info (clause 8.25). -/
def s103Pdf : IeDef := { type := 90, layout := [sized 1, uint 4, counted 1 1] }

/-- S1-U Data Forwarding Info (clause 8.26). -/
@[req "REQ-29274-8.26-001"]
def s1uDf : IeDef := { type := 91, layout := [flags 0x0F, sized 1, uint 4] }

/-- Delay Value in multiples of 50 ms (clause 8.27). -/
def delayValue : IeDef := { type := 92, layout := [uint 1] }

/-- Charging ID (clause 8.29). -/
def chargingId : IeDef := { type := 94, layout := [uint 4] }

/-- Charging Characteristics (clause 8.30). -/
def chargingCharacteristics : IeDef := { type := 95, layout := [uint 2] }

/-- Trace Information (clause 8.31): PLMN, trace id, triggering events (9
octets), NE types, depth, interfaces (12 octets), collection entity address. -/
@[req "REQ-29274-8.31-001" "REQ-29274-8.31-002"]
def traceInformation : IeDef :=
  { type := 96,
    layout := [octets 3, octets 3, octets 9, uint 2, uint 1, octets 12, tailOctets] }

/-- Bearer Flags (clause 8.32): ASI, Vind, VB and PPC. -/
def bearerFlags : IeDef := { type := 97, layout := [flags 0x0F] }

/-- A bearer marked with the Activity Status Indicator is preserved without a
radio access bearer, which the target need not set up. -/
@[req "REQ-29274-8.32-003"]
def rabSetupNeeded (bearerFlagOctet : Nat) : Bool := !bearerFlagOctet.testBit 3

/-- Procedure Transaction Id (clause 8.35). -/
def pti : IeDef := { type := 100, layout := [uint 1] }

/-! Round trips of representative values. -/

#guard fTeid.decode (fTeid.encode [some (.num 0x8A), some (.num 1234), some (.bytes [10, 0, 0, 1]), none])
  == some [some (.num 0x8A), some (.num 1234), some (.bytes [10, 0, 0, 1]), none]
#guard paa.wf [some (.num 1), none, none, some (.bytes [10, 0, 0, 2])]
#guard !paa.wf [some (.num 4), none, none, some (.bytes [10, 0, 0, 2])]
#guard imsi.wf [some (.bytes (Bytes.bcdEncode [2, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]))]

end FiveGLean.TS29274.Ie
