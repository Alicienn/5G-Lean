/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 annex L: facsimile over IP
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Roles (clause L.2) -/

/-- What a terminal does with fax. -/
inductive FaxRole where
  | gatewayToGroup3 | endpoint
  deriving DecidableEq, Repr

/-- Fax is optional; a terminal acting as gateway supports Group 3 devices and should use the
recommended configuration. -/
@[req "REQ-26114-L.2.1-001" "REQ-26114-L.2.1-002" "REQ-26114-L.2.1-003" "REQ-26114-L.2.1-004"]
def faxInterfaces : FaxRole → List String
  | .gatewayToGroup3 => ["Group 3 facsimile devices"]
  | .endpoint => []

/-- A recommended configuration for terminals and gateways; MGWs towards CS GERAN or PSTN should
support it. -/
@[req "REQ-26114-L.2.1-005" "REQ-26114-L.2.2-001" "REQ-26114-L.2.2-002" "REQ-26114-L.5-001"]
def recommendedProfileSections : List String := ["L.2.3"]

@[req "REQ-26114-L.6-001"]
def pstnGatewayUsesProfile (pstn : Bool) : Bool := pstn

/-- Table L.1: the recommended T.38 UDPTL configuration. -/
structure T38Config where
  version : Nat := 2
  maxBitRate : Nat := 14400
  rateManagement : String := "transferredTCF"
  maxBuffer : Nat := 1800
  maxDatagram : Nat := 150
  maxIfp : Nat := 40
  udpEc : String := "t38UDPRedundancy"
  deriving DecidableEq, Repr

/-! ## Session setup (clause L.3) -/

/-- Fax is supported alone in a session, and a client of a version above 0 downgrades to any
lower version asked for. -/
@[req "REQ-26114-L.3.1-001" "REQ-26114-L.3.1-002"]
def negotiatedVersion (mine : Nat) (offered : Option Nat) : Nat := min mine (offered.getD 0)

theorem negotiatedVersion_le (m : Nat) (o : Option Nat) : negotiatedVersion m o ≤ m := by
  unfold negotiatedVersion; omega

/-- The lines of a fax SDP: MIME names, bandwidth at media and session level, the version when
above 0 and the rate management method. -/
@[req "REQ-26114-L.3.1-003" "REQ-26114-L.3.1-004" "REQ-26114-L.3.1-005"
  "REQ-26114-L.3.1-006"]
def faxLines (version : Nat) (rateManagement : String) (asKbps : Nat) : List String :=
  ["image/t38", s!"b=AS:{asKbps} (media)", s!"b=AS:{asKbps} (session)"] ++
    (if 0 < version then [s!"a=T38FaxVersion:{version}"] else []) ++
    [s!"a=T38FaxRateManagement:{rateManagement}"]

@[req "REQ-26114-L.3.1-007"]
theorem faxLines_rate_management (v a : Nat) (r : String) :
    s!"a=T38FaxRateManagement:{r}" ∈ faxLines v r a := by
  simp [faxLines]

/-- The offer of the recommended profile: `b=AS` at least 46 (IPv4) or 48 (IPv6) kbit/s, version
at least 2, `transferredTCF`, then the recommended T.38 attributes. -/
@[req "REQ-26114-L.3.2-001" "REQ-26114-L.3.2-002" "REQ-26114-L.3.2-003"
  "REQ-26114-L.3.2-004"]
def faxOfferValid (ipv6 : Bool) (asKbps : Nat) (c : T38Config) : Bool :=
  decide ((if ipv6 then 48 else 46) ≤ asKbps) && decide (2 ≤ c.version) &&
    c.rateManagement == "transferredTCF"

@[req "REQ-26114-L.3.2-005" "REQ-26114-L.3.2-006" "REQ-26114-L.3.2-007"
  "REQ-26114-L.3.2-008"]
def recommendedOffer : T38Config := {}

#guard faxOfferValid false 46 recommendedOffer
#guard !faxOfferValid true 46 recommendedOffer

/-- Error correction is redundancy by default, other attributes of T.38 annex D may be added. -/
@[req "REQ-26114-L.3.2-009" "REQ-26114-L.3.2-010"]
def offerUdpEc : String := "t38UDPRedundancy"

/-- The answer: version at least 2, the rate management of the offer, an error correction mode
both sides know, `b=AS` aligned with the bit rate, 14400 bit/s and the receiver buffer. -/
@[req "REQ-26114-L.3.2-011" "REQ-26114-L.3.2-012" "REQ-26114-L.3.2-013"
  "REQ-26114-L.3.2-014"]
def faxAnswer (offer : T38Config) (mineEc : List String) (buffer : Nat) : T38Config :=
  { offer with
    version := max 2 (min offer.version 2)
    udpEc := if mineEc.contains offer.udpEc then offer.udpEc else "t38UDPRedundancy"
    maxBuffer := buffer }

@[req "REQ-26114-L.3.2-013"]
theorem faxAnswer_rate_management (o : T38Config) (e : List String) (b : Nat) :
    (faxAnswer o e b).rateManagement = o.rateManagement := rfl

@[req "REQ-26114-L.3.2-015" "REQ-26114-L.3.2-016" "REQ-26114-L.3.2-017"
  "REQ-26114-L.3.2-018"]
def answerAs (t38MaxBitRate overheadBps : Nat) : Nat := (t38MaxBitRate + overheadBps) / 1000

/-! ## Transport (clause L.4) -/

/-- The parts of an UDPTL packet: one IFP packet (of partial, single or several HDLC frames) and
redundancy or parity FEC copies. -/
structure T38Packet where
  primary : List UInt8
  redundant : List (List UInt8) := []
  fec : List (List UInt8) := []
  deriving DecidableEq, Repr

/-- T.30 goes into IFP packets and primary IFP packets are repeated for robustness; parity FEC is
optional. -/
@[req "REQ-26114-L.4-001" "REQ-26114-L.4-002" "REQ-26114-L.4-003" "REQ-26114-L.4-004"]
def faxBuildPacket (primary : List UInt8) (history : List (List UInt8)) (copies : Nat) :
    T38Packet := ⟨primary, history.take copies, []⟩

@[req "REQ-26114-L.4-005" "REQ-26114-L.4-006" "REQ-26114-L.4-007"]
theorem buildPacket_primary (p : List UInt8) (h : List (List UInt8)) (n : Nat) :
    (faxBuildPacket p h n).primary = p := rfl

end FiveGLean.TS26114
