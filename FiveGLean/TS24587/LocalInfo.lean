/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.ASN1.PERProofs

/-!
# TS 24.587 clause 9.6: the V2X local service information

The ASN.1 module of clause 9.6.2, transcribed as a schema of the generic PER codec. The clause
says "binary ASN.1 PER" without naming the variant, so the variant is a parameter.
-/

namespace FiveGLean.TS24587.LocalInfo

open FiveGLean.ASN1

def octets (n : Nat) : Ty := .octetString { lb := n, ub := some n }

def ipv4v6Address : Ty :=
  .sequence [("ipv4-address", octets 4, .mandatory), ("ipv6-address", octets 16, .mandatory)]
    (some [])

def asAddress : Ty :=
  .choice [("ipv4-address", octets 4), ("ipv6-address", octets 16),
    ("ipv4v6-address", ipv4v6Address), ("fqdn", .str .visible { lb := 1, ub := some 255 })]
    (some [])

def multicastAddress : Ty :=
  .choice [("ipv4-address", octets 4), ("ipv6-address", octets 16),
    ("ipv4v6-address", ipv4v6Address)] (some [])

def asInfo : Ty :=
  .sequence [("v2x-service-identifier", octets 4, .mandatory),
    ("v2x-as-address", asAddress, .mandatory), ("udp-port", .int, .mandatory)] (some [])

def coordinate : Ty :=
  .sequence [("latitudeSign", .enumerated ["north", "south"] none, .mandatory),
    ("degreesLatitude", .intRange 0 8388607, .mandatory),
    ("degreesLongitude", .intRange (-8388608) 8388607, .mandatory)] none

def serviceAreaParameter : Ty :=
  .choice [("tai", octets 6), ("cell-id", octets 8), ("geographical-area", .sequenceOf coordinate {})]
    (some [])

def frequencyAssistance : Ty :=
  .sequence [("frequency", .intRange 0 3279165, .optional),
    ("mbs-fsai-list", .sequenceOf (octets 3) {}, .optional)] none

def mbsConfiguration : Ty :=
  .sequence [("v2x-service-identifier", octets 4, .mandatory), ("tmgi", octets 6, .mandatory),
    ("nid", octets 6, .optional),
    ("mbs-service-type", .enumerated ["multicast", "broadcast"] (some []), .mandatory),
    ("mbs-service-area", .sequenceOf serviceAreaParameter {}, .optional),
    ("frequency-selection-parameter", frequencyAssistance, .optional),
    ("ip-multicast-address", multicastAddress, .mandatory), ("udp-port", .int, .mandatory)]
    (some [])

/-- V2X-local-service-information. -/
@[req "REQ-24587-9.6.2-001"]
def localServiceInformation : Ty :=
  .sequence [("v2x-as-info-list", .sequenceOf asInfo {}, .mandatory),
    ("v2x-mbs-configuration-list", .sequenceOf mbsConfiguration {}, .optional)] (some [])

def encode (aligned : Bool) (v : Val) : Option (List UInt8) :=
  PER.encodeBytes {} aligned PER.defaultFuel localServiceInformation v

def decode (aligned : Bool) (os : List UInt8) : Option Val :=
  PER.decodeBytes {} aligned PER.defaultFuel localServiceInformation os

/-- Whatever can be encoded is decoded back, in both variants. -/
theorem decode_encode (aligned : Bool) (v : Val) (os : List UInt8)
    (h : encode aligned v = some os) : decode aligned os = some v :=
  PER.roundTrip_bytes _ _ _ _ _ _ h

/-- One server for a service, by IPv4 address. -/
def sample : Val :=
  .seq [some (.seqOf [.seq [some (.octets [0, 0, 0, 32]),
    some (.choice 0 (.octets [10, 0, 0, 1])), some (.int 5000)] []]), none] []

/-- The sample has an encoding, so the round trip is not vacuous. -/
def sampleEncodes (aligned : Bool) : Bool := (encode aligned sample).isSome

#guard sampleEncodes false
#guard sampleEncodes true

end FiveGLean.TS24587.LocalInfo
