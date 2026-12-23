/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Uu

/-!
# TS 24.587 clauses 9.4 and 9.5: the SDP bodies of the MBS configurations

The SDP body is modelled after its RFC 4566 structure (the "c=" line, the "m=" lines and
their fmtp parameters), not as text.
-/

namespace FiveGLean.TS24587.Sdp

open FiveGLean.TS24587.IE (Family)
open FiveGLean.TS24587.Uu (DataType MediaLine)

/-- One "m=" line with the parameters of its fmtp attribute. -/
structure Media where
  media : String
  port : Nat
  proto : String
  fmt : String
  params : List (String × String) := []
  deriving Repr, DecidableEq

structure Body where
  /-- The multicast address of the "c=" line. -/
  connection : Nat
  media : List Media
  deriving Repr, DecidableEq

def v2xFormat : String := "vnd.3gpp.5gsv2x"

/-- The only parameters of the present specification. -/
def knownParam (p : String × String) : Bool := p.1 == "type" || p.1 == "v2x-message-family"

/-- Parameters not in this specification are ignored by the receiver. -/
@[req "REQ-24587-9.4.3-002"]
def knownParams (ps : List (String × String)) : List (String × String) := ps.filter knownParam

/-- The type of data of a line: the "type" parameter must be IP or non-IP, and non-IP needs
the message family. The order of the parameters does not matter. -/
def dataTypeOf (ps : List (String × String)) : Option DataType :=
  match (ps.find? (·.1 == "type")).map (·.2) with
  | some "IP" | some "ip" => some .ip
  | some "non-IP" =>
    ((ps.find? (·.1 == "v2x-message-family")).bind fun p => p.2.toNat?).bind fun n =>
      (Family.all.find? fun f => f.code.toNat == n).map DataType.nonIp
  | _ => none

/-- An "m=" line of the specified kind: application, udp and the V2X format. -/
def isV2xLine (m : Media) : Bool :=
  m.media == "application" && (m.proto == "udp" || m.proto == "UDP") && m.fmt == v2xFormat

/-- A receiver ignores every other "m=" line, and a V2X line whose type has no value or an
unknown value. -/
@[req "REQ-24587-9.4.1-006" "REQ-24587-9.4.3-003" "REQ-24587-9.4.2-001"]
def receiveLine (connection : Nat) (m : Media) : Option MediaLine :=
  if isV2xLine m then
    (dataTypeOf (knownParams m.params)).map fun t => ⟨t, connection, m.port⟩
  else none

def receiveBody (b : Body) : List MediaLine := b.media.filterMap (receiveLine b.connection)

theorem other_media_ignored (c : Nat) (m : Media) (h : isV2xLine m = false) :
    receiveLine c m = none := by
  simp [receiveLine, h]

/-- The line a sender writes for a port and type of data. -/
def senderLine (t : DataType) (port : Nat) : Media :=
  { media := "application", port := port, proto := "udp", fmt := v2xFormat,
    params := match t with
      | .ip => [("type", "IP")]
      | .nonIp f => [("type", "non-IP"), ("v2x-message-family", toString f.code.toNat)] }

/-- What a sender puts in a body: the connection address and, for each type of data, one line
with the port; nothing else. -/
@[req "REQ-24587-9.4.1-001" "REQ-24587-9.4.1-002" "REQ-24587-9.4.1-003"
  "REQ-24587-9.4.1-004"]
def senderBody (multicast : Nat) (ports : List (DataType × Nat)) : Body :=
  ⟨multicast, ports.map fun p => senderLine p.1 p.2⟩

/-- A sender writes only V2X "m=" lines and only known parameters. -/
@[req "REQ-24587-9.4.1-005" "REQ-24587-9.4.3-001"]
theorem sender_lines_conform (c : Nat) (ports : List (DataType × Nat)) (m : Media)
    (h : m ∈ (senderBody c ports).media) : isV2xLine m = true ∧ knownParams m.params = m.params := by
  simp only [senderBody, List.mem_map] at h
  obtain ⟨⟨t, p⟩, _, rfl⟩ := h
  cases t <;> exact ⟨by simp [isV2xLine, senderLine, v2xFormat],
    by simp [senderLine, knownParams, knownParam]⟩

/-! ## The V2X AS MBS configuration (clause 9.5) -/

def localServiceFormat : String := "vnd.3gpp-5gsv2x-local-service-information"

structure AsBody where
  connection : Nat
  media : String
  port : Nat
  proto : String
  fmt : String
  deriving Repr, DecidableEq

/-- The body of the discovery configuration: multicast address, UDP transport and port,
media "application" and the local service information format. -/
@[req "REQ-24587-9.5.1-001" "REQ-24587-9.5.1-002" "REQ-24587-9.5.1-003"
  "REQ-24587-9.5.1-004"]
def asBody (multicast port : Nat) : AsBody :=
  ⟨multicast, "application", port, "UDP", localServiceFormat⟩

@[req "REQ-24587-9.5.1-005" "REQ-24587-9.5.1-006" "REQ-24587-9.5.5-001"
  "REQ-24587-9.5.6-001"]
theorem asBody_media (c p : Nat) :
    (asBody c p).media = "application" ∧ (asBody c p).fmt = localServiceFormat := ⟨rfl, rfl⟩

@[req "REQ-24587-9.5.2-001" "REQ-24587-9.5.3-001" "REQ-24587-9.5.4-001"
  "REQ-24587-9.5.1-007"]
def asListen (b : AsBody) : Option (Nat × Nat) :=
  if b.proto == "UDP" then some (b.connection, b.port) else none

theorem asListen_body (c p : Nat) : asListen (asBody c p) = some (c, p) := rfl

end FiveGLean.TS24587.Sdp
