/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.561: common vocabulary

The N6 (and SGi) interworking of TS 29.561 is described twice: once for the SMF in 5GS and
once for the SMF+PGW-C in EPC interworking, and twice again for RADIUS and for Diameter. The
models take these as parameters, so that one theorem covers the four variants.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-- The session management node that talks to the external data network. -/
inductive Node where
  | smf
  | smfPgwc
  deriving DecidableEq, Repr

/-- The AAA protocol used towards the DN-AAA server. -/
inductive Protocol where
  | radius
  | diameter
  deriving DecidableEq, Repr

/-- The name of a session in the text: a PDU Session for the SMF, a PDN Connection for the
SMF+PGW-C. -/
def Node.sessionName : Node → String
  | .smf => "PDU Session"
  | .smfPgwc => "PDN Connection"

/-- Network functions that may host an AAA client. -/
inductive Host where
  | smf
  | smfPgwc
  | nssaaf
  deriving DecidableEq, Repr

/-- IP address families of an allocation. -/
structure IpSet where
  v4 : Option Nat := none
  v6 : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The set has neither an IPv4 address nor an IPv6 prefix. -/
def IpSet.isEmpty (s : IpSet) : Bool := s.v4.isNone && s.v6.isEmpty

end FiveGLean.TS29561
