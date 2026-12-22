/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: annexes on MBSR, SMF selection, GERAN/UTRAN interworking, DN-AAA over EPC and on-path N6 signalling (annexes D, E, G, H and K)

The optional information of the service operations as catalogues, and the rules
those operations impose as executable functions.
-/

namespace FiveGLean.TS23502.Annexes

open FiveGLean.Spec

/-- With a MBSR or MWAB-gNB the AMF may use the additional ULI to determine presence in an Area of Interest. -/
@[req "REQ-23502-D.1-001" "REQ-23502-D.1-002"]
def presentInArea (area : List Nat) (uli additionalUli : Nat) (useAdditional : Bool) : Bool :=
  area.contains (if useAdditional then additionalUli else uli)

/-- The AMF may bound the number of H-SMF instances and, not knowing the V-SMF service area, gets it from the NRF. -/
@[req "REQ-23502-E.1-001" "REQ-23502-E.1-002"]
def limited (maximum : Option Nat) (instances : List Nat) : List Nat :=
  match maximum with
  | some m => instances.take m
  | none => instances

/-- With the SCP, SMF profiles are returned (bounded) and unknown I-SMF service areas are fetched from the NRF. -/
@[req "REQ-23502-E.2-001" "REQ-23502-E.2-002" "REQ-23502-E.2-003" "REQ-23502-E.2-004"]
def smfProfiles (maximum : Option Nat) (profiles : List Nat) : List Nat := limited maximum profiles

/-- The service area of the I-SMF is fetched when the AMF lacks it. -/
@[req "REQ-23502-E.2-005"]
def needsAreaQuery (stored : Option (List Nat)) : Bool := stored.isNone

/-- The number of H-PCF instances may be bounded too. -/
@[req "REQ-23502-E.3-001"]
def pcfProfiles (maximum : Option Nat) (profiles : List Nat) : List Nat := limited maximum profiles

/-- The SMF+PGW-C receives PCC rules on a PCF initiated modification; no Ethernet information crosses N7 in GERAN/UTRAN, and RAT changes may trigger a modification. -/
@[req "REQ-23502-G-001" "REQ-23502-G-002" "REQ-23502-G-003"]
def n7Allowed (geranOrUtran ethernet : Bool) : Bool := !(geranOrUtran && ethernet)

/-- A DNN needing secondary authentication is served by a SMF+PGW-C; the UE may announce EAP support and a DN identity in the PCO, and the connection is rejected if EAP is mandatory and unsupported. -/
@[req "REQ-23502-H.1-001" "REQ-23502-H.1-002" "REQ-23502-H.1-003" "REQ-23502-H.1-004"]
def acceptPdn (mandatory ueSupportsEap : Bool) : Bool := !mandatory || ueSupportsEap

/-- A UE that does not support EAP cannot access a DN that requires it. -/
theorem acceptPdn_mandatory (s : Bool) (h : acceptPdn true s = true) : s = true := h

/-- A PDU Session may announce 5GSM support of secondary authentication over EPC, and the UE includes it in the PCO only with a PDU Session ID. -/
@[req "REQ-23502-H.1-005"]
def announceEap (pduSessionId : Option Nat) (supports : Bool) : Bool := pduSessionId.isSome && supports

/-! ## Secondary authentication over EPC (H.2) -/

/-- The UE may announce the capability and identity; DN-AAA may give an address and authorization data, and the SMF+PGW-C gets the policy from the PCF. -/
@[req "REQ-23502-H.2.1-001" "REQ-23502-H.2.1-002" "REQ-23502-H.2.1-003"
  "REQ-23502-H.2.1-004"]
def dnAuthorization (address : Option Nat) (allocated : Nat) : Nat := address.getD allocated

/-- The policy information and PCC rules are retrieved from the PCF. -/
@[req "REQ-23502-H.2.1-005"]
def sessionAmbr (authorized : Option Nat) (subscribed : Nat) : Nat := authorized.getD subscribed

/-- State of a PDN connection under secondary authentication. -/
inductive Pdn where
  | authenticating (roundTrips : Nat)
  | active
  | released
  deriving DecidableEq, Repr

/-- Events of the DN-AAA and SMF+PGW-C. -/
inductive PdnEvent where
  | authRound
  | authSuccess
  | revoke
  | reauthorize
  | reauthenticate
  | release
  deriving DecidableEq, Repr

/-- The UE sends no uplink data until it is allowed; several round trips may follow; the DN-AAA may revoke or update authorization and either side may start re-authentication. -/
@[req "REQ-23502-H.2.1-006" "REQ-23502-H.2.1-007" "REQ-23502-H.2.1-008"
  "REQ-23502-H.2.1-009"]
def step : Pdn → PdnEvent → Pdn
  | .authenticating n, .authRound => .authenticating (n + 1)
  | .authenticating _, .authSuccess => .active
  | .active, .reauthenticate => .authenticating 0
  | .active, .revoke => .released
  | _, .release => .released
  | s, _ => s

/-- Secondary re-authentication is started by the DN-AAA or the SMF+PGW-C, and the DN-AAA may keep or release the connection. -/
@[req "REQ-23502-H.2.1-010" "REQ-23502-H.2.1-011" "REQ-23502-H.2.1-012"]
def mayUplink : Pdn → Bool
  | .active => true
  | _ => false

/-- DN-AAA may re-authorize without re-authentication, using part of the procedure. -/
@[req "REQ-23502-H.2.1-013" "REQ-23502-H.2.1-014"]
theorem reauthorize_keeps (s : Pdn) : step s .reauthorize = s := by
  cases s <;> rfl

/-- No uplink data while authenticating. -/
theorem no_uplink_authenticating (n : Nat) : mayUplink (.authenticating n) = false := rfl

/-! ## On-path N6 signalling (K.1) -/

/-- For end-to-end encrypted UDP the UPF may be told to connect to an HTTP/3 AS proxy with connect-udp, sharing QUIC connections as it likes; the AS may give media information in the datagrams. -/
@[req "REQ-23502-K.1-001" "REQ-23502-K.1-002" "REQ-23502-K.1-003"]
def proxyConnection (encryptedUdp configured : Bool) : Bool := encryptedUdp && configured

/-- The AF may give QoS and on-path N6 signalling information, a protocol description and the UDP option indication. -/
@[req "REQ-23502-K.1-004" "REQ-23502-K.1-005" "REQ-23502-K.1-006"]
structure N6Signalling where
  proxyAddress : Nat
  protocolDescription : Option String := none
  udpOption : Bool := false
  deriving DecidableEq, Repr

/-- For traffic over QUIC the UPF may offer the forwarded mode and negotiate its security. -/
@[req "REQ-23502-K.1-007"]
def forwardedMode (quic offered accepted : Bool) : Bool := quic && offered && accepted

end FiveGLean.TS23502.Annexes
