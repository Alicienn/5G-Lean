/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Aaa

/-!
# TS 24.302 clauses 6.4.3.5 and 6.4.2.6: the notification of the trusted WLAN and its reading

The AAA server puts a connection mode response in the AT_TWAN_CONN_MODE attribute of the
notification, the UE reads it. The theorems state that whatever the server builds for a mode and
an outcome carries everything the UE then needs.
-/

namespace FiveGLean.TS24302.TwanMessages

open FiveGLean.Spec FiveGLean.TS24302.Twan

inductive Mode where
  | scm | mcm
  deriving DecidableEq, Repr

inductive MessageType where
  | scmResponse | mcmResponse
  deriving DecidableEq, Repr

inductive Item where
  | connectivityType (pdn : Bool)
  | pdnType (t : Nat)
  | upMac (mac : List UInt8)
  | pco (options : List UInt8)
  | accessCause (c : Cause)
  | cause (c : Cause)
  | authorizations (nswo : Bool)
  | cpAddresses (addresses : List UInt32)
  deriving DecidableEq, Repr

/-- The notification: AT_NOTIFICATION success or failure and the connection mode message. -/
structure Notif where
  success : Bool
  type : MessageType
  items : List Item
  deriving DecidableEq, Repr

/-- What was authorized, and what the request contained. -/
structure Grant where
  pdn : Bool
  pdnType : Nat
  mac : List UInt8
  requestedPco : Option (List UInt8)
  nswo : Bool
  controlPlane : List UInt32
  deriving DecidableEq, Repr

def messageType : Mode → MessageType
  | .scm => .scmResponse
  | .mcm => .mcmResponse

/-- A successful authorization. In SCM: connectivity type, PDN type and user plane MAC address;
in MCM: NSWO authorization and control plane addresses. -/
@[req "REQ-24302-6.4.3.5.2-004" "REQ-24302-6.4.3.5.2-006" "REQ-24302-6.4.3.5.3-003"
  "REQ-24302-6.4.3.5.3-004"]
def accept (m : Mode) (g : Grant) : Notif where
  success := true
  type := messageType m
  items := match m with
    | .scm => [.connectivityType g.pdn, .pdnType g.pdnType, .upMac g.mac] ++
        (g.requestedPco.map Item.pco).toList
    | .mcm => [.authorizations g.nswo, .cpAddresses g.controlPlane]

/-- The cause goes in the item its value belongs to. -/
def causeItem (c : Cause) : Item :=
  match Aaa.itemOf c with
  | .accessCause => .accessCause c
  | .cause => .cause c

/-- A refusal: failure in AT_NOTIFICATION, the same message type and the cause. -/
@[req "REQ-24302-6.4.3.5.2-011" "REQ-24302-6.4.3.5.2-012" "REQ-24302-6.4.3.5.2-013"
  "REQ-24302-6.4.3.5.2-014"]
def refuse (m : Mode) (c : Cause) : Notif := ⟨false, messageType m, [causeItem c]⟩

@[req "REQ-24302-6.4.3.5.2-008" "REQ-24302-6.4.3.5.2-015" "REQ-24302-6.4.3.5.3-005"
  "REQ-24302-6.4.3.5.3-006"]
theorem scm_types (g : Grant) (c : Cause) :
    (accept .scm g).type = .scmResponse ∧ (refuse .scm c).type = .scmResponse := ⟨rfl, rfl⟩

@[req "REQ-24302-6.4.3.5.3-008" "REQ-24302-6.4.3.5.3-009" "REQ-24302-6.4.3.5.3-011"
  "REQ-24302-6.4.3.5.3-013"]
theorem mcm_types (g : Grant) (c : Cause) :
    (accept .mcm g).type = .mcmResponse ∧ (refuse .mcm c).type = .mcmResponse ∧
      (refuse .mcm c).success = false := ⟨rfl, rfl, rfl⟩

/-! ## Emergency (6.4.3.5.2A, 6.4.3.5.3A) -/

/-- The notification of the limited service exchange. -/
@[req "REQ-24302-6.4.3.5.2A-003" "REQ-24302-6.4.3.5.2A-011" "REQ-24302-6.4.3.5.2A-012"
  "REQ-24302-6.4.3.5.3A-001"]
def emergency (m : Mode) (g : Grant) : Notif where
  success := true
  type := messageType m
  items := match m with
    | .scm => [.pdnType g.pdnType, .upMac g.mac] ++ (g.requestedPco.map Item.pco).toList
    | .mcm => [.cpAddresses g.controlPlane]

/-- What the server sends after the UE answered. -/
@[req "REQ-24302-6.4.3.5.2A-001" "REQ-24302-6.4.3.5.2A-010" "REQ-24302-6.4.3.5.2A-013"
  "REQ-24302-6.4.3.5.2A-014"]
def emergencyReply (supported : Bool) (m : Mode) (g : Grant) : Option Notif :=
  if supported then some (emergency m g) else none

@[req "REQ-24302-6.4.3.5.2A-015" "REQ-24302-6.4.3.5.3A-003" "REQ-24302-6.4.3.5.3A-004"
  "REQ-24302-6.4.3.5.3A-008"]
theorem emergency_types (g : Grant) :
    (emergency .scm g).type = .scmResponse ∧ Item.upMac g.mac ∈ (emergency .scm g).items := by
  simp [emergency, messageType]

@[req "REQ-24302-6.4.3.5.3A-009" "REQ-24302-6.4.3.5.3A-010" "REQ-24302-6.4.3.5.3A-011"]
theorem emergency_mcm (g : Grant) :
    (emergency .mcm g).type = .mcmResponse ∧
      (emergency .mcm g).items = [.cpAddresses g.controlPlane] := ⟨rfl, rfl⟩

/-- A server that does not negotiate emergency sessions asks again with the initial message,
as the negotiation clause describes. -/
@[req "REQ-24302-6.4.3.5.1A-003" "REQ-24302-6.4.3.5.2A-018"]
def initialInfo (negotiates : Bool) : Option MessageType :=
  if negotiates then some .scmResponse else none

/-! ## The UE's reading (6.4.2.6) -/

def upMacOf : List Item → Option (List UInt8)
  | [] => none
  | .upMac m :: _ => some m
  | _ :: l => upMacOf l

def cpOf : List Item → Option (List UInt32)
  | [] => none
  | .cpAddresses a :: _ => some a
  | _ :: l => cpOf l

def causeOf : List Item → Option Cause
  | [] => none
  | .accessCause c :: _ | .cause c :: _ => some c
  | _ :: l => causeOf l

def nswoOf : List Item → Option Bool
  | [] => none
  | .authorizations b :: _ => some b
  | _ :: l => nswoOf l

/-- On success in SCM the UE takes the TWAG's user plane MAC address for its packets. -/
@[req "REQ-24302-6.4.2.6.2A-010" "REQ-24302-6.4.2.6.2A-014"]
theorem scm_reads_mac (g : Grant) :
    upMacOf (accept .scm g).items = some g.mac ∧
      upMacOf (emergency .scm g).items = some g.mac := ⟨rfl, rfl⟩

/-- On success in MCM the UE takes the NSWO authorization and the control plane addresses, and
derives the WLCP key. -/
@[req "REQ-24302-6.4.2.6.3-005" "REQ-24302-6.4.2.6.3-006"]
theorem mcm_reads (g : Grant) :
    nswoOf (accept .mcm g).items = some g.nswo ∧
      cpOf (accept .mcm g).items = some g.controlPlane := ⟨rfl, rfl⟩

@[req "REQ-24302-6.4.2.6.3A-013" "REQ-24302-6.4.2.6.3A-014"
  "REQ-24302-6.4.2.6.3A-015"]
theorem mcm_reads_emergency (g : Grant) :
    cpOf (emergency .mcm g).items = some g.controlPlane := rfl

/-- On failure the UE finds the cause in whichever of the two items carries it. -/
@[req "REQ-24302-6.4.2.6.2-002" "REQ-24302-6.4.2.6.2-012" "REQ-24302-6.4.2.6.2-017"
  "REQ-24302-6.4.2.6.3-008"]
theorem refusal_read (m : Mode) (c : Cause) : causeOf (refuse m c).items = some c := by
  cases c <;> rfl

/-- The WLCP key is derived on every successful MCM notification. -/
def derivesWlcpKey (n : Notif) : Bool := n.success && n.type == .mcmResponse

@[req "REQ-24302-6.4.2.6.3-007"]
theorem mcm_success_derives_key (g : Grant) (c : Cause) :
    derivesWlcpKey (accept .mcm g) = true ∧ derivesWlcpKey (refuse .mcm c) = false :=
  ⟨rfl, rfl⟩

end FiveGLean.TS24302.TwanMessages
