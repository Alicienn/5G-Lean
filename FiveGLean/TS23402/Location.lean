/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clause 4.5.7.2.8: WLAN location information

The storage of the WLAN location by the AAA server, the ePDG and the PDN GW, and
the User Location Information sent over S2b.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- A WLAN location with its age. -/
structure WlanLocation where
  place : String
  age : Nat
  deriving DecidableEq, Repr

/-- What a WLAN access network reports. -/
structure LocationReport where
  location : WlanLocation
  trustworthy : Bool
  deriving DecidableEq, Repr

/-- The AAA server updates its storage with a trustworthy report, and removes it on an
untrustworthy one. -/
@[req "REQ-23402-4.5.7.2.8-001" "REQ-23402-4.5.7.2.8-002"]
def aaaStore (_old : Option WlanLocation) (r : LocationReport) : Option WlanLocation :=
  if r.trustworthy then some r.location else none

/-- The AAA server removes its storage when the WLAN session terminates. -/
@[req "REQ-23402-4.5.7.2.8-002"]
def aaaSessionEnded (_old : Option WlanLocation) : Option WlanLocation := none

theorem untrusted_removes (o : Option WlanLocation) (l : WlanLocation) :
    aaaStore o ⟨l, false⟩ = none := rfl

/-- The answer of the AAA server to a WLAN Location Information Request: the location and age,
or the indication that none is available. -/
@[req "REQ-23402-4.5.7.2.8-006"]
inductive LocationAnswer where
  | available (location : WlanLocation)
  | unavailable
  deriving DecidableEq, Repr

/-- When the ePDG needs the location for a message to the PDN GW it may ask the AAA server for
the latest one. -/
@[req "REQ-23402-4.5.7.2.8-005"]
def epdgMayRequest (needsUserLocation aaaSentBefore : Bool) : Bool := needsUserLocation && aaaSentBefore

/-- The ePDG stores what it receives, replacing its old information, and removes it when told
that none is available. -/
@[req "REQ-23402-4.5.7.2.8-003" "REQ-23402-4.5.7.2.8-004"
  "REQ-23402-4.5.7.2.8-007" "REQ-23402-4.5.7.2.8-008"]
def epdgStore (_old : Option WlanLocation) : LocationAnswer → Option WlanLocation
  | .available l => some l
  | .unavailable => none

theorem epdg_replaces (o : Option WlanLocation) (l : WlanLocation) :
    epdgStore o (.available l) = some l := rfl

theorem epdg_forgets (o : Option WlanLocation) : epdgStore o .unavailable = none := rfl

/-- The User Location Information: the UE local IP address, and the UDP or TCP source port when
NAT is detected, with the WLAN location and its age if known. -/
structure UserLocation where
  localIp : String
  sourcePort : Option Nat
  wlan : Option WlanLocation
  deriving DecidableEq, Repr

/-- The ePDG builds the User Location Information. -/
@[req "REQ-23402-4.5.7.2.8-009" "REQ-23402-7.10-008" "REQ-23402-7.10-009" "REQ-23402-7.6.3-009"]
def userLocation (localIp : String) (natDetected : Bool) (port : Nat)
    (wlan : Option WlanLocation) : UserLocation :=
  ⟨localIp, if natDetected then some port else none, wlan⟩

theorem port_only_with_nat (ip : String) (n : Bool) (p : Nat) (w : Option WlanLocation) :
    (userLocation ip n p w).sourcePort.isSome = n := by cases n <;> rfl

/-- The PDN GW deletes the information it stored when a message brings none. -/
@[req "REQ-23402-4.5.7.2.8-010" "REQ-23402-7.10-010" "REQ-23402-7.11.1-008" "REQ-23402-7.4.3.1-007"]
def pgwStore (_old : Option WlanLocation) (received : Option WlanLocation) :
    Option WlanLocation :=
  received

theorem pgw_deletes (o : Option WlanLocation) : pgwStore o none = none := rfl

/-- What the PDN GW forwards to the PCRF when asked: the local IP address, the port and the
WLAN location with its age. -/
@[req "REQ-23402-4.5.7.2.8-011" "REQ-23402-4.5.7.2.8-012" "REQ-23402-4.5.7.2.8-013"]
def forwardToPcrf (requested : Bool) (u : UserLocation) : Option UserLocation :=
  if requested then some u else none

/-- The same forwarding at bearer creation, modification and PDN release, and in the IP-CAN
session establishment. -/
@[req "REQ-23402-7.10-011" "REQ-23402-7.10-012" "REQ-23402-7.10-013" "REQ-23402-7.2.4-013"]
theorem forwards_when_requested (u : UserLocation) : forwardToPcrf true u = some u := rfl

/-- The ePDG includes the location, as it has it, in the Create Session Request of an emergency
connection. -/
@[req "REQ-23402-7.6.3-007" "REQ-23402-7.6.3-008"]
def emergencyLocation (u : UserLocation) : UserLocation := u

/-- A UE that must provide its location for an emergency session uses its own means, and
otherwise asks the WLAN access point by ANQP (civic or geospatial location). -/
@[req "REQ-23402-4.5.7.2.9-001" "REQ-23402-4.5.7.2.9-002"]
def ueLocation (own fromAnqp : Option String) : Option String := own.orElse fun _ => fromAnqp

theorem own_first (a : String) (b : Option String) : ueLocation (some a) b = some a := rfl

/-- The User Location Information of the other ePDG procedures has the same content. -/
@[req "REQ-23402-7.11.1-006" "REQ-23402-7.2.4-010" "REQ-23402-7.4.3.1-005"
  "REQ-23402-7.9.2-008"]
theorem uli_local_ip (ip : String) (n : Bool) (p : Nat) (w : Option WlanLocation) :
    (userLocation ip n p w).localIp = ip := rfl

/-- The WLAN location the ePDG got from the AAA server is included when it has one. -/
@[req "REQ-23402-7.11.1-007" "REQ-23402-7.2.4-011" "REQ-23402-7.4.3.1-006"
  "REQ-23402-7.9.2-009"]
theorem uli_wlan (ip : String) (n : Bool) (p : Nat) (w : Option WlanLocation) :
    (userLocation ip n p w).wlan = w := rfl

/-- The PDN GW deletes what it stored when nothing arrives, also at bearer release. -/
@[req "REQ-23402-7.9.2-010" "REQ-23402-8.6.2.1-005" "REQ-23402-8.6.2.1-006"]
theorem pgw_deletes_release (o : Option WlanLocation) : pgwStore o none = none := rfl

/-- Forwarding to the PCRF on request, in the other procedures. -/
@[req "REQ-23402-7.11.1-009" "REQ-23402-7.11.1-010" "REQ-23402-7.11.1-011"
  "REQ-23402-7.2.4-014"]
theorem forwards_on_request (u : UserLocation) : forwardToPcrf true u = some u := rfl

@[req "REQ-23402-7.2.4-015" "REQ-23402-7.4.3.1-009" "REQ-23402-7.4.3.1-010"
  "REQ-23402-7.4.3.1-011"]
theorem forwards_nothing_unasked (u : UserLocation) : forwardToPcrf false u = none := rfl

@[req "REQ-23402-7.9.2-011" "REQ-23402-7.9.2-012" "REQ-23402-7.9.2-013" "REQ-23402-8.6.2.1-007"]
theorem forwards_at_release (u : UserLocation) : forwardToPcrf true u = some u := rfl

@[req "REQ-23402-8.6.2.1-008" "REQ-23402-8.6.2.1-009"]
theorem forwards_at_session (u : UserLocation) : forwardToPcrf true u = some u := rfl

end FiveGLean.TS23402
