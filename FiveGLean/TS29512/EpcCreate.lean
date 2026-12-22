/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 annex B: interworking with EPC, create service operation
(B.3.1, B.3.2)
-/

namespace FiveGLean.TS29512.Epc

open FiveGLean.TS29512

/-- The OpenAPI annex takes precedence on encoding. -/
@[req "REQ-29512-A.1-001"]
def encodingAuthority {α : Type} (openApi other : Option α) : Option α := openApi.or other

/-- The clause 4.2 operations also apply with EPC. -/
@[req "REQ-29512-B.3.1-001"]
def epcOperations (clause42 epc : List String) : List String := clause42 ++ epc

/-- What an SMF+PGW-C knows from a Create Session Request. -/
structure CreateSessionInfo where
  imsi : Option String := none
  msisdn : Option String := none
  apn : Option String := none
  pduSessionId : Option Nat := none
  interworking : Bool := false
  supports5gcNas : Bool := true
  deriving DecidableEq, Repr

/-- The context attributes filled from the EPC information. -/
structure EpcContext where
  supi : Option String := none
  gpsi : Option String := none
  dnn : Option String := none
  pduSessionId : Option Nat := none
  deriving DecidableEq, Repr

/-- The IMSI, MSISDN and APN fill "supi", "gpsi" and "dnn"; the PGW assigns the
PDU session identifier to a UE allowed to interwork without 5GC NAS. -/
@[req "REQ-29512-B.3.2.0-001" "REQ-29512-B.3.2.0-002" "REQ-29512-B.3.2.0-003"
  "REQ-29512-B.3.2.0-004"]
def epcContext (i : CreateSessionInfo) (assigned : Nat) : EpcContext :=
  { supi := i.imsi, gpsi := i.msisdn, dnn := i.apn,
    pduSessionId :=
      if i.interworking && !i.supports5gcNas then some assigned else i.pduSessionId }

/-- Which access the session goes through. -/
inductive InterworkingAccess where
  | fiveGs | epc
  deriving DecidableEq, Repr

/-- The SMF+PGW-C follows the 5GS or the EPC procedure; with "PackFiltAllocPrecedence"
and a possible restriction of TFT packet filters, the PCF may give
"packFiltAllPrec". -/
@[req "REQ-29512-B.3.2.0-005" "REQ-29512-B.3.2.0-006"]
def packFiltPrecedence (f : Features) (restriction : Bool) (order : Nat) : Option Nat :=
  if f.has "PackFiltAllocPrecedence" && restriction then some order else none

def createClause : InterworkingAccess → String
  | .fiveGs => "4.2.2.2"
  | .epc => "B.3.2"

/-- A 5GS to EPS mobility is detected by subscribing to RAT type changes when the
association enables URSP provisioning in EPS, on a session supporting "EpsUrsp". -/
@[req "REQ-29512-B.3.2.0-007" "REQ-29512-B.3.2.0-008" "REQ-29512-B.3.2.0-009"]
def mobilitySubscription (urspInEps subscribed supportsEpsUrsp : Bool) : List String :=
  if urspInEps && !subscribed && supportsEpsUrsp then ["RAT_TY_CH"] else []

/-- A UE that announced URSP provisioning support in EPS is told of the support in
the accept message. -/
@[req "REQ-29512-B.3.2.0-010"]
def acceptIndication (ueIndicated : Bool) : Option String :=
  if ueIndicated then some "URSP Provisioning Support in EPS" else none

/-! ## Location and access type (B.3.2.1, B.3.2.2) -/

/-- The access network through which the PDN connection is set up. -/
inductive EpsAccess where
  | eutran
  | utran (hspaEvolution : Bool)
  | geran
  | epdg (virtual : Bool)
  deriving DecidableEq, Repr

/-- Location attributes of an E-UTRAN connection. -/
@[req "REQ-29512-B.3.2.1-001" "REQ-29512-B.3.2.1-002" "REQ-29512-B.3.2.1-003"]
def eutranLocation : List String := ["userLocationInfo.eutraLocation", "servNfId.anGwAddr"]

/-- Location attributes of UTRAN and GERAN connections, with "2G3GIWK". -/
@[req "REQ-29512-B.3.2.1-004" "REQ-29512-B.3.2.1-005" "REQ-29512-B.3.2.1-006"
  "REQ-29512-B.3.2.1-007"]
def legacyLocation (f : Features) : EpsAccess → List String
  | .utran _ =>
    if f.has "2G3GIWK" then ["userLocationInfo.utraLocationInfo", "servNfId.sgsnAddr"] else []
  | .geran =>
    if f.has "2G3GIWK" then ["userLocationInfo.geraLocationInfo", "servNfId.sgsnAddr"] else []
  | _ => []

@[req "REQ-29512-B.3.2.1-008" "REQ-29512-B.3.2.1-009"]
theorem legacyLocation_without (a) (f : Features) (h : f.has "2G3GIWK" = false) :
    legacyLocation f a = [] := by
  cases a <;> simp [legacyLocation, h]

/-- The "n3gaLocation" of an ePDG connection. -/
structure N3gaLocation where
  ueIpv4Addr : Option String := none
  ueIpv6Addr : Option String := none
  portNumber : Option Nat := none
  protocol : Option String := none
  twapId : Option String := none
  anGwAddr : Option String := none
  deriving DecidableEq, Repr

/-- An address, the port and protocol if known, the TWAP with "WLAN_Location" and
the ePDG identification. -/
@[req "REQ-29512-B.3.2.1-010" "REQ-29512-B.3.2.1-011" "REQ-29512-B.3.2.1-012"
  "REQ-29512-B.3.2.1-013"]
def n3gaLocation (f : Features) (info : N3gaLocation) : N3gaLocation :=
  { info with twapId := if f.has "WLAN_Location" then info.twapId else none }

/-- "accessType" and "ratType" of each access. -/
@[req "REQ-29512-B.3.2.2-001" "REQ-29512-B.3.2.2-002" "REQ-29512-B.3.2.2-003"]
def accessAttributes (f : Features) : EpsAccess → Option (String × String)
  | .eutran => some ("3GPP_ACCESS", "EUTRA")
  | .utran hspa =>
    if hspa && f.has "2G3GIWK_2" then some ("3GPP_ACCESS", "HSPA_EVOLUTION")
    else if f.has "2G3GIWK" then some ("3GPP_ACCESS", "UTRA") else none
  | .geran => if f.has "2G3GIWK" then some ("3GPP_ACCESS", "GERA") else none
  | .epdg virtual => some ("NON_3GPP_ACCESS", if virtual then "VIRTUAL" else "WLAN")

@[req "REQ-29512-B.3.2.2-004" "REQ-29512-B.3.2.2-005" "REQ-29512-B.3.2.2-006"
  "REQ-29512-B.3.2.2-007"]
theorem accessAttributes_legacy (f : Features) (h : f.has "2G3GIWK" = true)
    (g : f.has "2G3GIWK_2" = false) (hspa : Bool) :
    accessAttributes f (.utran hspa) = some ("3GPP_ACCESS", "UTRA") ∧
    accessAttributes f .geran = some ("3GPP_ACCESS", "GERA") := by
  simp [accessAttributes, h, g]

@[req "REQ-29512-B.3.2.2-008" "REQ-29512-B.3.2.2-009" "REQ-29512-B.3.2.2-010"
  "REQ-29512-B.3.2.2-011"]
theorem accessAttributes_hspa (f : Features) (h : f.has "2G3GIWK_2" = true) :
    accessAttributes f (.utran true) = some ("3GPP_ACCESS", "HSPA_EVOLUTION") := by
  simp [accessAttributes, h]

@[req "REQ-29512-B.3.2.2-012" "REQ-29512-B.3.2.2-013" "REQ-29512-B.3.2.2-014"
  "REQ-29512-B.3.2.2-015"]
theorem accessAttributes_epdg (f v) :
    (accessAttributes f (.epdg v)).map (·.1) = some "NON_3GPP_ACCESS" := by
  cases v <;> rfl

/-- The charging identifier of the session, or per bearer with "sessionChScope"
false. -/
@[req "REQ-29512-B.3.2.3-001"]
def chargingScope (perBearer : Bool) : Option Bool := if perBearer then some false else none

end FiveGLean.TS29512.Epc
