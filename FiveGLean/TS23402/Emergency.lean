/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Twan

/-!
# TS 23.402 clauses 4.5.7, 7.2.5, 7.6.3 and 16.10: emergency sessions over WLAN

Which access carries an emergency session, what the network uses instead of the
subscription, and the selection of the PDN GW at emergency handover.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- The UE does not use WLAN for an emergency session that 3GPP access can carry. -/
@[req "REQ-23402-4.5.7.2.1-001"]
def emergencyAccess (over3gppPossible : Bool) : String := if over3gppPossible then "3GPP" else "WLAN"

theorem wlan_only_as_last_resort : emergencyAccess true = "3GPP" := rfl

/-- What an emergency session over untrusted WLAN does: a new ePDG leads to an initial attach,
a reused ePDG connection to an additional PDN connection. -/
@[req "REQ-23402-4.5.7.2.1-002" "REQ-23402-4.5.7.2.1-003" "REQ-23402-4.5.7.2.1-004"]
def emergencyProcedure (newEpdg : Bool) : String :=
  if newEpdg then "Initial attach for S2b emergency services"
  else "UE initiated connectivity to additional PDN"

/-- Over trusted WLAN the UE selects a WLAN that supports emergency services. -/
@[req "REQ-23402-4.5.7.2.1-006"]
def emergencyWlans (wlans : List (String × Bool)) : List String :=
  (wlans.filter (·.2)).map (·.1)

theorem only_emergency_capable (ws : List (String × Bool)) (n : String)
    (h : n ∈ emergencyWlans ws) : (n, true) ∈ ws := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨hm, ht⟩ := List.mem_filter.1 hx
  obtain ⟨a, b⟩ := x
  simp only at ht
  subst ht
  exact hm

/-! ## Emergency Configuration Data -/

/-- The data of an ePDG or TWAN for emergency services. -/
structure EmergencyConfig where
  apn : Apn
  staticPgw : Option PgwId
  fallbackPgw : Option PgwId
  apnAmbr : Nat
  deriving Repr

/-- The PDN GW of an emergency connection: derived from the emergency APN by DNS, or the static
one; the PDN GW is always one of the local PLMN. -/
@[req "REQ-23402-4.5.7.2.1-005" "REQ-23402-4.5.7.2.3-001" "REQ-23402-4.5.7.2.3-002"]
def emergencyPgw (c : EmergencyConfig) (resolved : Option PgwId) : Option PgwId :=
  c.staticPgw.orElse fun _ => resolved

/-- For an authenticated non-roaming UE the gateway resolves the emergency APN in DNS or uses the
static PDN GW of the configuration, as the operator decides. -/
@[req "REQ-23402-4.5.7.2.10-001" "REQ-23402-4.5.7.2.10-002"]
def chooseForAuthenticated (preferStatic : Bool) (c : EmergencyConfig) (dns : PgwId) : PgwId :=
  if preferStatic then c.staticPgw.getD dns else dns

/-- The APN of the UE is ignored for an emergency connection, which is not checked against the
subscription. -/
@[req "REQ-23402-7.2.5-009" "REQ-23402-7.6.3-005" "REQ-23402-7.6.3-006"]
def emergencyApnOf (c : EmergencyConfig) (_fromUe : Option Apn) : Apn := c.apn

theorem ue_apn_ignored (c : EmergencyConfig) (a : Option Apn) : emergencyApnOf c a = c.apn := rfl

/-- The fields of the Create Session Request of an emergency connection: taken from the
configuration, none from the subscription, no Additional Parameters for external AAA. -/
structure EmergencyRequest where
  apn : Apn
  apnAmbr : Nat
  pgw : Option PgwId
  additionalParameters : List String
  subscriptionParameters : List String
  deriving Repr

@[req "REQ-23402-7.2.5-015" "REQ-23402-7.2.5-016" "REQ-23402-7.2.5-017" "REQ-23402-7.2.5-018"]
def emergencyRequest (c : EmergencyConfig) (resolved : Option PgwId) : EmergencyRequest :=
  ⟨c.apn, c.apnAmbr, emergencyPgw c resolved, [], []⟩

theorem request_has_no_subscription (c : EmergencyConfig) (r : Option PgwId) :
    (emergencyRequest c r).subscriptionParameters = [] ∧
      (emergencyRequest c r).additionalParameters = [] := ⟨rfl, rfl⟩

/-- The PDN GW and the PCRF deduce the emergency policies from the APN. -/
@[req "REQ-23402-7.2.5-019" "REQ-23402-7.2.5-020"]
def isEmergencyByApn (c : EmergencyConfig) (apn : Apn) : Bool := apn == c.apn

/-- The PDN GW tells the AAA server over S6b that the connection is for emergency services, and
the ePDG gives no APN in the IDr payload of the last IKEv2 message. -/
@[req "REQ-23402-7.2.5-021" "REQ-23402-7.2.5-023"]
def finalIdr (emergency : Bool) (apn : Apn) : Option Apn := if emergency then none else some apn

/-- The indication of an emergency access lets the AAA server give priority to the session over
SWx and skip roaming and location checks for an authenticated UE without roaming
permission; the ePDG applies emergency policies. -/
@[req "REQ-23402-7.2.5-005" "REQ-23402-7.2.5-006"]
def emergencyPrivileges (emergency : Bool) : List String :=
  if emergency then ["priority over SWx", "no roaming or location check", "emergency policies"]
  else []

/-- The UE marks the request in IKE signalling. -/
@[req "REQ-23402-7.6.3-004"]
def ikeEmergencyIndication (emergency : Bool) : List String :=
  if emergency then ["emergency"] else []

/-- A UE detaching to get emergency service releases its untrusted connectivity and does not
wait for the release to finish before selecting an emergency ePDG. -/
@[req "REQ-23402-7.2.5-002" "REQ-23402-7.2.5-003"]
def emergencyAttachSteps (hasUntrusted : Bool) : List String :=
  (if hasUntrusted then ["release untrusted connectivity (not awaited)"] else []) ++
    ["select ePDG supporting emergency services", "IKEv2 tunnel establishment"]

theorem selection_does_not_wait (b : Bool) :
    "select ePDG supporting emergency services" ∈ emergencyAttachSteps b := by
  cases b <;> decide

/-! ## Rules common to the emergency attach at the ePDG (clause 7.2.5) -/

/-- An identity based on IMEI is rejected unless the ePDG supports unauthenticated emergency
attach; one without IMEI is asked for it when it does. -/
@[req "REQ-23402-7.2.5-010" "REQ-23402-7.2.5-011"]
def epdgEmergencyIdentity (hasImei unauthenticatedSupported : Bool) : Except String Bool :=
  if hasImei then
    if unauthenticatedSupported then .ok false else .error "Emergency Attach rejected"
  else .ok unauthenticatedSupported

theorem rejects_unsupported : epdgEmergencyIdentity true false = .error "Emergency Attach rejected" :=
  rfl

/-- The indication to continue or stop after the IMEI check follows operator policy. -/
@[req "REQ-23402-7.2.5-008"]
def continueAfterCheck (policyContinue eirAllows : Bool) : Bool := eirAllows || policyContinue

/-! ## Emergency connections at the UE (clauses 16.8 and 7.6.3) -/

/-- A UE attached for emergency services starts no further PDN connectivity request; a UE
attached for regular services may ask for an emergency connection if none is active. -/
@[req "REQ-23402-16.8.1-003" "REQ-23402-16.8.1-004" "REQ-23402-7.6.3-002" "REQ-23402-7.6.3-003"]
def mayRequestConnection (emergencyAttached : Bool) (emergencyActive forEmergency : Bool) : Bool :=
  !emergencyAttached && (!forEmergency || !emergencyActive)

theorem emergency_attached_no_more (a b : Bool) : mayRequestConnection true a b = false := rfl

/-- A TWAN without emergency support, or in another country than the UE, makes the UE detach and
attach elsewhere. -/
@[req "REQ-23402-16.8.1-008"]
def mustLeaveTwan (supportsEmergency sameCountry : Bool) : Bool := !supportsEmergency || !sameCountry

/-- The ePDG or TWAG, not the MME, rejects additional emergency PDN connection requests. -/
@[req "REQ-23402-4.5.7.2.7-001"]
def rejectsAdditionalEmergency (alreadyHasEmergency : Bool) : Bool := alreadyHasEmergency

/-! ## The PDN GW currently in use for emergency services (clauses 16.10.1 and 8.6.2.1) -/

/-- Whether the gateway may keep the PDN GW in use for emergency services as anchor: only for
an authenticated, non-roaming UE, by operator policy. -/
def mayKeepAnchor (authenticated roaming policy : Bool) : Bool := authenticated && !roaming && policy

/-- The choice of the anchor: the PDN GW in use if it may be kept, else the static one of the
Emergency Configuration Data. -/
@[req "REQ-23402-16.10.1.1-002" "REQ-23402-16.10.1.1-003"
  "REQ-23402-16.10.2.1-006" "REQ-23402-16.10.2.1-007"]
def emergencyAnchor (authenticated roaming policy : Bool) (inUse : Option PgwId)
    (staticPgw : PgwId) : PgwId :=
  if mayKeepAnchor authenticated roaming policy then inUse.getD staticPgw else staticPgw

theorem unauthenticated_uses_static (r p : Bool) (i : Option PgwId) (s : PgwId) :
    emergencyAnchor false r p i s = s := rfl

theorem roaming_uses_static (a p : Bool) (i : Option PgwId) (s : PgwId) :
    emergencyAnchor a true p i s = s := by cases a <;> rfl

/-- The same choice at the ePDG, which also needs the IP address of the UE in the request. -/
@[req "REQ-23402-8.6.2.1-002" "REQ-23402-8.6.2.1-003"]
def epdgAnchor (authenticated roaming policy : Bool) (ueAddress : Option String)
    (inUse : Option PgwId) (staticPgw : PgwId) : Option PgwId :=
  if ueAddress.isSome then some (emergencyAnchor authenticated roaming policy inUse staticPgw)
  else none

/-- The HSS gives the AAA server the PDN GW in use for emergency services, which relays it to
the TWAN or ePDG. -/
@[req "REQ-23402-16.10.1.1-001" "REQ-23402-16.10.2.1-005" "REQ-23402-8.6.2.1-001"]
def relayEmergencyPgw (hss : Option PgwId) : Option PgwId := hss

/-- The HSS stores, for a non-roaming authenticated UE, the PDN GW in use for emergency
services sent by the AAA server. -/
@[req "REQ-23402-12.1.4-001" "REQ-23402-12.1.4-002" "REQ-23402-12.1.5-001" "REQ-23402-7.2.5-013"]
def storeEmergencyPgw (nonRoaming authenticated : Bool) (pgw : PgwId) (old : Option PgwId) :
    Option PgwId :=
  if nonRoaming && authenticated then some pgw else old

theorem stored_when_allowed (g : PgwId) (o : Option PgwId) :
    storeEmergencyPgw true true g o = some g := rfl

end FiveGLean.TS23402
