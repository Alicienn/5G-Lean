/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Session

/-!
# TS 23.501: LADN and secondary DN authentication

Computable data and decisions for LADN availability, service-area presence and
PDU-session handling (5.6.5), and secondary DN-AAA authorization (5.6.6).
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## Clause 5.6.5: Local Area Data Network -/

/-- A LADN key identifies a DNN and, when applicable, an S-NSSAI. -/
structure LadnKey where
  dnn : String
  snssai : Option String := none
  deriving DecidableEq, Repr

/-- A LADN location is represented by its Tracking Area identifier. -/
abbrev LadnTrackingArea := String

/-- A LADN service area is a set of Tracking Areas. -/
abbrev LadnServiceArea := List LadnTrackingArea

/-- AMF configuration for one LADN, with the assigned Registration Area kept separate. -/
structure LadnConfig where
  key : LadnKey
  serviceArea : LadnServiceArea
  registrationArea : LadnServiceArea
  deriving Repr

/-- The service area advertised to the UE is the intersection with its Registration Area. -/
@[req "REQ-23501-5.6.5-001" "REQ-23501-5.6.5-029" "REQ-23501-5.6.5-027"
  "REQ-23501-5.6.5-028"]
def LadnConfig.advertisedArea (c : LadnConfig) : LadnServiceArea :=
  c.serviceArea.filter (· ∈ c.registrationArea)

/-- The AMF does not derive or modify the Registration Area from LADN availability. -/
@[req "REQ-23501-5.6.5-001"]
def LadnConfig.registrationAreaAfterLadnUpdate (c : LadnConfig) (_ : LadnServiceArea) :=
  c.registrationArea

/-- Request options for retrieving LADN information at registration. -/
inductive LadnInfoRequest where
  | none
  | selected (keys : List LadnKey)
  | all
  deriving DecidableEq, Repr

/-- Select subscribed LADNs, respecting an explicit request and wildcard subscription. -/
@[req "REQ-23501-5.6.5-002" "REQ-23501-5.6.5-003"]
def selectLadnInfo (configured subscribed : List LadnKey) (wildcard : Bool)
    (request : LadnInfoRequest) : List LadnKey :=
  let candidates := match request with
    | .none => subscribed
    | .selected keys => keys.filter (fun k => wildcard || k ∈ subscribed)
    | .all => if wildcard then configured else configured.filter (· ∈ subscribed)
  candidates.filter (fun k => k ∈ configured)

/-- Flags describing LADN-per-(DNN, S-NSSAI) capability and provisioning support. -/
@[req "REQ-23501-5.6.5-024" "REQ-23501-5.6.5-025" "REQ-23501-5.6.5-026"]
structure LadnPerSliceSupport where
  /-- Whether the 5GS supports LADN per DNN and S-NSSAI. -/
  systemSupports : Bool
  /-- Whether the UE indicated support in UE MM Core Network Capability. -/
  ueSupports : Bool
  /-- Whether the service area is provisioned for a group or an individual subscriber. -/
  provisionedPerGroupOrSub : Bool
  deriving DecidableEq, Repr

/-- Select the LADN service area advertised to the UE according to UE per-slice support and
whether DNN-only or (DNN, S-NSSAI) areas exist at the AMF. -/
@[req "REQ-23501-5.6.5-030" "REQ-23501-5.6.5-031" "REQ-23501-5.6.5-032"
  "REQ-23501-5.6.5-033"]
def selectLadnAreaForUe (ueSupportsPerSlice singleSliceSub : Bool)
    (dnnArea dnnSliceArea : Option LadnServiceArea) : Option LadnServiceArea :=
  if ueSupportsPerSlice then dnnSliceArea
  else match dnnArea, dnnSliceArea with
    | some area, _ => some area
    | none, some area => if singleSliceSub then some area else none
    | none, none => none

/-- LADN information is supplied at registration or configuration update when selected. -/
@[req "REQ-23501-5.6.5-004"]
inductive LadnInfoDelivery where
  | registration
  | configurationUpdate
  deriving DecidableEq, Repr

/-- The UE's known service area for each LADN key. Missing information means outside. -/
structure LadnUeInfo where
  areas : List (LadnKey × LadnServiceArea)
  deriving Repr

/-- Determine UE presence; absent LADN service-area information is treated as outside. -/
@[req "REQ-23501-5.6.5-005"]
def ladnUeInside (info : LadnUeInfo) (key : LadnKey) (ta : LadnTrackingArea) : Bool :=
  match info.areas.lookup key with
  | none => false
  | some area => decide (ta ∈ area)

/-- The UE actions available for an LADN session at its current location. -/
structure LadnUeActions where
  requestActivation : Bool
  sendNasPayload : Bool
  establishOrModify : Bool
  deriving DecidableEq, Repr

/-- Outside the LADN service area, the UE shall not activate UP, send NAS user data, or
establish/modify a PDU session for the LADN DNN. -/
@[req "REQ-23501-5.6.5-006" "REQ-23501-5.6.5-007" "REQ-23501-5.6.5-008"]
def ladnUeActionsOutside : LadnUeActions :=
  { requestActivation := false, sendNasPayload := false, establishOrModify := false }

/-- Inside the LADN service area, the UE may establish/modify, activate UP, and send NAS data. -/
@[req "REQ-23501-5.6.5-009" "REQ-23501-5.6.5-010" "REQ-23501-5.6.5-011"]
def ladnUeActionsInside : LadnUeActions :=
  { requestActivation := true, sendNasPayload := true, establishOrModify := true }

/-- UE LADN actions: no activation, payload or establishment/modification outside the area. -/
def ladnUeActions (inside : Bool) : LadnUeActions :=
  if inside then ladnUeActionsInside else ladnUeActionsOutside

/-- Outside the LADN service area, all three UE session actions are forbidden. -/
@[req "REQ-23501-5.6.5-006" "REQ-23501-5.6.5-007" "REQ-23501-5.6.5-008"]
theorem ladnUeActions_outside_forbidden :
    ladnUeActions false = { requestActivation := false, sendNasPayload := false,
                            establishOrModify := false } := rfl

/-- AMF presence information forwarded for LADN establishment or service requests. -/
@[req "REQ-23501-5.6.5-012" "REQ-23501-5.6.5-013" "REQ-23501-5.6.5-034"]
def ladnSmfMayAccept (presence : Option Bool) : Bool := presence == some true

/-- An LADN request is accepted only when presence is explicitly reported inside. -/
@[req "REQ-23501-5.6.5-012"]
theorem ladn_accept_implies_inside (p : Option Bool)
    (h : ladnSmfMayAccept p = true) : p = some true := by
  cases p with
  | none => simp [ladnSmfMayAccept] at h
  | some value => simp [ladnSmfMayAccept] at h; simp [h]

/-- The SMF mobility report contains the LADN key whose presence is monitored. -/
@[req "REQ-23501-5.6.5-013" "REQ-23501-5.6.5-034"]
def ladnMobilitySubscription (key : LadnKey) : LadnKey := key

/-- Presence states reported to the SMF for an LADN service area. -/
inductive LadnPresence where
  | inside
  | outside
  | unknown
  deriving DecidableEq, Repr

/-- The SMF action in response to a LADN presence notification. -/
inductive LadnSmfAction where
  | release
  | deactivateAndDisableNotification
  | enableNotification
  | enableAndTriggerOnDownlink
  deriving DecidableEq, Repr

/-- Policy for handling an outside notification. -/
inductive LadnOutsidePolicy where
  | release
  | retainDeactivated
  deriving DecidableEq, Repr

/-- SMF action when UE presence in the LADN service area is OUT. -/
@[req "REQ-23501-5.6.5-014" "REQ-23501-5.6.5-015" "REQ-23501-5.6.5-016"]
def ladnOutsideAction : LadnOutsidePolicy → LadnSmfAction
  | .release => .release
  | .retainDeactivated => .deactivateAndDisableNotification

/-- SMF action when UE presence in the LADN service area is IN. -/
@[req "REQ-23501-5.6.5-017" "REQ-23501-5.6.5-018" "REQ-23501-5.6.5-019"]
def ladnInsideAction : LadnSmfAction := .enableAndTriggerOnDownlink

/-- SMF action when UE presence in the LADN service area is UNKNOWN. -/
@[req "REQ-23501-5.6.5-020" "REQ-23501-5.6.5-021" "REQ-23501-5.6.5-022"]
def ladnUnknownAction : LadnSmfAction := .enableNotification

/-- Choose outside-area handling using mobility analytics when available. -/
@[req "REQ-23501-5.6.5-023"]
def ladnOutsidePolicyFromAnalytics (prefersRelease : Bool) : LadnOutsidePolicy :=
  if prefersRelease then .release else .retainDeactivated

/-- Handle LADN presence according to operator policy; inside/unknown enable notification. -/
def ladnPresenceAction : LadnPresence → LadnOutsidePolicy → LadnSmfAction
  | .outside, policy => ladnOutsideAction policy
  | .inside, _ => ladnInsideAction
  | .unknown, _ => ladnUnknownAction

/-- An activated LADN UP connection is permitted only while inside its service area. -/
@[req "REQ-23501-5.6.5-006" "REQ-23501-5.6.5-012"]
def ladnCanActivate (inside : Bool) : Bool := inside

/-- Activation of an LADN PDU session implies that the UE is within the service area. -/
theorem ladn_activation_only_inside (inside : Bool)
    (h : ladnCanActivate inside = true) : inside = true := by
  exact h

/-! ## Clause 5.6.6: secondary authentication and authorization -/

/-- DN authorization data that may be returned for an established PDU session. -/
@[req "REQ-23501-5.6.6-003" "REQ-23501-5.6.6-004" "REQ-23501-5.6.6-005"]
structure SecAuthData where
  profileIndex : Option Nat := none
  allowedMacs : List Mac := []
  allowedVlans : List Nat := []
  vlanHandling : Option String := none
  sessionAmbr : Option Nat := none
  framedRoutes : List String := []
  l2tpInfo : Option String := none
  deriving DecidableEq, Repr

/-- Framed-route and L2TP fields carried in DN authorization data. -/
@[req "REQ-23501-5.6.6-011" "REQ-23501-5.6.6-012"]
def SecAuthData.tunnelAndRouteInfo (data : SecAuthData) : List String × Option String :=
  (data.framedRoutes, data.l2tpInfo)

/-- DN authorization lists apply only to Ethernet sessions. -/
@[req "REQ-23501-5.6.6-006" "REQ-23501-5.6.6-007" "REQ-23501-5.6.6-008"]
def secAuthDataValidFor (data : SecAuthData) (kind : PduType) : Bool :=
  kind == .ethernet || (data.allowedMacs.isEmpty && data.allowedVlans.isEmpty &&
    data.vlanHandling.isNone)

/-- The DN-authorized Session AMBR takes precedence over the subscribed value. -/
@[req "REQ-23501-5.6.6-009" "REQ-23501-5.6.6-010"]
def secAuthEffectiveAmbr (subscribed : Nat) (data : SecAuthData) : Nat :=
  data.sessionAmbr.getD subscribed

/-- A DN-authorized Session AMBR overrides the subscribed value. -/
@[req "REQ-23501-5.6.6-010"]
theorem secAuthEffectiveAmbr_dn_precedence (subscribed dnAmbr : Nat) (data : SecAuthData)
    (h : data.sessionAmbr = some dnAmbr) :
    secAuthEffectiveAmbr subscribed data = dnAmbr := by
  simp [secAuthEffectiveAmbr, h]

/-- Secondary authentication outcome for a PDU-session establishment. -/
inductive SecAuthResult where
  | notRequired
  | authorized (data : Option SecAuthData)
  | failed
  deriving DecidableEq, Repr

/-- Session disposition after secondary authentication. -/
inductive SecAuthSessionState where
  | rejected
  | established (data : Option SecAuthData)
  deriving DecidableEq, Repr

/-- Failed secondary authentication rejects establishment; success allows it. -/
@[req "REQ-23501-5.6.6-013" "REQ-23501-5.6.6-014" "REQ-23501-5.6.6-017"]
def secAuthEstablishment : SecAuthResult → SecAuthSessionState
  | .failed => .rejected
  | .notRequired => .established none
  | .authorized data => .established data

/-- Failed secondary authentication cannot yield an established PDU session. -/
@[req "REQ-23501-5.6.6-014"]
theorem secAuth_failure_rejects : secAuthEstablishment .failed = .rejected := rfl

/-- DN-specific identity may be presented for authentication or authorization by the DN. -/
@[req "REQ-23501-5.6.6-001" "REQ-23501-5.6.6-002"]
def secAuthIdentityAccepted (identityProvided dnAccepts : Bool) : Bool :=
  identityProvided && dnAccepts

/-- Whether a UE-provisioning session uses connectivity that reaches the provisioning server. -/
@[req "REQ-23501-5.6.6-015" "REQ-23501-5.6.6-016"]
def secAuthProvisioningAllowed (supportsRemoteProvisioning connectionReachesServer : Bool) : Bool :=
  !supportsRemoteProvisioning || connectionReachesServer

/-- Adding a PDU session anchor does not run secondary authentication again. -/
@[req "REQ-23501-5.6.6-018"]
def secAuthOnAnchorAddition : SecAuthSessionState → SecAuthSessionState
  | state => state

/-- Apply policy-controlled notification of UPF MAC address changes to DN-AAA. -/
@[req "REQ-23501-5.6.6-019"]
def secAuthNotifyMacChange (policyRequiresNotification : Bool) : Bool :=
  policyRequiresNotification

/-- Local authorization data is used when DN-AAA supplies none. -/
@[req "REQ-23501-5.6.6-020"]
def secAuthUseData (localData : SecAuthData) (dnData : Option SecAuthData) : SecAuthData :=
  dnData.getD localData

/-- A DN-AAA revocation request releases the session; an update request updates its data. -/
inductive SecAuthDnRequest where
  | revoke
  | update (data : SecAuthData)
  deriving Repr

/-- SMF action following a DN-AAA revocation or authorization-data update. -/
inductive SecAuthDnAction where
  | release
  | update (data : SecAuthData)
  deriving Repr

@[req "REQ-23501-5.6.6-021" "REQ-23501-5.6.6-022"]
def secAuthHandleDnRequest : SecAuthDnRequest → SecAuthDnAction
  | .revoke => .release
  | .update data => .update data

/-- Re-authentication may be triggered by either the DN-AAA server or the SMF. -/
@[req "REQ-23501-5.6.6-023"]
inductive SecAuthReauthTrigger where
  | dnAaa
  | smf
  deriving DecidableEq, Repr

/-- Values received during re-authorization that are reported to the PCF. -/
@[req "REQ-23501-5.6.6-024"]
def secAuthPcfReport (data : SecAuthData) : Option (Option Nat × Option Nat) :=
  if data.sessionAmbr.isSome || data.profileIndex.isSome then
    some (data.sessionAmbr, data.profileIndex)
  else none

end FiveGLean.TS23501
