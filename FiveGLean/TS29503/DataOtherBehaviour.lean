/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.Ee
import FiveGLean.TS29503.Pp
import FiveGLean.TS29503.DataTypes

/-!
# TS 29.503 clauses 6.4 to 6.6: behaviour required by resources and data types

URI variables, notification callbacks, monitoring configurations, reporting
values and the other sentences of the `Nudm_EE`, `Nudm_PP` and
`Nudm_NIDDAU` APIs that are not presence rules of an attribute. The presence
rules are in `DataEe`, `DataPp` and `DataNidd`.
-/

namespace FiveGLean.TS29503.Data

open FiveGLean.Spec

/-! ## URI variables -/

/-- What an identity variable of a resource URI represents. -/
inductive UeVariable where
  | gpsiOrSupi (id : String)
  | externalGroup (id : String)
  | anyUe
  deriving DecidableEq, Repr

def UeVariable.render : UeVariable → String
  | .gpsiOrSupi i => i
  | .externalGroup g => g
  | .anyUe => "anyUE"

/-- The `ueIdentity` variable of the event exposure subscription resources. -/
@[req "REQ-29503-6.4.3.2.2-002" "REQ-29503-6.4.3.2.2-003" "REQ-29503-6.4.3.2.2-004"]
def eeIdentity : UeVariable → String := UeVariable.render

@[req "REQ-29503-6.4.3.3.1-002" "REQ-29503-6.4.3.3.1-003" "REQ-29503-6.4.3.3.1-004"]
def eeIndividualIdentity : UeVariable → String := UeVariable.render

/-- The `ueId` variable of parameter provisioning; groups and any UE only where the
resource allows them. -/
@[req "REQ-29503-6.5.3.2.2-002" "REQ-29503-6.5.3.2.2-003"]
def ppIdentityOk : UeVariable → Bool
  | .anyUe => false
  | _ => true

@[req "REQ-29503-6.5.3.4.2-002" "REQ-29503-6.5.3.4.2-003" "REQ-29503-6.5.3.4.2-004"]
def ppEntryIdentity : UeVariable → String := UeVariable.render

theorem ppIdentityOk_single (i g : String) :
    ppIdentityOk (.gpsiOrSupi i) = true ∧ ppIdentityOk (.externalGroup g) = true := ⟨rfl, rfl⟩

/-- A deletion of a subscription has an empty request body. -/
@[req "REQ-29503-6.4.3.3.2.1-003"]
def deleteBody : Option String := none

/-! ## Notification callbacks -/

/-- A notification is a `POST` to the URI provided in the subscription. -/
structure Callback where
  uri : String
  method : String := "POST"
  deriving DecidableEq, Repr

@[req "REQ-29503-6.4.5.2-001" "REQ-29503-6.4.5.3-001" "REQ-29503-6.4.5.4-003"
  "REQ-29503-6.6.5.2-001"]
def callbackFor (subscribed : String) : Callback := { uri := subscribed }

/-- The data restoration callback may also be discovered through the NRF. -/
@[req "REQ-29503-6.4.5.4-001"]
def restorationCallback (subscribed discovered : Option String) : Option Callback :=
  (FiveGLean.TS29503.Ee.restorationUri subscribed discovered).map callbackFor

/-- NIDD authorization updates are generated until the validity time of the UE
expires, which ends the subscription. -/
@[req "REQ-29503-6.6.5.2-002"]
def niddNotifies (validUntil : Option Nat) (now : Nat) : Bool :=
  (validUntil.map (fun t => decide (now < t))).getD true

theorem niddNotifies_expired (t n : Nat) (h : t ≤ n) : niddNotifies (some t) n = false := by
  simp only [niddNotifies, Option.map_some, Option.getD_some, decide_eq_false_iff_not]
  omega

/-! ## Monitoring configurations (clause 6.4.6.2.3) -/

structure ImmediateRequest where
  flag : Bool := false
  /-- The event is detected by the UDM, not by a remote NF. -/
  atUdm : Bool := true
  deriving DecidableEq, Repr

/-- Whether the current status goes into the service operation response. -/
@[req "REQ-29503-6.4.6.2.3-001" "REQ-29503-6.4.6.2.3-002" "REQ-29503-6.4.6.2.3-003"]
def includeCurrentStatus (r : ImmediateRequest) (available : Bool) : Bool :=
  r.flag && r.atUdm && available

theorem includeCurrentStatus_no_flag (a b : Bool) :
    includeCurrentStatus { flag := false, atUdm := a } b = false := rfl

/-- A shared monitoring suspension. -/
structure Suspension where
  inside : List String := []
  /-- Absent when the suspension restricts no outside area. -/
  outside : Option (List String) := none
  deriving DecidableEq, Repr

/-- Monitoring in a PLMN is suspended when one of the shared suspensions lists it
as inside, or one of them lists outside PLMNs without it. -/
@[req "REQ-29503-6.4.6.2.3-010" "REQ-29503-6.4.6.2.3-011" "REQ-29503-6.4.6.2.3-012"]
def suspended (l : List Suspension) (plmn : String) : Bool :=
  l.any (fun s => s.inside.contains plmn) ||
    l.any (fun s => (s.outside.map (fun o => !o.contains plmn)).getD false)

theorem suspended_inside (s : Suspension) (l : List Suspension) (p : String)
    (h : s.inside.contains p = true) : suspended (s :: l) p = true := by
  unfold suspended
  rw [List.any_cons, h]
  rfl

/-- On inter PLMN mobility the UDM subscribes or unsubscribes at the new AMF. -/
inductive AmfAction where
  | subscribe
  | unsubscribe
  | none
  deriving DecidableEq, Repr

@[req "REQ-29503-6.4.6.2.3-013" "REQ-29503-6.4.6.2.3-014"]
def onPlmnChange (wasSuspended isSuspended : Bool) : AmfAction :=
  match wasSuspended, isSuspended with
  | true, false => .subscribe
  | false, true => .unsubscribe
  | _, _ => .none

/-! ## Monitoring reports (clause 6.4.6.2.4) -/

/-- Whether the PEI is included in a report of an event that the UDM detects. -/
@[req "REQ-29503-6.4.6.2.4-002" "REQ-29503-6.4.6.2.4-003" "REQ-29503-6.4.6.2.4-004"]
def peiInReport (roamingStatus peiRequested optIn : Bool) : Bool :=
  peiRequested || (!roamingStatus && optIn)

theorem peiInReport_requested (a b : Bool) : peiInReport a true b = true := rfl

/-- A purged registration reports the last known PLMN. -/
@[req "REQ-29503-6.4.6.2.8-001"]
def reportedPlmn (purged : Bool) (current : Option String) (lastKnown : String) : String :=
  if purged then lastKnown else current.getD lastKnown

theorem reportedPlmn_purged (c : Option String) (p : String) : reportedPlmn true c p = p := rfl

/-! ## Simple types and enumerations (clauses 6.4.6.3 and 6.5.6) -/

@[req "REQ-29503-6.4.6.3.2-001" "REQ-29503-6.4.6.3.2-002" "REQ-29503-6.5.6.1-001"]
def referenceIdOk (n : Nat) : Bool := decide (n < 2 ^ 64)

#guard referenceIdOk 0 && !referenceIdOk (2 ^ 64)

/-- Where the reachability report goes: directly from the AMF, or through the UDM. -/
@[req "REQ-29503-6.4.6.3.3-001" "REQ-29503-6.4.6.3.3-002"]
def reachabilityViaUdm (reportCfg : Option String) : Bool := reportCfg == some "INDIRECT_REPORT"

/-- A deprecated event type is handled as the PDN connectivity status event. -/
@[req "REQ-29503-6.4.6.3.3-003" "REQ-29503-6.4.6.3.3-004"]
def normalizedEvent (e : String) : String :=
  if e == "PDU_SES_REL" then "PDN_CONNECTIVITY_STATUS" else e

/-- The change that a location accuracy reports, and on which access. -/
@[req "REQ-29503-6.4.6.3.4-001" "REQ-29503-6.4.6.3.4-002" "REQ-29503-6.4.6.3.4-003"
  "REQ-29503-6.4.6.3.4-004"]
def accuracy3gpp : String → Option String
  | "CELL_LEVEL" => some "cell"
  | "RAN_NODE_LEVEL" => some "serving RAN node"
  | "TA_LEVEL" => some "tracking area"
  | "PLMN_LEVEL" => some "PLMN"
  | _ => none

@[req "REQ-29503-6.4.6.3.4-005" "REQ-29503-6.4.6.3.4-006" "REQ-29503-6.4.6.3.4-007"]
def accuracyNon3gpp : String → Option String
  | "N3IWF_LEVEL" => some "N3IWF"
  | "UE_IP" => some "UE IP address"
  | "UE_PORT" => some "UE source port"
  | _ => none

#guard accuracy3gpp "UE_IP" == none && accuracyNon3gpp "CELL_LEVEL" == none

/-- Whether a change of the PEI is reported. A change of the software version alone
is reported for `IMEISV_CHANGE` only. -/
@[req "REQ-29503-6.4.6.3.6-001" "REQ-29503-6.4.6.3.6-002"]
def reportsPeiChange (type : String) (imeiChanged svChanged : Bool) : Bool :=
  if type == "IMEI_CHANGE" then imeiChanged else imeiChanged || svChanged

theorem sv_only (b : Bool) : reportsPeiChange "IMEI_CHANGE" false b = false := by
  simp [reportsPeiChange]

/-- With indirect reporting the UDM notifies the consumer on a reachability report or
on a registration of the AMF. -/
@[req "REQ-29503-6.4.6.3.10-001"]
def indirectNotify (indirect reachabilityReport registration : Bool) : Bool :=
  indirect && (reachabilityReport || registration)

/-! ## Parameter provisioning data types -/

/-- A repeated internal group identifier is refused by the UDR. -/
@[req "REQ-29503-6.5.6.2.6-008"]
def createGroupId (existing : List String) (id : String) : Nat × Option String :=
  if existing.contains id then (403, some "INTERNAL_GROUP_ID_NOT_UNIQUE") else (201, none)

/-- A network area does not identify N3IWF nodes. -/
@[req "REQ-29503-6.5.6.2.11-001"]
def gRanNodeOk (hasN3IwfId : Bool) : Bool := !hasN3IwfId

/-- The authentication that an EEC and an ECS perform for a method. -/
@[req "REQ-29503-6.5.6.3.6-001" "REQ-29503-6.5.6.3.6-002" "REQ-29503-6.5.6.3.6-003"]
def ecsAuthentication : String → Option String
  | "TLS_CLIENT_SERVER_CERTIFICATE" => some "mutual TLS"
  | "TLS_AKMA" => some "AKMA pre-shared key"
  | "TLS_GBA" => some "GBA pre-shared key"
  | _ => none

/-- The simple types that the clauses list are carried as strings and numbers. -/
@[req "REQ-29503-6.5.6.3.2-001" "REQ-29503-6.6.6.3.2-001"]
def simpleTypes : List String := ["Uri", "DateTime", "Dnn", "Supi", "Gpsi"]

/-! ## Service specific authorization and SMS delivery status resources -/

/-- The information of a request that creates or removes an authorization. -/
@[req "REQ-29503-6.8.3.2.4.2.2-002" "REQ-29503-6.8.3.2.4.3.2-002"]
def ssauRequestParts : List (String × List String) :=
  [("authorize", ["authUpdateCallbackUri", "snssai", "dnn", "mtcProviderInformation", "afId"]),
    ("remove", ["authId"])]

@[req "REQ-29503-6.8.5.2-001"]
def ssauCallback (provided : String) : Callback := callbackFor provided

/-- The delivery status report names the SM-Delivery status. -/
@[req "REQ-29503-6.9.3.2.4.2.2-002"]
def smsReportElement : String := "smStatusReport"

/-! ## `Nudm_UEID` operation (clause 6.10.4) -/

/-- The answers of the de-concealment operation: the SUPI, or an error whose
`cause` says why. -/
@[req "REQ-29503-6.10.4.2.2-001" "REQ-29503-6.10.4.2.2-002" "REQ-29503-6.10.4.2.2-003"
  "REQ-29503-6.10.4.2.2-004"]
def deconcealAnswer (supi : Option String) (cause : String) : Nat × String :=
  match supi with
  | some s => (200, s)
  | none => (if cause == "USER_NOT_FOUND" then 404 else 501, cause)

theorem deconcealAnswer_ok (s c : String) : deconcealAnswer (some s) c = (200, s) := rfl

/-! ## Descriptions of the OpenAPI definitions (Annex A) -/

/-- The `supported-features` query parameter of some operations should not be used,
and the local policy applies in its absence. -/
@[req "REQ-29503-A.2-001" "REQ-29503-A.2-002"]
def queryFeatures (_received : Option String) (localPolicy : String) : String := localPolicy

@[req "REQ-29503-A.2-003"]
def codeWordInUe : String := "CODEWORD_CHECK_IN_UE"

/-- The SMSF Diameter address and E.164 number should be present with their
protocol. -/
@[req "REQ-29503-A.3-001" "REQ-29503-A.3-002" "REQ-29503-A.3-003"]
def smsfAddresses (supportsDiameter supportsMap : Bool) : List String :=
  (if supportsDiameter then ["smsfDiameterAddress"] else []) ++
    (if supportsMap then ["smsfMAPAddress"] else [])

/-- The UDM should send only the vectors that 5G ProSe needs. -/
@[req "REQ-29503-A.4-001"]
def proSeVectors (requested : Nat) (vectors : List String) : List String := vectors.take requested

/-- The key `ALL` of a failed monitoring configuration applies to every
reference. -/
@[req "REQ-29503-A.5-001" "REQ-29503-A.5-002"]
def failedFor (failed : List (String × String)) (referenceId : String) : Option String :=
  (failed.lookup referenceId).orElse fun _ => failed.lookup "ALL"

@[req "REQ-29503-A.5-003"]
def deprecatedEvent (e : String) : Bool := e == "PDU_SES_EST" || e == "PDU_SES_REL"

/-- The entries of `membersData` are empty objects. -/
@[req "REQ-29503-A.6-001" "REQ-29503-A.6-002"]
def membersDataOk (values : List String) : Bool := values.all (· == "{}")

/-- A complete list of serving PLMNs with their enhanced coverage configuration. -/
@[req "REQ-29503-A.6-003"]
def coverageAllowed (plmns : List (String × String)) (serving : String) : Option String :=
  plmns.lookup serving

end FiveGLean.TS29503.Data
