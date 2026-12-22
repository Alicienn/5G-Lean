/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: UDM, AUSF and CHF related services (clauses 5.2.3 to 5.2.5, 5.2.16 and 5.2.18)

The optional information of the service operations as catalogues, and the rules
those operations impose as executable functions.
-/

namespace FiveGLean.TS23502.UdmServices

open FiveGLean.Spec

/-- AMF or SMF may subscribe to P-CSCF restoration at registration. -/
@[req "REQ-23502-5.2.3.2.1-001"]
def subscribesRestoration (consumerIsAmfOrSmf wants : Bool) : Bool := consumerIsAmfOrSmf && wants

/-- Optional inputs of Nudm_UECM_Registration. -/
@[req "REQ-23502-5.2.3.2.1-002"]
def registrationInputs : List String :=
  ["pei", "pcscfRestoration", "nid", "backupAmf", "imsVoiceSupport", "srvccCapability",
   "epdgAccess", "vgmlcId"]

/-- A retrieved PEI is always provided to the UDM so that it holds the latest. -/
@[req "REQ-23502-5.2.3.2.1-003"]
def registerPei (retrieved : Option Nat) (stored : Option Nat) : Option Nat := retrieved <|> stored

/-- A GPSI list, when present, has at least one GPSI. -/
@[req "REQ-23502-5.2.3.3.1-001"]
def validGpsiList : Option (List Nat) → Bool
  | some l => !l.isEmpty
  | none => true

/-- Mobility subscription data. -/
@[req "REQ-23502-5.2.3.3.1-002" "REQ-23502-5.2.3.3.1-003" "REQ-23502-5.2.3.3.1-004"
  "REQ-23502-5.2.3.3.1-005"]
def mobilityData : List String :=
  ["allowedCagList", "cagOnly", "cagValidity", "periodicRegistrationTimer", "activeTime",
   "mbsrLocationTime"]

/-- Overriding information and CHF group. -/
@[req "REQ-23502-5.2.3.3.1-006" "REQ-23502-5.2.3.3.1-007" "REQ-23502-5.2.3.3.1-008"
  "REQ-23502-5.2.3.3.1-009"]
def mobilityOverrides : List String :=
  ["overridesAmfConfiguration", "chfGroupId", "astiAuthorization", "astiActiveTimes"]

/-- Time synchronization coverage and clock quality attributes. -/
@[req "REQ-23502-5.2.3.3.1-010" "REQ-23502-5.2.3.3.1-011"]
def timeSyncData : List String :=
  ["timeSyncCoverageArea", "timeSource", "utcTraceability", "gnssTraceability", "syncState",
   "clockAccuracy", "frequencyStability"]

/-- Session management subscription data. -/
@[req "REQ-23502-5.2.3.3.1-012" "REQ-23502-5.2.3.3.1-013" "REQ-23502-5.2.3.3.1-014"
  "REQ-23502-5.2.3.3.1-015"]
def sessionData : List String :=
  ["nefInfrequentData", "staticAddressSmf", "overridesSmsfConfiguration", "smsfChfGroupId"]

/-- SMF overrides, CHF group and VLAN tags. -/
@[req "REQ-23502-5.2.3.3.1-016" "REQ-23502-5.2.3.3.1-017" "REQ-23502-5.2.3.3.1-018"
  "REQ-23502-5.2.3.3.1-019"]
def smfData : List String :=
  ["overridesSmfConfiguration", "smfChfGroupId", "allowedVlanTags", "dnAaaAddressing"]

/-- MSISDN use and the authorized time synchronization service of an AF. -/
@[req "REQ-23502-5.2.3.3.1-020" "REQ-23502-5.2.3.3.1-021" "REQ-23502-5.2.3.3.1-022"
  "REQ-23502-5.2.3.3.1-023"]
def authorizedTimeData : List String :=
  ["msisdnForT4", "authorizedCoverageArea", "authorizedTimePeriods", "authorizedErrorBudget"]

/-- Clock quality the AF may request. -/
@[req "REQ-23502-5.2.3.3.1-024" "REQ-23502-5.2.3.3.1-025" "REQ-23502-5.2.3.3.1-026"]
def afClockData : List String :=
  ["afClockQualityRequest", "acceptanceCriteriaSets", "tssAttributes"]

/-- The UDM answers only an authorized consumer. -/
@[req "REQ-23502-5.2.3.3.2-001"]
def authorizedGet (authorized : List Nat) (consumer : Nat) : Bool := authorized.contains consumer

/-- Subscriber data returned to an SMF. -/
@[req "REQ-23502-5.2.3.3.2-002"]
def smfSubscriberData : List String :=
  ["allowedPduSessionTypes", "allowedSscModes", "defaultQos", "subscribedSnssais"]

/-- An AMF that already holds the data asks for Steering of Roaming information according to the registration type. -/
@[req "REQ-23502-5.2.3.3.2-003"]
def sorIndicator (needsSor initialRegistration emergency : Bool) : Option String :=
  if !needsSor then none
  else if initialRegistration then some "Initial Registration"
  else if emergency then some "Emergency Registration" else none

/-- Session data in an update notification. -/
@[req "REQ-23502-5.2.3.3.3-001"]
def updatedSessionData : List String :=
  ["allowedPduSessionTypes", "allowedSscModes", "defaultQos"]

/-- A failed notification of the AMF sets a cause value. -/
@[req "REQ-23502-5.2.3.3.3-002"]
def notificationCause (ok : Bool) (cause : Nat) : Option Nat := if ok then none else some cause

/-- Subscriptions are allowed to authorized consumers only. -/
@[req "REQ-23502-5.2.3.3.4-001"]
def authorizedSubscribe (authorized : List Nat) (consumer : Nat) : Bool := authorized.contains consumer

/-- In a SNPN the AUSF may be asked to authenticate towards an AAA server. -/
@[req "REQ-23502-5.2.3.4.1-001"]
def authenticationTarget (snpn useAaaS : Bool) : String :=
  if snpn && useAaaS then "AAA-S" else "AUSF"

/-- A combined SCEF+NEF marks a monitoring event applicable to EPC too, possibly with the SCEF address. -/
@[req "REQ-23502-5.2.3.5.2-001"]
def epcApplicable (applicableToEpc : Bool) (scefAddress : Option Nat) : Bool × Option Nat :=
  (applicableToEpc, if applicableToEpc then scefAddress else none)

/-- AM policy information of the PCF, from the V-PCF when roaming. -/
@[req "REQ-23502-5.2.5.2.1-001" "REQ-23502-5.2.5.2.1-002" "REQ-23502-5.2.5.2.1-003"
  "REQ-23502-5.2.5.2.1-004"]
def amPolicyInformation : List String :=
  ["accessAndMobilityPolicy", "policyTriggers"]

/-- Subscriptions and updates of the AM policy association. -/
@[req "REQ-23502-5.2.5.2.1-005" "REQ-23502-5.2.5.2.1-006" "REQ-23502-5.2.5.2.1-007"
  "REQ-23502-5.2.5.2.1-008"]
def amPolicyOperations : List String :=
  ["subscribeAmf", "createResponsePolicy", "updateResponsePolicy", "updateNotify"]

/-- Policy authorization events are early or late. -/
@[req "REQ-23502-5.2.5.3.5-001"]
def eventNotificationType : List String :=
  ["EARLY", "LATE"]

/-- Policy information of a PDU Session. -/
@[req "REQ-23502-5.2.5.4.1-001" "REQ-23502-5.2.5.4.1-002" "REQ-23502-5.2.5.4.1-003"
  "REQ-23502-5.2.5.4.1-004"]
def smPolicyInformation : List String :=
  ["sessionPolicy", "pccRules", "policyTriggers"]

/-- Policy delivery of the SM policy association. -/
@[req "REQ-23502-5.2.5.4.1-005" "REQ-23502-5.2.5.4.1-006" "REQ-23502-5.2.5.4.1-007"]
def smPolicyOperations : List String :=
  ["createResponsePolicy", "updateResponsePolicy", "updateNotify"]

/-- UE policy association consumers and providers. -/
@[req "REQ-23502-5.2.5.6.1-001" "REQ-23502-5.2.5.6.1-002" "REQ-23502-5.2.5.6.1-003"
  "REQ-23502-5.2.5.6.1-004"]
def uePolicyConsumers : List String :=
  ["amf", "sessionPcfOnEps", "hPcfUrsp", "andsp", "policyTriggers"]

/-- Trigger handling of the UE policy association. -/
@[req "REQ-23502-5.2.5.6.1-005" "REQ-23502-5.2.5.6.1-006" "REQ-23502-5.2.5.6.1-007"
  "REQ-23502-5.2.5.6.1-008"]
def uePolicyOperations : List String :=
  ["reportTrigger", "subscribeAmf", "createResponsePolicy", "updatedPolicy"]

/-- Updates towards a target AMF. -/
@[req "REQ-23502-5.2.5.6.1-009" "REQ-23502-5.2.5.6.1-010" "REQ-23502-5.2.5.6.1-011"]
def uePolicyRelocation : List String :=
  ["triggerFromTargetAmf", "policyToTargetAmf", "updateNotify"]

/-- The notification names the receiving NF. -/
@[req "REQ-23502-5.2.5.7.2-001"]
def policyEventReceiver : List String :=
  ["receivingNfId"]

/-- Several events occurring at once may be reported together with their time stamp. -/
@[req "REQ-23502-5.2.5.7.4-001"]
def groupByTime (events : List (Nat × Nat)) (t : Nat) : List Nat :=
  (events.filter (·.2 == t)).map (·.1)

/-- Procedures that invoke slice selection, and the roaming cases. -/
@[req "REQ-23502-5.2.16.2.1-001" "REQ-23502-5.2.16.2.1-002" "REQ-23502-5.2.16.2.1-003"
  "REQ-23502-5.2.16.2.1-004"]
def nssfInvocationContexts : List String :=
  ["registration", "interPlmnMobility", "pduSessionEstablishment", "configurationUpdate",
   "amfReallocation", "vplmnHNrf", "hplmnNsiId", "servingPlmnUpdate"]

/-- The NSSF provides the authorized NSAGs per tracking area if it has them. -/
@[req "REQ-23502-5.2.16.3.2-001"]
def nsagPerTai (info : Option (List (Nat × Nat))) : List (Nat × Nat) := info.getD []

/-- The NSSF may notify that a slice or slice instance is to be replaced. -/
@[req "REQ-23502-5.2.16.3.3-001"]
def replacement (snssai : Nat) (alternative : Option Nat) : Nat := alternative.getD snssai

/-- Inputs of the replacement subscription. -/
@[req "REQ-23502-5.2.16.3.4-001"]
def replacementSubscription : List String :=
  ["servedSnssais", "nfType", "requesterId", "event"]

/-- An expiry in the answer never exceeds the requested one. -/
@[req "REQ-23502-5.2.16.3.4-002"]
def expiry (requested : Option Nat) (policy : Nat) : Nat :=
  match requested with
  | some r => min r policy
  | none => policy

theorem expiry_le_requested (r p : Nat) : expiry (some r) p ≤ r := Nat.min_le_left r p

/-- A UCMF dictionary entry has no UTRAN radio capabilities. -/
@[req "REQ-23502-5.2.18.2.1-001"]
def validEntry (utranCapabilities : Option (List UInt8)) : Bool := utranCapabilities.isNone

/-- Entries are deleted by UE radio capability ID, or by IMEI/TAC. -/
@[req "REQ-23502-5.2.18.2.2-001"]
def deleteEntries (dictionary : List (Nat × Nat)) (ids tacs : List Nat) : List (Nat × Nat) :=
  dictionary.filter fun e => !ids.contains e.1 && !tacs.contains e.2

/-- The paging radio capability follows the coding format: NR paging also carries E-UTRA when the PLMN supports E-UTRA connected to 5GC. -/
@[req "REQ-23502-5.2.18.3.1-001" "REQ-23502-5.2.18.3.1-002"]
def pagingRats (nrFormat plmnHasEutra5gc : Bool) : List String :=
  if !nrFormat then ["E-UTRA"] else if plmnHasEutra5gc then ["NR", "E-UTRA"] else ["NR"]

/-- Only an authorized consumer may subscribe to UCMF updates. -/
@[req "REQ-23502-5.2.18.3.3-001"]
def authorizedUcmf (authorized : List Nat) (consumer : Nat) : Bool := authorized.contains consumer

end FiveGLean.TS23502.UdmServices
