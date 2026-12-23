/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.Calls

/-!
# TS 29.513 clauses 5.5.2 to 5.5.4, 5.5.8 and 5.5.9: PFD management, traffic influence,
# service parameters, background data transfer and QoS monitoring
-/

namespace FiveGLean.TS29513.Flows

open FiveGLean.Spec

/-! ### PFD management, clause 5.5.2 -/

inductive PfdChange where
  | create | update | remove
  deriving DecidableEq, Repr

/-- The NEF stores the change in the "Individual PFD Data" of the application, and the UDR
answers. -/
@[req "REQ-29513-5.5.2.1-001" "REQ-29513-5.5.2.1-002" "REQ-29513-5.5.2.1-003"
  "REQ-29513-5.5.2.1-004"]
def pfdUdrCall (c : PfdChange) (appId : String) : Call :=
  match c with
  | .create => ⟨.nef, .udr, "Nudr_DataRepository_Create", .put, "Individual PFD Data/" ++ appId⟩
  | .update => ⟨.nef, .udr, "Nudr_DataRepository_Update", .put, "Individual PFD Data/" ++ appId⟩
  | .remove =>
    ⟨.nef, .udr, "Nudr_DataRepository_Delete", .delete, "Individual PFD Data/" ++ appId⟩

private def pfdApps : String := "{apiRoot}/nnef-pfdmanagement/v1/applications"

/-- The SMF retrieves PFDs for one or several applications: GET for the full pull, POST
"partialpull" for the partial one when "PartialPull" is supported. -/
@[req "REQ-29513-5.5.2.2.1-001" "REQ-29513-5.5.2.2.1-002" "REQ-29513-5.5.2.2.1-003"]
def pfdFetch (partialPull featurePartialPull : Bool) (appIds : List String) : Call :=
  if partialPull && featurePartialPull then
    ⟨.smf, .nef, "Nnef_PFDmanagement_Fetch", .post, pfdApps ++ "/partialpull"⟩
  else match appIds with
    | [a] => ⟨.smf, .nef, "Nnef_PFDmanagement_Fetch", .get, pfdApps ++ "/" ++ a⟩
    | _ => ⟨.smf, .nef, "Nnef_PFDmanagement_Fetch", .get,
        pfdApps ++ "?application-ids=" ++ ",".intercalate appIds⟩

/-- The PFDF reads the PFDs from the UDR. -/
@[req "REQ-29513-5.5.2.2.1-005" "REQ-29513-5.5.2.2.1-006" "REQ-29513-5.5.2.2.1-007"]
def pfdUdrQuery (appIds : List String) : Call :=
  match appIds with
  | [a] => ⟨.pfdf, .udr, "Nudr_DataRepository_Query", .get, "Individual PFD Data/" ++ a⟩
  | _ => ⟨.pfdf, .udr, "Nudr_DataRepository_Query", .get, "PFD Data"⟩

/-- With "NotificationPush" the PFDF may tell the SMF which operation each pushed PFD needs. -/
@[req "REQ-29513-5.5.2.2.1-004"]
def pfdOperation (notificationPush : Bool) (op : String) : Option String :=
  if notificationPush then some op else none

/-- The PFDF updates or deletes PFDs in the SMF, with PfdChangeNotification, or asks it to
retrieve them with a NotificationPush. -/
@[req "REQ-29513-5.5.2.2.2-001" "REQ-29513-5.5.2.2.2-002" "REQ-29513-5.5.2.2.2-003"]
def pfdNotify (push notificationPush : Bool) (notifyUri : String) : Call :=
  if push && notificationPush then
    ⟨.pfdf, .smf, "Nnef_PFDmanagement_Notify", .post, notifyUri ++ "/notifypush"⟩
  else ⟨.pfdf, .smf, "Nnef_PFDmanagement_Notify", .post, notifyUri⟩

/-- On a push the SMF uses the full or the partial pull, and may later unsubscribe. -/
@[req "REQ-29513-5.5.2.2.2-004" "REQ-29513-5.5.2.2.2-005"]
def onPush (partialPull featurePartialPull : Bool) (apps : List String) (stop : Bool) :
    List Call :=
  [pfdFetch partialPull featurePartialPull apps] ++
  onlyIf stop ⟨.smf, .nef, "Nnef_PFDmanagement_Unsubscribe", .delete,
    "Individual PFD subscription"⟩

/-! ### AF influence on traffic routing, clause 5.5.3 -/

/-- The content of an AF request: the influenced functions and event subscriptions. -/
structure InfluenceRequest where
  routing : Bool := false
  steeringN6 : Bool := false
  headerHandling : Bool := false
  smfEvents : List String := []
  upfEvents : List String := []
  ulBuffering : Bool := false
  deriving Repr

@[req "REQ-29513-5.5.3.1-001" "REQ-29513-5.5.3.1-002" "REQ-29513-5.5.3.1-003"]
def influences (r : InfluenceRequest) : Bool := r.routing || r.steeringN6 || r.headerHandling

/-- Where the AF sends a request for sessions not identified by a UE address. -/
inductive InfluenceTarget where
  | nefStoresInUdr | vNefStoresInVUdr | hPcf (viaHNef : Bool)
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.3.1-004" "REQ-29513-5.5.3.1-005" "REQ-29513-5.5.3.1-006"]
def influenceTarget (hrSbo vplmnSla viaHNef : Bool) : InfluenceTarget :=
  if !hrSbo then .nefStoresInUdr
  else if vplmnSla then .vNefStoresInVUdr else .hPcf viaHNef

/-- The requests for an individual UE address: who is in the PCC rule notification URI. -/
inductive UpNotificationCase where
  | nef | af | pCscf
  deriving DecidableEq, Repr

structure NotificationTarget where
  uri : String
  correlationId : String
  /-- The PCF itself is the receiver (P-CSCF requests for UE-Satellite-UE). -/
  isPcf : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.3.2-001" "REQ-29513-5.5.3.2-002" "REQ-29513-5.5.3.2-003"]
def ruleNotification (c : UpNotificationCase) (uri correlation pcfUri pcfCorrelation : String) :
    NotificationTarget :=
  match c with
  | .nef | .af => ⟨uri, correlation, false⟩
  | .pCscf => ⟨pcfUri, pcfCorrelation, true⟩

/-- Early notification comes before the user plane is reconfigured, late notification after. -/
inductive SmfStep where
  | notify | reconfigure
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.3.2-004" "REQ-29513-5.5.3.2-005"]
def upPathSteps (early late : Bool) : List SmfStep :=
  (if early then [.notify] else []) ++ [.reconfigure] ++ (if late then [.notify] else [])

theorem upPathSteps_early_first (late : Bool) : (upPathSteps true late).head? = some .notify := by
  cases late <;> rfl

theorem upPathSteps_late_last (early : Bool) :
    (upPathSteps early true).getLast? = some .notify := by
  cases early <;> rfl

/-- When AF acknowledgement is expected the SMF gives an URI for it, which the NEF also gives
towards the AF. -/
@[req "REQ-29513-5.5.3.2-006" "REQ-29513-5.5.3.2-007" "REQ-29513-5.5.3.2-008"
  "REQ-29513-5.5.3.3-001"]
def ackUri (ackExpected : Bool) (uri : String) : Option String :=
  if ackExpected then some uri else none

/-- Header handling reporting goes from the UPF towards the AF, through the NEF or directly,
where the AF answers "204 No Content". -/
@[req "REQ-29513-5.5.3.2-009" "REQ-29513-5.5.3.2-010" "REQ-29513-5.5.3.3-003"]
def headerReport (viaNef : Bool) : Call :=
  ⟨.upf, if viaNef then .nef else .af, "Nupf_EventExposure_Notify", .post, "notification URI"⟩

@[req "REQ-29513-5.5.3.3-002"]
def ulBufferingIndication (featureUlBuffering wanted : Bool) : Bool := featureUlBuffering && wanted

/-- HR-SBO: the V-SMF indicates support to the H-SMF, which forwards it to the H-PCF; the PCF
answers with the VPLMN specific offloading policy, which travels back. -/
structure HrSbo where
  featureSupported : Bool
  vSmfIndicates : Bool
  deriving Repr

@[req "REQ-29513-5.5.3.4-001" "REQ-29513-5.5.3.4-002"]
def hSmfIndicatesHrSbo (c : HrSbo) : Bool := c.featureSupported && c.vSmfIndicates

@[req "REQ-29513-5.5.3.4-003" "REQ-29513-5.5.3.4-004" "REQ-29513-5.5.3.4-005"
  "REQ-29513-5.5.3.4-006"]
def offloadingPolicyPath (c : HrSbo) (policy : Option String) : Option (String × List Nf) :=
  if hSmfIndicatesHrSbo c then policy.map (·, [.hpcf, .smf, .smf]) else none

/-- The V-SMF subscribes to AF traffic influence data at the V-NEF, which notifies it. -/
@[req "REQ-29513-5.5.3.4-007" "REQ-29513-5.5.3.4-008"]
def vSmfInfluenceCalls (changed : Bool) : List Call :=
  [⟨.smf, .nef, "Nnef_TrafficInfluenceData_Subscribe", .post, "nnef-traffic-influence-data"⟩] ++
  onlyIf changed ⟨.nef, .smf, "Nnef_TrafficInfluenceData_Notify", .post, "notification URI"⟩

/-! ### Background data transfer, clauses 5.5.4 and 5.5.5 -/

/-- The AF request for future background data transfer. -/
structure BdtRequest where
  aspId : String
  volumePerUe : Nat
  numberOfUes : Nat
  window : Nat × Nat
  area : Option (List String) := none
  notifUri : Option String := none
  energy : Option Bool := none
  deriving Repr

/-- The mandatory content, and the optional notification URI and energy indicator under their
features. -/
@[req "REQ-29513-5.5.4-001" "REQ-29513-5.5.4-002" "REQ-29513-5.5.4-003"]
def bdtRequest (features : List String) (r : BdtRequest) : BdtRequest :=
  { r with
    notifUri := if supports features "BdtNotification_5G" then r.notifUri else none
    energy := if supports features "Energy" then r.energy else none }

theorem bdtRequest_mandatory (f : List String) (r : BdtRequest) :
    (bdtRequest f r).aspId = r.aspId ∧ (bdtRequest f r).volumePerUe = r.volumePerUe ∧
      (bdtRequest f r).numberOfUes = r.numberOfUes ∧ (bdtRequest f r).window = r.window :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The (H-)PCF queries all stored transfer policies ("BdtData"). -/
@[req "REQ-29513-5.5.4-004" "REQ-29513-5.5.5-001"]
def bdtQueryAll : Call := ⟨.hpcf, .udr, "Nudr_DataRepository_Query", .get, "BdtData"⟩

/-- The AF, or the NEF, may disable or enable the warning notification and energy indicator. -/
@[req "REQ-29513-5.5.4-005" "REQ-29513-5.5.4-006"]
def bdtToggle (features : List String) (warning energy : Option Bool) :
    Option Bool × Option Bool :=
  (if supports features "BdtNotification_5G" then warning else none,
    if supports features "Energy" then energy else none)

/-- After a BDT warning the stored policy is updated with the chosen candidate, or removed when
none is chosen. -/
@[req "REQ-29513-5.5.5-002" "REQ-29513-5.5.5-003"]
def afterBdtWarning (stored : Bool) (chosen : Option Nat) (bdtId : String) : List Call :=
  if !stored then [] else match chosen with
  | some _ =>
    [⟨.hpcf, .udr, "Nudr_DataRepository_Update", .patch, "IndividualBdtData/" ++ bdtId⟩]
  | none =>
    [⟨.hpcf, .udr, "Nudr_DataRepository_Delete", .delete, "IndividualBdtData/" ++ bdtId⟩]

/-! ### Service parameter provisioning, clause 5.5.8 -/

/-- The request may carry a subscription to the outcome of the UE policy procedure. -/
@[req "REQ-29513-5.5.8.1-001" "REQ-29513-5.5.8.2-001"]
def outcomeSubscription (wanted : Bool) (uri : String) : Option String :=
  if wanted then some uri else none

@[req "REQ-29513-5.5.8.1-002"]
def serviceSpecificAuthorization (supported authorized : Bool) : Bool := !supported || authorized

/-- The PCF derives UE policies (URSP, V2X, A2X, ProSe, ranging) from the stored parameters,
the subscription, the operator policy and the UE capabilities, and then delivers them with a UE
policy association modification. -/
@[req "REQ-29513-5.5.8.1-003"]
def uePolicies (parameters capabilities : List String) (allowed : String → Bool) :
    List String :=
  parameters.filter fun p => capabilities.contains p && allowed p

/-- For TNAP ID and non-3GPP device information the request targets one UE, not "any UE" or a
group. -/
inductive Target where
  | ue (id : String) | group (id : String) | anyUe
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.8.3-002" "REQ-29513-5.5.8.4-002"]
def targetAllowed : Target → Bool
  | .ue _ => true
  | .group _ | .anyUe => false

/-- With the stored TNAP identifiers the PCF may apply location dependent policies, and with
non-3GPP device information specific QoS policies, delivered in an SM policy procedure. -/
@[req "REQ-29513-5.5.8.3-001" "REQ-29513-5.5.8.3-003" "REQ-29513-5.5.8.3-004"]
def tnapPolicy (provisioned : List String) (serving : String) : Option String :=
  provisioned.find? (· == serving)

@[req "REQ-29513-5.5.8.4-001" "REQ-29513-5.5.8.4-003" "REQ-29513-5.5.8.4-004"]
def non3gppPolicy (devices : List (String × Nat)) (device : String) : Option Nat :=
  devices.lookup device

/-! ### QoS monitoring, clause 5.5.9 -/

inductive Measurement where
  | packetDelay | congestion | dataRate | delayVariation | rtDelayTwoFlows
  deriving DecidableEq, Repr

/-- The measurements done by the UPF, and those done by the PCF. -/
def Measurement.doneBy : Measurement → Nf
  | .packetDelay | .congestion | .dataRate => .upf
  | .delayVariation | .rtDelayTwoFlows => .pcf

/-- The AF subscribes to (or unsubscribes from) monitoring through the PCF, via the NEF, and
with "ExposureToEAS" may ask for direct notification from the UPF. -/
@[req "REQ-29513-5.5.9-001" "REQ-29513-5.5.9-002" "REQ-29513-5.5.9-003"]
def monitoringSources (exposureToEas direct : Bool) (m : List Measurement) : List Nf :=
  (m.map Measurement.doneBy) ++ if exposureToEas && direct then [.upf] else []

/-- Who receives the event notification. -/
inductive Delivery where
  | toPcf | toNefViaPcf | toNefFromSmf
  deriving DecidableEq, Repr

structure MonitoringPolicy where
  /-- The "QOS_MONITORING" trigger is provided to the SMF. -/
  trigger : Bool
  notifyUri : Option String
  notifyCorreId : Option String
  directNotification : Bool
  deriving DecidableEq, Repr

/-- What the PCF puts in the PCC rule and the triggers: the trigger when the notification goes
through the PCF, the NEF URI and correlation id when the SMF notifies directly, and both for
duplicated notification. -/
@[req "REQ-29513-5.5.9-004" "REQ-29513-5.5.9-005" "REQ-29513-5.5.9-006"]
def monitoringPolicy (d : Delivery) (duplicated : Bool) (uri correlation : String)
    (alreadyProvided : Bool) : MonitoringPolicy :=
  let direct := d == .toNefFromSmf || duplicated
  { trigger := (d != .toNefFromSmf || duplicated) && !alreadyProvided
    notifyUri := if direct then some uri else none
    notifyCorreId := if direct then some correlation else none
    directNotification := direct }

@[req "REQ-29513-5.5.9-007" "REQ-29513-5.5.9-008" "REQ-29513-5.5.9-009"]
def monitoringPcc (requested : List Measurement) (nefDirect : Bool) (appId : Option String) :
    Bool × Bool × Option String :=
  (requested.contains .packetDelay,
    nefDirect && requested.contains .packetDelay, appId)

/-- The SMF requests monitoring from the UPF and NG-RAN, reports directly to the NEF when told
to, and to other consumers on their subscription; without an active PCC rule it may use the
default QoS flow. -/
structure SmfMonitoring where
  ruleReceived : Bool
  directToNef : Bool := false
  activeRule : Bool := false
  defaultFlowAllowed : Bool := false
  consumerSubscribed : Bool := false
  deriving Repr

inductive SmfRequest where
  | monitor | directToNef | directToConsumer | defaultFlowIndication
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.9-013" "REQ-29513-5.5.9-014" "REQ-29513-5.5.9-015"
  "REQ-29513-5.5.9-016"]
def smfRequests (s : SmfMonitoring) : List SmfRequest :=
  (if s.ruleReceived then [.monitor] else []) ++
  (if s.directToNef then [.directToNef] else []) ++
  (if s.consumerSubscribed && s.activeRule then [.directToConsumer] else []) ++
  (if s.consumerSubscribed && !s.activeRule && s.defaultFlowAllowed
    then [.defaultFlowIndication] else [])

/-- A consumer such as the NWDAF subscribes to UPF monitoring events through the SMF. -/
@[req "REQ-29513-5.5.9-010" "REQ-29513-5.5.9-011" "REQ-29513-5.5.9-012"]
def subscribeUpfEvents (upeas : Bool) (s : SmfMonitoring) : Option Nat :=
  if upeas && (s.activeRule || s.defaultFlowAllowed) then some 201 else none

/-- Where the PCF decides to send the notification (step 8). -/
@[req "REQ-29513-5.5.9-017" "REQ-29513-5.5.9-018"]
def deliveryBranch : Delivery → Nf
  | .toPcf | .toNefViaPcf => .pcf
  | .toNefFromSmf => .smf

end FiveGLean.TS29513.Flows
