/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502 clauses 4.3.6, 4.3.7 and 4.3.8: AF influence and UP deactivation

Executable models of AF influence on traffic routing, service function chaining and payload
header handling, of the notifications of user plane management events, of the CN initiated
selective deactivation of a UP connection and of the change of network slice instance.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec

/-! ## Clause 4.3.6.1: the AF request -/

/-- AF traffic influence information used by the policy and user-plane functions. -/
structure AfInfluenceRequest where
  /-- AF transaction identifier. -/
  transaction : Nat
  /-- Target UE IP address, when the request names an individual UE. -/
  ueAddress : Option Nat := none
  /-- Whether the supplied UE address is private. -/
  privateAddress : Bool := false
  /-- An indication that the session uses HR-SBO. -/
  hrSbo : Bool := false
  /-- Subscriber identity supplied for an HR-SBO session. -/
  supi : Option Nat := none
  /-- HPLMN DNN and S-NSSAI context supplied for HR-SBO. -/
  hplmnContext : Option (Nat × Nat) := none
  /-- Target local access identifiers. -/
  dnais : List Nat := []
  /-- Optional routing profile identifiers. -/
  routingProfiles : List Nat := []
  /-- N6 traffic routing information is present. -/
  hasN6Routing : Bool := false
  /-- Service function chain identifiers. -/
  sfcIds : List Nat := []
  /-- Header handling control information. -/
  headerControl : Option Nat := none
  /-- Subscriptions to user-plane management events. -/
  eventSubscriptions : List Nat := []
  /-- Request N6 delay measurement. -/
  considerN6Delay : Bool := false
  /-- Notification target for the AF. -/
  notificationTarget : Option Nat := none
  /-- Route an AF request to an individual PCF through the BSF. -/
  useBsf : Bool := false
  /-- Whether the request may affect an already established PDU session. -/
  affectsEstablishedSession : Bool := false
  /-- Whether this request targets any UE. -/
  targetsAnyUe : Bool := false
  /-- Whether target DNAIs can change dynamically. -/
  dynamicDnais : Bool := false
  /-- HPLMN identity added to an any-UE subscription key. -/
  hplmnId : Option Nat := none
  deriving DecidableEq, Repr

/-- What an AF request changes in the user plane. -/
structure AfInfluenceEffect where
  upfCandidates : List Nat
  localRoutingDnais : List Nat
  steeringSfcIds : List Nat
  headerHandling : Option Nat
  deriving DecidableEq, Repr

/-- An AF request may influence the (re)selection of the UPF, allow routing to a local access
identified by a DNAI, steer traffic to service function chains and ask for payload header
handling. -/
@[req "REQ-23502-4.3.6.1-002"]
def afInfluenceUserPlane (influences : Bool) (r : AfInfluenceRequest)
    (servesDnai : Nat → Nat → Bool) (candidates : List Nat) : AfInfluenceEffect :=
  if influences then
    { upfCandidates :=
        if r.dnais.isEmpty then candidates
        else candidates.filter fun u => r.dnais.any (servesDnai u)
      localRoutingDnais := r.dnais
      steeringSfcIds := r.sfcIds
      headerHandling := r.headerControl }
  else ⟨candidates, [], [], none⟩

/-- An AF request with its subscriptions to SMF events and to UPF events. -/
structure AfSubscribedRequest where
  request : AfInfluenceRequest
  smfEvents : List Nat
  upfEvents : List Nat
  deriving DecidableEq, Repr

/-- The AF may also provide in its request subscriptions to SMF events or UPF events. -/
@[req "REQ-23502-4.3.6.1-003"]
def afSubscribeInRequest (r : AfInfluenceRequest) (smfEvents upfEvents : List Nat) :
    AfSubscribedRequest :=
  ⟨r, smfEvents, upfEvents⟩

/-- For a delay sensitive application the AF may request N6 delay measurement with the
Indication of considering N6 delay. -/
@[req "REQ-23502-4.3.6.1-004"]
def afRequestN6Delay (delaySensitive requests : Bool) (r : AfInfluenceRequest) :
    AfInfluenceRequest :=
  { r with considerN6Delay := delaySensitive && requests }

/-- User-plane actions derived from AF traffic influence. -/
structure AfUpPolicy where
  /-- The request arrived through NEF rather than directly at the PCF. -/
  receivedViaNef : Bool := false
  /-- Candidate DNAIs passed toward the user plane. -/
  dnais : List Nat := []
  /-- N6-LAN service function chain selection. -/
  sfcIds : List Nat := []
  /-- Header handling control installed at the UPF. -/
  headerControl : Option Nat := none
  /-- N6 delay measurement is enabled. -/
  measureN6Delay : Bool := false
  /-- AF event subscriptions retained by the policy. -/
  eventSubscriptions : List Nat := []
  /-- Notification target retained by the policy. -/
  notificationTarget : Option Nat := none
  deriving DecidableEq, Repr

/-- The policy information that the PCF derives from an AF request. -/
def afPolicyFromRequest (r : AfInfluenceRequest) : AfUpPolicy :=
  { dnais := r.dnais
    sfcIds := r.sfcIds
    headerControl := r.headerControl
    measureN6Delay := r.considerN6Delay
    eventSubscriptions := r.eventSubscriptions
    notificationTarget := r.notificationTarget }

/-- Optional SMF work selected from updated PCF policy information. -/
structure AfPolicyActions where
  /-- Apply received policy information to the session. -/
  applyPolicy : Bool
  /-- Reconfigure the session's user plane for routing influence. -/
  reconfigureUserPlane : Bool
  /-- Consider analytics before choosing a user-plane action. -/
  considerAnalytics : Bool
  /-- Retrieve EAS deployment information for discovery support. -/
  retrieveEasDeployment : Bool
  /-- Install DNS handling for UE DNS messages. -/
  handleDnsMessages : Bool
  /-- Install N6-LAN traffic steering parameters at the UPF. -/
  installN6LanSteering : Bool
  /-- Install payload header handling information at the UPF. -/
  installHeaderControl : Bool
  /-- Notify AMF with the target DNAI for current or next session selection. -/
  notifyAmfTargetDnai : Bool
  deriving DecidableEq, Repr

/-- Derive the SMF's optional actions from an updated policy and AF request. -/
def afApplyUpdatedPolicy (p : AfUpPolicy) : AfPolicyActions :=
  { applyPolicy := true
    reconfigureUserPlane := !p.dnais.isEmpty || !p.sfcIds.isEmpty || p.headerControl.isSome
    considerAnalytics := !p.dnais.isEmpty
    retrieveEasDeployment := !p.dnais.isEmpty
    handleDnsMessages := !p.dnais.isEmpty
    installN6LanSteering := !p.sfcIds.isEmpty
    installHeaderControl := p.headerControl.isSome
    notifyAmfTargetDnai := !p.dnais.isEmpty }

/-- On updated policy information about the PDU Session from the PCF the SMF may take the actions
that the information calls for. -/
@[req "REQ-23502-4.3.6.2-005"]
def smfActOnUpdatedPolicy {Action : Type} (received : Option AfUpPolicy) (takesAction : Bool)
    (actionsFor : AfUpPolicy → List Action) : List Action :=
  match received, takesAction with
  | some p, true => actionsFor p
  | _, _ => []

/-- For AF influence on traffic routing the SMF may reconfigure the User Plane of the PDU
Session. -/
@[req "REQ-23502-4.3.6.2-006"]
def smfReconfigureForAfInfluence {UserPlane : Type} (afTrafficRouting reconfigures : Bool)
    (reconfigure : UserPlane → UserPlane) (userPlane : UserPlane) : UserPlane :=
  if afTrafficRouting && reconfigures then reconfigure userPlane else userPlane

/-- An AF request influences the SMF routeing decisions: when it names a target DNAI, the SMF
reconfigures the user plane of the PDU Session and can tell the AMF about that DNAI. -/
@[req "REQ-23502-4.3.6.1-001"]
theorem af_request_influences_smf_routing (r : AfInfluenceRequest) (h : r.dnais ≠ []) :
    (afApplyUpdatedPolicy (afPolicyFromRequest r)).reconfigureUserPlane = true ∧
    (afApplyUpdatedPolicy (afPolicyFromRequest r)).notifyAmfTargetDnai = true := by
  cases hd : r.dnais with
  | nil => exact absurd hd h
  | cons a l => simp [afApplyUpdatedPolicy, afPolicyFromRequest, hd]

/-- The role of the SMF that informs a UPF about an HR-SBO PDU Session. -/
inductive AfSmfRole where
  /-- The SMF of the visited PLMN. -/
  | vSmf
  /-- The SMF of the home PLMN. -/
  | hSmf
  deriving DecidableEq, Repr

/-- What an SMF provides to a UPF about an HR-SBO PDU Session. -/
structure AfHrSboInfo where
  /-- IP address of the UE in this PDU Session. -/
  ueIp : Nat
  /-- Subscriber identity. -/
  supi : Nat
  /-- DNN of the HPLMN. -/
  hplmnDnn : Nat
  /-- S-NSSAI of the HPLMN. -/
  hplmnSnssai : Nat
  /-- Indication that the PDU Session works in HR-SBO mode. -/
  hrSboIndication : Bool := true
  deriving DecidableEq, Repr

/-- When HR-SBO applies, the V-SMF provides the L-PSA UPF with the HR-SBO
indication, the SUPI and the HPLMN DNN and S-NSSAI of the PDU Session; the H-SMF
may provide the same to the UPF. -/
@[req "REQ-23502-4.3.6.1-006" "REQ-23502-4.3.6.5.4-001"]
def afSmfInformUpfHrSbo (sender : AfSmfRole) (hrSboApplies hSmfChooses : Bool)
    (ueIp supi dnn snssai : Nat) : Option (AfSmfRole × String × AfHrSboInfo) :=
  let info : AfHrSboInfo := { ueIp, supi, hplmnDnn := dnn, hplmnSnssai := snssai }
  if !hrSboApplies then none
  else match sender with
    | .vSmf => some (.vSmf, "L-PSA UPF", info)
    | .hSmf => if hSmfChooses then some (.hSmf, "UPF", info) else none

/-- If the UE IP address of the AF request is a private one (`isPrivate`), the NEF determines
whether the request relates to HR-SBO from local configuration, or from the UPF, which holds what
the V-SMF provided to it. A public address is not decided here. -/
@[req "REQ-23502-4.3.6.1-005"]
def afNefIsHrSboPrivate (isPrivate : Bool) (localHrSboAddresses : List Nat)
    (interactsWithUpf : Bool) (upfRecords : List AfHrSboInfo) (ueIp : Nat) : Option Bool :=
  if isPrivate then
    some (localHrSboAddresses.contains ueIp ||
      (interactsWithUpf && upfRecords.any fun i => i.hrSboIndication && i.ueIp == ueIp))
  else none

/-- The PCF that an AF or a NEF sends a request to: the one from local configuration, or else
the one of the binding that the BSF holds for the UE address. -/
@[req "REQ-23502-4.3.6.1-007"]
def afFindPcf (configured : Option Nat) (bsfBindings : List (Nat × Nat)) (ueIp : Nat) :
    Option Nat :=
  match configured with
  | some pcf => some pcf
  | none => (bsfBindings.find? fun b => b.1 == ueIp).map Prod.snd

/-- The UEs that an AF request targets. -/
inductive AfTarget where
  /-- One UE, by its IP address. -/
  | ueAddress (ip : Nat)
  /-- Individual UEs, by one or more GPSIs. -/
  | gpsis (ids : List Nat)
  /-- UEs with external subscriber categories, possibly combined with external group ids. -/
  | subscriberCategories (categories groups : List Nat)
  /-- A group of UEs. -/
  | groups (ids : List Nat)
  /-- Any UE. -/
  | anyUe
  deriving DecidableEq, Repr

/-- An established PDU Session, with what a request can be matched against. -/
structure AfSessionRef where
  /-- DNN of the session. -/
  dnn : Nat
  /-- S-NSSAI of the session. -/
  snssai : Nat
  /-- IP address of the UE. -/
  ueIp : Nat
  /-- GPSI of the UE. -/
  gpsi : Nat
  /-- Groups of the UE. -/
  groups : List Nat := []
  /-- Subscriber categories of the PDU Session policy control subscription. -/
  subscriberCategories : List Nat := []
  deriving DecidableEq, Repr

/-- Whether an established PDU Session is impacted by a request for a DNN and S-NSSAI. -/
def afSessionImpacted (target : AfTarget) (dnn snssai : Nat) (s : AfSessionRef) : Bool :=
  s.dnn == dnn && s.snssai == snssai &&
    match target with
    | .ueAddress ip => s.ueIp == ip
    | .gpsis ids => ids.contains s.gpsi
    | .subscriberCategories cats groups =>
      cats.any s.subscriberCategories.contains && (groups.isEmpty || groups.any s.groups.contains)
    | .groups ids => ids.any s.groups.contains
    | .anyUe => true

/-- The established PDU Sessions that a request also affects; the PCF uses the subscriber
categories of a session to decide this for a request that targets categories. -/
@[req "REQ-23502-4.3.6.1-008" "REQ-23502-4.3.6.2-004"]
def afImpactedSessions (target : AfTarget) (dnn snssai : Nat)
    (established : List AfSessionRef) : List AfSessionRef :=
  established.filter (afSessionImpacted target dnn snssai)

/-- Whether an AF request is sent directly to the PCF or through the NEF. -/
inductive AfRequestPath where
  /-- AF invokes the PCF policy authorization service directly. -/
  | directPcf
  /-- AF invokes the NEF, which stores the request and relays policy information. -/
  | viaNef
  deriving DecidableEq, Repr

/-- Send an AF request. A request that does not target a UE address goes to the NEF, which
stores it in the UDR; a request for one UE address may go directly to the PCF when the
deployment allows it. The second component is the UDR content. -/
@[req "REQ-23502-4.3.6.1-009"]
def afSubmitRequest (target : AfTarget) (directDeployment : Bool) (r : AfInfluenceRequest)
    (udr : List AfInfluenceRequest) : AfRequestPath × List AfInfluenceRequest :=
  match target with
  | .ueAddress _ => (if directDeployment then .directPcf else .viaNef, udr)
  | _ => (.viaNef, r :: udr)

/-- A function that subscribes to the AF influence data in the UDR. -/
inductive AfSubscriber where
  /-- A PCF. -/
  | pcf
  /-- An SMF, through the NEF. -/
  | smfViaNef
  deriving DecidableEq, Repr

/-- Who subscribes for requests that target any UE: the PCFs, and also the SMFs through the NEF
when a specific PLMN is targeted (HR-SBO, clause 4.3.6.5). -/
@[req "REQ-23502-4.3.6.1-010"]
def afAnyUeSubscribers (targetPlmn : Option Nat) : List AfSubscriber :=
  match targetPlmn with
  | none => [.pcf]
  | some _ => [.pcf, .smfViaNef]

/-- A procedure that handles an AF request that was stored in the UDR. -/
inductive AfProcedure where
  /-- Processing by the PCF (clause 4.3.6.2). -/
  | pcfProcessing
  /-- Processing in the VPLMN for HR-SBO (clause 4.3.6.5). -/
  | hrSboProcessing
  deriving DecidableEq, Repr

/-- A request that targets any UE may also be handled by the procedure of clause 4.3.6.5. -/
@[req "REQ-23502-4.3.6.1-011"]
def afProceduresFor (target : AfTarget) : List AfProcedure :=
  match target with
  | .anyUe => [.pcfProcessing, .hrSboProcessing]
  | _ => [.pcfProcessing]

/-- How an AF request says to reach its target DNAIs. -/
inductive AfRoutingDetail where
  /-- One or more Routing Profile IDs. -/
  | routingProfiles (first : Nat) (others : List Nat)
  /-- N6 traffic routing information. -/
  | n6Routing
  deriving DecidableEq, Repr

/-- When the DNAIs where the applications are instantiated vary dynamically, the AF puts the
target DNAIs in its request together with Routing Profile IDs or N6 routing information. -/
@[req "REQ-23502-4.3.6.1-012"]
def afAddTargetDnais (r : AfInfluenceRequest) (dnais : List Nat) (detail : AfRoutingDetail) :
    AfInfluenceRequest :=
  if r.dynamicDnais then
    match detail with
    | .routingProfiles first others =>
      { r with dnais := dnais, routingProfiles := first :: others }
    | .n6Routing => { r with dnais := dnais, hasN6Routing := true }
  else r

/-! ## Clauses 4.3.6.2 and 4.3.6.4: processing by the PCF and the SMF -/

/-- Select create after UE IP change for an individual address; otherwise update. -/
inductive AfTrafficInfluenceOperation where
  /-- Create a new traffic influence resource. -/
  | create
  /-- Update an existing traffic influence resource. -/
  | update
  deriving DecidableEq, Repr

/-- Which AF instance acts in an AF instance change. -/
inductive AfInstanceRole where
  /-- The AF instance that is left. -/
  | source
  /-- The AF instance that takes over. -/
  | target
  deriving DecidableEq, Repr

/-- The operations that each AF instance may use for an AF instance change, towards the NEF or
towards the PCF: the target AF may create or update, the source AF may update. -/
@[req "REQ-23502-4.3.6.2-001" "REQ-23502-4.3.6.4-002"]
def afInstanceChangeOperations (role : AfInstanceRole) : List AfTrafficInfluenceOperation :=
  match role with
  | .source => [.update]
  | .target => [.create, .update]

/-- The subscription resource that holds where the AF receives its notifications. -/
structure AfSubscriptionResource where
  /-- Notification target address. -/
  notificationTarget : Nat
  deriving DecidableEq, Repr

/-- An update may carry a new notification target address, which the resource then holds for the
target AF. -/
@[req "REQ-23502-4.3.6.2-002" "REQ-23502-4.3.6.4-004"]
def afUpdateSubscription (resource : AfSubscriptionResource) (newTarget : Option Nat) :
    AfSubscriptionResource :=
  { notificationTarget := newTarget.getD resource.notificationTarget }

/-- Service experience of one DNAI, from analytics per UP path. -/
structure AfDnaiExperience where
  /-- The DNAI. -/
  dnai : Nat
  /-- Its score; higher is better. -/
  score : Nat
  deriving DecidableEq, Repr

/-- The list of DNAIs that the PCF provides to the SMF: with service experience analytics per
UP path, the requested DNAIs whose experience reaches the operator threshold. -/
@[req "REQ-23502-4.3.6.2-003" "REQ-23502-4.3.6.4-003"]
def afPcfDnaiList (requested : List Nat) (analytics : Option (List AfDnaiExperience))
    (minScore : Nat) : List Nat :=
  match analytics with
  | none => requested
  | some es => requested.filter fun d => es.any fun e => e.dnai == d && decide (minScore ≤ e.score)

/-- The target DNAI that the SMF chooses before it acts: with analytics per UP path, the
candidate with the best score, and otherwise the first candidate. -/
@[req "REQ-23502-4.3.6.2-007" "REQ-23502-4.3.6.4-006"]
def afSmfTargetDnai (candidates : List Nat) (analytics : Option (List AfDnaiExperience)) :
    Option Nat :=
  let best := ((analytics.getD []).filter fun e => candidates.contains e.dnai).foldl
    (fun acc e => if acc.any (fun a => decide (e.score ≤ a.score)) then acc else some e) none
  match best with
  | some e => some e.dnai
  | none => candidates.head?

/-- The DNS message handling rule for the UPF. -/
structure AfDnsRule where
  /-- Forward the DNS messages of the UE. -/
  forward : Bool
  /-- Report when DNS messages are detected. -/
  report : Bool
  deriving DecidableEq, Repr

/-- What the SMF does to assist EAS discovery and rediscovery. -/
structure AfEasAssistance where
  /-- EAS deployment information, when the SMF retrieved it. -/
  easDeploymentInfo : Option Nat
  /-- DNS message handling rule, when the SMF provides one to the UPF. -/
  dnsRule : Option AfDnsRule
  deriving DecidableEq, Repr

/-- When updated policy information about a PDU Session with Session Breakout is received from the
PCF, the SMF may take actions that assist EAS discovery and rediscovery: retrieve the EAS
deployment information (`retrieves`) and provide a DNS message handling rule (`dnsRule`). Each
action is the SMF's choice. -/
@[req "REQ-23502-4.3.6.2-008" "REQ-23502-4.3.6.2-009"
  "REQ-23502-4.3.6.2-010"]
def afSmfEasAssistance (updatedPolicy : Option AfUpPolicy) (sessionBreakout retrieves : Bool)
    (retrieveEasDeployment : Unit → Nat) (dnsRule : Option AfDnsRule) : Option AfEasAssistance :=
  if updatedPolicy.isSome && sessionBreakout then
    some { easDeploymentInfo := if retrieves then some (retrieveEasDeployment ()) else none
           dnsRule := dnsRule }
  else none

/-- A rule that the SMF provisions in the UPF for AF influence. -/
inductive AfN4Rule where
  /-- N6-LAN traffic steering control for service function chains. -/
  | n6LanSteering (sfcIds : List Nat) (parameters : Nat)
  /-- Header Handling Control information. -/
  | headerHandling (controlInfo : Nat)
  deriving DecidableEq, Repr

/-- With AF influence on service function chaining, the SMF may take actions that enforce the N6-LAN
traffic steering control (`enforces`): it then provides the control parameters to the UPF. -/
@[req "REQ-23502-4.3.6.2-011" "REQ-23502-4.3.6.2-012"
  "REQ-23502-4.3.6.4-007" "REQ-23502-4.3.6.4-008"]
def afSmfSteeringRule (p : AfUpPolicy) (enforces : Bool) (parameters : Nat) : Option AfN4Rule :=
  if enforces && !p.sfcIds.isEmpty then some (.n6LanSteering p.sfcIds parameters) else none

/-- With AF influence on the handling of payload headers, the SMF may provision the UPF with the
Header Handling Control information (`provisions`). -/
@[req "REQ-23502-4.3.6.2-013" "REQ-23502-4.3.6.4-009"]
def afSmfHeaderRule (p : AfUpPolicy) (provisions : Bool) : Option AfN4Rule :=
  if provisions then p.headerControl.map AfN4Rule.headerHandling else none

/-- `Nsmf_PDUSession_SMContextStatusNotify` about a target DNAI. -/
structure AfSmContextStatusNotify where
  /-- The target DNAI. -/
  targetDnai : Option Nat
  /-- Whether it applies to the next PDU Session rather than the current one. -/
  forNextSession : Bool := false
  deriving DecidableEq, Repr

/-- When the SMF decides that the AMF needs the target DNAI, to trigger SMF or I-SMF
(re)selection, it informs the AMF for the current or for the next PDU Session. -/
@[req "REQ-23502-4.3.6.2-014"]
def afSmfNotifyTargetDnai (required : Bool) (targetDnai : Nat) (forNextSession : Bool) :
    Option AfSmContextStatusNotify :=
  if required then
    some { targetDnai := some targetDnai, forNextSession := forNextSession }
  else none

/-- The steps of the procedure for one UE address: the AF may send its request to the PCF
directly, in which case step 1 is skipped, or through the NEF. -/
@[req "REQ-23502-4.3.6.4-001"]
def afIndividualRequestSteps (path : AfRequestPath) : List Nat :=
  match path with
  | .directPcf => [2, 3, 4, 5]
  | .viaNef => [1, 2, 3, 4, 5]

/-- Handling a PCC update may reconfigure the UPF for routing, SFC, or headers. -/
def afApplyPccUpdate (p : AfUpPolicy) : AfPolicyActions :=
  afApplyUpdatedPolicy p

/-- On a PCC rule received from the PCF the SMF may, when applicable, reconfigure the User Plane
of the PDU Session. -/
@[req "REQ-23502-4.3.6.4-005"]
def smfReconfigureOnPccRule {Rule UserPlane : Type} (received : Option Rule)
    (applicable reconfigures : Bool) (reconfigure : Rule → UserPlane → UserPlane)
    (userPlane : UserPlane) : UserPlane :=
  match received with
  | some rule => if applicable && reconfigures then reconfigure rule userPlane else userPlane
  | none => userPlane

/-! ## Clause 4.3.6.3: notification of user plane management events -/

/-- Whether a notification comes before or after the SMF changes the user plane. -/
inductive AfNotifyTiming where
  /-- Early notification. -/
  | early
  /-- Late notification. -/
  | late
  deriving DecidableEq, Repr

/-- Who the SMF notifies. -/
inductive AfNotifyReceiver where
  /-- The NEF, which maps the notification and forwards it to the AF. -/
  | nef
  /-- The AF directly. -/
  | af
  deriving DecidableEq, Repr

/-- The subscription of an AF to user plane management events. -/
structure AfEventSubscription where
  /-- Where the notifications go. -/
  notificationTarget : Nat
  /-- Whether they go through the NEF. -/
  viaNef : Bool
  /-- Early notification is requested. -/
  early : Bool := false
  /-- Late notification is requested. -/
  late : Bool := false
  /-- The DNAIs that the source AF supports. -/
  sourceAfDnais : List Nat := []
  deriving DecidableEq, Repr

/-- The SMF sends a notification only when the AF subscribed to it: to the NEF, or directly. -/
@[req "REQ-23502-4.3.6.3-001"]
def afNotificationReceiver (subscription : Option AfEventSubscription)
    (timing : AfNotifyTiming) : Option AfNotifyReceiver :=
  subscription.bind fun s =>
    let requested := match timing with
      | .early => s.early
      | .late => s.late
    if requested then some (if s.viaNef then .nef else .af) else none

/-- What an early notification is about. -/
inductive AfEarlyInfo where
  /-- The target DNAI of the PDU Session. -/
  | targetDnai (dnai : Nat)
  /-- Candidate DNAIs. -/
  | candidateDnais (dnais : List Nat)
  /-- An indication of EAS rediscovery. -/
  | easRediscovery
  deriving DecidableEq, Repr

/-- What a late notification is about. -/
inductive AfLateInfo where
  /-- The target DNAI of the PDU Session. -/
  | targetDnai (dnai : Nat)
  /-- An indication of EAS rediscovery. -/
  | easRediscovery
  /-- The serving PLMN changed. -/
  | servingPlmnChange (servingPlmn hplmnDnn hplmnSnssai : Nat)
  deriving DecidableEq, Repr

/-- The content of `Nsmf_EventExposure_Notify` about a user plane change. -/
structure AfEventNotification (α : Type) where
  /-- What changes. -/
  info : α
  /-- Whether the 5GC can support EAS IP replacement. -/
  supportsEasIpReplacement : Bool
  /-- Target AF ID, when the source AF does not support the target DNAI. -/
  targetAfId : Option Nat
  deriving DecidableEq, Repr

/-- The target AF ID that the SMF provides when the source AF does not support the target
DNAI. -/
def afTargetAfId (s : AfEventSubscription) (dnai targetAf : Nat) : Option Nat :=
  if s.sourceAfDnais.contains dnai then none else some targetAf

/-- The early notification, sent to the NEF or to the AF as subscribed: the target DNAI, the
candidate DNAIs or EAS rediscovery, the EAS IP replacement capability of the 5GC, and, when the
source AF does not support the target DNAI, the target AF ID if the SMF provides it
(`targetAf`). -/
@[req "REQ-23502-4.3.6.3-002" "REQ-23502-4.3.6.3-003"
  "REQ-23502-4.3.6.3-006" "REQ-23502-4.3.6.3-007"]
def afEarlyNotification (s : AfEventSubscription) (info : AfEarlyInfo)
    (easIpReplacementSupported : Bool) (targetAf : Option Nat) :
    Option (AfNotifyReceiver × AfEventNotification AfEarlyInfo) :=
  (afNotificationReceiver (some s) .early).map fun receiver =>
    (receiver,
      { info := info
        supportsEasIpReplacement := easIpReplacementSupported
        targetAfId := match info with
          | .targetDnai d => targetAf.bind (afTargetAfId s d)
          | _ => none })

/-- The late notification: as the early one, but with the new serving PLMN, HPLMN DNN and
S-NSSAI instead of candidates, and only when local traffic offload is allowed there. -/
@[req "REQ-23502-4.3.6.3-019" "REQ-23502-4.3.6.3-020"
  "REQ-23502-4.3.6.3-022" "REQ-23502-4.3.6.3-023"]
def afLateNotification (s : AfEventSubscription) (info : AfLateInfo) (offloadAllowed : Bool)
    (easIpReplacementSupported : Bool) (targetAf : Option Nat) :
    Option (AfNotifyReceiver × AfEventNotification AfLateInfo) :=
  let allowed := match info with
    | .servingPlmnChange .. => offloadAllowed
    | _ => true
  if allowed then
    (afNotificationReceiver (some s) .late).map fun receiver =>
      (receiver,
        { info := info
          supportsEasIpReplacement := easIpReplacementSupported
          targetAfId := match info with
            | .targetDnai d => targetAf.bind (afTargetAfId s d)
            | _ => none })
  else none

/-- The candidate DNAIs that the SMF reports among the DNAIs that the AF listed, at most `limit`.
The SMF may consider the UE location (`location`, the distance from the UE to a DNAI) to select the
closest ones, and may provide them in a prioritized order (`priority`, which says whether a DNAI
goes before another). Without the location nothing is selected by distance, and without a priority
the order of the AF is kept. -/
@[req "REQ-23502-4.3.6.3-004" "REQ-23502-4.3.6.3-005"]
def afCandidateDnais (availableFromAf : List Nat) (location : Option (Nat → Nat))
    (priority : Option (Nat → Nat → Bool)) (limit : Nat) : List Nat :=
  let selected := match location with
    | none => availableFromAf
    | some distance =>
      let closest :=
        (availableFromAf.mergeSort fun a b => decide (distance a ≤ distance b)).take limit
      availableFromAf.filter closest.contains
  let ordered := match priority with
    | none => selected
    | some before => selected.mergeSort before
  ordered.take limit

/-- Application relocation information that may be returned by an AF. -/
structure AfRelocationReply where
  /-- Whether relocation was accepted. -/
  accepted : Bool
  /-- DNAI selected or suggested for the relocated application. -/
  targetDnai : Option Nat := none
  /-- Routing data for the target DNAI. -/
  routingData : Option Nat := none
  /-- Whether uplink buffering remains necessary. -/
  uplinkBuffering : Bool := false
  /-- Information for EAS IP replacement. -/
  easIpReplacement : Bool := false
  deriving DecidableEq, Repr

/-- The AF may include in its reply the N6 traffic routing details of the target DNAI and the
'uplink buffering' indication, which says that uplink traffic to that DNAI has to be buffered. -/
@[req "REQ-23502-4.3.6.3-008" "REQ-23502-4.3.6.3-012"]
def afReplyWithRouting (reply : AfRelocationReply) (targetDnai : Nat) (routing : Option Nat)
    (bufferingNeeded : Bool) : AfRelocationReply :=
  { reply with
    targetDnai := some targetDnai
    routingData := routing
    uplinkBuffering := bufferingNeeded }

/-- Information for EAS IP replacement: the source and the target EAS addresses. -/
structure EasIpReplacementInfo where
  sourceEas : Nat
  targetEas : Nat
  deriving DecidableEq, Repr

/-- A relocation reply together with the Information for EAS IP Replacement it carries. -/
structure AfReplyWithEasReplacement where
  reply : AfRelocationReply
  easReplacement : Option EasIpReplacementInfo
  deriving DecidableEq, Repr

/-- The AF may include Information for EAS IP Replacement in 5GC. -/
@[req "REQ-23502-4.3.6.3-009" "REQ-23502-4.3.6.3-013"]
def afIncludeEasReplacement (reply : AfRelocationReply)
    (information : Option EasIpReplacementInfo) : AfReplyWithEasReplacement :=
  ⟨{ reply with easIpReplacement := information.isSome }, information⟩

/-- The answer of the AF to an early notification. The AF may reply in negative (`negative`), for
example when it determines that the application relocation cannot be completed successfully or on
time; the reason is its own. -/
@[req "REQ-23502-4.3.6.3-010" "REQ-23502-4.3.6.3-014"]
def afEarlyReply (negative : Bool) (details : AfRelocationReply) : AfRelocationReply :=
  if negative then { accepted := false } else { details with accepted := true }

/-- The answer of the AF to a late notification. -/
structure AfLateReply where
  /-- Whether the answer is positive. -/
  accepted : Bool
  /-- N6 routing data for the target DNAI. -/
  routingData : Option Nat := none
  /-- Buffering of uplink traffic towards the target DNAI is no longer needed. -/
  bufferingNoLongerNeeded : Bool := false
  deriving DecidableEq, Repr

/-- The answer of the AF to a late notification. The AF may reply in negative (`negative`), for
example when it determines that the application relocation cannot be completed successfully on
time; the reason is its own. -/
@[req "REQ-23502-4.3.6.3-024" "REQ-23502-4.3.6.3-028"]
def afLateReply (negative : Bool) (details : AfLateReply) : AfLateReply :=
  if negative then { accepted := false } else { details with accepted := true }

/-- A positive answer may say that uplink buffering towards the target DNAI is over. -/
@[req "REQ-23502-4.3.6.3-025" "REQ-23502-4.3.6.3-029"]
def afBufferingAfterReply (buffering : Bool) (reply : AfLateReply) : Bool :=
  buffering && !(reply.accepted && reply.bufferingNoLongerNeeded)

/-- The service that the AF uses for a follow-up request. -/
inductive AfService where
  /-- `Nnef_TrafficInfluence`. -/
  | nnefTrafficInfluence
  /-- `Npcf_PolicyAuthorization`. -/
  | npcfPolicyAuthorization
  deriving DecidableEq, Repr

/-- A request that the AF sends after it answered a notification. -/
structure AfFollowUpRequest where
  /-- Service used. -/
  service : AfService
  /-- Create or update. -/
  operation : AfTrafficInfluenceOperation
  /-- N6 routing data for the target DNAI. -/
  routingData : Option Nat
  deriving DecidableEq, Repr

/-- The follow-up request carries the routing data that the AF gave in its relocation answer,
and otherwise the data that the AF wants to change. -/
@[req "REQ-23502-4.3.6.3-011" "REQ-23502-4.3.6.3-016"
  "REQ-23502-4.3.6.3-027" "REQ-23502-4.3.6.3-031"]
def afFollowUpRequest (service : AfService) (operation : AfTrafficInfluenceOperation)
    (relocationAnswerRouting changedRouting : Option Nat) : AfFollowUpRequest :=
  { service := service
    operation := operation
    routingData := relocationAnswerRouting.orElse fun _ => changedRouting }

/-- P-CSCF relocation input may supply routing details and ULCL flow description. -/
structure AfUlclRelocationInput where
  /-- N6 routing details for the target DNAI. -/
  routingData : Option Nat := none
  /-- Flow description used to configure uplink classification. -/
  flowDescription : Option Nat := none
  deriving DecidableEq, Repr

/-- The AF acting as P-CSCF may include in its request the N6 routing details of the target DNAI
and the flow description that configures the ULCL for uplink traffic towards that DNAI. -/
@[req "REQ-23502-4.3.6.3-015"]
def pcscfUlclRouting (includes : Bool) (targetDnai : Nat) (routingFor : Nat → Nat)
    (flowDescription : Nat) : Option (Nat × AfUlclRelocationInput) :=
  if includes then
    some (targetDnai, { routingData := some (routingFor targetDnai),
                        flowDescription := some flowDescription })
  else none

/-- Local runtime coordination determines whether SMF waits for AF acknowledgement. -/
def afWaitForEarlyAck (runtimeCoordination ackExpected : Bool) : Bool :=
  runtimeCoordination && ackExpected

/-- With runtime coordination enabled and an AF acknowledgement expected, the SMF may wait for the
response of the AF to the early notification. -/
@[req "REQ-23502-4.3.6.3-018"]
def smfMayWaitForEarlyResponse (runtimeCoordination ackExpected waits : Bool) : Bool :=
  runtimeCoordination && ackExpected && waits

/-- Positive AF acknowledgement gates activation of a new UP path when requested. -/
def afMayActivateLatePath (runtimeCoordination ackExpected positiveReply : Bool) : Bool :=
  !runtimeCoordination || !ackExpected || positiveReply

/-- What the SMF does before the new UP path. -/
inductive LatePathStep where
  | sendLateNotificationAndWait
  | activateNewPath
  | keepCurrentPath
  deriving DecidableEq, Repr

/-- With runtime coordination enabled and an AF acknowledgement expected, the SMF may send the late
notification and wait for a positive response of the AF before it activates the new UP path. -/
@[req "REQ-23502-4.3.6.3-021"]
def smfLatePathStep (runtimeCoordination ackExpected usesLateNotification : Bool)
    (response : Option Bool) : LatePathStep :=
  if runtimeCoordination && ackExpected && usesLateNotification then
    match response with
    | none => .sendLateNotificationAndWait
    | some true => .activateNewPath
    | some false => .keepCurrentPath
  else .activateNewPath

/-- Choose the NEF operation after a UE IP address change notification. -/
@[req "REQ-23502-4.3.6.3-026"]
def afChooseNefOperation (individualAddress ipChanged : Bool) : AfTrafficInfluenceOperation :=
  if individualAddress && ipChanged then .create else .update

/-- Choose PCF create when UE IP changed, and update otherwise. -/
@[req "REQ-23502-4.3.6.3-030"]
def afChoosePcfOperation (ipChanged : Bool) : AfTrafficInfluenceOperation :=
  if ipChanged then .create else .update

/-! ## Clause 4.3.6.5: HR-SBO -/

/-- On a notification from the V-NEF, the V-SMF may take the actions on the user plane, and as in
step 7 of Figure 4.3.6.2-1 it sends `Nsmf_PDUSession_SMContextStatusNotify` to the AMF when the
AMF needs the target DNAI. -/
@[req "REQ-23502-4.3.6.5.2-001"]
def afVsmfOnNotification (data : AfInfluenceRequest) (takesActions amfNeedsDnai : Bool) :
    Option AfPolicyActions × Option AfSmContextStatusNotify :=
  (if takesActions then some (afApplyUpdatedPolicy (afPolicyFromRequest data)) else none,
    if amfNeedsDnai then data.dnais.head?.map fun d => { targetDnai := some d } else none)

/-- From the Traffic Influence data that it received, the V-SMF may reconfigure traffic routing
(`reconfigures`). -/
@[req "REQ-23502-4.3.6.5.3-001" "REQ-23502-4.3.6.5.4-003"]
def afVsmfRouteReconfiguration (data : Option AfInfluenceRequest) (reconfigures : Bool) :
    Option AfPolicyActions :=
  if reconfigures then data.map fun d => afApplyUpdatedPolicy (afPolicyFromRequest d) else none

/-- The HPLMN DNN and S-NSSAI that the H-NEF returns: those of the H-UPF, or else those it is
configured with. -/
@[req "REQ-23502-4.3.6.5.4-002"]
def afHnefHplmnParams (fromHupf configured : Option (Nat × Nat)) : Option (Nat × Nat) :=
  fromHupf.orElse fun _ => configured

/-- The Data Key under which a V-SMF subscribes to Traffic Influence data. -/
structure AfSubscriptionKey where
  /-- DNN. -/
  dnn : Nat
  /-- S-NSSAI. -/
  snssai : Nat
  /-- HPLMN ID. -/
  hplmnId : Option Nat := none
  deriving DecidableEq, Repr

/-- For a target "any UE", the V-SMF may add the HPLMN ID to the subscription Data Key. -/
@[req "REQ-23502-4.3.6.5.5-001"]
def afVsmfSubscriptionKey (key : AfSubscriptionKey) (targetsAnyUe vsmfAddsIt : Bool)
    (hplmnId : Nat) : AfSubscriptionKey :=
  if targetsAnyUe && vsmfAddsIt then { key with hplmnId := some hplmnId } else key

/-- The AF may add the HPLMN ID (`hplmnId`) and the HPLMN DNN and S-NSSAI (`context`) to its
influence request. What it does not add stays as it is. -/
@[req "REQ-23502-4.3.6.5.5-002"]
def afAddHplmnContext (r : AfInfluenceRequest) (hplmnId : Option Nat)
    (context : Option (Nat × Nat)) : AfInfluenceRequest :=
  { r with hplmnId := hplmnId.orElse fun _ => r.hplmnId
           hplmnContext := context.orElse fun _ => r.hplmnContext }

/-! ## Clause 4.3.7: CN initiated selective deactivation of a UP connection -/

/-- Cause for considering a PDU session's UP connection for deactivation. -/
inductive AfDeactivateCause where
  /-- The UPF observed the configured inactivity interval. -/
  | inactivity
  /-- A handover rejected all QoS flows or setup failed. -/
  | handoverFailure
  /-- UE left an area in which the session is allowed. -/
  | areaExit
  /-- UE left the LADN service area. -/
  | ladnExit
  deriving DecidableEq, Repr

/-- State needed to decide and perform selective UP connection deactivation. -/
structure AfDeactivateState where
  /-- Always-on sessions do not request UPF inactivity reports. -/
  alwaysOn : Bool := false
  /-- The UPF is the N3 terminating point. -/
  upfAtN3 : Bool := true
  /-- Retain or discard the UPF's downlink data. -/
  discardDownlink : Bool := false
  /-- Stop subsequent Data Notification messages. -/
  suppressNotifications : Bool := false
  /-- The UE is currently in RRC inactive state. -/
  rrcInactive : Bool := false
  deriving DecidableEq, Repr

/-- Computed actions of the CN-initiated deactivation procedure. -/
structure AfDeactivateActions where
  /-- Configure the UPF to report inactivity. -/
  reportInactivity : Bool
  /-- Release the UPF's N3 terminating point. -/
  releaseN3Upf : Bool
  /-- Modify the adjacent UPF to remove tunnel information. -/
  modifyAdjacentUpf : Bool
  /-- Ask the UPF to discard downlink data and suppress notifications. -/
  discardAndSuppress : Bool
  /-- Request release of NG-RAN resources. -/
  releaseRanResources : Bool
  /-- NG-RAN specific signalling runs now (skipped while RRC inactive). -/
  ranSignalsNow : Bool
  deriving DecidableEq, Repr

/-- Selectively deactivate the UP connection and determine UPF and NG-RAN actions. -/
@[req "REQ-23502-4.3.7-001"]
def afDeactivateUp (s : AfDeactivateState) (cause : AfDeactivateCause)
    (releaseN3 : Bool) (ladnMovedOut : Bool) : AfDeactivateActions :=
  let shouldReleaseN3 := releaseN3 && s.upfAtN3
  let ladnDiscard := cause == .ladnExit && ladnMovedOut
  { reportInactivity := !s.alwaysOn
    releaseN3Upf := shouldReleaseN3
    modifyAdjacentUpf := shouldReleaseN3 || s.upfAtN3
    discardAndSuppress := ladnDiscard && (s.discardDownlink || s.suppressNotifications)
    releaseRanResources := true
    ranSignalsNow := !s.rrcInactive }

/-- Whether the SMF releases the UPF of the N3 terminating point (steps 2 and 3) or keeps it
(step 4): it may decide to release it, and does so after a failed handover. -/
@[req "REQ-23502-4.3.7-002"]
def afReleasesN3Upf (cause : AfDeactivateCause) (smfDecides : Bool) : Bool :=
  cause == .handoverFailure || smfDecides

/-- The SMF decision helped by the UE presence pattern in the LADN service area: it keeps the
UPF for a UE that is likely to come back, and without analytics follows its local policy. -/
@[req "REQ-23502-4.3.7-003"]
def afReleaseDecisionWithPresence (localPolicy : Bool) (returnLikely : Option Bool) : Bool :=
  match returnLikely with
  | some likely => !likely
  | none => localPolicy

/-- The inactivity report that the SMF configures in the UPF. -/
structure AfInactivityReport where
  /-- Value of the Inactivity Timer. -/
  timer : Nat
  deriving DecidableEq, Repr

/-- The Inactivity Timer that the SMF provides to the UPF, determined from the UE Communication
analytics of the NWDAF when there are some; none for an always-on PDU Session. -/
@[req "REQ-23502-4.3.7-004"]
def afSmfInactivityReport (alwaysOn : Bool) (configured : Nat) (analytics : Option Nat) :
    Option AfInactivityReport :=
  if alwaysOn then none else some { timer := analytics.getD configured }

/-- N4 messages of the deactivation. -/
inductive AfN4Message where
  /-- N4 Session Release. -/
  | sessionRelease (upf : Nat)
  /-- N4 Session Modification. -/
  | sessionModification (upf : Nat)
      (removeCnTunnel removeAnTunnel discardDownlink stopDataNotification : Bool)
  deriving DecidableEq, Repr

/-- Step 2: the SMF releases each intermediate UPF of the N3 terminating point. -/
@[req "REQ-23502-4.3.7-005"]
def afReleaseIntermediateUpfs (release : Bool) (intermediateUpfs : List Nat) :
    List AfN4Message :=
  if release then intermediateUpfs.map AfN4Message.sessionRelease else []

/-- Step 3, after a release: the UPF connected to the released one removes the CN Tunnel Info;
for a LADN session whose UE moved out, the SMF may also tell it to discard downlink data and to
stop Data Notification messages. -/
@[req "REQ-23502-4.3.7-006"]
def afModifyConnectingUpf (released : Bool) (connectingUpf : Nat)
    (ladnSession movedOut discard stopNotification : Bool) : Option AfN4Message :=
  if released then
    some (.sessionModification connectingUpf true false
      (ladnSession && movedOut && discard) (ladnSession && movedOut && stopNotification))
  else none

/-- Step 4, without a release: the UPF of the N3 terminating point removes the AN Tunnel Info,
with the same choice for a LADN session whose UE moved out. -/
@[req "REQ-23502-4.3.7-007"]
def afModifyN3Upf (released : Bool) (n3Upf : Nat)
    (ladnSession movedOut discard stopNotification : Bool) : Option AfN4Message :=
  if released then none
  else
    some (.sessionModification n3Upf false true
      (ladnSession && movedOut && discard) (ladnSession && movedOut && stopNotification))

/-- The NG-RAN signalling that releases the radio resources of a PDU Session. -/
structure AfRrcReconfiguration where
  /-- The PDU Session whose resources are released. -/
  pduSessionId : Nat
  deriving DecidableEq, Repr

/-- Step 7: the NG-RAN may issue NG-RAN specific signalling (`signals`) to release the resources of
the PDU Session received from the AMF; the step is skipped for a UE in RRC_INACTIVE state. -/
@[req "REQ-23502-4.3.7-008"]
def afNgRanReleaseSignalling (pduSessionId : Nat) (rrcInactive signals : Bool) :
    Option AfRrcReconfiguration :=
  if !rrcInactive && signals then some { pduSessionId := pduSessionId } else none

/-! ## Clause 4.3.8: change of network slice instance -/

/-- During PDU Session Establishment, the AMF may select a new network slice instance for the
S-NSSAI (`selects`) by querying the NSSF. -/
@[req "REQ-23502-4.3.8-001"]
def afAmfSelectNewNsi (establishing selects : Bool) (snssai : Nat)
    (queryNssf : Nat → List Nat) : Option Nat :=
  if establishing && selects then (queryNssf snssai).head? else none

/-- Result of AMF slice instance selection. -/
structure AfSliceSelection where
  /-- Selected network slice instance, if one is available. -/
  selectedInstance : Option Nat
  /-- Whether the related network slices were changed after no instance was found. -/
  changedSlices : Bool
  deriving DecidableEq, Repr

/-- Select a new slice instance via NSSF, or change related slices if none is available. -/
@[req "REQ-23502-4.3.8-002"]
def afSelectSliceInstance (available : List Nat) (changeRelatedSlices : Bool) : AfSliceSelection :=
  match available with
  | nsId :: _ => { selectedInstance := some nsId, changedSlices := false }
  | [] => { selectedInstance := none, changedSlices := changeRelatedSlices }

/-! ## Simple properties -/

/-- An always-on session never requests inactivity reporting. -/
theorem af_always_on_no_inactivity_report (s : AfDeactivateState)
    (cause : AfDeactivateCause) (releaseN3 ladnMovedOut : Bool) (h : s.alwaysOn = true) :
    (afDeactivateUp s cause releaseN3 ladnMovedOut).reportInactivity = false := by
  simp [afDeactivateUp, h]

end FiveGLean.TS23502
