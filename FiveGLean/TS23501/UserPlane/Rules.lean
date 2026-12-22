/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.UserPlane.Reporting

/-!
# TS 23.501: PCC rule enforcement, N4 rules and other UPF functions (clauses
5.8.2.8, 5.8.2.16, 5.8.2.21 to 5.8.2.23 and 5.8.5)
-/

namespace FiveGLean.TS23501.UserPlane

open FiveGLean.Spec

/-! ## Clause 5.8.2.8: enforcement of PCC rules -/

/-- Where an item of a rule is configured. -/
structure RuleContent where
  applicationId : Option Nat := none
  steeringPolicyIds : List Nat := []
  sdfFilters : List Nat := []
  /-- Parameters whose handling policies are configured in the UPF. -/
  upfPolicyRuleIds : List Nat := []
  deriving DecidableEq, Repr

/-- What the SMF sends the UPF to activate a predefined PCC rule: identifiers
of what is configured in the UPF, and the filters otherwise. -/
@[req "REQ-23501-5.8.2.8.1-001" "REQ-23501-5.8.2.8.1-002" "REQ-23501-5.8.2.8.1-003"
  "REQ-23501-5.8.2.8.1-004"]
def predefinedRuleToUpf (c : RuleContent) (appFiltersInUpf : Bool) : RuleContent :=
  { c with applicationId := if appFiltersInUpf then c.applicationId else none }

/-- Traffic handling policies configured in the UPF are activated by rule ID,
and the SMF keeps the mapping from PCC rules to flow level PDRs. -/
@[req "REQ-23501-5.8.2.8.1-005" "REQ-23501-5.8.2.8.1-006" "REQ-23501-5.8.2.8.2-003"]
abbrev RuleMapping := List (Nat × List Nat)

/-- Application detection for dynamic rules: filters configured in the SMF are
sent as service data flow filters, otherwise the application identifier. -/
@[req "REQ-23501-5.8.2.8.2-001" "REQ-23501-5.8.2.8.2-002"]
def dynamicDetection (smfFilters : Option (List Nat)) (appId : Nat) : RuleContent :=
  match smfFilters with
  | some f => { sdfFilters := f }
  | none => { applicationId := some appId }

/-- Where a redirection is enforced. -/
inductive Enforcer where
  | smf
  | upf
  deriving DecidableEq, Repr

/-- What the SMF provides for uplink redirection: to the UPF the destination
when it enforces and the destination comes from the rule or the SMF, or an
instruction to forward to the SMF when the SMF enforces. -/
structure Redirect where
  forwardToSmf : Bool
  destinationToUpf : Option String
  deriving DecidableEq, Repr

@[req "REQ-23501-5.8.2.8.3-001" "REQ-23501-5.8.2.8.3-002" "REQ-23501-5.8.2.8.3-003"]
def destinationSource (inRule smfConfig : Option String) : Option String := inRule.or smfConfig

@[req "REQ-23501-5.8.2.8.3-004" "REQ-23501-5.8.2.8.3-005"]
def redirectProvision (e : Enforcer) (inRule smfConfig : Option String) : Redirect :=
  match e with
  | .upf => ⟨false, destinationSource inRule smfConfig⟩
  | .smf => ⟨true, none⟩

/-- The PFD set of an application identifier. -/
abbrev PfdStore := List (Nat × List Nat)

/-- The NEF (PFDF) provides PFDs on pull or push, and may use NWDAF
determination analytics to create, update or delete them. -/
@[req "REQ-23501-5.8.2.8.4-001" "REQ-23501-5.8.2.8.4-002"]
inductive PfdSource where
  | pull
  | push
  | analytics
  deriving DecidableEq, Repr

/-- The SMF provides the PFDs of applications with active PDRs, fetching them
when not cached, and re-provisions updates. -/
@[req "REQ-23501-5.8.2.8.4-003" "REQ-23501-5.8.2.8.4-004" "REQ-23501-5.8.2.8.4-005"
  "REQ-23501-5.8.2.8.4-008"]
def pfdsToProvision (activeApps : List Nat) (cache : PfdStore) (fetch : Nat → List Nat) :
    PfdStore :=
  activeApps.map fun a => (a, (cache.lookup a).getD (fetch a))

/-- The latest received PFDs overwrite the stored ones. -/
@[req "REQ-23501-5.8.2.8.4-006"]
def PfdStore.update (s : PfdStore) (app : Nat) (pfds : List Nat) : PfdStore :=
  (app, pfds) :: s.filter (·.1 != app)

theorem pfd_latest_wins (s : PfdStore) (a p) : (s.update a p).lookup a = some p := by
  simp [PfdStore.update]

/-- When a removed or changed PFD makes the stop of an application undetectable,
the UPF reports the application stop. -/
@[req "REQ-23501-5.8.2.8.4-007"]
def stopReportDue (started stopDetectableAfter : Bool) : Bool := started && !stopDetectableAfter

/-! ## Clause 5.8.2.16: L2TP -/

/-- L2TP information, from the DNN configuration, the DN-AAA server or the UPF. -/
@[req "REQ-23501-5.8.2.16-002" "REQ-23501-5.8.2.16-003" "REQ-23501-5.8.2.16-004"]
structure L2tpInfo where
  lnsAddress : Option Nat := none
  lnsName : Option String := none
  deriving DecidableEq, Repr

def l2tpSource (dnnConfig dnAaa upfConfig : Option L2tpInfo) : Option L2tpInfo :=
  dnAaa.or (dnnConfig.or upfConfig)

/-- A tunnel to the LNS set up by the PSA UPF on request. -/
structure L2tpTunnel where
  lns : L2tpInfo
  papChap : Option (String × String)
  deriving DecidableEq, Repr

/-- The UPF sets up the tunnel when requested, with PAP/CHAP information given
by the UE when available. -/
@[req "REQ-23501-5.8.2.16-001" "REQ-23501-5.8.2.16-005"]
def l2tpSetup (requested : Bool) (lns : Option L2tpInfo) (auth : Option (String × String)) :
    Option L2tpTunnel :=
  if requested then lns.map fun l => ⟨l, auth⟩ else none

/-- The SMF may select a supporting UPF; the UPF (LAC) may get the UE address and
DNS addresses from the LNS and report the latter. -/
@[req "REQ-23501-5.8.2.16-006" "REQ-23501-5.8.2.16-007" "REQ-23501-5.8.2.16-008"]
def fromLns (supports : Bool) (address dns : Option Nat) : Option (Option Nat × Option Nat) :=
  if supports then some (address, dns) else none

/-! ## Clauses 5.8.2.21 to 5.8.2.23 -/

/-- Operator defined, non-standardized or partially standardized UPF features,
which the SMF may consider at UPF selection. -/
@[req "REQ-23501-5.8.2.21-001" "REQ-23501-5.8.2.21-002"]
def upfWithCapabilities (upfs : List (Nat × List String)) (wanted : List String) : List Nat :=
  (upfs.filter fun u => wanted.all u.2.contains).map (·.1)

/-- A header handling action on a configured protocol. -/
structure HeaderHandling where
  value : String
  /-- The value refers to information the SMF must fill in. -/
  referencesSmfInfo : Bool := false
  reporting : Bool := false
  endpoints : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The SMF substitutes referenced session information, and may ask for reports
by adding its notification address and correlation ID. -/
@[req "REQ-23501-5.8.2.22-001" "REQ-23501-5.8.2.22-002" "REQ-23501-5.8.2.22-003"]
def smfPrepare (h : HeaderHandling) (sessionInfo : String) (wantReports : Bool)
    (address correlation : Nat) : HeaderHandling :=
  let h := if h.referencesSmfInfo then
    { h with value := sessionInfo, referencesSmfInfo := false } else h
  if wantReports then { h with reporting := true, endpoints := (address, correlation) :: h.endpoints }
  else h

/-- The UPF applies the rule's Header Detection Reference from its predefined
configuration and may notify the SMF, NEF or AF. -/
@[req "REQ-23501-5.8.2.22-004" "REQ-23501-5.8.2.22-005"]
def headerNotifications (h : HeaderHandling) : List (Nat × Nat) :=
  if h.reporting then h.endpoints else []

/-- N6 delay measurement by candidate UPFs to DN endpoints, triggered by AF
influence or by the SMF. -/
@[req "REQ-23501-5.8.2.23-001" "REQ-23501-5.8.2.23-002" "REQ-23501-5.8.2.23-003"]
def measureN6Delay (afRequests smfConfigured assistance : Bool) : Bool :=
  afRequests || (smfConfigured && assistance)

/-- The SMF may select the PSA UPF with the best measured delay. -/
@[req "REQ-23501-5.8.2.23-004"]
def bestByDelay : List (Nat × Nat) → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl (fun b y => if y.2 < b.2 then y else b) x).1

/-! ## Clause 5.8.5: parameters for N4 session management -/

/-- The content of an N4 Session: an identifier and the rules. -/
@[req "REQ-23501-5.8.5.1-001" "REQ-23501-5.8.5.1-002" "REQ-23501-5.8.5.1-003"
  "REQ-23501-5.8.5.1-004"]
structure N4Session where
  id : Nat
  pdrs : List Detection := []
  fars : List Nat := []
  mars : List Nat := []
  urrs : List Urr := []
  qers : List Nat := []
  srrs : List Nat := []
  trace : Option Nat := none
  portManagement : Option Nat := none
  bridgeRouterInfo : Option Nat := none
  accessTunnels : List Nat := []
  accessAvailabilityReport : Bool := false
  deriving DecidableEq, Repr

/-- The further parameter kinds of an N4 Session. -/
@[req "REQ-23501-5.8.5.1-005" "REQ-23501-5.8.5.1-006" "REQ-23501-5.8.5.1-007"]
inductive N4RuleKind where
  | usageReporting
  | qosEnforcement
  | sessionReporting
  deriving DecidableEq, Repr

/-- Trace is activated only if the UPF supports it, one session at a time, and
may be deactivated. Trace requirements, port management and bridge information
are carried in the session. -/
@[req "REQ-23501-5.8.5.1-008" "REQ-23501-5.8.5.1-011" "REQ-23501-5.8.5.1-012"
  "REQ-23501-5.8.5.1-013"]
def N4Session.activateTrace (s : N4Session) (upfSupports : Bool) (t : Nat) : Option N4Session :=
  if upfSupports && s.trace.isNone then some { s with trace := some t } else none

theorem one_trace (s s' : N4Session) (t u : Nat) (h : s.activateTrace true t = some s') :
    s'.activateTrace true u = none := by
  unfold N4Session.activateTrace at h ⊢
  split at h
  · cases h; simp
  · cases h

def N4Session.deactivateTrace (s : N4Session) : N4Session := { s with trace := none }

/-- For an MA PDU Session the SMF may add an access tunnel through the MAR, and
ask for access availability reports. -/
@[req "REQ-23501-5.8.5.1-009" "REQ-23501-5.8.5.1-010" "REQ-23501-5.8.5.1-014"
  "REQ-23501-5.8.5.1-015"]
def N4Session.addAccess (s : N4Session) (far : Nat) (report : Bool) : N4Session :=
  { s with accessTunnels := far :: s.accessTunnels, fars := far :: s.fars
           accessAvailabilityReport := report || s.accessAvailabilityReport }

/-- An N4 session may control both the UPF and NW-TT, with transparent exchange
of user plane node and port management containers, and a preconfigured User
Plane Node ID. -/
@[req "REQ-23501-5.8.5.1-016" "REQ-23501-5.8.5.1-017" "REQ-23501-5.8.5.1-018"]
structure TsnControl where
  nwtt : Bool
  userPlaneNodeId : Option Nat
  containers : List (List Nat) := []
  deriving DecidableEq, Repr

/-- The UPF may pick internal resources from the S-NSSAI and Network Instance. -/
@[req "REQ-23501-5.8.5.2-001"]
def upfResources {α : Type} (pick : Nat → Option String → α) (snssai : Nat) (ni : Option String) :
    α :=
  pick snssai ni

/-- Extension headers are stored with the packet; local switching may be kept
for a DNN and S-NSSAI dedicated to PIN. -/
@[req "REQ-23501-5.8.5.3-001" "REQ-23501-5.8.5.3-002"]
structure ReceivedPacket where
  extensionHeaders : List Nat
  localSwitch : Bool
  deriving DecidableEq, Repr

/-- QoS Enforcement Rule: the gate, bit rates and marking. -/
@[req "REQ-23501-5.8.5.4-001" "REQ-23501-5.8.5.4-002" "REQ-23501-5.8.5.4-003"]
structure Qer where
  id : Nat
  qfi : Option Nat := none
  maximumBitrate : Option Nat := none
  guaranteedBitrate : Option Nat := none
  averagingWindow : Option Nat := none
  deriving DecidableEq, Repr

/-- Data Burst Size and Time to Next Burst given to NG-RAN for scheduling. -/
@[req "REQ-23501-5.8.5.4-004" "REQ-23501-5.8.5.4-005"]
structure BurstAssistance where
  dataBurstSize : Option Nat
  timeToNextBurst : Option Nat
  deriving DecidableEq, Repr

/-- A URR measurement: a time measurement stops after an inactivity period
without packets. -/
@[req "REQ-23501-5.8.5.5-001" "REQ-23501-5.8.5.5-002"]
def measuredTime (inactivity : Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => min (b - a) inactivity + measuredTime inactivity (b :: rest)

/-- Actions of a Forwarding Action Rule. -/
inductive FarAction where
  | forward
  | drop (notify : Bool)
  | buffer
  deriving DecidableEq, Repr

/-- A Forwarding Action Rule. -/
@[req "REQ-23501-5.8.5.6-001" "REQ-23501-5.8.5.6-002" "REQ-23501-5.8.5.6-006"
  "REQ-23501-5.8.5.6-007"]
structure Far where
  id : Nat
  action : FarAction
  policy : Option String := none
  arpProxy : Bool := false
  outerHeader : Option Nat := none
  endMarkerAfter : Bool := false
  deriving DecidableEq, Repr

/-- On forwarding, stored extension headers are added, GTP-U time stamps when
delay monitoring applies; a new outer header comes with the end marker
parameter. -/
@[req "REQ-23501-5.8.5.6-003" "REQ-23501-5.8.5.6-004" "REQ-23501-5.8.5.6-005"]
def outgoing (p : ReceivedPacket) (delayMonitoring : Bool) (f : Far) : List Nat × Bool × Bool :=
  (p.extensionHeaders, delayMonitoring, f.outerHeader.isSome && f.endMarkerAfter)

/-- Session reporting suggestions and one time indication of a FAR or URR. -/
@[req "REQ-23501-5.8.5.6-008" "REQ-23501-5.8.5.7-001"]
def reportsAgain (oneTime : Bool) (reports : Nat) : Bool := !oneTime || reports == 0

/-- The transport mode of the MPQUIC steering functionalities. -/
inductive Steering where
  | mpquicUdp
  | mpquicIp
  | mpquicEthernet
  | mptcp
  | atsssLl
  deriving DecidableEq, Repr

/-- The Transport Mode is included exactly for the MPQUIC functionalities. -/
@[req "REQ-23501-5.8.5.8-001" "REQ-23501-5.8.5.8-002" "REQ-23501-5.8.5.8-003"]
def transportModeIn (s : Steering) (mode : Nat) : Option Nat :=
  match s with
  | .mpquicUdp | .mpquicIp | .mpquicEthernet => some mode
  | .mptcp | .atsssLl => none

theorem transportMode_only_mpquic (m) : transportModeIn .mptcp m = none := rfl

/-- What the Session Reporting Rule reports. -/
@[req "REQ-23501-5.8.5.11-001" "REQ-23501-5.8.5.11-002" "REQ-23501-5.8.5.11-003"
  "REQ-23501-5.8.5.11-004"]
inductive SessionEvent where
  | qosMonitoring (qfi : Nat)
  | accessAvailabilityChange (access : Nat)
  | n6TrafficParameters (qfi : Nat)
  deriving DecidableEq, Repr

/-- The UPF may notify the AF, possibly through a local NEF. -/
@[req "REQ-23501-5.8.5.12-001"]
def notifyAf (localNef : Bool) : String := if localNef then "local NEF" else "AF"

/-- TSC management information reports may go directly to the TSNAF or TSCTSF
when the UPF supports it and the address is given. -/
@[req "REQ-23501-5.8.5.14-001" "REQ-23501-5.8.5.14-002"]
def tscReportTarget (upfSupports : Bool) (pcfAddress : Option Nat) : Option Nat :=
  if upfSupports then pcfAddress else none

end FiveGLean.TS23501.UserPlane
