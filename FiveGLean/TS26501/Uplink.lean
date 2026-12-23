/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.Broadcast

/-!
# TS 26.501 clauses 6.3 to 6.9, 8 and 9: uplink sessions, edge procedures and Service URL
-/

namespace FiveGLean.TS26501

/-! ## Uplink sessions (clauses 6.1, 6.3 and 6.4) -/

/-- The uplink client receives the Service Access Information or instructions for a remote
control session. -/
inductive UplinkStart where
  | information (i : ServiceAccessInformation)
  | remoteControl (instruction : String)
  deriving Repr

@[req "REQ-26501-6.1-002"]
def uplinkStart (i : Option ServiceAccessInformation) (instruction : String) : UplinkStart :=
  match i with
  | some i => .information i
  | none => .remoteControl instruction

/-- The application may refresh an expired access token at M5u. -/
@[req "REQ-26501-6.3.3.2-001"]
def uplinkToken (t : AccessToken) (now : Nat) (refresh : AccessToken → AccessToken) :
    AccessToken :=
  currentToken t now refresh

/-- An active uplink session should be terminated when done. -/
@[req "REQ-26501-6.4-001"]
def terminateUplink (active : Bool) (done : Bool) : Bool := active && !done

theorem done_terminates (a : Bool) : terminateUplink a true = false := by
  simp [terminateUplink]

/-- With RAN signalling based assistance the AF is not used; a higher level entity tracks it. -/
@[req "REQ-26501-6.7-001"]
def assistanceTracker (m : AssistanceMethod) : String :=
  match m with
  | .anbr => "higher level network entity"
  | .afBased => "5GMS AF"

/-! ## Dynamic policies for uplink (clause 6.9) -/

/-- The answer of the AF to an uplink policy invocation. -/
structure PolicyStatus where
  accepted : Bool
  enforcementMethod : Option String := none
  enforcementBitRateKbps : Option Nat := none
  deriving Repr, DecidableEq

/-- The handler gives the flow description at invocation; the answer says whether the policy is
accepted and, if so, how it is enforced. -/
@[req "REQ-26501-6.9.3-010" "REQ-26501-6.9.3-011"]
def invokeUplinkPolicy (flows : List String) (limitKbps requestedKbps : Nat) : PolicyStatus :=
  if !flows.isEmpty && requestedKbps ≤ limitKbps then
    ⟨true, some "rate limiting", some requestedKbps⟩
  else ⟨false, none, none⟩

theorem enforcement_within_limit (f : List String) (l r b : Nat)
    (h : (invokeUplinkPolicy f l r).enforcementBitRateKbps = some b) : b ≤ l := by
  unfold invokeUplinkPolicy at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  · simp at h

/-- The AF in an external Data Network uses the NEF; the PCF is reached directly otherwise. -/
@[req "REQ-26501-6.9.3-001" "REQ-26501-6.9.3-002" "REQ-26501-6.9.3-003" "REQ-26501-6.9.3-004"]
def uplinkCoreService (d : Deployment) (e : PolicyEffect) (_c : ChargingSpecification) : String :=
  coreService d e

/-- The provider may update, terminate or schedule the termination of the session, the content
being removed, and the client streams to the AS at M4. -/
@[req "REQ-26501-6.9.3-005" "REQ-26501-6.9.3-006" "REQ-26501-6.9.3-007"
  "REQ-26501-6.9.3-008"]
def uplinkProvisioning (s : ProvisioningSession) (ops : List ProvisioningOp) :
    ProvisioningSession :=
  ops.foldl applyOp s

/-- The QoS call flow is that of TS 23.502 clause 4.15.6.6, and media goes to the AS at M4u. -/
@[req "REQ-26501-6.9.3-009" "REQ-26501-6.9.3-012"]
def uplinkStreaming : String × ReferencePoint := ("TS 23.502 4.15.6.6", .m4)

/-- Uplink Background Data Transfer windows recur and are subject to the same quotas. -/
@[req "REQ-26501-6.9.7-001" "REQ-26501-6.9.7-002" "REQ-26501-6.9.7-003"]
def uplinkBdtRequest (p : BdtParameters) (u : BdtUsage) (now estimate : Nat) : Option BdtUsage :=
  bdtRequest p u now estimate

theorem uplink_within (p : BdtParameters) (u v : BdtUsage) (n e : Nat)
    (h : uplinkBdtRequest p u n e = some v) : v.clients ≤ p.maxClients ∧ v.volume ≤ p.maxVolume :=
  bdtRequest_within p u v n e h

@[req "REQ-26501-6.9.7-004" "REQ-26501-6.9.7-005"]
def uplinkOperatorPolicy (provisioned : Option String) : Option String × List String :=
  operatorPolicy provisioned

@[req "REQ-26501-6.9.7-006" "REQ-26501-6.9.7-007" "REQ-26501-6.9.7-008"]
def uplinkBdtWarning (cancel : Bool) (inProgress : List String) : List String :=
  onBdtWarning cancel inProgress

/-- With L4S the streamer is told of the activation and reacts to congestion marks or to a lower
bit rate by changing the representation. -/
@[req "REQ-26501-6.9.8-001" "REQ-26501-6.9.8-002" "REQ-26501-6.9.8-003"]
def uplinkAdapt (l4sActive ceMarked rateDrop : Bool) (rate : Nat) : Nat :=
  adaptRate (l4sActive || rateDrop) (ceMarked || rateDrop) rate

theorem uplink_adapt_never_raises (a c d : Bool) (r : Nat) : uplinkAdapt a c d r ≤ r :=
  adapt_never_raises _ _ _

/-- QoS monitoring for uplink, with the same exposure paths as downlink. -/
@[req "REQ-26501-6.9.9-001" "REQ-26501-6.9.9-002"]
def uplinkMonitoringFlag (canConsume : Bool) : Bool := monitoringFlag canConsume

@[req "REQ-26501-6.9.9-003" "REQ-26501-6.9.9-004"]
def uplinkMonitoringSources (d : Deployment) (edge : Bool) : List String :=
  monitoringSources d edge

/-- The streamer may use the results to choose its bit rate, and so may the AS given them by the
AF at M3u. -/
@[req "REQ-26501-6.9.9-005" "REQ-26501-6.9.9-006" "REQ-26501-6.9.9-007"
  "REQ-26501-6.9.9-008"]
def uplinkRate (rates : List Nat) (capacity : Nat) : Option Nat := chooseRate rates capacity

/-! ## Edge processing procedures (clause 8) -/

/-- The edge provisioning phase may be repeated to cover more areas or add capacity. -/
@[req "REQ-26501-8.1-001" "REQ-26501-8.2-002"]
def extendCoverage (areas added : List String) : List String :=
  areas ++ added.filter (fun a => !areas.contains a)

theorem coverage_only_grows (areas added : List String) (a : String) (h : a ∈ areas) :
    a ∈ extendCoverage areas added :=
  List.mem_append_left _ h

/-- The provider creates the configurations and launches the server application in the AS. -/
@[req "REQ-26501-8.1-002" "REQ-26501-8.1-003"]
def edgeProvisioningSteps : List String :=
  ["content hosting, reporting and edge processing configurations", "launch the server application"]

/-- Streaming starts after the EAS has been discovered. -/
@[req "REQ-26501-8.1-004" "REQ-26501-8.1-005" "REQ-26501-8.2-005"]
def startStreaming (discovered : Option String) : Option String := discovered

theorem no_discovery_no_streaming : startStreaming none = none := rfl

/-- AS instances may be added, removed or reprovisioned at any time as demand changes. -/
@[req "REQ-26501-8.2-001" "REQ-26501-8.2-003"]
def reprovision (instances : List (String × Nat)) (name : String) (capacity : Nat) :
    List (String × Nat) :=
  if capacity = 0 then instances.filter (·.1 != name)
  else (name, capacity) :: instances.filter (·.1 != name)

/-- The AF decides eligibility for edge resources from the criteria of the edge resource
template. -/
@[req "REQ-26501-8.2-004"]
def templateEligible (c : EdgeCriteria) (app area : String) : Bool := eligible c app area

/-! ## Launch from a 3GPP Service URL (clauses 5.1 and 9.1) -/

/-- A service may be announced by a 3GPP Service URL which launches it. -/
@[req "REQ-26501-5.1-007" "REQ-26501-9.1-001"]
def announcedUrl (externalServiceId : String) (entry : Option String) : Announcement :=
  .serviceUrl externalServiceId entry

/-- The handler fetches the Service Access Information with the external service identifier of
the URL. -/
@[req "REQ-26501-9.1-002" "REQ-26501-9.1-003"]
def retrieve (sessions : List ServiceAccessInformation) (u : ServiceUrl) :
    Option ServiceAccessInformation :=
  sessions.find? (·.externalServiceId == u.externalServiceId)

theorem retrieved_matches (l : List ServiceAccessInformation) (u : ServiceUrl)
    (i : ServiceAccessInformation) (h : retrieve l u = some i) :
    i.externalServiceId = u.externalServiceId := by
  simpa using List.find?_some h

/-- The application may instead launch the stream handler with any entry it obtained that the
client supports. -/
@[req "REQ-26501-9.1-004"]
def directLaunch (supported : String → Bool) (entries : List String) : Option String :=
  entries.find? supported

/-- The use of each API depends on the feature and the interactions during reception. -/
@[req "REQ-26501-5.1-008"]
def apiUse (used : List ReferencePoint) (p : ReferencePoint) : Bool := used.contains p

end FiveGLean.TS26501
