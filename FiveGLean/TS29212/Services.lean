/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Usage

/-!
# TS 29.212 clauses 4.5.18 to 4.5.24: AF signalling, priority services and reporting

AF signalling flows, multimedia priority service (MPS), sponsored data connectivity, PCRF
restart, access network information reporting, application detection and group communication.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-! ## AF signalling and P-CSCF restoration (clause 4.5.18) -/

/-- A dynamic rule describing the signalling flows between the UE and the AF, with the
signalling protocol (`AF-Signalling-Protocol`). -/
structure SignallingRule where
  rule : Rule
  protocol : Nat
  deriving DecidableEq, Repr

/-- When the AF provisions its signalling flows, the PCRF installs the missing rules with an
RA-Request. -/
@[req "REQ-29212-4.5.18-001" "REQ-29212-4.5.18-002" "REQ-29212-4.5.18-003" "REQ-29212-4.5.18-004"]
def signallingInstall (installed : List String) (flows : List Filter) (name : String)
    (protocol : Nat) : Option (Delivery × SignallingRule) :=
  if installed.contains name then none
  else some (.raRequest, { rule := { name, filters := some flows }, protocol })

/-- The PCEF answers with an RA-Answer, starts the bearer procedure if needed, and takes the AF
address from the rules to monitor it. -/
@[req "REQ-29212-4.5.18-005" "REQ-29212-4.5.18-006" "REQ-29212-4.5.18-009"]
def afAddresses (rules : List SignallingRule) : List Nat :=
  rules.flatMap (fun r => (r.rule.filters.getD []).filterMap (·.remoteAddr))

/-- De-provisioning removes the corresponding rules by name, again with an RA-Request. -/
@[req "REQ-29212-4.5.18-007" "REQ-29212-4.5.18-008"]
def signallingRemove (names : List String) : Delivery × List RuleOp :=
  (.raRequest, names.map (.remove · false))

/-- A P-CSCF restoration request makes the PCRF send `PCSCF-Restoration-Indication` 0, which the
PCEF acknowledges, then runs the procedure of TS 23.380 on the IMS connection. -/
@[req "REQ-29212-4.5.18-010" "REQ-29212-4.5.18-011"]
def pcscfRestoration (requested : Bool) : Option (Delivery × Nat) :=
  if requested then some (.raRequest, 0) else none

/-! ## Multimedia priority services (clause 4.5.19) -/

/-- An ARP: priority level (1 is the highest priority) and pre-emption flags. -/
structure Arp where
  level : Nat
  capability : Bool := false
  vulnerability : Bool := true
  deriving DecidableEq, Repr

/-- The MPS data of a user in the SPR. -/
structure MpsProfile where
  epsPriority : Bool := false
  priorityLevel : Option Nat := none
  imsSignalling : Bool := false
  deriving DecidableEq, Repr

/-- The QoS of the default bearer and of a rule, as decided by the PCRF. -/
structure RuleArp where
  name : String
  mps : Bool
  imsSignalling : Bool := false
  arp : Arp
  qci : Nat
  deriving DecidableEq, Repr

/-- The policy of the operator for prioritized services. -/
structure MpsPolicy where
  priorityArp : Arp
  priorityQci : Nat

/-- PCC rules of an MPS service get the prioritized ARP and QCI; other rules are derived as
usual and are upgraded when Priority EPS Service is invoked. -/
@[req "REQ-29212-4.5.19.1.1-002" "REQ-29212-4.5.19.1.1-003" "REQ-29212-4.5.19.1.1-004" "REQ-29212-4.5.19.1.1-005"]
def mpsRule (p : MpsPolicy) (invoked : Bool) (r : RuleArp) : RuleArp :=
  if r.mps || (invoked && !r.mps) then { r with arp := p.priorityArp, qci := p.priorityQci } else r

theorem mpsRule_no_invocation (p : MpsPolicy) (r : RuleArp) (h : r.mps = false) :
    mpsRule p false r = r := by
  simp [mpsRule, h]

/-- Both kinds of rules are provisioned by the normal procedure; with `MPSforDTS`, a request for
it follows clause 4.5.19.1.4. -/
@[req "REQ-29212-4.5.19.1.1-001" "REQ-29212-4.5.19.1.1-006"]
def mpsClause (dtsRequest dtsFeature : Bool) : String :=
  if dtsRequest && dtsFeature then "4.5.19.1.4" else "4.5.2.0"

/-- On the initial request the PCRF reads the MPS data of the SPR and derives rules and default
bearer QoS. IMS signalling priority counts only on an APN dedicated to IMS. -/
@[req "REQ-29212-4.5.19.1.1-007" "REQ-29212-4.5.19.1.1-008" "REQ-29212-4.5.19.1.1-009" "REQ-29212-4.5.19.1.1-010"]
def defaultArp (p : MpsPolicy) (profile : MpsProfile) (imsApn : Bool) (normal : Arp) : Arp :=
  if profile.epsPriority || (profile.imsSignalling && imsApn) then p.priorityArp else normal

theorem defaultArp_not_ims (p : MpsPolicy) (pr : MpsProfile) (a : Arp)
    (h : pr.epsPriority = false) : defaultArp p pr false a = a := by
  simp [defaultArp, h]

/-- A change of the MPS data in the SPR is followed by a new decision, sent with an RA-Request
when it changes something. -/
@[req "REQ-29212-4.5.19.1.1-011"]
def onProfileChange (old new : Arp) : Option (Delivery × Arp) :=
  if old = new then none else some (.raRequest, new)

/-- While an MPS session is active the default bearer has a priority level at least as high (a
number at most as large) as the best one of the MPS rules, and pre-emption capability if any of
them has it. -/
@[req "REQ-29212-4.5.19.1.1-012" "REQ-29212-4.5.19.1.1-013"]
def raiseDefault (mpsRules : List Arp) (bearer : Arp) : Arp :=
  { bearer with
    level := mpsRules.foldl (fun m a => min m a.level) bearer.level
    capability := bearer.capability || mpsRules.any (·.capability) }

theorem foldl_min_le (l : List Arp) (m : Nat) : l.foldl (fun m a => min m a.level) m ≤ m ∧
    ∀ a ∈ l, l.foldl (fun m a => min m a.level) m ≤ a.level := by
  induction l generalizing m with
  | nil => simp
  | cons h t ih =>
    have := ih (min m h.level)
    refine ⟨Nat.le_trans this.1 (Nat.min_le_left _ _), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_trans this.1 (Nat.min_le_right _ _)
    · exact this.2 a ha

/-- The default bearer is at least as prioritized as every MPS rule. -/
theorem raiseDefault_priority (l : List Arp) (b : Arp) (a : Arp) (h : a ∈ l) :
    (raiseDefault l b).level ≤ a.level := (foldl_min_le l b.level).2 a h

/-- Invocation and revocation of Priority EPS Bearer Service: provision the rules and the QoS,
and the default bearer QoS, as in clauses 4.5.2.0, 4.5.5.2 and 4.5.5.9. -/
@[req "REQ-29212-4.5.19.1.2-001" "REQ-29212-4.5.19.1.2-002" "REQ-29212-4.5.19.1.2-003" "REQ-29212-4.5.19.1.2-004"]
def priorityBearerProcedures (invoked : Bool) : Bool × List String :=
  (invoked, ["4.5.2.0", "4.5.5.2", "4.5.5.9"])

/-- The default bearer QoS of a Priority EPS Bearer Service follows clause 4.5.5.9. -/
@[req "REQ-29212-4.5.19.1.2-005"]
theorem priorityBearer_default (i : Bool) : "4.5.5.9" ∈ (priorityBearerProcedures i).2 := by
  simp [priorityBearerProcedures]

/-- IMS multimedia priority: on a session indication (or active IMS signalling priority) the
default bearer gets the priority ARP and the MPS rules are derived from Rx; on release of all
MPS sessions with signalling priority off the MPS rules are deleted and ARPs reverted. -/
@[req "REQ-29212-4.5.19.1.3-001" "REQ-29212-4.5.19.1.3-002" "REQ-29212-4.5.19.1.3-003" "REQ-29212-4.5.19.1.3-004"]
def imsPriority (p : MpsPolicy) (session signallingPriority : Bool) (normal : Arp)
    (rx : List (String × Arp)) : Arp × List (String × Arp) :=
  if session || signallingPriority then (p.priorityArp, rx) else (normal, [])

/-- After release, the MPS rules are gone, and the default bearer and the IMS signalling rules
get the inactive-priority ARP. -/
@[req "REQ-29212-4.5.19.1.3-005" "REQ-29212-4.5.19.1.3-006" "REQ-29212-4.5.19.1.3-007"]
def imsPriorityRelease (inactive : Arp) (rules : List RuleArp) : Arp × List RuleArp :=
  (inactive, (rules.filter (!·.mps)).map (fun r => if r.imsSignalling then { r with arp := inactive } else r))

theorem imsPriorityRelease_no_mps (a : Arp) (rules : List RuleArp) :
    ∀ r ∈ (imsPriorityRelease a rules).2, r.mps = false := by
  intro r hr
  simp [imsPriorityRelease] at hr
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hr
  split <;> simp [hx]

/-- Session initiation and release are provisioned as in clauses 4.5.2.0, 4.5.5.2 and
4.5.5.9. -/
@[req "REQ-29212-4.5.19.1.3-008" "REQ-29212-4.5.19.1.3-009" "REQ-29212-4.5.19.1.3-010"]
def imsPriorityProcedures : List String := ["4.5.2.0", "4.5.5.2", "4.5.5.9"]

/-- MPS for Data Transport Service: ARP and QCI of the default bearer change on invocation and
go back to the PCRF decision on revocation, when `MPSforDTS` is supported, with an
RA-Request. -/
@[req "REQ-29212-4.5.19.1.4-001" "REQ-29212-4.5.19.1.4-002" "REQ-29212-4.5.19.1.4-003" "REQ-29212-4.5.19.1.4-004"]
def mpsForDts (feature invocation : Bool) (p : MpsPolicy) (normal : Arp × Nat) :
    Option (Delivery × (Arp × Nat)) :=
  if !feature then none
  else some (.raRequest, if invocation then (p.priorityArp, p.priorityQci) else normal)

/-- Revocation reverts to the PCRF decision, with the default bearer QoS provisioning of
clause 4.5.5.9. -/
@[req "REQ-29212-4.5.19.1.4-005" "REQ-29212-4.5.19.1.4-006"]
theorem mpsForDts_revoke (p : MpsPolicy) (normal : Arp × Nat) :
    mpsForDts true false p normal = some (.raRequest, normal) := rfl

/-- When the AF asks for the outcome, the PCRF arms `SUCCESSFUL_QOS_UPDATE`, informs the AF on
its report, and informs it of the failure event of clause 4.5.5.10 otherwise. -/
@[req "REQ-29212-4.5.19.1.4-007" "REQ-29212-4.5.19.1.4-008" "REQ-29212-4.5.19.1.4-009"]
def dtsOutcome (afAsked : Bool) (report : Option Bool) : Option String :=
  if !afAsked then none
  else match report with
    | some true => some "invocation successful"
    | some false => some "invocation failed"
    | none => none

/-! ## Sponsored data connectivity (clause 4.5.20) -/

/-- What the AF provides. -/
structure Sponsorship where
  sponsor : String
  asp : String
  threshold : Option Nat := none
  enabled : Bool := true
  deriving DecidableEq, Repr

/-- The sponsor and application service provider identities go in the rule definition through
the normal provisioning, when the AF provides them and has not disabled sponsoring; they are
mandatory with the reporting level `SPONSORED_CONNECTIVITY_LEVEL` (6 here: a name for the
level). -/
@[req "REQ-29212-4.5.20-001" "REQ-29212-4.5.20-002" "REQ-29212-4.5.20-003" "REQ-29212-4.5.20-004"]
def sponsorRule (s : Sponsorship) (r : Rule) : Rule :=
  if s.enabled then { r with sponsor := some s.sponsor, asp := some s.asp } else r

/-- A rule reporting at sponsored connectivity level carries both identities. -/
@[req "REQ-29212-4.5.20-005"]
def sponsorReportingValid (sponsoredLevel : Bool) (r : Rule) : Bool :=
  !sponsoredLevel || (r.sponsor.isSome && r.asp.isSome)

theorem sponsorRule_reporting (s : Sponsorship) (r : Rule) (h : s.enabled = true) :
    sponsorReportingValid true (sponsorRule s r) = true := by
  simp [sponsorReportingValid, sponsorRule, h]

/-- Usage thresholds from the AF create a monitoring key from the sponsor identity. -/
@[req "REQ-29212-4.5.20-006"]
def sponsorMonitoringKey (s : Sponsorship) : Option (String × Nat) :=
  if s.enabled then s.threshold.map (s!"sponsor:{s.sponsor}", ·) else none

/-- Ending the sponsoring: the rules report at service identifier or rating group level
without sponsor identities, the charging key may change, and sponsored monitoring is
disabled. -/
@[req "REQ-29212-4.5.20-007" "REQ-29212-4.5.20-008" "REQ-29212-4.5.20-009"]
def endSponsorship (newKey : Option Nat) (r : Rule) : Rule :=
  { r with sponsor := none, asp := none, reportingLevel := some 1, monitoringKey := none,
           ratingGroup := newKey <|> r.ratingGroup }

/-! ## PCRF failure and restoration (clause 4.5.21) -/

/-- A PCEF knowing that the PCRF restarted sends no modification request and may tear the PDN
connection down, but not emergency, RLOS or eMPS sessions. -/
@[req "REQ-29212-4.5.21-001" "REQ-29212-4.5.21-002"]
def onPcrfRestart (policyTearDown protected_ : Bool) : Bool × Bool :=
  (false, policyTearDown && !protected_)

/-! ## Access network information reporting (clause 4.5.22) -/

/-- What the AF asks to be told. -/
structure NetLocRequest where
  userLocation : Bool := false
  timeZone : Bool := false
  deriving DecidableEq, Repr

/-- With `NetLoc`, the `Required-Access-Info` goes in an installed or modified rule if there is
one, else in the removal of the rules, and `ACCESS_NETWORK_INFO_REPORT` is armed. -/
@[req "REQ-29212-4.5.22-001" "REQ-29212-4.5.22-002" "REQ-29212-4.5.22-003" "REQ-29212-4.5.22-004"]
def requireAccessInfo (netLoc : Bool) (installing removing : List String) (armed : Bool) :
    Option (String × Bool) :=
  if !netLoc then none
  else match installing, removing with
    | _ :: _, _ => some ("Charging-Rule-Definition", !armed)
    | [], _ :: _ => some ("Charging-Rule-Remove", !armed)
    | [], [] => none

/-- Preliminary and AF signalling rules use QCI and ARP which avoid signalling to the UE, and
carry no `Packet-Filter-Usage`. -/
@[req "REQ-29212-4.5.22-005" "REQ-29212-4.5.22-006" "REQ-29212-4.5.22-007" "REQ-29212-4.5.22-008"]
def quietRule (defaultQci defaultArp : Nat) (r : Rule) (avps : List String) : Rule × List String :=
  ({ r with qos := some { (r.qos.getD {}) with qci := some defaultQci, arp := some defaultArp } },
   avps.filter (· != "Packet-Filter-Usage"))

theorem quietRule_no_usage (q a : Nat) (r : Rule) (avps : List String) :
    "Packet-Filter-Usage" ∉ (quietRule q a r avps).2 := by
  simp [quietRule]

/-- The PCEF reports lack of support at once in the RA-Answer (`NETLOC_ACCESS_NOT_SUPPORTED`,
value 0), otherwise it gets the information from the access network. -/
@[req "REQ-29212-4.5.22-009" "REQ-29212-4.5.22-010"]
def netLocAnswer (armed supported : Bool) : Option Nat :=
  if armed && !supported then some 0 else none

/-- The information sent when the PCEF obtained it: the location with its time, or else the
serving PLMN, and the time zone, as requested, with the event trigger. -/
@[req "REQ-29212-4.5.22-011" "REQ-29212-4.5.22-012" "REQ-29212-4.5.22-013" "REQ-29212-4.5.22-014"]
def netLocAvps (q : NetLocRequest) (r : AccessReport) : List String :=
  (if q.userLocation then
    if r.userLocation.isSome then "3GPP-User-Location-Info" :: incl r.locationTime "User-Location-Info-Time"
    else ["3GPP-SGSN-MCC-MNC"]
   else []) ++
  (if q.timeZone then incl r.timeZone "3GPP-MS-TimeZone" else []) ++ ["Event-Trigger"]

/-- At bearer deactivation and session termination the requested information is given in the
same way, at termination only if the trigger is set. -/
@[req "REQ-29212-4.5.22-015" "REQ-29212-4.5.22-016" "REQ-29212-4.5.22-017"]
def netLocAtRelease (termination armed : Bool) (q : NetLocRequest) (r : AccessReport) :
    List String :=
  if termination && !armed then [] else netLocAvps q r

/-- Later access network updates are not reported without a new provisioning or removal, unless
the bearer or connection was released. -/
@[req "REQ-29212-4.5.22-018"]
def reportUpdate (provisionedSinceLastReport released : Bool) : Bool :=
  provisionedSinceLastReport || released

/-! ## Application detection and control (clause 4.5.23) -/

/-- The detection instruction of a rule. -/
structure Detection where
  appId : String
  mute : Bool := false
  subscribedStartStop : Bool
  deriving DecidableEq, Repr

/-- To be told about start and stop the PCRF installs the rules (dynamic with
`TDF-Application-Identifier`, or predefined by name) and arms both application triggers. -/
@[req "REQ-29212-4.5.23-001" "REQ-29212-4.5.23-002" "REQ-29212-4.5.23-003"]
def detectionArm (app : String) (mute report : Bool) : Detection × List String :=
  ({ appId := app, mute, subscribedStartStop := report },
   if report then ["APPLICATION_START", "APPLICATION_STOP"] else [])

/-- The `Application-Detection-Information` of a report. -/
structure DetectionReport where
  appId : String
  start : Bool
  flows : List (String × String) := []
  instance? : Option Nat := none
  deriving DecidableEq, Repr

/-- A detection is reported when subscribed and not muted, even if the traffic is then
discarded; flows (with `Flow-Description` and `Flow-Direction`) and the instance identifier come
together, when deducible, on a start. -/
@[req "REQ-29212-4.5.23-004" "REQ-29212-4.5.23-005" "REQ-29212-4.5.23-006" "REQ-29212-4.5.23-007"]
def detectionReport (d : Detection) (start : Bool) (flows : Option (List (String × String)))
    (instance? : Nat) : Option DetectionReport :=
  if d.subscribedStartStop && !d.mute then
    some { appId := d.appId, start,
           flows := if start then flows.getD [] else [],
           instance? := if start && flows.isSome then some instance? else none }
  else none

theorem detectionReport_muted (d : Detection) (s : Bool) (f) (i : Nat) (h : d.mute = true) :
    detectionReport d s f i = none := by
  simp [detectionReport, h]

/-- The instance identifier given at start is repeated at stop, with the corresponding event
trigger. -/
@[req "REQ-29212-4.5.23-008" "REQ-29212-4.5.23-009" "REQ-29212-4.5.23-010"]
def stopReport (start : DetectionReport) : DetectionReport × String :=
  ({ start with start := false, flows := [] }, "APPLICATION_STOP")

theorem stopReport_instance (r : DetectionReport) : (stopReport r).1.instance? = r.instance? := rfl

/-- The PCRF may decide on new rules from the report; when a removed or changed PFD makes a
reported application stop undetectable, the PCEF reports the stop. -/
@[req "REQ-29212-4.5.23-011" "REQ-29212-4.5.23-012"]
def onPfdChange (reportedStarted stopUndetectable : Bool) (start : DetectionReport) :
    Option (DetectionReport × String) :=
  if reportedStarted && stopUndetectable then some (stopReport start) else none

/-! ## Group communication services (clause 4.5.24) -/

/-- On a prioritized GC session the PCRF derives its rules with the ARP from Rx and operator
policy, and gives the default bearer a prioritized ARP; a priority change modifies both. -/
@[req "REQ-29212-4.5.24-001" "REQ-29212-4.5.24-002" "REQ-29212-4.5.24-003" "REQ-29212-4.5.24-004"]
def gcSession (rxArp : Arp) (policy : Arp → Arp) (prioritized : Arp) (rules : List RuleArp) :
    Arp × List RuleArp :=
  (prioritized, rules.map (fun r => { r with arp := policy rxArp }))

/-- Termination removes the rules; when the last prioritized session of the IP-CAN session
ends, the default ARP is restored. -/
@[req "REQ-29212-4.5.24-005" "REQ-29212-4.5.24-006"]
def gcRelease (remaining : Nat) (normal prioritized : Arp) : Arp :=
  if remaining = 0 then normal else prioritized

/-- Provisioning and QoS follow clauses 4.5.2.0, 4.5.5.2 and 4.5.5.9. -/
@[req "REQ-29212-4.5.24-007" "REQ-29212-4.5.24-008" "REQ-29212-4.5.24-009"]
def gcProcedures : List String := ["4.5.2.0", "4.5.5.2", "4.5.5.9"]

end FiveGLean.TS29212
