/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GxxPolicy

/-!
# TS 29.212 clause 4a.5.14 onwards: priority services, location, priority sharing and versions

The Gxx side of the services defined for Gx: the QoS rules are derived from the PCC rules of
clause 4.5 and follow the same decisions.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- QoS rules of MPS and non-MPS services are both derived from the generated PCC rules and are
provisioned by the normal procedure. -/
@[req "REQ-29212-4.6-231" "REQ-29212-4.6-232" "REQ-29212-4.6-234" "REQ-29212-4.6-240"]
def mpsQosRules (preconf : String → Nat) (pccRules : List Rule) : List QosRule :=
  pccRules.map (fun r => qosRuleOf preconf r none)

@[req "REQ-29212-4.6-245"]
theorem mpsQosRules_names (p : String → Nat) (rs : List Rule) :
    (mpsQosRules p rs).map (·.name) = rs.map (·.name) := by
  simp [mpsQosRules, qosRuleOf, Function.comp_def]

/-- On the initial request the PCRF reads the MPS data of the subscription repository; the ARP
of the default bearer follows clause 4.5.19.1.1, IMS signalling priority counting only on an
IMS APN. -/
@[req "REQ-29212-4.6-233" "REQ-29212-4.6-235" "REQ-29212-4.6-236" "REQ-29212-4.6-238"]
def gxxDefaultArp (p : MpsPolicy) (profile : MpsProfile) (imsApn : Bool) (normal : Arp) : Arp :=
  defaultArp p profile imsApn normal

theorem gxxDefaultArp_not_ims (p : MpsPolicy) (pr : MpsProfile) (a : Arp)
    (h : pr.epsPriority = false) : gxxDefaultArp p pr false a = a :=
  defaultArp_not_ims p pr a h

/-- A change of the MPS data in the repository leads to a new decision, sent with an
RA-Request. -/
@[req "REQ-29212-4.6-237"]
def gxxProfileChange (old new : Arp) : Option (Delivery × Arp) := onProfileChange old new

/-- Which clause the PCRF follows for a priority service event. -/
inductive PriorityEvent where
  | epsInvocation
  | imsSession
  | dtsInvocation
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-239" "REQ-29212-4.6-244" "REQ-29212-4.6-249"]
def PriorityEvent.clause : PriorityEvent → String
  | .epsInvocation => "4.5.19.1.2"
  | .imsSession => "4.5.19.1.3"
  | .dtsInvocation => "4.5.19.1.4"

/-- The provisioning on Gxx of each kind of priority event: the rules by clause 4a.5.2, the QoS
by 4a.5.10.4 and the default bearer by 4a.5.10.1. -/
@[req "REQ-29212-4.6-241" "REQ-29212-4.6-242" "REQ-29212-4.6-243" "REQ-29212-4.6-246"]
def priorityProvisioning : PriorityEvent → List String
  | .epsInvocation => ["4a.5.2", "4a.5.10.4", "4a.5.10.1"]
  | .imsSession => ["4a.5.2", "4a.5.10.4", "4a.5.10.1"]
  | .dtsInvocation => ["4a.5.10.1"]

@[req "REQ-29212-4.6-247" "REQ-29212-4.6-248" "REQ-29212-4.6-250"]
theorem priority_default_bearer (e : PriorityEvent) : "4a.5.10.1" ∈ priorityProvisioning e := by
  cases e <;> decide

/-- A modification of a Gateway Control session towards a PCRF known to have restarted is not
sent; the PDN connection may be torn down by operator policy, never an emergency or eMPS one. -/
@[req "REQ-29212-4.6-251" "REQ-29212-4.6-252"]
def restartReaction (pcrfRestarted policyTearDown protected_ : Bool) : Bool × Bool :=
  if pcrfRestarted then (false, (onPcrfRestart policyTearDown protected_).1) else (true, false)

/-- Network location: the information requested is indicated in a QoS rule being installed or
modified, else in the removal, and the event trigger is armed if it is not already. -/
@[req "REQ-29212-4.6-253" "REQ-29212-4.6-254" "REQ-29212-4.6-255" "REQ-29212-4.6-256"]
def gxxRequireAccessInfo (netLoc : Bool) (installing removing : List String) (armed : Bool) :
    Option (String × Bool) :=
  if !netLoc then none
  else match installing, removing with
    | _ :: _, _ => some ("QoS-Rule-Definition", !armed)
    | [], _ :: _ => some ("QoS-Rule-Remove", !armed)
    | [], [] => none

/-- Preliminary service information uses the default bearer QoS, carries no
`Packet-Filter-Usage`, and needs no PCC rule. -/
@[req "REQ-29212-4.6-257" "REQ-29212-4.6-258" "REQ-29212-4.6-259"]
def preliminaryRule (defaultQci defaultArpValue : Nat) (r : Rule) (avps : List String) :
    Rule × List String := quietRule defaultQci defaultArpValue r avps

theorem preliminaryRule_no_usage (q a : Nat) (r : Rule) (avps : List String) :
    "Packet-Filter-Usage" ∉ (preliminaryRule q a r avps).2 := quietRule_no_usage q a r avps

/-- With the trigger set, a request for location on a rule change is answered at once by
`NETLOC_ACCESS_NOT_SUPPORTED` (0) if the IP-CAN type cannot, else by the IP-CAN procedures. -/
@[req "REQ-29212-4.6-260" "REQ-29212-4.6-261" "REQ-29212-4.6-262"]
def bberfNetLocAnswer (armed supported : Bool) : Option Nat := netLocAnswer armed supported

/-- The information the BBERF then provides: location and its time, else the PLMN; the time
zone; and the event trigger. -/
@[req "REQ-29212-4.6-263" "REQ-29212-4.6-264" "REQ-29212-4.6-265" "REQ-29212-4.6-266"]
def bberfNetLocAvps (q : NetLocRequest) (r : AccessReport) : List String := netLocAvps q r

@[req "REQ-29212-4.6-267"]
theorem bberfNetLocAvps_trigger (q : NetLocRequest) (r : AccessReport) :
    "Event-Trigger" ∈ bberfNetLocAvps q r := by
  simp [bberfNetLocAvps, netLocAvps]

/-- At bearer deactivation and session termination, the same information, at termination only if
the trigger is set; later updates need a new request or a release. -/
@[req "REQ-29212-4.6-268" "REQ-29212-4.6-269"]
def bberfAtRelease (termination armed : Bool) (q : NetLocRequest) (r : AccessReport) :
    List String := netLocAtRelease termination armed q r

@[req "REQ-29212-4.6-270"]
def bberfReportUpdate (provisionedSinceLastReport released : Bool) : Bool :=
  reportUpdate provisionedSinceLastReport released

/-- A QoS rule for priority sharing. -/
structure PriorityRule where
  name : String
  qci : Nat
  arp : Arp
  sharing : Bool
  deriving DecidableEq, Repr

/-- The shared ARP of rules with the same QCI and the priority sharing indicator: the best
priority level, pre-emption capability if any has it, vulnerability only if all have it. -/
@[req "REQ-29212-4.6-272" "REQ-29212-4.6-273" "REQ-29212-4.6-274" "REQ-29212-4.6-275"]
def sharedArpOf (group : List Arp) (current : Arp) : Arp :=
  { level := group.foldl (fun m a => min m a.level) current.level
    capability := current.capability || group.any (·.capability)
    vulnerability := current.vulnerability && group.all (·.vulnerability) }

theorem sharedArpOf_capability (g : List Arp) (c a : Arp) (h : a ∈ g) (hc : a.capability = true) :
    (sharedArpOf g c).capability = true := by
  simp only [sharedArpOf, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨a, h, hc⟩

/-- Every rule sharing priority with `r` gets the shared ARP; a change of the QCI or ARP of one
of them re-derives it, and the result is provisioned. -/
@[req "REQ-29212-4.6-276" "REQ-29212-4.6-277"]
def rederiveShared (rules : List PriorityRule) (r : PriorityRule) : PriorityRule :=
  let group := (rules.filter (fun x => x.sharing && x.qci == r.qci)).map (·.arp)
  if r.sharing then { r with arp := sharedArpOf group r.arp } else r

theorem rederiveShared_off (rs : List PriorityRule) (r : PriorityRule) (h : r.sharing = false) :
    rederiveShared rs r = r := by
  simp [rederiveShared, h]

/-- The AF may suggest the pre-emption values the PCRF takes into account. -/
@[req "REQ-29212-4.6-271"]
def preemptionSuggestion (own : Arp) (suggested : Option (Bool × Bool)) : Arp :=
  match suggested with
  | some (cap, vul) => { own with capability := cap, vulnerability := vul }
  | none => own

/-- Pre-emption control after a failed resource reservation with MCPTT-Preemption: applied to the
QoS rules as derived before priority sharing. A rule without capability is refused and the AF
told; otherwise a vulnerable rule of worse priority is removed and the failed one retried. -/
@[req "REQ-29212-4.6-278" "REQ-29212-4.6-279" "REQ-29212-4.6-280" "REQ-29212-4.6-281"]
def gxxPreempt (applies : Bool) (failed : Arp) (active : List SharingRule) : Option Preemption :=
  preempt applies failed active

@[req "REQ-29212-4.6-282" "REQ-29212-4.6-283" "REQ-29212-4.6-284" "REQ-29212-4.6-286"]
theorem gxxPreempt_eq (a : Bool) (f : Arp) (l : List SharingRule) :
    gxxPreempt a f l = preempt a f l := rfl

/-- The failed provisioning is retried after the victim is removed; with no rule of worse
priority, a rule of the same priority matching the AF condition; else the AF is told. -/
@[req "REQ-29212-4.6-285" "REQ-29212-4.6-287" "REQ-29212-4.6-288" "REQ-29212-4.6-289"]
def afterPreemption : Preemption → Option String × String
  | .removeAndRetry n => (some n, "retry")
  | .notifyFailure => (none, "notify AF")

@[req "REQ-29212-4.6-290"]
theorem gxxPreempt_no_vulnerable (f : Arp) (l : List SharingRule) (hc : f.capability = true)
    (h : ∀ r ∈ l, r.arp.vulnerability = false) : gxxPreempt true f l = some .notifyFailure := by
  have : l.filter (·.arp.vulnerability) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp [h r hr]
  simp [gxxPreempt, preempt, hc, this]

/-- A QoS rule with its content version. -/
structure VersionedQosRule where
  rule : QosRule
  version : Option Nat := none
  deriving Repr

/-- With `RuleVersioning`, each modification of a versioned rule carries all of its content and a
new version. -/
@[req "REQ-29212-4.6-291" "REQ-29212-4.6-292" "REQ-29212-4.6-293" "REQ-29212-4.6-294"]
def modifyQosVersioned (installed : VersionedQosRule) (change : QosRule) : VersionedQosRule :=
  { rule := installed.rule.merge change, version := installed.version.map (· + 1) }

theorem modifyQosVersioned_version (v : VersionedQosRule) (c : QosRule) (n : Nat)
    (h : v.version = some n) : (modifyQosVersioned v c).version = some (n + 1) := by
  simp [modifyQosVersioned, h]

/-- A report of versioned rules carries the versions, possibly several of one rule enforced
together, with the final status. -/
@[req "REQ-29212-4.6-295" "REQ-29212-4.6-296" "REQ-29212-4.6-297"]
def qosVersionedReport (name : String) (versions : List Nat) (finalActive : Bool) :
    String × List Nat × Bool := versionedReport name versions finalActive

end FiveGLean.TS29212
