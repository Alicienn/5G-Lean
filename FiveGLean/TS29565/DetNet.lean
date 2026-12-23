/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.TscEvents

/-!
# TS 29.565 annexes B and C: the 3GPP extension of the DetNet YANG model

The 5GS DetNet node: requirements that the DetNet controller provides, the status that the
TSCTSF reports from the notifications of the PCF, the node identity, and the rules of the YANG
module `_3gpp-5gs-detnet-node`.

The module name starts with an underscore, as published, because a YANG identifier cannot start
with a digit.
-/

namespace FiveGLean.TS29565.DetNet

open FiveGLean.TS29565

/-! ## The extension data types (annex B.2.2) -/

/-- `_3gpp-5gs-node-requirements`: the maximum delay and loss that the 5GS has to satisfy for
the flows of a forwarding sub-layer. -/
@[req "REQ-29565-B.1.2.2-001" "REQ-29565-B.1.2.2-002" "REQ-29565-B.1.2.2-003"
  "REQ-29565-B.1.2.2-004"]
structure NodeRequirements where
  forwardingSubLayer : String
  /-- Maximum latency from 5GS node ingress to egress, in nanoseconds (`uint32`). -/
  maxLatency : Option Nat := none
  /-- Maximum packet loss ratio between ingress and egress (`uint32`). -/
  maxLoss : Option Nat := none
  deriving DecidableEq, Repr

/-- Both values are `uint32`. -/
def NodeRequirements.valid (r : NodeRequirements) : Bool :=
  r.maxLatency.all (· < 2 ^ 32) && r.maxLoss.all (· < 2 ^ 32)

/-- The values of the `_3gpp-5gs-node-configuration-status` enumeration
(table B.2.2.2.3.3-1). -/
@[req "REQ-29565-B.2.2.2.1-002" "REQ-29565-B.2.2.2.3.3-001" "REQ-29565-C.2-001"]
inductive ConfigStatus where
  | resourceAllocationSuccess
  | resourceAllocationFailure
  | portRelease
  deriving DecidableEq, Repr

/-- The `enum` string of a status. -/
@[req "REQ-29565-B.2.2.2.3.3-002"]
def ConfigStatus.name : ConfigStatus → String
  | .resourceAllocationSuccess => "_3gpp-5gs-node-resource-allocation-success"
  | .resourceAllocationFailure => "_3gpp-5gs-node-resource-allocation-failure"
  | .portRelease => "_3gpp-5gs-node-port-release"

theorem ConfigStatus.name_injective {a b : ConfigStatus} (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [ConfigStatus.name] at h

/-- `_3gpp-5gs-node-configuration-outcome`: the outcome that the 5GS adds to a configuration
request. -/
@[req "REQ-29565-B.2.2.2.1-001" "REQ-29565-B.2.2.2.2.3-001" "REQ-29565-B.2.2.2.2.3-002"
  "REQ-29565-C.2-002"]
structure ConfigOutcome where
  forwardingSubLayer : String
  status : Option ConfigStatus := none
  deriving DecidableEq, Repr

/-- `_3gpp-5gs-node-identity`: the 5GS node handling the flows of a forwarding sub-layer. -/
structure NodeIdentity where
  forwardingSubLayer : String
  nodeId : Option String := none
  deriving DecidableEq, Repr

/-- The simple data types of the module: table B.2.2.2.3.2-1 is an empty template, so there is
none to support. -/
@[req "REQ-29565-B.2.2.2.3.2-001"]
def simpleTypes : List String := []

/-! ## Behaviour of the TSCTSF (annex B.1.2) -/

/-- The QoS part of the RFC 9633 configuration of a DetNet flow: end-to-end maximum latency and
loss. -/
@[req "REQ-29565-B.1.2.1-001"]
structure FlowQos where
  maxLatency : Option Nat := none
  maxLoss : Option Nat := none
  deriving DecidableEq, Repr

/-- Deployment-specific mapping from the end-to-end values of RFC 9633 to 5GS values. -/
structure Mapping where
  latency : Option (Nat → Nat) := none
  loss : Option (Nat → Nat) := none

/-- The 5GS latency and loss requirements of a flow. The extension values apply when both sides
support the extension; otherwise a preconfigured mapping of the RFC 9633 values may apply. -/
@[req "REQ-29565-B.1.2.1-002" "REQ-29565-B.1.2.2-005" "REQ-29565-C.1-001"]
def fiveGsRequirements (both : Bool) (ext : Option NodeRequirements) (qos : FlowQos)
    (m : Mapping) : Option Nat × Option Nat :=
  let ext := if both then ext else none
  let latency := (ext.bind (·.maxLatency)).or (m.latency.bind fun f => qos.maxLatency.map f)
  let loss := (ext.bind (·.maxLoss)).or (m.loss.bind fun f => qos.maxLoss.map f)
  (latency, loss)

/-- A 5GS specific value provided by the controller takes precedence over the mapping. -/
theorem fiveGsRequirements_extension (e : NodeRequirements) (q : FlowQos) (m : Mapping)
    (v : Nat) (h : e.maxLatency = some v) :
    (fiveGsRequirements true (some e) q m).1 = some v := by
  simp [fiveGsRequirements, h]

/-- Without support of the extension, only the mapping of the RFC 9633 values applies. -/
theorem fiveGsRequirements_unsupported (e : Option NodeRequirements) (q : FlowQos)
    (m : Mapping) :
    fiveGsRequirements false e q m = fiveGsRequirements false none q m := by
  simp [fiveGsRequirements]

/-- The events of the configured flows that the 5GS reports. -/
@[req "REQ-29565-B.1.2.3-001" "REQ-29565-B.1.2.3-002" "REQ-29565-B.1.2.3-004"
  "REQ-29565-B.1.2.3-006"]
inductive FlowEvent where
  | deactivated
  | allocationFailed
  | allocationSucceeded
  | pduSessionReleased
  deriving DecidableEq, Repr

/-- The events that the TSCTSF subscribes to with the PCF for DetNet flows. -/
def pcfFlowEvents : List TscEvent :=
  [.failedResourcesAllocation, .successfulResourcesAllocation]

/-- The subscription covers the deactivation of service data flows and both outcomes of the
resource allocation. -/
@[req "REQ-29565-B.1.2.3-003" "REQ-29565-B.1.2.3-005"]
theorem pcfFlowEvents_subscribe :
    wantsDeactivation pcfFlowEvents = true ∧ wantsAllocationOutcome pcfFlowEvents = true ∧
      pcfSubscriptions pcfFlowEvents =
        ["FAILED_RESOURCES_ALLOCATION", "SUCCESSFUL_RESOURCES_ALLOCATION"] := by
  decide

/-- The failure reason told to the DetNet controller. -/
inductive Reason where
  /-- A 5GS specific status of the extension. -/
  | extension (status : ConfigStatus)
  /-- A failure reason defined by RFC 9633. -/
  | ietf (reason : String)
  deriving DecidableEq, Repr

/-- The report of an event to the DetNet controller. `both` says that controller and TSCTSF
support the extension. The deactivation has no 5GS specific value, and a successful allocation
is not a failure that RFC 9633 could express. -/
@[req "REQ-29565-B.1.2.1-003" "REQ-29565-B.1.2.3-007"]
def report (both : Bool) : FlowEvent → Option Reason
  | .deactivated => some (.ietf "resource-unavailable")
  | .allocationFailed =>
    some (if both then .extension .resourceAllocationFailure else .ietf "resource-unavailable")
  | .allocationSucceeded =>
    if both then some (.extension .resourceAllocationSuccess) else none
  | .pduSessionReleased =>
    some (if both then .extension .portRelease else .ietf "resource-unavailable")

@[req "REQ-29565-B.1.2.3-008" "REQ-29565-B.1.2.3-009"]
theorem report_allocation :
    report true .allocationFailed = some (.extension .resourceAllocationFailure) ∧
      report true .allocationSucceeded = some (.extension .resourceAllocationSuccess) :=
  ⟨rfl, rfl⟩

/-- The release of the PDU session is reported (AMB-2956505). Clause B.1.2.3 calls the value
`..-pdu-session-release`; the enumeration of the YANG module, which is what is sent, has
`_3gpp-5gs-node-port-release` for it. -/
@[req "REQ-29565-B.1.2.3-010"]
theorem report_release :
    report true .pduSessionReleased = some (.extension .portRelease) ∧
      ∀ s : ConfigStatus, s.name ≠ "_3gpp-5gs-node-pdu-session-release" := by
  refine ⟨rfl, fun s => ?_⟩
  cases s <;> decide

/-- Without the extension, no 5GS specific value is ever sent. -/
theorem report_unsupported (e : FlowEvent) (s : ConfigStatus) :
    report false e ≠ some (.extension s) := by
  cases e <;> simp [report]

/-- The node identity given to the controller is generated from the user-plane node identifier
received from the PCF (TS 29.514 clause 4.2.5.16), when both sides support the extension. -/
@[req "REQ-29565-B.1.2.1-004" "REQ-29565-B.1.2.4-001" "REQ-29565-B.1.2.4-002"]
def nodeIdentity (both : Bool) (generate : String → String) (forwardingSubLayer : String)
    (upNodeId : Option String) : Option NodeIdentity :=
  if both then upNodeId.map fun n => ⟨forwardingSubLayer, some (generate n)⟩ else none

theorem nodeIdentity_supported {b : Bool} {g : String → String} {f : String}
    {u : Option String} {i : NodeIdentity} (h : nodeIdentity b g f u = some i) :
    b = true ∧ ∃ n, u = some n ∧ i.nodeId = some (g n) := by
  unfold nodeIdentity at h
  split at h
  · rename_i hb
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hb, n, hn, rfl⟩
  · exact absurd h (by simp)

/-! ## The YANG module (annex B.2 and C.2) -/

/-- The module name, set by clause B.2.2.1 and starting with the prefix of clause B.2.1.2. -/
@[req "REQ-29565-B.2.1.2-001" "REQ-29565-B.2.2.1-001"]
def moduleName : String := "_3gpp-5gs-detnet-node"

theorem moduleName_prefix : moduleName = "_3gpp-5gs-detnet" ++ "-node" := rfl

@[req "REQ-29565-B.2.1.3.1-001" "REQ-29565-B.2.2.1-002"]
def yangVersion : String := "1.1"

/-- The namespace `urn:3gpp:node:detnet:<module-name>` (RFC 8407 section 4.9). -/
@[req "REQ-29565-B.2.1.3.2-001" "REQ-29565-B.2.1.3.2-002" "REQ-29565-B.2.2.1-003"]
def yangNamespace : String := "urn:3gpp:node:detnet:" ++ moduleName

/-- The prefix of the module. -/
@[req "REQ-29565-B.2.2.1-004"]
def yangPrefix : String := "_5gs3gppdnet"

/-- The prefix ends with "3gppdnet" and has at most 13 characters. It is longer than the 10
characters that are preferred. -/
@[req "REQ-29565-B.2.1.3.3-001" "REQ-29565-B.2.1.3.3-002"]
theorem yangPrefix_rules :
    "3gppdnet".toList <:+ yangPrefix.toList ∧ yangPrefix.length ≤ 13 ∧ 10 < yangPrefix.length := by
  refine ⟨⟨"_5gs".toList, by decide⟩, by decide, by decide⟩

@[req "REQ-29565-B.2.1.4.1-001"]
def organization : String := "3GPP CT3 Working Group"

/-- The contact statement: the web link of the CT3 working group. -/
@[req "REQ-29565-B.2.1.4.2-001" "REQ-29565-B.2.1.4.2-002"]
def contact : String :=
  "CT3 WG Web: <https://www.3gpp.org/3gpp-groups/core-network-terminals-ct/ct-wg3>"

/-- The `description` statement of the module: what it extends, the copyright notice and the
reference to the specification. -/
structure Description where
  text : String
  copyright : String
  reference : String
  deriving DecidableEq, Repr

@[req "REQ-29565-B.2.1.4.3-001"]
def moduleDescription : Description :=
  ⟨"Extension of the IETF RFC 9633 DetNet YANG module for interworking with 3GPP 5GS.",
    "(c) 2024, 3GPP Organizational Partners (ARIB, ATIS, CCSA, ETSI, TSDSI, TTA, TTC).",
    "3GPP TS 29.565"⟩

/-- A `revision` statement: the date of the CT plenary that approved the change, and the module
version. -/
structure Revision where
  year : Nat
  month : Nat
  day : Nat
  version : String
  deriving DecidableEq, Repr

/-- The description sub-statement of a revision carries the module version, which follows the
versioning of TS 29.501 clause 4.3. -/
@[req "REQ-29565-B.2.1.4.5-006" "REQ-29565-B.2.1.4.5-007"]
def Revision.description (r : Revision) : String := "version: " ++ r.version

/-- The revision statements, newest first. There is at least one; a frozen release has exactly
one, the latest. -/
@[req "REQ-29565-B.2.1.4.5-001" "REQ-29565-B.2.1.4.5-002" "REQ-29565-B.2.1.4.5-003"]
def revisionsOk (frozen : Bool) (revs : List Revision) : Bool :=
  !revs.isEmpty && (!frozen || revs.length == 1)

/-- At the freeze only the last revision statement is kept. -/
@[req "REQ-29565-B.2.1.4.5-004"]
def freeze (revs : List Revision) : List Revision := revs.take 1

theorem freeze_ok (frozen : Bool) (revs : List Revision) (h : revisionsOk false revs = true) :
    revisionsOk frozen (freeze revs) = true ∧ (freeze revs).head? = revs.head? := by
  cases revs with
  | nil => simp [revisionsOk] at h
  | cons a l => cases frozen <;> simp [freeze, revisionsOk]

/-- The revision of the frozen Release module: the date is that of the CT plenary. -/
@[req "REQ-29565-B.2.1.4.5-005"]
def publishedRevisions : List Revision := [⟨2024, 12, 10, "v1.0.0"⟩]

theorem publishedRevisions_ok : revisionsOk true publishedRevisions = true := by decide

/-! ### The code component rules (clause B.2.1.2) -/

/-- The kinds of YANG data node used for new components. -/
@[req "REQ-29565-B.2.1.2-006"]
inductive NodeKind where
  | leaf
  | leafList
  | container
  | list
  deriving DecidableEq, Repr

/-- The data nodes of the module: three containers and their leaves. -/
def dataNodes : List (String × NodeKind) :=
  [("_3gpp-5gs-node-requirements", .container), ("forwarding-sub-layer", .leaf),
   ("_3gpp-5gs-node-max-latency", .leaf), ("_3gpp-5gs-node-max-loss", .leaf),
   ("_3gpp-5gs-node-configuration-outcome", .container),
   ("_3gpp-5gs-node-configuration-status", .leaf),
   ("_3gpp-5gs-node-identity", .container), ("_3gpp-5gs-node-id", .leaf)]

/-- A line of the module: no tab, no no-break space, no other white space than the normal
space, and no trailing space. -/
@[req "REQ-29565-B.2.1.2-009" "REQ-29565-B.2.1.2-010" "REQ-29565-B.2.1.2-011"
  "REQ-29565-B.2.1.2-012"]
def lineOk (l : String) : Bool :=
  l.toList.all (fun c => c != '\t' && c != '\u00a0' && (!c.isWhitespace || c == ' ')) &&
    l.toList.getLast? != some ' '

theorem lineOk_no_tab (l : String) (h : lineOk l = true) : '\t' ∉ l.toList := by
  intro hm
  simp only [lineOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 _ hm
  simp at this

/-- A code component: the body between `<CODE BEGINS> file "..."` and `<CODE ENDS>`. Comments
follow the YANG 1.1 syntax. -/
@[req "REQ-29565-B.2.1.2-003" "REQ-29565-B.2.1.2-004" "REQ-29565-B.2.1.2-005"
  "REQ-29565-B.2.1.2-008"]
def render (file : String) (body : List String) : List String :=
  ("<CODE BEGINS> file \"" ++ file ++ "\"") :: body ++ ["<CODE ENDS>"]

/-- The file name of the module (RFC 6020 section 5.2). -/
def fileName : String := moduleName ++ ".yang"

theorem render_delimited (f : String) (b : List String) :
    (render f b).head? = some ("<CODE BEGINS> file \"" ++ f ++ "\"") ∧
      (render f b).getLast? = some "<CODE ENDS>" := by
  simp [render, List.getLast?_cons, List.getLast?_append]

/-- The layout of the module is that of the linkage and definition statements: linkage first,
then meta information, revision history and definitions, in the "PL" style. -/
@[req "REQ-29565-B.2.1.1-001" "REQ-29565-B.2.1.2-002" "REQ-29565-B.2.1.2-007"]
def layout : List String :=
  ["yang-version", "namespace", "prefix", "import", "organization", "contact", "description",
   "reference", "revision", "typedef", "container"]

theorem layout_nodup : layout.Nodup := by decide

/-! ## Provision of the node information (annex B.1.2.3 and B.1.2.4) -/

/-- The outcome container told to the controller for an event, when both sides support the
extension. -/
def outcomeOf (both : Bool) (forwardingSubLayer : String) (e : FlowEvent) :
    Option ConfigOutcome :=
  match report both e with
  | some (.extension s) => some ⟨forwardingSubLayer, some s⟩
  | _ => none

theorem outcomeOf_supported {b : Bool} {f : String} {e : FlowEvent} {o : ConfigOutcome}
    (h : outcomeOf b f e = some o) : b = true := by
  cases b with
  | true => rfl
  | false => cases e <;> simp [outcomeOf, report] at h

end FiveGLean.TS29565.DetNet
