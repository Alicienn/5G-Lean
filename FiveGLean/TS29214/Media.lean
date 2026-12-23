/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Features
import FiveGLean.TS29214.Results
import FiveGLean.TS29214.Values

/-!
# TS 29.214 clauses 4.4.3, 4.4.9, 4.4.10 and 5.3: service information

The service information which the AF provides: media components, media sub-components, IP
flow filters, codec data, gates, content versions and the two encodings of bandwidth.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-! ## Flow-Description (clause 5.3.8) -/

/-- An address of an IPFilterRule. -/
inductive AddressSpec where
  | any
  | assigned
  | literal (text : String)
  deriving DecidableEq, Repr

/-- A port or port range of an IPFilterRule. -/
inductive PortRange where
  | single (p : Nat)
  | range (low high : Nat)
  deriving DecidableEq, Repr

/-- A general IPFilterRule of RFC 6733, before the Rx restrictions. -/
structure FilterRule where
  permit : Bool
  protocol : Option Nat
  sourceInverted : Bool := false
  source : AddressSpec
  sourcePorts : List PortRange := []
  destinationInverted : Bool := false
  destination : AddressSpec
  destinationPorts : List PortRange := []
  options : List String := []
  deriving DecidableEq, Repr

def PortRange.isSingle : PortRange → Bool
  | .single _ => true
  | .range _ _ => false

/-- A port list is a single port or nothing: no lists and no ranges. -/
@[req "REQ-29214-5.3.8-003"]
def portsAllowed (ports : List PortRange) : Bool :=
  ports.length ≤ 1 && ports.all PortRange.isSingle

/-- The restrictions of clause 5.3.8 on the IPFilterRule of Rx. -/
@[req "REQ-29214-5.3.8-001" "REQ-29214-5.3.8-004" "REQ-29214-5.3.8-005"
  "REQ-29214-5.3.8-006"]
def FilterRule.admissible (r : FilterRule) : Bool :=
  r.permit && r.options.isEmpty && !r.sourceInverted && !r.destinationInverted &&
    r.source != .assigned && r.destination != .assigned &&
    portsAllowed r.sourcePorts && portsAllowed r.destinationPorts

/-- The keyword `assigned` is never admissible. -/
@[req "REQ-29214-5.3.8-007"]
theorem assigned_rejected (r : FilterRule) (h : r.source = .assigned ∨ r.destination = .assigned) :
    r.admissible = false := by
  unfold FilterRule.admissible
  rcases h with h | h <;> simp [h]

/-- The source port may be omitted, meaning any source port. -/
@[req "REQ-29214-5.3.8-002"]
def FilterRule.sourcePortMatches (r : FilterRule) (p : Nat) : Bool :=
  match r.sourcePorts with
  | [] => true
  | l => l.contains (.single p)

theorem sourcePort_omitted (r : FilterRule) (h : r.sourcePorts = []) (p : Nat) :
    r.sourcePortMatches p = true := by
  simp [FilterRule.sourcePortMatches, h]

/-- The server answers a violated restriction with `FILTER_RESTRICTIONS`. -/
@[req "REQ-29214-5.3.8-008"]
def checkFilters (rules : List FilterRule) : Result :=
  if rules.all FilterRule.admissible then .success else .error .filterRestrictions

theorem checkFilters_success (rs : List FilterRule) :
    checkFilters rs = .success ↔ ∀ r ∈ rs, r.admissible = true := by
  unfold checkFilters
  split
  · rename_i h
    simpa using h
  · rename_i h
    constructor
    · intro h'
      cases h'
    · intro hr
      exact absurd (List.all_eq_true.2 hr) h

/-- One Flow-Description describes one flow: a source and a destination, at most one port
each. -/
@[req "REQ-29214-5.3.8-009"]
theorem admissible_single_flow (r : FilterRule) (h : r.admissible = true) :
    r.sourcePorts.length ≤ 1 ∧ r.destinationPorts.length ≤ 1 := by
  simp only [FilterRule.admissible, portsAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2.1, h.2.1⟩

/-! ## Codec-Data (clause 5.3.7) -/

/-- Whether the SDP was received from the UE (uplink) or from the network (downlink). -/
inductive SdpOrigin where
  | uplink | downlink
  deriving DecidableEq, Repr

inductive SdpKind where
  | offer | answer | description
  deriving DecidableEq, Repr

/-- The words of the first and second lines. -/
@[req "REQ-29214-5.3.7-003" "REQ-29214-5.3.7-004" "REQ-29214-5.3.7-005"]
def SdpOrigin.word : SdpOrigin → String
  | .uplink => "uplink"
  | .downlink => "downlink"

@[req "REQ-29214-5.3.7-006" "REQ-29214-5.3.7-011" "REQ-29214-5.3.7-012"
  "REQ-29214-5.3.7-013"]
def SdpKind.word : SdpKind → String
  | .offer => "offer"
  | .answer => "answer"
  | .description => "description"

/-- The SDP origin of the direction in which it travelled: from the UE to the network is
uplink. -/
def sdpOrigin (fromUe : Bool) : SdpOrigin := if fromUe then .uplink else .downlink

/-- The kind of the SDP: an RTSP `DESCRIBE` reply is a description; otherwise the role in
the offer and answer exchange. -/
@[req "REQ-29214-5.3.7-007"]
def sdpKind (describeReply offerAnswer isOffer : Bool) : SdpKind :=
  if describeReply || !offerAnswer then .description
  else if isOffer then .offer else .answer

structure CodecData where
  origin : SdpOrigin
  kind : SdpKind
  /-- SDP lines, the first being the `m=` line. -/
  sdp : List String
  deriving DecidableEq, Repr

/-- The SDP lines of the value: an `m=` line, then `a=` and `b=` lines related to it. -/
@[req "REQ-29214-5.3.7-008" "REQ-29214-5.3.7-009" "REQ-29214-5.3.7-010"]
def sdpLinesValid : List String → Bool
  | [] => false
  | first :: rest =>
    first.startsWith "m=" && rest.all (fun l => l.startsWith "a=" || l.startsWith "b=")

/-- Attribute lines whose content other AVPs carry; they may be left out. -/
@[req "REQ-29214-5.3.7-014"]
def redundantLine (l : String) : Bool :=
  ["a=sendrecv", "a=recvonly", "a=sendonly", "a=inactive"].contains l ||
    ["a=bw-info", "b=AS", "b=RS", "b=RR"].any (fun p => l.startsWith p)

/-- Lines of the AVP value: origin word, kind word, then the SDP lines. -/
@[req "REQ-29214-5.3.7-001" "REQ-29214-5.3.7-002"]
def CodecData.lines (c : CodecData) : List String := c.origin.word :: c.kind.word :: c.sdp

def parseOrigin (w : String) : Option SdpOrigin :=
  if w = "uplink" then some .uplink else if w = "downlink" then some .downlink else none

def parseKind (w : String) : Option SdpKind :=
  if w = "offer" then some .offer else if w = "answer" then some .answer
  else if w = "description" then some .description else none

def CodecData.parse : List String → Option CodecData
  | o :: k :: sdp =>
    match parseOrigin o, parseKind k with
    | some o, some k => if sdpLinesValid sdp then some ⟨o, k, sdp⟩ else none
    | _, _ => none
  | _ => none

theorem CodecData.parse_lines (c : CodecData) (h : sdpLinesValid c.sdp = true) :
    CodecData.parse c.lines = some c := by
  rcases c with ⟨o, k, sdp⟩
  cases o <;> cases k <;>
    simp [CodecData.lines, CodecData.parse, parseOrigin, parseKind, SdpOrigin.word,
      SdpKind.word, h]

/-- Zero, one or two `Codec-Data` AVPs; two form an offer and its answer; a session
description without offer and answer has at most one. -/
@[req "REQ-29214-5.3.16-010" "REQ-29214-5.3.16-014" "REQ-29214-5.3.16-016"]
def codecDataValid (offerAnswer : Bool) (l : List CodecData) : Bool :=
  if offerAnswer then
    match l with
    | [] | [_] => true
    | [a, b] => (a.kind == .offer && b.kind == .answer) ||
        (a.kind == .answer && b.kind == .offer)
    | _ => false
  else l.length ≤ 1

theorem codecDataValid_length (oa : Bool) (l : List CodecData) (h : codecDataValid oa l = true) :
    l.length ≤ 2 := by
  unfold codecDataValid at h
  split at h
  · split at h <;> simp_all
  · simp at h; omega

/-- The AF provisions the information of both the SDP answer and the offer: a component whose
only codec data is an offer waits for the answer. -/
@[req "REQ-29214-5.3.16-013" "REQ-29214-5.3.16-015"]
def awaitsAnswer (l : List CodecData) : Bool :=
  match l with
  | [a] => a.kind == .offer
  | _ => false

/-- A value given in another AVP of this message, or of a previous one, wins over the codec
data; the codec data only fills what nothing else gives. -/
@[req "REQ-29214-5.3.16-011" "REQ-29214-5.3.16-012"]
def resolve {α : Type} (current previous fromCodec : Option α) : Option α :=
  current <|> previous <|> fromCodec

theorem resolve_current {α : Type} (v : α) (p c : Option α) : resolve (some v) p c = some v := by
  rfl

theorem resolve_previous {α : Type} (v : α) (c : Option α) : resolve none (some v) c = some v :=
  rfl

/-! ## Media sub-components and media components -/

/-- The bandwidth attributes of one direction, in bit/s. -/
structure Rates where
  maxRequested : Option Nat := none
  maxSupported : Option Nat := none
  minDesired : Option Nat := none
  minRequested : Option Nat := none
  deriving DecidableEq, Repr

structure SubComponent where
  /-- `Flow-Number`, the ordinal number of the IP flow. -/
  flowNumber : Nat
  descriptions : List FilterRule := []
  flowStatus : Option FlowStatus := none
  usage : Option FlowUsage := none
  maxUl : Option Nat := none
  maxDl : Option Nat := none
  signallingProtocol : Option SignallingProtocol := none
  tosTrafficClass : Option Nat := none
  deriving DecidableEq, Repr

structure MediaComponent where
  /-- `Media-Component-Number`; 0 for AF signalling. -/
  number : Nat
  mediaType : Option MediaType := none
  flowStatus : Option FlowStatus := none
  uplink : Rates := {}
  downlink : Rates := {}
  reservationPriority : Option Nat := none
  subs : List SubComponent := []
  codecData : List CodecData := []
  sharingKeyUl : Option Nat := none
  sharingKeyDl : Option Nat := none
  contentVersion : Option Nat := none
  prioritySharing : Option PrioritySharing := none
  preemptionCapability : Option Bool := none
  preemptionVulnerability : Option Bool := none
  afAppId : Option String := none
  maxLatencyMs : Option Nat := none
  maxLossTenthPercent : Option Nat := none
  flusIdentifier : Option String := none
  deriving DecidableEq, Repr

/-- At most two Flow-Description AVPs: one uplink and one downlink. -/
def SubComponent.wellFormed (s : SubComponent) : Bool :=
  s.descriptions.length ≤ 2 &&
    (s.signallingProtocol.isNone || s.usage == some .afSignalling)

/-- `AF-Signalling-Protocol` is only allowed with `AF_SIGNALLING`. -/
@[req "REQ-29214-5.3.18-002"]
theorem protocol_needs_signalling (s : SubComponent) (h : s.wellFormed = true)
    (p : SignallingProtocol) (hp : s.signallingProtocol = some p) :
    s.usage = some .afSignalling := by
  simp only [SubComponent.wellFormed, hp, Option.isNone_some, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at h
  exact h.2

/-- The `ToS-Traffic-Class` AVP asks for a packet filter on the DSCP or traffic class of the
flow. -/
@[req "REQ-29214-5.3.18-001"]
def tosFilter (s : SubComponent) (tos : Nat) : Bool :=
  match s.tosTrafficClass with
  | some t => t == tos
  | none => true

/-- An update of a sub-component: omitted AVPs keep their previous value, given
Flow-Descriptions replace all previous ones. -/
def SubComponent.update (old new : SubComponent) : SubComponent :=
  { flowNumber := old.flowNumber
    descriptions := if new.descriptions.isEmpty then old.descriptions else new.descriptions
    flowStatus := new.flowStatus <|> old.flowStatus
    usage := new.usage <|> old.usage
    maxUl := new.maxUl <|> old.maxUl
    maxDl := new.maxDl <|> old.maxDl
    signallingProtocol := new.signallingProtocol <|> old.signallingProtocol
    tosTrafficClass := new.tosTrafficClass <|> old.tosTrafficClass }

theorem SubComponent.update_empty (s : SubComponent) :
    s.update { flowNumber := s.flowNumber } = s := by
  cases s; rfl

theorem SubComponent.update_replaces (o n : SubComponent) (h : n.descriptions ≠ []) :
    (o.update n).descriptions = n.descriptions := by
  simp [SubComponent.update, h]

/-- The status of a flow: the sub-component value wins over the component value. -/
def effectiveStatus (c : MediaComponent) (s : SubComponent) : FlowStatus :=
  (s.flowStatus <|> c.flowStatus).getD .enabled

theorem effectiveStatus_sub (c : MediaComponent) (s : SubComponent) (v : FlowStatus)
    (h : s.flowStatus = some v) : effectiveStatus c s = v := by
  simp [effectiveStatus, h]

/-- The media component to which the information applies to: `REMOVED` permanently disables
its flows, and the server may delete the filters and state. -/
@[req "REQ-29214-5.3.16-008" "REQ-29214-5.3.18-003" "REQ-29214-5.3.11-006"]
def purge (c : MediaComponent) : MediaComponent :=
  if c.flowStatus = some .removed then { c with subs := [], codecData := [] }
  else { c with subs := c.subs.filter (fun s => s.flowStatus != some .removed) }

theorem purge_no_removed (c : MediaComponent) (s : SubComponent) (h : s ∈ (purge c).subs) :
    s.flowStatus ≠ some .removed := by
  unfold purge at h
  split at h
  · cases h
  · simp only [List.mem_filter, bne_iff_ne] at h
    exact h.2

/-- A description of an IP flow appears in one media component only. -/
def flowKeys (c : MediaComponent) : List FilterRule := c.subs.flatMap (·.descriptions)

/-- Within one message no IP flow is described by two media components. -/
@[req "REQ-29214-5.3.16-003"]
def singleDescription (cs : List MediaComponent) : Bool :=
  decide (cs.flatMap flowKeys).Nodup

theorem singleDescription_two (c d : MediaComponent) (f : FilterRule) (hc : f ∈ flowKeys c)
    (hd : f ∈ flowKeys d) : singleDescription [c, d] = false := by
  simp only [singleDescription, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    decide_eq_false_iff_not]
  intro h
  rw [List.nodup_append] at h
  exact h.2.2 f hc f hd rfl

/-- Service information describes the media exchanged between the AF and the client. -/
@[req "REQ-29214-5.3.16-001" "REQ-29214-5.3.16-002"]
def classifiers (c : MediaComponent) : List (Nat × FilterRule) :=
  c.subs.flatMap (fun s => s.descriptions.map (fun d => (s.flowNumber, d)))

theorem classifiers_length (c : MediaComponent) :
    (classifiers c).length = (flowKeys c).length := by
  unfold classifiers flowKeys
  induction c.subs with
  | nil => rfl
  | cons s t ih => simp [ih]

/-- The priority of the IP flows of a component: `DEFAULT` (0) when not specified. -/
def flowPriority (c : MediaComponent) : Nat := c.reservationPriority.getD 0

theorem flowPriority_default (c : MediaComponent) (h : c.reservationPriority = none) :
    flowPriority c = 0 := by
  simp [flowPriority, h]

/-- Priority based admission: under congestion only the components at or above the threshold
are admitted. -/
@[req "REQ-29214-5.3.16-009"]
def priorityAdmission (congested : Bool) (threshold : Nat) (components : List MediaComponent) :
    List MediaComponent :=
  components.filter (fun c => !congested || threshold ≤ flowPriority c)

theorem priorityAdmission_higher (b : Bool) (t : Nat) (l : List MediaComponent)
    (c d : MediaComponent) (hc : c ∈ priorityAdmission b t l) (hd : d ∈ l)
    (h : flowPriority c ≤ flowPriority d) : d ∈ priorityAdmission b t l := by
  simp only [priorityAdmission, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
  exact ⟨hd, hc.2.imp_right (fun ht => Nat.le_trans ht h)⟩

/-- The `QoSHint` and `FLUS` attributes are only used with their features. -/
@[req "REQ-29214-5.3.16-004" "REQ-29214-5.3.16-005" "REQ-29214-5.3.16-006"]
def hintsUsable (features : FeatureSet) (c : MediaComponent) : Bool :=
  (c.maxLatencyMs.isNone && c.maxLossTenthPercent.isNone ||
      features.contains "QoSHint" || features.contains "FLUS") &&
    (c.flusIdentifier.isNone || features.contains "FLUS")

theorem hintsUsable_empty (c : MediaComponent) (h : c.maxLatencyMs = none)
    (h' : c.maxLossTenthPercent = none) (hf : c.flusIdentifier = none) (f : FeatureSet) :
    hintsUsable f c = true := by
  simp [hintsUsable, h, h', hf]

/-- Components with the same sharing key in a direction may share resources in it. -/
@[req "REQ-29214-5.3.16-017"]
def mayShare (a b : MediaComponent) (d : Direction) : Bool :=
  match d with
  | .uplink => a.sharingKeyUl.isSome && a.sharingKeyUl == b.sharingKeyUl
  | .downlink => a.sharingKeyDl.isSome && a.sharingKeyDl == b.sharingKeyDl

theorem mayShare_comm (a b : MediaComponent) (d : Direction) : mayShare a b d = mayShare b a d := by
  cases d <;>
  · simp only [mayShare]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2 ▸ h1, h2.symm⟩

/-- The attributes of a component which the PCRF considers for the ARP. -/
@[req "REQ-29214-5.3.16-018" "REQ-29214-5.3.16-019" "REQ-29214-5.3.16-020"]
def arpInputs (c : MediaComponent) : Option Nat × PrioritySharing × Option Bool × Option Bool :=
  (c.contentVersion, prioritySharing c.prioritySharing, c.preemptionCapability,
    c.preemptionVulnerability)

/-! ## Acceptable service information -/

/-- The entry of `Acceptable-Service-Info`: only the component number and the maximum
bandwidths. -/
@[req "REQ-29214-5.3.16-021" "REQ-29214-5.3.16-022"]
def acceptableEntry (number : Nat) (maxUl maxDl : Option Nat) : MediaComponent :=
  { number, uplink := { maxRequested := maxUl }, downlink := { maxRequested := maxDl } }

theorem acceptableEntry_minimal (n : Nat) (u d : Option Nat) :
    (acceptableEntry n u d).subs = [] ∧ (acceptableEntry n u d).flowStatus = none ∧
      (acceptableEntry n u d).number = n := ⟨rfl, rfl, rfl⟩

/-! ## Gates (clause 4.4.3) -/

/-- The gate of a direction of a sub-component: RTCP flows are open in both directions unless
they are removed, whatever the flow status says. -/
@[req "REQ-29214-4.4.3-001" "REQ-29214-4.4.3-002" "REQ-29214-4.4.3-003"]
def gateOpen (c : MediaComponent) (s : SubComponent) (d : Direction) : Bool :=
  if s.usage = some .rtcp && effectiveStatus c s != .removed then true
  else (effectiveStatus c s).open d

theorem gateOpen_rtcp (c : MediaComponent) (s : SubComponent) (d : Direction)
    (hu : s.usage = some .rtcp) (hr : effectiveStatus c s ≠ .removed) :
    gateOpen c s d = true := by
  simp [gateOpen, hu, hr]

theorem gateOpen_removed (c : MediaComponent) (s : SubComponent) (d : Direction)
    (hr : effectiveStatus c s = .removed) : gateOpen c s d = false := by
  cases d <;> simp [gateOpen, hr, FlowStatus.open]

/-- The answer to a gate instruction: the success code and one AVP for each access network
charging identifier which the PCRF knows at this moment. -/
@[req "REQ-29214-4.4.3-004"]
def gateAnswer (available : List String) : List (String × String) :=
  ("Result-Code", "2001") :: available.map ("Access-Network-Charging-Identifier", ·)

theorem gateAnswer_all (l : List String) (i : String) (h : i ∈ l) :
    ("Access-Network-Charging-Identifier", i) ∈ gateAnswer l :=
  List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, h, rfl⟩)

/-! ## Media component versioning (clause 4.4.9) -/

/-- The content versions which the AF has used for each media component. -/
structure VersionState where
  /-- Component number to latest content version. -/
  latest : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- A version used for a new content of a component must exceed all used before for it. -/
def VersionState.current (s : VersionState) (component : Nat) : Option Nat :=
  (s.latest.find? (·.1 == component)).map (·.2)

/-- The AF, when required by policy and the feature is supported, assigns a fresh version at
each modification of a component which has one. -/
@[req "REQ-29214-4.4.9-001" "REQ-29214-4.4.9-002" "REQ-29214-4.4.9-003"]
def VersionState.assign (s : VersionState) (supported : Bool) (component : Nat) :
    VersionState × Option Nat :=
  if supported then
    let v := (s.current component).map (· + 1) |>.getD 1
    ({ latest := (component, v) :: s.latest }, some v)
  else (s, none)

/-- A new version is strictly larger than the previous one of the same component, hence unique
for the lifetime of the component. -/
@[req "REQ-29214-4.4.9-005" "REQ-29214-5.3.49-001"]
theorem version_fresh (s : VersionState) (c v : Nat) (h : (s.assign true c).2 = some v) :
    ∀ w, s.current c = some w → w < v := by
  intro w hw
  simp [VersionState.assign, hw] at h
  omega

theorem version_current (s : VersionState) (c : Nat) :
    (s.assign true c).1.current c = (s.assign true c).2 := by
  simp [VersionState.assign, VersionState.current]

/-- With a new content version the component carries all of its content, not a delta. -/
@[req "REQ-29214-4.4.9-004"]
def fullContent (component : MediaComponent) (previous : Option MediaComponent) :
    MediaComponent :=
  match component.contentVersion, previous with
  | some _, some p =>
    { component with
      mediaType := component.mediaType <|> p.mediaType
      flowStatus := component.flowStatus <|> p.flowStatus
      subs := if component.subs.isEmpty then p.subs else component.subs }
  | _, _ => component

/-- The `Flows` AVP of a resource report: component, flow numbers, content versions and
status. -/
structure Flows where
  component : Nat
  flowNumbers : List Nat := []
  contentVersions : List Nat := []
  status : Option ComponentStatus := none
  finalUnitAction : Option Nat := none
  deriving DecidableEq, Repr

/-- Without flow numbers the `Flows` AVP refers to all flows of the component. -/
def Flows.covers (f : Flows) (component flow : Nat) : Bool :=
  f.component == component && (f.flowNumbers.isEmpty || f.flowNumbers.contains flow)

theorem Flows.covers_all (c n : Nat) : Flows.covers { component := c } c n = true := by
  simp [Flows.covers]

/-- The report of a resource outcome: the status of each content version of a component, all
versions when the PCEF reported several. The status is included when the rules of a
modification failed. -/
@[req "REQ-29214-4.4.9-006" "REQ-29214-4.4.9-007" "REQ-29214-5.3.10-001"
  "REQ-29214-5.3.10-002"]
def resourceFlows (provisionedWithVersion : Bool) (component : Nat) (flows : List Nat)
    (versions : List Nat) (modificationFailed active : Bool) : Flows :=
  { component
    flowNumbers := flows
    contentVersions := if provisionedWithVersion then versions else []
    status := if modificationFailed || provisionedWithVersion then
      some (componentStatus active) else none }

theorem resourceFlows_versions (c : Nat) (f v : List Nat) (m a : Bool) :
    (resourceFlows true c f v m a).contentVersions = v := rfl

/-! ## Extended bandwidth (clause 4.4.10) -/

/-- The largest value of a bandwidth AVP in bit/s. -/
def maxBps : Nat := 2 ^ 32 - 1

/-- The kinds of bandwidth which have an extended form. -/
inductive BandwidthKind where
  | maxRequested | maxSupported | minDesired | minRequested
  deriving DecidableEq, Repr

/-- The feature which allows the extended form of a kind. -/
def BandwidthKind.feature : BandwidthKind → String
  | .maxRequested => "Extended-Max-Requested-BW-NR"
  | .minRequested => "Extended-Min-Requested-BW-NR"
  | .maxSupported | .minDesired => "Extended-BW-E2EQOSMTSI-NR"

/-- The name of the AVP carrying a kind in a direction, in bit/s or (extended) kbit/s. -/
def BandwidthKind.avpName (k : BandwidthKind) (d : Direction) (extended : Bool) : String :=
  let dir := match d with | .uplink => "UL" | .downlink => "DL"
  let stem := match k, extended with
    | .maxRequested, false => "Max-Requested-Bandwidth-"
    | .maxSupported, false => "Max-Supported-Bandwidth-"
    | .minDesired, false => "Min-Desired-Bandwidth-"
    | .minRequested, false => "Min-Requested-Bandwidth-"
    | .maxRequested, true => "Extended-Max-Requested-BW-"
    | .maxSupported, true => "Extended-Max-Supported-BW-"
    | .minDesired, true => "Extended-Min-Desired-BW-"
    | .minRequested, true => "Extended-Min-Requested-BW-"
  stem ++ dir

/-- Every name which `avpName` produces is an AVP of the table. -/
theorem avpName_in_table :
    ∀ k ∈ [BandwidthKind.maxRequested, .maxSupported, .minDesired, .minRequested],
      ∀ d ∈ [Direction.uplink, .downlink], ∀ e ∈ [false, true],
        k.avpName d e ∈ rxAvps.map (·.name) := by
  decide +kernel

/-- What the AF sends for one bandwidth value in bit/s: the bit/s AVP, capped at `2^32-1`,
and the extended kbit/s AVP only for higher values when the feature is supported. -/
structure BandwidthAvps where
  bps : Nat
  kbps : Option Nat
  deriving DecidableEq, Repr

-- see AMB-2921405
@[req "REQ-29214-4.4.10-001" "REQ-29214-4.4.10-006" "REQ-29214-4.4.10-007"]
def encodeBandwidth (extendedSupported : Bool) (value : Nat) : BandwidthAvps :=
  if value ≤ maxBps then ⟨value, none⟩
  else ⟨maxBps, if extendedSupported then some ((value + 999) / 1000) else none⟩

/-- The receiver uses the extended value when present. -/
def decodeBandwidth (a : BandwidthAvps) : Nat :=
  match a.kbps with
  | some k => k * 1000
  | none => a.bps

/-- The bit/s AVP never exceeds `2^32-1`. -/
theorem encodeBandwidth_bps (e : Bool) (v : Nat) : (encodeBandwidth e v).bps ≤ maxBps := by
  unfold encodeBandwidth
  split
  · assumption
  · exact Nat.le_refl _

theorem decode_encode_small (e : Bool) (v : Nat) (h : v ≤ maxBps) :
    decodeBandwidth (encodeBandwidth e v) = v := by
  simp [encodeBandwidth, h, decodeBandwidth]

/-- With the feature the receiver never gets less than requested, and at most 999 bit/s
more, the kbit/s value being rounded up. -/
theorem decode_encode_extended (v : Nat) (h : maxBps < v) :
    v ≤ decodeBandwidth (encodeBandwidth true v) ∧
      decodeBandwidth (encodeBandwidth true v) < v + 1000 := by
  have hn : ¬ v ≤ maxBps := by omega
  simp only [encodeBandwidth, ite_eq_right hn, decodeBandwidth, ite_true]
  omega

/-- The AVPs which carry one value: the plain ones below `2^32`, the extended ones in kbit/s
above, when the feature of the kind is supported. -/
@[req "REQ-29214-4.4.10-002" "REQ-29214-4.4.10-003" "REQ-29214-4.4.10-004"
  "REQ-29214-4.4.10-005"]
def bandwidthAvpNames (features : FeatureSet) (k : BandwidthKind) (d : Direction)
    (value : Nat) : List String :=
  if value ≤ maxBps || !features.contains k.feature then [k.avpName d false]
  else [k.avpName d false, k.avpName d true]

/-- Above `2^32-1` the extended AVP of the kind is used when its feature is supported: the
Max-Requested and Min-Requested cases. -/
@[req "REQ-29214-5.3.14-001" "REQ-29214-5.3.15-001" "REQ-29214-5.3.32-001"
  "REQ-29214-5.3.33-001"]
theorem extended_used (features : FeatureSet) (k : BandwidthKind) (d : Direction) (v : Nat)
    (hv : maxBps < v) (hf : k.feature ∈ features) :
    k.avpName d true ∈ bandwidthAvpNames features k d v := by
  have hn : ¬ v ≤ maxBps := by omega
  simp [bandwidthAvpNames, hn, hf]

/-- The same for the Max-Supported and Min-Desired bandwidths. -/
@[req "REQ-29214-5.3.41-001" "REQ-29214-5.3.42-001" "REQ-29214-5.3.43-001"
  "REQ-29214-5.3.44-001"]
theorem extended_used_qos (features : FeatureSet) (d : Direction) (v : Nat) (hv : maxBps < v)
    (hf : "Extended-BW-E2EQOSMTSI-NR" ∈ features) :
    BandwidthKind.avpName .maxSupported d true ∈
        bandwidthAvpNames features .maxSupported d v ∧
      BandwidthKind.avpName .minDesired d true ∈ bandwidthAvpNames features .minDesired d v :=
  ⟨extended_used _ _ _ _ hv hf, extended_used _ _ _ _ hv hf⟩

/-- Higher bandwidth values are represented by the extended AVPs of the media component. -/
@[req "REQ-29214-5.3.16-007"]
theorem extended_only_above (features : FeatureSet) (k : BandwidthKind) (d : Direction) (v : Nat)
    (h : v ≤ maxBps) : bandwidthAvpNames features k d v = [k.avpName d false] := by
  simp [bandwidthAvpNames, h]

/-! ## Sharing keys (clauses 5.3.37 and 5.3.38) -/

/-- The sharing key of component `i`: one value common to the components which share across
AF sessions, a different one for each component which does not. -/
@[req "REQ-29214-5.3.37-002" "REQ-29214-5.3.37-003" "REQ-29214-5.3.37-004"]
def sharingKeyDl (common : Nat) (share : Bool) (component : Nat) : Nat :=
  if share then common else common + 1 + component

@[req "REQ-29214-5.3.38-002" "REQ-29214-5.3.38-003" "REQ-29214-5.3.38-004"]
def sharingKeyUl (common : Nat) (share : Bool) (component : Nat) : Nat :=
  sharingKeyDl common share component

theorem sharingKey_shared (k i j : Nat) : sharingKeyDl k true i = sharingKeyDl k true j := rfl

theorem sharingKey_distinct (k i j : Nat) (h : i ≠ j) :
    sharingKeyDl k false i ≠ sharingKeyDl k false j := by
  simp [sharingKeyDl, h]

/-- The keys are `Unsigned32` AVPs with the codes of the table. -/
@[req "REQ-29214-5.3.37-001" "REQ-29214-5.3.38-001"]
theorem sharingKey_avps :
    (avpByCode 539).map (·.name) = some "Sharing-Key-DL" ∧
      (avpByCode 540).map (·.name) = some "Sharing-Key-UL" ∧
      (avpByCode 539).map (·.ty) = some .unsigned32 := by
  decide +kernel

/-! ## Other AVPs of the service information -/

/-- `MCPTT-Identifier`: one of the MCPTT namespace values, followed, possibly, by the name of
the service provider. -/
@[req "REQ-29214-5.3.45-001"]
def mcpttIdentifier (nameSpace : String) (provider : Option String) : String :=
  match provider with
  | none => nameSpace
  | some p => nameSpace ++ " " ++ p

/-- `Service-URN` omits the `urn:service:` prefix and keeps all that follows, including
sub-services. -/
@[req "REQ-29214-5.3.23-001" "REQ-29214-5.3.23-002"]
def serviceUrn (urn : String) : Option String :=
  if urn.startsWith "urn:service:" then some (urn.drop 12).toString else none

/-- `FLUS-Identifier`: the text after `a=label:` when it starts with `flus`. -/
@[req "REQ-29214-5.3.63-001"]
def flusIdentifierOf (line : String) : Option String :=
  if line.startsWith "a=label:flus" then some (line.drop 8).toString else none

/-! ## Identifiers and what the receiver does with them (clauses 5.3.2 to 5.3.62) -/

/-- The charging address is not passed on over an inter-operator interface. -/
@[req "REQ-29214-5.3.2-001"]
def forwardedAvps (interOperator : Bool) (avps : List String) : List String :=
  if interOperator then avps.filter (· != "Access-Network-Charging-Address") else avps

theorem forwardedAvps_no_address (l : List String) :
    "Access-Network-Charging-Address" ∉ forwardedAvps true l := by
  simp [forwardedAvps]

/-- Charging correlation: the identifier from the bearer layer (`Access-Network-Charging-
Identifier`) or from the session layer (`AF-Charging-Identifier`) joins the two records. -/
@[req "REQ-29214-5.3.3-001" "REQ-29214-5.3.6-001"]
def correlate (session bearer : List (String × String)) : List (String × String × String) :=
  session.filterMap (fun s => (bearer.lookup s.1).map (fun b => (s.1, s.2, b)))

theorem correlate_keyed (s b : List (String × String)) (x : String × String × String)
    (h : x ∈ correlate s b) : (x.1, x.2.1) ∈ s ∧ b.lookup x.1 = some x.2.2 := by
  simp only [correlate, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, c, hc, rfl⟩ := h
  exact ⟨ha, hc⟩

/-- The QoS class of a service: the value for the application and media type, else the default
of the application (when the AF gave no full service information), else the policy default. -/
@[req "REQ-29214-5.3.5-001" "REQ-29214-5.3.5-002" "REQ-29214-5.3.5-003"]
def qosClassFor (byType : List ((String × MediaType) × Nat)) (byApplication : List (String × Nat))
    (policyDefault : Nat) (application : Option String) (media : Option MediaType) : Nat :=
  match application with
  | none => policyDefault
  | some a =>
    match media.bind (fun m => byType.lookup (a, m)) with
    | some q => q
    | none => (byApplication.lookup a).getD policyDefault

theorem qosClassFor_no_application (t : List ((String × MediaType) × Nat))
    (b : List (String × Nat)) (d : Nat) (m : Option MediaType) :
    qosClassFor t b d none m = d := rfl

/-- The identifier may also make the PCRF ask the PCEF or TDF to detect the application. -/
@[req "REQ-29214-5.3.5-004"]
def detectionTrigger (detected : List String) (application : Option String) : Option String :=
  application.filter (fun a => detected.contains a)

/-- Charging of the dialogues of one IMS session by their content identifier, and the callee
information for volume based charging. -/
@[req "REQ-29214-5.3.60-001" "REQ-29214-5.3.62-001"]
def chargingKeyFor (keys : List (String × Nat)) (callee : Option String)
    (contentIdentifier : String) : Nat × Option String :=
  ((keys.lookup contentIdentifier).getD 0, callee)

end FiveGLean.TS29214
