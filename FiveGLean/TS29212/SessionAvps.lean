/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.AvpUse

/-!
# TS 29.212 clause 5.6: AVP usage, feature negotiation and commands of Gxx, Sd and St

The rows of the AVP tables that say when an AVP may or shall appear, the Supported-Features
negotiation common to the three reference points and the commands that manage their sessions.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- What a Gxx or Sd rule installation wants to do. -/
inductive RuleAction where
  | installDefinition | activateName | activateBaseName
  deriving DecidableEq, Repr

/-- The AVP carrying each action, for QoS rules (Gxx). -/
@[req "REQ-29212-5.6.5-005" "REQ-29212-5.6.5-006" "REQ-29212-5.6.5-007"]
def qosRuleAvp : RuleAction → String
  | .installDefinition => "QoS-Rule-Definition"
  | .activateName => "QoS-Rule-Name"
  | .activateBaseName => "QoS-Rule-Base-Name"

/-- The AVP carrying each action, for ADC rules (Sd). -/
@[req "REQ-29212-5.6.5-065" "REQ-29212-5.6.5-066" "REQ-29212-5.6.5-067"]
def adcRuleAvp : RuleAction → String
  | .installDefinition => "ADC-Rule-Definition"
  | .activateName => "ADC-Rule-Name"
  | .activateBaseName => "ADC-Rule-Base-Name"

theorem qosRuleAvp_injective (a b : RuleAction) (h : qosRuleAvp a = qosRuleAvp b) : a = b := by
  cases a <;> cases b <;> simp [qosRuleAvp] at h <;> rfl

/-- The BBERF notifies resource allocation only if this installation carries the AVP. -/
@[req "REQ-29212-5.6.5-008"]
def notifyAllocation (installCarriesNotification : Bool) (_earlier : Bool) : Bool :=
  installCarriesNotification

theorem notifyAllocation_forgets (e : Bool) : notifyAllocation false e = false := rfl

/-- The charging identifier of a QoS rule after a modification: the new one, else the previous.
It is the identifier of the corresponding PCC rule. -/
@[req "REQ-29212-5.6.5-009" "REQ-29212-5.6.5-010" "REQ-29212-5.6.5-011"]
def chargingId (previous new : Option Nat) : Option Nat := new <|> previous

theorem chargingId_keeps (p : Option Nat) : chargingId p none = p := rfl

/-- The source port that applies: the one of the rule (trusted S2c only) over the command level
one. -/
@[req "REQ-29212-5.6.5-012"]
def udpSourcePort (trustedS2c : Bool) (inRule atCommand : Option Nat) : Option Nat :=
  if trustedS2c then inRule <|> atCommand else atCommand

/-- AVPs added to a QoS rule installation or removal. -/
structure QosRuleContext where
  afRequestsAccessInfo : Bool
  removedOnAfRequest : Bool
  sharingCandidate : Bool
  ruleVersioning : Bool
  versionInDefinition : Bool
  deriving DecidableEq, Repr

@[req "REQ-29212-5.6.5-013" "REQ-29212-5.6.5-014"]
def includesRequiredAccessInfo (c : QosRuleContext) (removal : Bool) : Bool :=
  c.afRequestsAccessInfo && (!removal || c.removedOnAfRequest)

@[req "REQ-29212-5.6.5-015" "REQ-29212-5.6.5-034" "REQ-29212-5.6.5-035"]
def includesSharingKeys (c : QosRuleContext) : Bool := c.sharingCandidate

/-- With RuleVersioning, a removal or report echoes the version given at installation. -/
@[req "REQ-29212-5.6.5-016" "REQ-29212-5.6.5-017"]
def echoesContentVersion (c : QosRuleContext) : Bool := c.ruleVersioning && c.versionInDefinition

/-- A rule report: the rule names and their status. -/
structure GroupedRuleReport where
  ruleNames : List String
  status : String
  failureCode : Option Nat
  contentVersion : Option Nat
  deriving DecidableEq, Repr

/-- A report carrying a `Content-Version` names exactly one rule. -/
@[req "REQ-29212-5.6.5-019"]
def GroupedRuleReport.conforms (r : GroupedRuleReport) : Bool :=
  r.contentVersion.isNone || r.ruleNames.length == 1

/-- Different status or failure code values go into different report instances: group the
(name, status, code) triples by status and code. -/
@[req "REQ-29212-5.6.5-018" "REQ-29212-5.6.5-073"]
def reportsOf : List (String × String × Option Nat) → List GroupedRuleReport
  | [] => []
  | (n, s, c) :: rest =>
    let rs := reportsOf rest
    if rs.any (fun r => r.status == s && r.failureCode == c) then
      rs.map (fun r => if r.status == s && r.failureCode == c then
        { r with ruleNames := n :: r.ruleNames } else r)
    else ⟨[n], s, c, none⟩ :: rs

theorem reportsOf_single (n s : String) (c : Option Nat) :
    reportsOf [(n, s, c)] = [⟨[n], s, c, none⟩] := rfl

/-- The session linking indication of a CCR on Gxx. -/
inductive SessionLinking where
  | immediate | deferred
  deriving DecidableEq, Repr

/-- Value of the Session-Linking-Indicator AVP (code 1064). -/
def SessionLinking.code : SessionLinking → Nat
  | .immediate => 0 | .deferred => 1

/-- In case 2b an absent AVP means immediate linking. -/
@[req "REQ-29212-5.6.5-020" "REQ-29212-5.6.5-021"]
def sessionLinking (avp : Option SessionLinking) : SessionLinking := avp.getD .immediate

@[req "REQ-29212-5.6.5-022" "REQ-29212-5.6.5-023"]
def linksNow (avp : Option SessionLinking) : Bool := sessionLinking avp == .immediate

theorem linksNow_absent : linksNow none = true := rfl

/-- Flow information and packet filter rows of the Gxx and Sd re-used AVP tables. -/
@[req "REQ-29212-5.6.5-028" "REQ-29212-5.6.5-032" "REQ-29212-5.6.5-033"]
def gxxPacketFilterFields (extendedFilter : Bool) : List String :=
  ["Flow-Description", "Packet-Filter-Identifier", "ToS-Traffic-Class",
    "Security-Parameter-Index", "Flow-Label", "Packet-Filter-Usage"] ++
  if extendedFilter then ["Destination-Address"] else []

/-- Which direction of the Sd or St reference point may carry an AVP. -/
inductive Sender where
  | policyServer | node
  deriving DecidableEq, Repr

/-- `Event-Trigger` from the PCRF asks for a re-request; from the TDF it reports an event.
Event triggers may be included in the initial request of the PCRF. -/
@[req "REQ-29212-5.6.5-085" "REQ-29212-5.6.5-149"]
def eventTriggerMeaning : Sender → String
  | .policyServer => "re-request ADC rules when the event occurs"
  | .node => "the event has occurred"

/-- `Flow-Information` on Sd: the TDF reports the filter of a detected application, the PCRF
identifies the flow to steer. -/
@[req "REQ-29212-5.6.5-086" "REQ-29212-5.6.5-087" "REQ-29212-5.6.5-158"]
def flowInformationCarrier : Sender → String
  | .node => "Application-Detection-Information"
  | .policyServer => "ADC-Rule-Definition"

/-- `Flow-Status` gates the detected application in each direction. -/
@[req "REQ-29212-5.6.5-088"]
def adcGateOpen (uplinkDisabled downlinkDisabled : Bool) : Bool × Bool :=
  (!uplinkDisabled, !downlinkDisabled)

/-- `Monitoring-Time` may be added to the granted or used units with UMCH. -/
@[req "REQ-29212-5.6.5-093" "REQ-29212-5.6.5-113"]
def unitAvps (umch : Bool) (monitoringTime : Option Nat) : List String :=
  ["CC-Total-Octets"] ++ if umch && monitoringTime.isSome then ["Monitoring-Time"] else []

@[req "REQ-29212-5.6.5-096"]
def logicalAccessIdCircuit (virtualPath virtualChannel : Nat) : Nat × Nat :=
  (virtualPath, virtualChannel)

/-- What the TDF meters for offline and online charging, and whether each is enabled. -/
structure AdcMeteringAvps where
  meteringMethod : Option String
  offline : Bool
  online : Bool
  deriving DecidableEq, Repr

@[req "REQ-29212-5.6.5-100" "REQ-29212-5.6.5-103" "REQ-29212-5.6.5-104"]
def chargingInterfaces (a : AdcMeteringAvps) : List String :=
  (if a.offline then ["offline"] else []) ++ (if a.online then ["online"] else [])

/-- The mute status of an ADC rule is fixed at installation. -/
@[req "REQ-29212-5.6.5-070" "REQ-29212-5.6.5-102"]
def muteAfterModify (installed _requested : Bool) : Bool := installed

theorem muteAfterModify_fixed (a b : Bool) : muteAfterModify a b = a := rfl

/-- Of several overlapping ADC rules the one with the lowest precedence value applies. -/
@[req "REQ-29212-5.6.5-109" "REQ-29212-5.6.5-162"]
def precedenceWinner : List (Nat × String) → Option (Nat × String)
  | [] => none
  | r :: rs => match precedenceWinner rs with
    | none => some r
    | some b => some (if r.1 ≤ b.1 then r else b)

theorem precedenceWinner_isSome (r : Nat × String) (rs : List (Nat × String)) :
    (precedenceWinner (r :: rs)).isSome = true := by
  unfold precedenceWinner
  split <;> rfl

/-- The time measurement of a monitoring key stops after this idle period. -/
@[req "REQ-29212-5.6.5-110"]
def quotaTimeStopped (quotaConsumptionTime idle : Nat) : Bool := quotaConsumptionTime ≤ idle

@[req "REQ-29212-5.6.5-112" "REQ-29212-5.6.5-068"]
def usageMonitored (monitoringKey : Option String) (disabled : List String) : Bool :=
  match monitoringKey with
  | none => false
  | some k => !disabled.contains k

/-- Sponsor and application service provider identities are mandatory at sponsored
connectivity reporting level. -/
@[req "REQ-29212-5.6.5-069"]
def sponsorIdsPresent (sponsoredLevel : Bool) (sponsor provider : Option String) : Bool :=
  !sponsoredLevel || (sponsor.isSome && provider.isSome)

/-- Traffic steering policy identifiers per direction. -/
structure SteeringIds where
  uplink : Option String
  downlink : Option String
  deriving DecidableEq, Repr

/-- Identical policies in both directions give identical identifiers. -/
@[req "REQ-29212-5.6.5-071" "REQ-29212-5.6.5-072"]
def steeringIds (uplink downlink : Option String) : SteeringIds := ⟨uplink, downlink⟩

theorem steeringIds_same (p : String) :
    (steeringIds (some p) (some p)).uplink = (steeringIds (some p) (some p)).downlink := rfl

@[req "REQ-29212-5.6.5-163"]
def markingDetectionValues (pcefTdfCombined : Bool) (configuredAtTssf : List String) :
    List String := if pcefTdfCombined then configuredAtTssf else []

/-- A Diameter session on St: established by an initial TSR, modified by update TSRs, both
from the PCRF, and ended by an STR (command code 275). Sd sessions may be modified by either
side. -/
inductive StCommand where
  | tsr (requestType : Nat) | str
  deriving DecidableEq, Repr

@[req "REQ-29212-5.6.5-152" "REQ-29212-5.6.5-153" "REQ-29212-5.6.5-154"]
def stCommand : (establish : Bool) → (terminate : Bool) → StCommand
  | _, true => .str
  | true, false => .tsr 0
  | false, false => .tsr 1

@[req "REQ-29212-5.6.5-185"]
def strCommandCode : Nat := 275

@[req "REQ-29212-5.6.5-062"]
def sdMayModify (_ : Sender) : Bool := true

/-- The AVP table of a reference point gives, per AVP, code, type, flags and whether it may be
encrypted; access types and charging applicability are given where they differ. -/
@[req "REQ-29212-5.6.5-003" "REQ-29212-5.6.5-063" "REQ-29212-5.6.5-155"]
structure AvpTableRow where
  name : String
  code : Nat
  valueType : String
  flags : Flags
  mayEncrypt : Bool
  accessTypes : List String := []
  deriving Repr

/-! ## Supported features (clauses 5a.4.1, 5b.4.1 and 5c.4.2) -/

/-- The features of a node, as bit numbers per feature list identifier. -/
abbrev NodeFeatures := List (Nat × Nat)

/-- The first answer lists the features in common. -/
@[req "REQ-29212-5.6.5-039" "REQ-29212-5.6.5-040" "REQ-29212-5.6.5-124" "REQ-29212-5.6.5-125"]
def commonFeatures (requester answerer : NodeFeatures) : NodeFeatures :=
  requester.filter answerer.contains

@[req "REQ-29212-5.6.5-164" "REQ-29212-5.6.5-165"]
theorem commonFeatures_subset (r a : NodeFeatures) :
    ∀ f ∈ commonFeatures r a, f ∈ r ∧ f ∈ a := by
  intro f hf
  simpa [commonFeatures, List.mem_filter] using hf

/-- Later commands use only negotiated features. -/
@[req "REQ-29212-5.6.5-041" "REQ-29212-5.6.5-042" "REQ-29212-5.6.5-126" "REQ-29212-5.6.5-127"]
def mayUseFeature (negotiated : NodeFeatures) (f : Nat × Nat) : Bool := negotiated.contains f

@[req "REQ-29212-5.6.5-166" "REQ-29212-5.6.5-167" "REQ-29212-5.6.5-052" "REQ-29212-5.6.5-137"]
theorem mayUseFeature_both (r a : NodeFeatures) (f : Nat × Nat)
    (h : mayUseFeature (commonFeatures r a) f = true) : f ∈ r ∧ f ∈ a := by
  refine commonFeatures_subset r a f ?_
  simpa [mayUseFeature] using h

@[req "REQ-29212-5.6.5-177"]
theorem commonFeatures_idem (r a : NodeFeatures) :
    commonFeatures (commonFeatures r a) a = commonFeatures r a := by
  simp only [commonFeatures, List.filter_filter, Bool.and_self]

/-- Discovery of features and error handling follow TS 29.229 clause 7.2.1, on the initial
request and on its receipt. -/
@[req "REQ-29212-5.6.5-043" "REQ-29212-5.6.5-048" "REQ-29212-5.6.5-128" "REQ-29212-5.6.5-133"]
def discoveryClause : Reference → String
  | _ => "TS 29.229 clause 7.2.1"

@[req "REQ-29212-5.6.5-168" "REQ-29212-5.6.5-173" "REQ-29212-5.4.1-005" "REQ-29212-5.4.1-010"]
theorem discoveryClause_all (r : Reference) : discoveryClause r = "TS 29.229 clause 7.2.1" := rfl

/-- Without features beyond the base functionality the AVP may be absent. -/
@[req "REQ-29212-5.6.5-044" "REQ-29212-5.6.5-129" "REQ-29212-5.6.5-169"]
def mayOmitFeatures (own : NodeFeatures) : Bool := own.isEmpty

/-- New AVPs of a feature have the 'M' bit cleared and are not mandatory in the ABNF. -/
@[req "REQ-29212-5.6.5-045" "REQ-29212-5.6.5-130" "REQ-29212-5.6.5-170"]
def featureAvpRule : NewAvpRule := ⟨false, false⟩

theorem featureAvpRule_conforms : featureAvpRule.conforms = true := rfl

/-- Vendor of the Supported-Features AVP and the Feature-List-ID telling lists apart. -/
@[req "REQ-29212-5.6.5-046" "REQ-29212-5.6.5-131" "REQ-29212-5.6.5-171"]
def featureAvpVendor : Nat := 10415

@[req "REQ-29212-5.6.5-047" "REQ-29212-5.6.5-132" "REQ-29212-5.6.5-172"]
def featureListIds (own : NodeFeatures) : List Nat := (own.map Prod.fst).eraseDups

/-- The Supported-Features AVP of a request has the 'M' bit cleared. -/
@[req "REQ-29212-5.6.5-049" "REQ-29212-5.6.5-134" "REQ-29212-5.6.5-174"]
def requestFeaturesMBit : Bool := false

/-- A request without the AVP gets an answer without it, and both sides behave as the release
that introduced the reference point. -/
@[req "REQ-29212-5.6.5-050" "REQ-29212-5.6.5-135" "REQ-29212-5.6.5-175"]
def answerFeatures (request : Option NodeFeatures) (own : NodeFeatures) : Option NodeFeatures :=
  request.map (fun r => commonFeatures r own)

theorem answerFeatures_absent (o : NodeFeatures) : answerFeatures none o = none := rfl

@[req "REQ-29212-5.6.5-051" "REQ-29212-5.6.5-136" "REQ-29212-5.6.5-176"]
def baseRelease : Reference → Nat
  | .gxx => 8 | .sd => 11 | .st => 13

/-- Clauses the Gxx and Sd feature tables point to. -/
@[req "REQ-29212-5.6.5-053" "REQ-29212-5.6.5-054" "REQ-29212-5.6.5-138" "REQ-29212-5.6.5-140"]
def featureClauseOn : String → Option String
  | "NetLoc" => some "4a.5.16"
  | "ResShare" => some "4a.5.10.6"
  | "UMCH" => some "4b.5.7.7"
  | "CNO-ULI" => some "B.3.16"
  | "TSC" => some "4b.5.15"
  | _ => none

@[req "REQ-29212-5.6.5-139" "REQ-29212-5.6.5-141" "REQ-29212-5.6.5-142"]
theorem featureClauseOn_tsc : featureClauseOn "TSC" = some "4b.5.15" := rfl

/-- The charging addresses that may come with the initial provisioning. -/
@[req "REQ-29212-5.6.3-001"]
def initialChargingAddresses (primaryCcf secondaryCcf primaryOcs secondaryOcs : Option String) :
    List String := [primaryCcf, secondaryCcf, primaryOcs, secondaryOcs].filterMap id

end FiveGLean.TS29212
