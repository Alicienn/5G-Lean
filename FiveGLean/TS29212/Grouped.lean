/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Filters
import FiveGLean.TS29212.Triggers

/-!
# TS 29.212 clause 5.3: content of grouped AVPs

Which AVPs a grouped AVP carries, when one AVP requires another, and what the absence of an
AVP means.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- A value an AVP sets stays until it is provided again. -/
def latest {α : Type} (previous received : Option α) : Option α := received.orElse (fun _ => previous)

/-- Bearer-Usage: absent means no information; a value holds until the next one. -/
@[req "REQ-29212-5.3.1-001" "REQ-29212-5.3.1-002" "REQ-29212-5.3.1-003"]
def bearerUsage (history : List (Option BearerUsage)) : Option BearerUsage :=
  history.foldl latest none

theorem bearerUsage_keeps (h : List (Option BearerUsage)) :
    bearerUsage (h ++ [none]) = bearerUsage h := by
  simp [bearerUsage, latest]

/-- Network-Request-Support: absent means not supported; a value holds until the next one. -/
@[req "REQ-29212-5.3.24-001" "REQ-29212-5.3.24-002"]
def networkRequestSupport (history : List (Option NetworkRequestSupport)) :
    NetworkRequestSupport :=
  (history.foldl latest none).getD .notSupported

theorem networkRequestSupport_nil : networkRequestSupport [] = .notSupported := rfl

/-- The content of a Charging-Rule-Install AVP. -/
structure RuleInstall where
  definitions : List String
  names : List String
  baseNames : List String
  bearerId : Option Nat
  resourceNotification : Bool
  correlationIndicator : Bool
  deriving DecidableEq, Repr

/-- New or modified rules come as definitions, predefined rules as names or base names. -/
@[req "REQ-29212-5.3.2-001" "REQ-29212-5.3.2-002" "REQ-29212-5.3.2-003"]
def RuleInstall.ruleNames (i : RuleInstall) : List String := i.definitions ++ i.names ++ i.baseNames

/-- The bearer: the one named (GPRS with PCRF bearer binding) or one the PCEF selects for each
rule. -/
@[req "REQ-29212-5.3.2-004" "REQ-29212-5.3.2-005" "REQ-29212-5.3.2-006"]
def RuleInstall.bearerFor (i : RuleInstall) (select : String → Nat) (rule : String) : Nat :=
  i.bearerId.getD (select rule)

theorem RuleInstall.bearerFor_named (i : RuleInstall) (s : String → Nat) (r : String) (b : Nat)
    (h : i.bearerId = some b) : i.bearerFor s r = b := by
  simp [RuleInstall.bearerFor, h]

/-- What the PCEF owes back: notification only if this install asks for it (an earlier one does
not carry over), and the charging identifier for dynamic rules when indicated. -/
@[req "REQ-29212-5.3.2-007" "REQ-29212-5.3.2-008"]
def RuleInstall.reports (i : RuleInstall) : List String × List String :=
  (if i.resourceNotification then i.ruleNames else [],
   if i.correlationIndicator then i.definitions else [])

/-- The content of a Charging-Rule-Remove AVP. -/
structure RuleRemove where
  names : List String
  requiredAccessInfo : List String
  releaseNotification : Bool
  deriving DecidableEq, Repr

/-- Access information is requested only for a removal the AF asked it for; release is notified
only on request. -/
@[req "REQ-29212-5.3.3-001" "REQ-29212-5.3.3-002"]
def RuleRemove.releaseReport (r : RuleRemove) : List String :=
  if r.releaseNotification then r.names else []

/-- The content of a Charging-Rule-Definition that decides its validity. -/
structure RuleDefinition where
  flows : List FlowInformation
  tdfApplication : Option String
  defaultBearerIndication : Option DefaultBearerValue
  monitoringKey : Option String
  flowsAvp : Bool
  afChargingId : Bool
  imsSignalling : Bool
  afSignalling : Bool
  reportingLevel : Option ReportingLevel
  sponsorIdentity : Bool
  providerIdentity : Bool
  trafficPolicyUl : Option String
  trafficPolicyDl : Option String
  deriving Repr

/-- Either flow information or an application identifier. -/
@[req "REQ-29212-5.3.4-001"]
def RuleDefinition.hasDetection (d : RuleDefinition) : Bool :=
  !d.flows.isEmpty || d.tdfApplication.isSome

/-- Which parameters are used for bearer binding. -/
@[req "REQ-29212-5.3.4-002" "REQ-29212-5.3.4-003"]
def usesQosForBinding (history : List (Option DefaultBearerValue)) : Bool :=
  history.foldl latest none != some .bindToDefault

theorem usesQosForBinding_default (h : List (Option DefaultBearerValue)) :
    usesQosForBinding (h ++ [some .bindToDefault]) = false := by
  simp [usesQosForBinding, latest]

/-- Conditional presence of the other AVPs. -/
@[req "REQ-29212-5.3.4-004" "REQ-29212-5.3.4-005" "REQ-29212-5.3.4-008"]
def RuleDefinition.valid (d : RuleDefinition) : Bool :=
  d.hasDetection && (d.flowsAvp == d.afChargingId) && (!d.afSignalling || d.imsSignalling) &&
  (d.reportingLevel != some .sponsoredConnectivity || (d.sponsorIdentity && d.providerIdentity))

/-- Mute status is fixed for the lifetime of the rule: a modification cannot change it. -/
@[req "REQ-29212-5.3.4-007"]
def muteChangeAllowed (old new : Option MuteNotificationValue) : Bool := new == old || new == none

/-- Identical steering policies in both directions have equal identifiers. -/
@[req "REQ-29212-5.3.4-012"]
def steeringIdentifiers (same : Bool) (ul dl : String) : Bool := !same || ul == dl

/-- AVPs that are optional in a definition and what enables them. -/
structure RuleOptional where
  contentVersion : Bool
  maxPlr : Bool
  callingParty : Bool
  ranSupportInfo : Bool
  vbclte : Bool
  ruleVersioning : Bool
  deriving DecidableEq, Repr

@[req "REQ-29212-5.3.4-013" "REQ-29212-5.3.4-014" "REQ-29212-5.3.4-015"]
def RuleOptional.valid (o : RuleOptional) : Bool :=
  (!o.maxPlr || o.ranSupportInfo) && (!o.callingParty || o.vbclte)

/-- Rules as a PCEF reports them. -/
structure ReportedRule where
  name : String
  status : PccRuleStatus
  failure : Option RuleFailureCode
  version : Option Nat
  bearerId : Option Nat
  deriving DecidableEq, Repr

/-- One Charging-Rule-Report per status and failure code. A content version identifies exactly one
rule, so a report with a version has a single name. -/
structure RuleReportAvp where
  names : List String
  status : PccRuleStatus
  failure : Option RuleFailureCode
  version : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-5.3.18-002" "REQ-29212-5.3.18-003" "REQ-29212-5.3.18-004"]
def reportAvps (ruleVersioning : Bool) : List ReportedRule → List RuleReportAvp
  | [] => []
  | r :: rest =>
    let tail := reportAvps ruleVersioning rest
    if ruleVersioning && r.version.isSome then
      ⟨[r.name], r.status, r.failure, r.version⟩ :: tail
    else
      match tail.span (fun a => !(a.status == r.status && a.failure == r.failure &&
          a.version.isNone)) with
      | (before, a :: after) => before ++ { a with names := r.name :: a.names } :: after
      | (_, []) => ⟨[r.name], r.status, r.failure, none⟩ :: tail

@[req "REQ-29212-5.3.18-001"]
def reportsBearer (pcrfBinding : Bool) (r : ReportedRule) : Option Nat :=
  if pcrfBinding then r.bearerId else none

/-- Bearer identifiers are chosen by the PCEF, unique inside the IP-CAN session: the lowest free
number. -/
@[req "REQ-29212-5.3.20-001" "REQ-29212-5.3.20-002"]
def freshBearerId (used : List Nat) : Nat := used.foldr max 0 + 1

theorem freshBearerId_fresh (used : List Nat) : freshBearerId used ∉ used := by
  have h : ∀ x ∈ used, x ≤ used.foldr max 0 := by
    intro x hx
    induction used with
    | nil => simp at hx
    | cons a t ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)
  intro hm
  have := h _ hm
  unfold freshBearerId at this
  omega

/-- The bearer event of a UE-initiated bearer carries the Bearer-Identifier. -/
@[req "REQ-29212-5.3.21-001"]
def bearerEventId (ueInitiated : Bool) (bearer : Nat) : Option Nat :=
  if ueInitiated then some bearer else none

/-- Charging identifier information: all the rules associated with the identifier are listed
unless the identifier covers the whole session. -/
@[req "REQ-29212-5.3.22-001" "REQ-29212-5.3.22-002"]
def chargingIdentifierRules (wholeSession : Bool) (associated : List String) : List String :=
  if wholeSession then [] else associated

/-- QoS-Information. -/
structure QosInformationContent where
  bearerId : Option Nat
  refersToUeBearer : Bool
  pcrfBinding : Bool
  deriving DecidableEq, Repr

@[req "REQ-29212-5.3.16-001" "REQ-29212-5.3.16-002"]
def QosInformationContent.valid (q : QosInformationContent) : Bool :=
  !(q.refersToUeBearer && q.pcrfBinding) || q.bearerId.isSome

/-- No authorized QoS was ever supplied: nothing is enforced. -/
@[req "REQ-29212-5.3.16-003"]
def authorizedQos {α : Type} (history : List (Option α)) : Option α := history.foldl latest none

theorem authorizedQos_never {α : Type} (n : Nat) :
    authorizedQos (List.replicate n (none : Option α)) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [authorizedQos, latest, List.replicate_succ] using ih

/-- An authorized bitrate is not raised above the request when the SGSN cannot upgrade QoS. -/
@[req "REQ-29212-5.3.29-001"]
def authorizedBitrate (sgsnCanUpgrade : Bool) (requested decided : Nat) : Nat :=
  if sgsnCanUpgrade then decided else min requested decided

theorem authorizedBitrate_le (r d : Nat) : authorizedBitrate false r d ≤ r := by
  simp [authorizedBitrate]
  omega

/-- Priority level of the default bearer: the numerically low values are the high priorities. -/
structure DefaultArp where
  priorityLevel : Nat
  preemptionVulnerability : PreEmption
  deriving DecidableEq, Repr

@[req "REQ-29212-5.3.32-001"]
def DefaultArp.protective (a : DefaultArp) : Bool :=
  a.priorityLevel ≤ 8 && a.preemptionVulnerability == .disabled

/-- Priority levels 1 to 8 are for prioritised services of the operator, 9 to 15 may be used
when the UE is roaming. -/
@[req "REQ-29212-5.3.45-001" "REQ-29212-5.3.45-002"]
def priorityAssignable (roaming prioritised : Bool) (level : Nat) : Bool :=
  if level ≤ 8 then prioritised else level ≤ 15 && (roaming || !prioritised)

/-- A bearer or flow that must not be pre-empted. -/
@[req "REQ-29212-5.3.47-001"]
def preemptable : PreEmption → Bool
  | .disabled => false
  | .enabled => true

/-- Default-EPS-Bearer-QoS has no GBR values. -/
structure DefaultBearerQosContent where
  qci : Nat
  gbrUl : Option Nat
  gbrDl : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-5.3.48-001"]
def DefaultBearerQosContent.valid (q : DefaultBearerQosContent) : Bool :=
  q.gbrUl.isNone && q.gbrDl.isNone

/-- The AVP carrying a bit rate, plain or extended. -/
inductive RateAvp where
  | plain (value : Nat)
  | extended (kilobits : Nat)
  deriving DecidableEq, Repr

/-- With Extended-BW-NR, a value above `2^32 - 1` bits per second goes in the Extended AVP, in
kilobits per second. -/
@[req "REQ-29212-5.3.25-001" "REQ-29212-5.3.26-001" "REQ-29212-5.3.39-001"
  "REQ-29212-5.3.40-001"]
def rateAvp (extendedBwNr : Bool) (bitsPerSecond : Nat) : Option RateAvp :=
  if bitsPerSecond < 2 ^ 32 then some (.plain bitsPerSecond)
  else if extendedBwNr then some (.extended (bitsPerSecond / 1000))
  else none

theorem rateAvp_plain (e : Bool) (v : Nat) (h : v < 2 ^ 32) : rateAvp e v = some (.plain v) :=
  ite_eq_left h

/-- IP-CAN-Type: always at establishment, at a modification only if the type changed and the PCRF
asked to be told, then together with the event trigger. -/
@[req "REQ-29212-5.3.27-001" "REQ-29212-5.3.27-002" "REQ-29212-5.3.27-003"
  "REQ-29212-5.3.27-004"]
def ipCanAvps (establishment changed subscribed : Bool) : Bool × Bool :=
  if establishment then (true, false)
  else if changed && subscribed then (true, true)
  else (false, false)

theorem ipCanAvps_trigger (e c s : Bool) (h : (ipCanAvps e c s).2 = true) :
    (ipCanAvps e c s).1 = true := by
  cases e <;> cases c <;> cases s <;> simp_all [ipCanAvps]

/-- Offline or online charging of a rule: the rule's value if present; otherwise the default,
where a PCRF default overrides the PCEF one. -/
@[req "REQ-29212-5.3.9-001" "REQ-29212-5.3.9-002" "REQ-29212-5.3.9-003"]
def offlineEnabled (rule pcrfDefault : Option OfflineValue) (pcefDefault : OfflineValue) : Bool :=
  (rule.getD (pcrfDefault.getD pcefDefault)) == .enable

@[req "REQ-29212-5.3.10-001" "REQ-29212-5.3.10-002" "REQ-29212-5.3.10-003"]
def onlineEnabled (rule pcrfDefault : Option OnlineValue) (pcefDefault : OnlineValue) : Bool :=
  (rule.getD (pcrfDefault.getD pcefDefault)) == .enable

theorem offlineEnabled_pcrf (p : OfflineValue) (d : OfflineValue) :
    offlineEnabled none (some p) d = (p == .enable) := rfl

/-- What offline charging measures; also used for unit requests with decentralized unit
determination. -/
@[req "REQ-29212-5.3.8-001" "REQ-29212-5.3.8-002"]
def measures : MeteringMethod → Bool × Bool × Bool
  | .duration => (true, false, false)
  | .volume => (false, true, false)
  | .durationVolume => (true, true, false)
  | .event => (false, false, true)

/-- Precedence: the lower value is applied first; the PCEF gives lower values to filters of
higher evaluation precedence, and the lowest precedence to a wild card routing filter. -/
@[req "REQ-29212-5.3.11-001" "REQ-29212-5.3.11-002" "REQ-29212-5.3.11-003"]
def precedenceOrder {α : Type} (precedence : α → Nat) (rules : List α) : List α :=
  rules.mergeSort (fun a b => precedence a ≤ precedence b)

theorem precedenceOrder_sorted {α : Type} (p : α → Nat) (l : List α) :
    (precedenceOrder p l).Pairwise (fun a b => p a ≤ p b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (p a ≤ p b))
    (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) l
  simpa [precedenceOrder] using h

end FiveGLean.TS29212
