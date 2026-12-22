/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Pcrf

/-!
# TS 29.212 clause 4.5.5: authorized QoS on the Gx reference point

Where the authorized QoS is carried, how the PCEF computes bearer bitrates from the rules,
the APN aggregate maximum bitrate (unconditional, conditional and time conditioned), the
default bearer QoS and resource sharing.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The level at which a `QoS-Information` AVP applies, which decides where it is carried. -/
inductive QosScope where
  | bearer | rule | perQci | apn | defaultBearer
  deriving DecidableEq, Repr

/-- Where the AVP is carried and whether it has a `Bearer-Identifier`. -/
structure QosPlacement where
  /-- Inside the `Charging-Rule-Definition`, else at command level. -/
  inRuleDefinition : Bool
  bearerIdentifier : Bool
  /-- In `Default-EPS-Bearer-QoS` instead of `QoS-Information`. -/
  defaultEpsBearerQos : Bool := false
  deriving DecidableEq, Repr

/-- Authorized QoS travels in a CC-Answer or an RA-Request: bearer QoS at command level with the
bearer identifier, rule QoS inside the rule definition without it, default bearer QoS in
`Default-EPS-Bearer-QoS`. -/
@[req "REQ-29212-4.5.5.0-002" "REQ-29212-4.5.5.0-003" "REQ-29212-4.5.5.0-004" "REQ-29212-4.5.5.0-005"]
def qosPlacement : QosScope → QosPlacement
  | .bearer => ⟨false, true, false⟩
  | .rule => ⟨true, false, false⟩
  | .perQci => ⟨false, false, false⟩
  | .apn => ⟨false, false, false⟩
  | .defaultBearer => ⟨false, false, true⟩

/-- A rule scoped QoS carries no bearer identifier and lives in the rule definition. -/
@[req "REQ-29212-4.5.5.2-001" "REQ-29212-4.5.5.2-002" "REQ-29212-4.5.5.0-009"]
theorem rule_qos_placement :
    (qosPlacement .rule).inRuleDefinition = true ∧ (qosPlacement .rule).bearerIdentifier = false ∧
      (qosPlacement .defaultBearer).defaultEpsBearerQos = true := by
  decide

/-- The PCRF may send authorized QoS, which may be dynamic or predefined; with a sharing
candidate the sharing keys go in the rule and the bearer QoS at command level. -/
@[req "REQ-29212-4.5.5.0-001" "REQ-29212-4.5.5.0-006" "REQ-29212-4.5.5.0-007" "REQ-29212-4.5.5.0-008"]
def sharingPlacement (sharingCandidate : Bool) : QosScope := if sharingCandidate then .bearer else .rule

/-- The source of authorized QoS. -/
@[req "REQ-29212-4.5.5.0-010"]
def qosSource (kind : RuleKind) : String :=
  match kind with
  | .dynamic => "PCRF"
  | .predefined => "PCEF"

/-- The total QoS of the rules of a bearer must stay within the authorized bearer QoS. -/
@[req "REQ-29212-4.5.5.0-011"]
def withinBearerQos (ruleDl : List Nat) (authorizedDl : Nat) : Bool := decide (ruleDl.sum ≤ authorizedDl)

/-- A rejection when the PCRF cannot decide on a request. -/
@[req "REQ-29212-4.5.5.0-012"]
def qosDecisionAnswer (canDecide : Bool) (ops : List RuleOp) : CcAnswer :=
  answer (if canDecide then none else some .initialParameters) ops

/-- Binding a rule to the default bearer uses the dedicated procedure of clause 4.5.5.13. -/
@[req "REQ-29212-4.5.5.2-003" "REQ-29212-4.5.5.3-011"]
def usesDefaultBearerProcedure (boundToDefault : Bool) : String :=
  if boundToDefault then "4.5.5.13" else "4.5.5.3"

/-! ## Policy enforcement for authorized QoS per service data flow (clause 4.5.5.3) -/

/-- Police a service data flow to the maximum authorized bandwidth: the excess is discarded. -/
@[req "REQ-29212-4.5.5.3-001"]
def police (mbr : Option Nat) (offered : Nat) : Nat × Nat :=
  match mbr with
  | some m => (min offered m, offered - m)
  | none => (offered, 0)

/-- Policing never passes more than the maximum, and passes or discards every bit. -/
theorem police_bounded (m offered : Nat) :
    (police (some m) offered).1 ≤ m ∧ (police (some m) offered).1 + (police (some m) offered).2 = offered := by
  simp only [police]
  omega

/-- A GBR bearer gets the sums of the GBRs and MBRs of its active rules. -/
@[req "REQ-29212-4.5.5.3-002" "REQ-29212-4.5.5.3-003" "REQ-29212-4.5.5.3-004"]
def gbrBearer (rules : List Qos) : Nat × Nat :=
  ((rules.map (·.gbrDl.getD 0)).sum, (rules.map (·.mbrDl.getD 0)).sum)

/-- The MBR of a non-GBR bearer with a separate MBR: the authorized MBR per QCI if provided,
otherwise the sum of the rule MBRs. -/
@[req "REQ-29212-4.5.5.3-005" "REQ-29212-4.5.5.3-006" "REQ-29212-4.5.5.6-002" "REQ-29212-4.5.5.6-003"]
def nonGbrMbr (perQci : Option Nat) (rules : List Qos) : Nat :=
  match perQci with
  | some m => m
  | none => (rules.map (·.mbrDl.getD 0)).sum

/-- The authorized MBR per QCI is never exceeded. -/
@[req "REQ-29212-4.5.5.6-001"]
theorem nonGbrMbr_le (m : Nat) (rules : List Qos) : nonGbrMbr (some m) rules ≤ m := Nat.le_refl _

/-- Actions needed to make the provisioned resources match the authorized values. -/
@[req "REQ-29212-4.5.5.3-007" "REQ-29212-4.5.5.3-008"]
inductive BearerProcedure where
  | establish | modify | none_
  deriving DecidableEq, Repr

/-- The procedure for a bearer, given its existence and whether its values change. -/
def bearerProcedure (bearerExists changed : Bool) : BearerProcedure :=
  if !bearerExists then .establish else if changed then .modify else .none_

/-- Enforcement failures are reported, and removing a rule frees its resources. -/
@[req "REQ-29212-4.5.5.3-009" "REQ-29212-4.5.5.3-010"]
def releaseResources (reserved : List (String × Nat)) (rule : String) : List (String × Nat) :=
  reserved.filter (·.1 != rule)

theorem releaseResources_frees (r : List (String × Nat)) (n : String) :
    ∀ x ∈ releaseResources r n, x.1 ≠ n := by
  intro x hx
  simp [releaseResources] at hx
  exact hx.2

/-! ## Authorized QoS per QCI (clause 4.5.5.5) -/

/-- The GBR QCIs of TS 23.203. A parameter. -/
abbrev IsGbrQci := Nat → Bool

/-- A valid per QCI authorization: a non-GBR QCI, no guaranteed bitrate, a maximum bitrate. -/
structure PerQciQos where
  qci : Nat
  mbrUl : Option Nat
  mbrDl : Option Nat
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  deriving DecidableEq, Repr

/-- The PCRF never provisions authorized QoS per QCI for a GBR QCI, and fills no guaranteed
bitrate. -/
@[req "REQ-29212-4.5.5.5-001" "REQ-29212-4.5.5.5-002" "REQ-29212-4.5.5.5-003" "REQ-29212-4.5.5.5-004"]
def PerQciQos.valid (gbr : IsGbrQci) (q : PerQciQos) : Bool :=
  !gbr q.qci && q.gbrUl.isNone && q.gbrDl.isNone && (q.mbrUl.isSome || q.mbrDl.isSome)

/-- The PCRF may provision (and change) it at any time; the newest value for a QCI counts. -/
@[req "REQ-29212-4.5.5.5-005" "REQ-29212-4.5.5.5-006"]
def setPerQci (table : List PerQciQos) (q : PerQciQos) : List PerQciQos :=
  q :: table.filter (·.qci != q.qci)

/-! ## Authorized QoS per APN (clauses 4.5.5.7 and 4.5.5.8) -/

/-- An APN aggregate maximum bitrate (uplink, downlink); the extended AVPs carry the large
values. -/
structure Ambr where
  ul : Option Nat := none
  dl : Option Nat := none
  extended : Bool := false
  deriving DecidableEq, Repr

/-- A conditional APN policy: the RAT types and IP-CAN types under which it applies. An empty
list means the condition is absent. -/
structure ConditionalAmbr where
  ambr : Ambr
  ratTypes : List Nat := []
  ipCanTypes : List Nat := []
  deriving DecidableEq, Repr

/-- The `QoS-Information` content for the APN level: unconditional and conditional parts. -/
@[req "REQ-29212-4.5.5.7-004" "REQ-29212-4.5.5.7-005" "REQ-29212-4.5.5.7-006" "REQ-29212-4.5.5.7-007"]
structure ApnQosInfo where
  unconditional : Option Ambr := none
  conditional : List ConditionalAmbr := []
  deriving DecidableEq, Repr

/-- A conditional instance has a bitrate and at least one condition. Its presence needs the
`ConditionalAPNPolicyInfo` feature. -/
@[req "REQ-29212-4.5.5.7-008" "REQ-29212-4.5.5.7-009" "REQ-29212-4.5.5.7-013"]
def ApnQosInfo.valid (feature : Bool) (i : ApnQosInfo) : Bool :=
  (i.conditional.isEmpty || feature) &&
  i.conditional.all (fun c => (c.ambr.ul.isSome || c.ambr.dl.isSome) && !(c.ratTypes.isEmpty && c.ipCanTypes.isEmpty))

/-- The APN level state at the PCEF. A new message with `QoS-Information` replaces all the
conditional instances (removing them when it has none) and updates the unconditional values it
carries. -/
@[req "REQ-29212-4.5.5.7-010" "REQ-29212-4.5.5.7-011" "REQ-29212-4.5.5.7-012" "REQ-29212-4.5.5.7-003"]
def applyApnQos (old new : ApnQosInfo) : ApnQosInfo :=
  { unconditional := new.unconditional <|> old.unconditional, conditional := new.conditional }

theorem applyApnQos_removes (old new : ApnQosInfo) (h : new.conditional = []) :
    (applyApnQos old new).conditional = [] := by
  simp [applyApnQos, h]

/-- The condition holds for the current access. -/
def ConditionalAmbr.holds (c : ConditionalAmbr) (rat ipCan : Nat) : Bool :=
  (c.ratTypes.isEmpty || c.ratTypes.contains rat) && (c.ipCanTypes.isEmpty || c.ipCanTypes.contains ipCan)

/-- Strictness of a condition: both conditions beat one, and a RAT type condition beats an
IP-CAN type condition alone. -/
def ConditionalAmbr.strictness (c : ConditionalAmbr) : Nat :=
  (if c.ratTypes.isEmpty then 0 else 2) + (if c.ipCanTypes.isEmpty then 0 else 1)

/-- The strictest matching conditional policy. -/
@[req "REQ-29212-4.5.5.8-009" "REQ-29212-4.5.5.8-010"]
def bestConditional (rat ipCan : Nat) (l : List ConditionalAmbr) : Option ConditionalAmbr :=
  (l.filter (·.holds rat ipCan)).foldl
    (fun best c => match best with
      | some b => some (if b.strictness < c.strictness then c else b)
      | none => some c) none

/-- The APN AMBR in force: the matching conditional policy, otherwise the unconditional one. -/
@[req "REQ-29212-4.5.5.8-005" "REQ-29212-4.5.5.8-006" "REQ-29212-4.5.5.8-007" "REQ-29212-4.5.5.8-008"]
def enforcedAmbr (i : ApnQosInfo) (rat ipCan : Nat) : Option Ambr :=
  match bestConditional rat ipCan i.conditional with
  | some c => some c.ambr
  | none => i.unconditional

theorem enforcedAmbr_unconditional (i : ApnQosInfo) (rat ipCan : Nat) (h : i.conditional = []) :
    enforcedAmbr i rat ipCan = i.unconditional := by
  simp [enforcedAmbr, bestConditional, h]

/-- The PCEF limits the aggregate of all non-GBR flows of the APN to the AMBR. -/
@[req "REQ-29212-4.5.5.8-001" "REQ-29212-4.5.5.8-002" "REQ-29212-4.5.5.8-003" "REQ-29212-4.5.5.8-004"]
def apnPolice (ambr : Option Nat) (nonGbrOffered : List Nat) : Nat :=
  (police ambr nonGbrOffered.sum).1

theorem apnPolice_le (a : Nat) (l : List Nat) : apnPolice (some a) l ≤ a := by
  simp [apnPolice, police]; omega

/-- The PCRF provisions the APN QoS, from the SPR or internal policy, at establishment and may
change it while an IP-CAN session for the APN is active, on every such session. -/
@[req "REQ-29212-4.5.5.7-001" "REQ-29212-4.5.5.7-002" "REQ-29212-4.5.5.7-014"]
def apnUpdates (sessions : List Nat) (info : ApnQosInfo) : List (Nat × ApnQosInfo) :=
  sessions.map (·, info)

/-- If the modification fails at the PCEF acting as bearer binding function, it keeps the old
value and reports it with `APN-AMBR_MODIFICATION_FAILURE`, and the current RAT and IP-CAN type
for a conditional value. -/
@[req "REQ-29212-4.5.5.7-015" "REQ-29212-4.5.5.7-016"]
def apnModification (success conditional : Bool) (old new : Ambr) (rat ipCan : Nat) :
    Ambr × Option (Ambr × Option (Nat × Nat)) :=
  if success then (new, none) else (old, some (old, if conditional then some (rat, ipCan) else none))

/-! ## Default bearer QoS (clauses 4.5.5.9 and 4.5.5.10) -/

/-- Content of `Default-EPS-Bearer-QoS`. -/
structure DefaultQos where
  qci : Nat
  arp : Nat
  deriving DecidableEq, Repr

/-- The default bearer QoS is provisioned at command level, with a non-GBR QCI and an ARP, from
the SPR or internal policy. -/
@[req "REQ-29212-4.5.5.9-001" "REQ-29212-4.5.5.9-002" "REQ-29212-4.5.5.9-003" "REQ-29212-4.5.5.9-004"]
def DefaultQos.valid (gbr : IsGbrQci) (q : DefaultQos) : Bool := !gbr q.qci

/-- The PCEF enforces it, possibly changing the subscribed value; on failure it keeps the old
one and reports it with `DEFAULT-EPS-BEARER-QOS_MODIFICATION_FAILURE`. -/
@[req "REQ-29212-4.5.5.10-001" "REQ-29212-4.5.5.10-002" "REQ-29212-4.5.5.10-003"]
def defaultQosModification (success : Bool) (old new : DefaultQos) : DefaultQos × Option DefaultQos :=
  if success then (new, none) else (old, some old)

/-! ## Resource sharing (clause 4.5.5.11) -/

/-- A rule with its sharing keys and GBR/MBR per direction. -/
structure Shared where
  bearer : Nat
  keyUl : Option Nat := none
  keyDl : Option Nat := none
  gbrUl : Nat := 0
  gbrDl : Nat := 0
  mbrUl : Nat := 0
  mbrDl : Nat := 0
  deriving DecidableEq, Repr

/-- Sharing applies when at least two rules of a bearer share the same key. -/
@[req "REQ-29212-4.5.5.11-005" "REQ-29212-4.5.5.11-006" "REQ-29212-4.5.5.11-001"]
def sharingApplies (feature : Bool) (bearer key : Nat) (l : List Shared) : Bool :=
  feature && decide (2 ≤ (l.filter (fun r => r.bearer == bearer && (r.keyUl == some key || r.keyDl == some key))).length)

/-- The common GBR of a sharing group is the highest GBR among its rules, each direction on its
own. -/
@[req "REQ-29212-4.5.5.11-002" "REQ-29212-4.5.5.11-003"]
def sharedGbr (bearer : Nat) (d : Dir) (key : Nat) (l : List Shared) : Nat :=
  let members := l.filter (fun r => r.bearer == bearer &&
    (match d with | .ul => r.keyUl | .dl => r.keyDl) == some key)
  (members.map (fun r => match d with | .ul => r.gbrUl | .dl => r.gbrDl)).foldl max 0

/-- The MBR of a shared group may be the highest MBR of its rules, and changing a key moves the
rule out of the group. -/
@[req "REQ-29212-4.5.5.11-004" "REQ-29212-4.5.5.11-007"]
def sharedMbr (mbrs : List Nat) : Nat := mbrs.foldl max 0

/-! ## Time conditioned authorized QoS (clause 4.5.5.12) -/

/-- One `Conditional-Policy-Information`: an execution time and the values it installs. -/
structure TimedPolicy where
  time : Nat
  apn : Option ApnQosInfo := none
  defaultQos : Option DefaultQos := none
  deriving Repr

/-- Up to four instances, only with the corresponding features, each with an execution time. -/
@[req "REQ-29212-4.5.5.12.1-001" "REQ-29212-4.5.5.12.1-002" "REQ-29212-4.5.5.12.2-001" "REQ-29212-4.5.5.12.3-001"]
def timedValid (apnFeature defaultFeature : Bool) (l : List TimedPolicy) : Bool :=
  decide (l.length ≤ 4) && l.all (fun p => (p.apn.isNone || apnFeature) && (p.defaultQos.isNone || defaultFeature))

/-- A new set of time conditioned policies replaces all earlier ones. -/
@[req "REQ-29212-4.5.5.12.1-004" "REQ-29212-4.5.5.12.1-005" "REQ-29212-4.5.5.12.2-002" "REQ-29212-4.5.5.12.3-002"]
def replaceTimed (_old new : List TimedPolicy) : List TimedPolicy := new

/-- The latest instance whose time has come, if any. -/
def dueInstance (now : Nat) (sel : TimedPolicy → Bool) (l : List TimedPolicy) : Option TimedPolicy :=
  (l.filter (fun p => sel p && p.time ≤ now)).foldl
    (fun best p => match best with
      | some b => some (if b.time ≤ p.time then p else b)
      | none => some p) none

/-- The PCEF applies the due APN policy at its execution time without contacting the PCRF; an
execution time in the past is applied at once. -/
@[req "REQ-29212-4.5.5.12.1-003" "REQ-29212-4.5.5.12.2-003" "REQ-29212-4.5.5.12.2-005"]
def timedApn (now : Nat) (current : ApnQosInfo) (l : List TimedPolicy) : ApnQosInfo :=
  match (dueInstance now (·.apn.isSome) l).bind (·.apn) with
  | some i => applyApnQos current i
  | none => current

/-- The same for the default bearer QoS. -/
@[req "REQ-29212-4.5.5.12.3-003" "REQ-29212-4.5.5.12.3-007"]
def timedDefaultQos (now : Nat) (current : DefaultQos) (l : List TimedPolicy) : DefaultQos :=
  ((dueInstance now (·.defaultQos.isSome) l).bind (·.defaultQos)).getD current

/-- Removing the time conditioned APN values: without `CondPolicyInfo-DefaultQoS` the command
has no `Conditional-Policy-Information` and carries the new APN values in `QoS-Information`;
with it, the command carries an empty `Conditional-Policy-Information`. -/
structure TimedRemoval where
  /-- The number of `Conditional-Policy-Information` instances, and their content. -/
  conditionalInfo : List TimedPolicy
  apnQos : Option ApnQosInfo

@[req "REQ-29212-4.5.5.12.1-006" "REQ-29212-4.5.5.12.1-007" "REQ-29212-4.5.5.12.2-004"]
def removeTimedApn (defaultFeature : Bool) (newApn : ApnQosInfo) : TimedRemoval :=
  if defaultFeature then { conditionalInfo := [{ time := 0 }], apnQos := some newApn }
  else { conditionalInfo := [], apnQos := some newApn }

/-- Deleting the time conditioned default bearer QoS needs the new value in the same
command. -/
@[req "REQ-29212-4.5.5.12.3-006"]
def removeTimedDefaultValid (deletes : Bool) (newDefault : Option DefaultQos) : Bool :=
  !deletes || newDefault.isSome

/-! ## Binding a rule to the default bearer (clause 4.5.5.13) -/

/-- `Default-Bearer-Indication`. -/
inductive DefaultBearerIndication where
  | bindToDefault | bindToApplicable
  deriving DecidableEq, Repr

/-- A rule kept on the default bearer until the PCRF releases it or removes it. -/
@[req "REQ-29212-4.5.5.13-001" "REQ-29212-4.5.5.13-002" "REQ-29212-4.5.5.13-004" "REQ-29212-4.5.5.13-005"]
def boundBearer (feature : Bool) (indication : Option DefaultBearerIndication) (previous : Bool) : Bool :=
  if !feature then false
  else match indication with
    | some .bindToDefault => true
    | some .bindToApplicable => false
    | none => previous

/-- With the default binding the QCI and ARP of the rule QoS are ignored; once released, the
full QoS is enforced again. -/
@[req "REQ-29212-4.5.5.13-006" "REQ-29212-4.5.5.13-007" "REQ-29212-4.5.5.13-003"]
def effectiveRuleQos (bound : Bool) (q : Qos) : Qos :=
  if bound then { q with qci := none, arp := none } else q

/-- The PCRF changes the binding with a rule modification carrying the new indication. -/
@[req "REQ-29212-4.5.5.13-008" "REQ-29212-4.5.5.13-009"]
def rebind (previous want : Bool) : Option DefaultBearerIndication :=
  if previous = want then none else some (if want then .bindToDefault else .bindToApplicable)

theorem rebind_applies (p w : Bool) : boundBearer true (rebind p w) p = w := by
  cases p <;> cases w <;> rfl

/-- After a time conditioned change of the default bearer QoS, rules indicated for the default
bearer stay on it and other rules bound to it are bound again (TS 29.213 clause 5.4). -/
@[req "REQ-29212-4.5.5.12.3-004" "REQ-29212-4.5.5.12.3-005"]
def afterDefaultChange (bind : Binding) (defaultBearer : Nat) (kept : String → Bool)
    (rules : List ActiveRule) : List ActiveRule :=
  rules.map (fun a =>
    if a.bearer == defaultBearer && !kept a.rule.name then { a with bearer := bind a.rule } else a)

end FiveGLean.TS29212
