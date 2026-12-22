/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Services

/-!
# TS 29.212 clause 4.5.25: network based IP flow mobility (NBIFOM)

One IP-CAN session over two accesses. The PCRF decides whether NBIFOM applies, which mode and
which access each rule may use; the PCEF keeps the routing rule identifiers of Gx aligned with
those of GTP.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The NBIFOM mode. -/
inductive NbifomMode where
  | ueInitiated | networkInitiated
  deriving DecidableEq, Repr

/-- The PCRF decisions for a session. -/
structure NbifomSession where
  applies : Bool
  mode : NbifomMode := .ueInitiated
  defaultAccess : RoutingAccess := .threeGppEps
  ranRules : Bool := false
  deriving DecidableEq, Repr

/-- The PCRF decides whether NBIFOM applies, its mode, the default access and, in
network initiated mode only, whether RAN rule handling applies. -/
@[req "REQ-29212-4.5.25.1.1-001" "REQ-29212-4.5.25.1.1-002" "REQ-29212-4.5.25.1.1-003" "REQ-29212-4.5.25.1.1-008"]
def decideNbifom (allowed : Bool) (mode : NbifomMode) (access : RoutingAccess) (ran : Bool) :
    NbifomSession :=
  { applies := allowed, mode, defaultAccess := access, ranRules := ran && mode == .networkInitiated }

theorem ran_rules_network_only (a : Bool) (acc : RoutingAccess) (r : Bool) :
    (decideNbifom a .ueInitiated acc r).ranRules = false := by
  simp [decideNbifom]

/-- A PCC rule with its allowed access; without an explicit access it uses the default one. -/
structure AccessRule where
  name : String
  access : Option RoutingAccess := none
  /-- Packet filters, each with the NBIFOM routing rule identifier given by the PCRF. -/
  filters : List (Nat × Filter) := []
  deriving DecidableEq, Repr

/-- The access of a rule. -/
@[req "REQ-29212-4.5.25.1.2-008" "REQ-29212-4.5.25.1.2-009" "REQ-29212-4.5.25.1.1-005" "REQ-29212-4.5.25.1.2-010"]
def allowedAccess (s : NbifomSession) (r : AccessRule) : RoutingAccess :=
  r.access.getD s.defaultAccess

/-- In the UE initiated mode (and for UE requested IP flow mapping) the received routing rules
are authorized against subscription and policy, and rules are mapped one to one to routing
rules. -/
@[req "REQ-29212-4.5.25.1.1-004" "REQ-29212-4.5.25.1.1-007" "REQ-29212-4.5.25.2.5-007" "REQ-29212-4.5.25.2.6-007"]
def authorizeRouting (permitted : NbifomRule → Bool) (received : List NbifomRule) :
    List (NbifomRule × AccessRule) × List Nat :=
  ((received.filter permitted).map (fun r =>
     (r, { name := s!"nbifom-{r.id}", access := some r.access, filters := [(r.id, r.filter)] })),
   (received.filter (fun r => !permitted r)).map (·.id))

/-- Every authorized rule comes from exactly one routing rule, with its access. -/
theorem authorizeRouting_access (p : NbifomRule → Bool) (l : List NbifomRule) :
    ∀ x ∈ (authorizeRouting p l).1, x.2.access = some x.1.access := by
  intro x hx
  simp [authorizeRouting] at hx
  obtain ⟨a, _, rfl⟩ := hx
  rfl

/-- In network initiated mode every packet filter of a rule gets a routing rule identifier. -/
@[req "REQ-29212-4.5.25.1.1-006"]
def numberFilters (first : Nat) (filters : List Filter) : List (Nat × Filter) :=
  (List.range' first filters.length).zip filters

theorem numberFilters_total (n : Nat) (f : List Filter) : (numberFilters n f).map (·.2) = f := by
  unfold numberFilters
  rw [List.map_snd_zip]
  simp

/-- The PCRF may remove an access; each access keeps a rule that can use its default
bearer. -/
@[req "REQ-29212-4.5.25.1.1-009" "REQ-29212-4.5.25.1.1-010"]
def defaultBearerCovered (s : NbifomSession) (accesses : List RoutingAccess)
    (rules : List AccessRule) : Bool :=
  accesses.all (fun a => rules.any (fun r => allowedAccess s r == a))

/-- In UE initiated mode a rule created on a network request goes to the default access. -/
@[req "REQ-29212-4.5.25.1.1-011"]
def networkRequestedRule (s : NbifomSession) (name : String) : AccessRule :=
  { name, access := some s.defaultAccess }

/-! ## PCEF behaviour (clause 4.5.25.1.2) -/

/-- What the PCEF negotiates with the PCRF. -/
inductive Negotiation where
  | supportAndMode | supportAndDefaultAccess | defaultAccess
  deriving DecidableEq, Repr

/-- Negotiation on PDN connectivity over the first access, over an additional access, and on an
IP flow mobility request in UE initiated mode. -/
@[req "REQ-29212-4.5.25.1.2-001" "REQ-29212-4.5.25.1.2-002" "REQ-29212-4.5.25.1.2-003"]
def negotiate (connected : Nat) (mobilityRequest : Bool) : Negotiation :=
  if mobilityRequest then .defaultAccess
  else if connected = 0 then .supportAndMode else .supportAndDefaultAccess

/-- The routing rules over Gx are derived from the GTP ones; in network initiated mode the PCEF
keeps the mapping of the identifier in the PCC rule to that of GTP. -/
@[req "REQ-29212-4.5.25.1.2-004" "REQ-29212-4.5.25.1.2-005" "REQ-29212-4.5.25.1.2-006" "REQ-29212-4.5.25.1.2-011"]
def gtpToGx (table : List (Nat × Nat)) (gtpId : Nat) (fresh : Nat) : Nat × List (Nat × Nat) :=
  match table.find? (·.2 == gtpId) with
  | some e => (e.1, table)
  | none => (fresh, mapNbifomId table fresh gtpId)

/-- A GTP rule already known keeps its Gx identifier. -/
theorem gtpToGx_stable (table : List (Nat × Nat)) (g f : Nat) :
    (gtpToGx (gtpToGx table g f).2 g (f + 1)).1 = (gtpToGx table g f).1 := by
  unfold gtpToGx
  cases h : table.find? (·.2 == g) with
  | some e => simp [h]
  | none => simp [mapNbifomId]

/-- Modifying an existing UE requested mapping uses the identifier assigned by the PCRF for the
packet filter of the PCC rule. -/
@[req "REQ-29212-4.5.25.1.2-007"]
def pcrfAssignedId (rule : AccessRule) (filter : Filter) : Option Nat :=
  (rule.filters.find? (·.2 == filter)).map (·.1)

/-- Location, RAT type and access information may be sent per access. -/
@[req "REQ-29212-4.5.25.1.2-012" "REQ-29212-4.5.25.1.2-013"]
def accessInfoAvps (userLocation rat stratum : Option Nat) : List String :=
  incl userLocation "3GPP-User-Location-Info" ++ incl rat "RAT-Type" ++
  incl stratum "Access-Availability-Info"

/-! ## Session establishment and access changes (clauses 4.5.25.2.1 to 4.5.25.2.3) -/

/-- The initial CCR carries `NBIFOM-Support` = `NBIFOM_SUPPORTED` (1) and the requested
`NBIFOM-Mode`, besides the content of clause 4.5.1. -/
@[req "REQ-29212-4.5.25.2.1-001" "REQ-29212-4.5.25.2.1-002"]
def establishmentAvps (support : Bool) (mode : Option NbifomMode) : List String :=
  match support, mode with
  | true, some _ => ["NBIFOM-Support", "NBIFOM-Mode"]
  | _, _ => []

/-- The CC-Answer: `NBIFOM-Support` 1 or 0, the selected mode when supported, and the RAN rule
support if the network has it. -/
@[req "REQ-29212-4.5.25.2.1-003" "REQ-29212-4.5.25.2.1-004" "REQ-29212-4.5.25.2.1-005" "REQ-29212-4.5.25.2.1-006"]
def establishmentAnswer (s : NbifomSession) (networkRan : Bool) :
    Nat × Option NbifomMode × Bool :=
  (if s.applies then 1 else 0, if s.applies then some s.mode else none, networkRan)

/-- The events of an access change. -/
inductive AccessEvent where
  | addition | removal | unavailable | available
  deriving DecidableEq, Repr

/-- A handover request with the NBIFOM indication reports the added access, with IP-CAN and RAT
type, and in UE initiated mode the routing rules. -/
@[req "REQ-29212-4.5.25.2.2-001" "REQ-29212-4.5.25.2.2-002" "REQ-29212-4.5.25.2.2-003" "REQ-29212-4.5.25.2.2-009"]
def additionAvps (mode : NbifomMode) (hasRouting : Bool) : List String :=
  ["Event-Trigger", "IP-CAN-Type", "RAT-Type"] ++
  (if hasRouting && mode == .ueInitiated then ["Routing-Rule-Install"] else [])

/-- The answer to an access addition: rejected with `DIAMETER_ERROR_NBIFOM_NOT_AUTHORIZED`
(5149) for a disallowed combination; otherwise the default access, verified against the
subscription in UE initiated mode, and the rejected routing rules in `Routing-Rule-Report`. -/
structure AdditionAnswer where
  resultCode : Option Nat := none
  defaultAccess : Option RoutingAccess := none
  rejectedRules : List Nat := []
  deriving DecidableEq, Repr

@[req "REQ-29212-4.5.25.2.2-004" "REQ-29212-4.5.25.2.2-005" "REQ-29212-4.5.25.2.2-006" "REQ-29212-4.5.25.2.2-007"]
def answerAddition (s : NbifomSession) (allowed : Bool) (ueDefault : RoutingAccess)
    (subscribed : RoutingAccess → Bool) (rejected : List Nat) : AdditionAnswer :=
  if !allowed then { resultCode := some 5149 }
  else match s.mode with
    | .networkInitiated => { defaultAccess := some s.defaultAccess, rejectedRules := rejected }
    | .ueInitiated =>
      { defaultAccess := some (if subscribed ueDefault then ueDefault else s.defaultAccess),
        rejectedRules := rejected }

/-- An accepted addition always says which access is the default. -/
@[req "REQ-29212-4.5.25.2.2-008" "REQ-29212-4.5.25.2.2-010"]
theorem addition_has_default (s : NbifomSession) (u : RoutingAccess) (f) (rej : List Nat) :
    (answerAddition s true u f rej).defaultAccess.isSome = true := by
  cases h : s.mode <;> simp [answerAddition, h]

/-- Why an access goes away, as told by the PCEF. -/
inductive RemovalReason where
  | ue | interPlmnNoSupport
  deriving DecidableEq, Repr

/-- The report of a removed access: the affected rules, still `ACTIVE`, with `NO_BEARER_BOUND`
when the UE removes the access or `NO_NBIFOM_SUPPORT` after an inter PLMN change. -/
@[req "REQ-29212-4.5.25.2.3.1-001" "REQ-29212-4.5.25.2.3.1-002" "REQ-29212-4.5.25.2.3.1-003" "REQ-29212-4.5.25.2.3.1-004"]
def removalReport (reason : RemovalReason) (affected : List String) :
    AccessEvent × List String × Bool × String :=
  (.removal, affected, true,
   match reason with | .ue => "NO_BEARER_BOUND" | .interPlmnNoSupport => "NO_NBIFOM_SUPPORT")

@[req "REQ-29212-4.5.25.2.3.1-005" "REQ-29212-4.5.25.2.3.1-006" "REQ-29212-4.5.25.2.3.1-007"]
theorem removalReport_active (r : RemovalReason) (a : List String) :
    (removalReport r a).2.2.1 = true := rfl

/-- The PCRF modifies or removes the affected rules; after an inter PLMN change it sends no
NBIFOM related AVP. -/
@[req "REQ-29212-4.5.25.2.3.1-008" "REQ-29212-4.5.25.2.3.1-009"]
def removalAnswerAvps (reason : RemovalReason) (avps : List String) : List String :=
  match reason with
  | .ue => avps
  | .interPlmnNoSupport => avps.filter (fun a => !a.startsWith "NBIFOM" && a != "Default-Access")

/-- The PCRF may remove one access, by `Removal-Of-Access` 0 and its IP-CAN type; the PCEF then
deletes the rules of that access and starts the removal procedure. -/
@[req "REQ-29212-4.5.25.2.3.2-001" "REQ-29212-4.5.25.2.3.2-002" "REQ-29212-4.5.25.2.3.2-003"]
def removeAccess (s : NbifomSession) (access : RoutingAccess) (rules : List AccessRule) :
    Nat × List AccessRule × Bool :=
  (0, rules.filter (fun r => allowedAccess s r != access), true)

/-! ## Rule changes in network initiated mode (clause 4.5.25.2.4) -/

/-- The PCRF moves flows to another access by sending the updated rules with their new access
and routing rule identifiers. -/
@[req "REQ-29212-4.5.25.2.4-001" "REQ-29212-4.5.25.2.4-002" "REQ-29212-4.5.25.2.4-004" "REQ-29212-4.5.25.2.4-005"]
def moveFlows (target : RoutingAccess) (names : List String) (rules : List AccessRule) :
    List AccessRule :=
  rules.map (fun r => if names.contains r.name then { r with access := some target } else r)

/-- Creating or modifying installs rules with the access and identifiers; deleting removes them
by name. -/
@[req "REQ-29212-4.5.25.2.4-006" "REQ-29212-4.5.25.2.4-009"]
def networkRuleChange (install : List AccessRule) (remove : List String)
    (rules : List AccessRule) : List AccessRule :=
  rules.filter (fun r => !remove.contains r.name && !install.any (·.name == r.name)) ++ install

/-- The PCEF derives the GTP routing rules from the PCC rules, keeps the identifier mapping and
binds the rule in its allowed access. -/
@[req "REQ-29212-4.5.25.2.4-003" "REQ-29212-4.5.25.2.4-007" "REQ-29212-4.5.25.2.4-008"]
def gxToGtp (s : NbifomSession) (rules : List AccessRule) : List (Nat × RoutingAccess) :=
  rules.flatMap (fun r => r.filters.map (fun f => (f.1, allowedAccess s r)))

/-- The UE may reject a routing rule; the PCEF reports the rule with the cause from GTP. -/
@[req "REQ-29212-4.5.25.2.4-010" "REQ-29212-4.5.25.2.4-011"]
def ueRejection (rule : String) (gtpCause : Nat) : RuleReport :=
  { names := [rule], active := false, failure := some (.other gtpCause) }

/-! ## UE initiated changes (clauses 4.5.25.2.5 and 4.5.25.2.6) -/

/-- A UE request about routing rules (or IP flow mappings). -/
inductive MappingRequest where
  | create (rules : List NbifomRule)
  | modify (rules : List NbifomRule)
  | delete (ids : List Nat)
  | defaultAccess (access : RoutingAccess)
  deriving DecidableEq, Repr

/-- The CCR with `ROUTING_RULE_CHANGE`: installs for new and changed rules, removals by
identifier, and the chosen default access. -/
@[req "REQ-29212-4.5.25.2.5-001" "REQ-29212-4.5.25.2.5-002" "REQ-29212-4.5.25.2.5-003" "REQ-29212-4.5.25.2.5-005"]
def mappingAvps : MappingRequest → List String
  | .create _ => ["Event-Trigger", "Routing-Rule-Install"]
  | .modify _ => ["Event-Trigger", "Routing-Rule-Install"]
  | .delete _ => ["Event-Trigger", "Routing-Rule-Remove"]
  | .defaultAccess _ => ["Event-Trigger", "Default-Access"]

/-- The identifiers in the request are those the PCEF mapped to the GTP identifiers, and a new
mapping gets a new one. -/
@[req "REQ-29212-4.5.25.2.5-004" "REQ-29212-4.5.25.2.5-006" "REQ-29212-4.5.25.2.6-002" "REQ-29212-4.5.25.2.6-003"]
def requestIds (table : List (Nat × Nat)) (gtpIds : List Nat) : List Nat :=
  gtpIds.filterMap (fun g => (table.find? (·.2 == g)).map (·.1))

/-- The same for UE requested IP flow mappings: the trigger, the installs for created,
modified and re-accessed mappings (with `IP-CAN-Type` when there is no rule over Gx yet), the
removals by identifier. -/
@[req "REQ-29212-4.5.25.2.6-001" "REQ-29212-4.5.25.2.6-004" "REQ-29212-4.5.25.2.6-005" "REQ-29212-4.5.25.2.6-006"]
def flowMappingAvps (hasGxRule : Bool) : MappingRequest → List String
  | .modify _ => ["Event-Trigger", "Routing-Rule-Install"] ++ (if hasGxRule then [] else ["IP-CAN-Type"])
  | r => mappingAvps r

/-- A PCC rule with its access and, when it was created by a routing rule, that rule's
identifier. -/
structure BoundRule where
  rule : AccessRule
  createdBy : Option Nat := none
  precedence : Nat := 0
  deriving DecidableEq, Repr

/-- The PCC rule derived from a new routing rule: its filter and precedence, the QoS of local
policy, its access. -/
@[req "REQ-29212-4.5.25.2.5-009" "REQ-29212-4.5.25.2.6-009" "REQ-29212-4.5.25.2.5-008" "REQ-29212-4.5.25.2.6-008"]
def derivedRule (r : NbifomRule) : BoundRule :=
  { rule := { name := s!"nbifom-{r.id}", access := some r.access, filters := [(r.id, r.filter)] },
    createdBy := some r.id, precedence := r.precedence }

/-- Creation: reuse the installed rule with a matching filter, changing only its access, or
derive a new one. -/
@[req "REQ-29212-4.5.25.2.5-014" "REQ-29212-4.5.25.2.5-015" "REQ-29212-4.5.25.2.6-014" "REQ-29212-4.5.25.2.6-015"]
def onCreate (r : NbifomRule) (rules : List BoundRule) : BoundRule :=
  match rules.find? (fun b => b.rule.filters.any (·.2 == r.filter)) with
  | some b => { b with rule := { b.rule with access := some r.access } }
  | none => derivedRule r

/-- The answer installs the rule with the new access, or for a removal removes the rule the
routing rule created, otherwise only its allowed access. -/
inductive AccessAction where
  | install (rule : AccessRule)
  | remove (name : String)
  deriving DecidableEq, Repr

@[req "REQ-29212-4.5.25.2.5-010" "REQ-29212-4.5.25.2.5-012" "REQ-29212-4.5.25.2.5-016" "REQ-29212-4.5.25.2.5-018"]
def installAction (b : BoundRule) : AccessAction := .install b.rule

/-- Modification updates the rule of the routing rule with the new access. -/
@[req "REQ-29212-4.5.25.2.5-011" "REQ-29212-4.5.25.2.5-017" "REQ-29212-4.5.25.2.6-011" "REQ-29212-4.5.25.2.6-012"]
def onModify (r : NbifomRule) (b : BoundRule) : AccessAction :=
  .install { b.rule with access := some r.access }

@[req "REQ-29212-4.5.25.2.5-013" "REQ-29212-4.5.25.2.5-019" "REQ-29212-4.5.25.2.5-020" "REQ-29212-4.5.25.2.5-021"]
def onDelete (id : Nat) (b : BoundRule) : AccessAction :=
  if b.createdBy = some id then .remove b.rule.name else .install { b.rule with access := none }

/-- A rule created by the deleted routing rule is removed; another one loses its access. -/
@[req "REQ-29212-4.5.25.2.6-013" "REQ-29212-4.5.25.2.6-020" "REQ-29212-4.5.25.2.6-021" "REQ-29212-4.5.25.2.6-022"]
theorem onDelete_created (b : BoundRule) (i : Nat) (h : b.createdBy = some i) :
    onDelete i b = .remove b.rule.name := by
  simp [onDelete, h]

/-- The answer for a derived rule installs it with its access. -/
@[req "REQ-29212-4.5.25.2.6-010" "REQ-29212-4.5.25.2.6-016"]
theorem derived_install (r : NbifomRule) :
    installAction (derivedRule r) = .install (derivedRule r).rule := rfl

/-- For a routing rule identifier given by the PCRF: a rule with one filter moves as a whole;
otherwise the named filter moves to its own rule with the new access and the rest keep the old
one. -/
@[req "REQ-29212-4.5.25.2.6-017" "REQ-29212-4.5.25.2.6-018" "REQ-29212-4.5.25.2.6-019"]
def splitByFilter (id : Nat) (newAccess : RoutingAccess) (r : AccessRule) : List AccessRule :=
  if r.filters.length ≤ 1 then [{ r with access := some newAccess }]
  else [{ r with filters := r.filters.filter (·.1 != id) },
        { name := r.name ++ "-moved", access := some newAccess,
          filters := r.filters.filter (·.1 == id) }]

/-- The default access asked by the UE is checked against the subscription and reported back,
then the PCEF answers the UE and binds in the allowed access. -/
@[req "REQ-29212-4.5.25.2.5-022" "REQ-29212-4.5.25.2.5-023" "REQ-29212-4.5.25.2.5-024" "REQ-29212-4.5.25.2.6-023"]
def answerDefaultAccess (s : NbifomSession) (requested : RoutingAccess)
    (subscribed : RoutingAccess → Bool) : NbifomSession :=
  if subscribed requested then { s with defaultAccess := requested } else s

/-! ## Availability, access information, usage (clauses 4.5.25.2.7 to 4.5.25.2.10) -/

/-- An access becomes unavailable or available again: the trigger, the access type and the
reason. -/
@[req "REQ-29212-4.5.25.2.7-001" "REQ-29212-4.5.25.2.7-002" "REQ-29212-4.5.25.2.7-004" "REQ-29212-4.5.25.2.7-005"]
def availabilityReport (up : Bool) (access : RoutingAccess) (reason : Nat) :
    AccessEvent × RoutingAccess × Nat :=
  (if up then .available else .unavailable, access, reason)

/-- The PCRF may then move the rules or remove them. -/
@[req "REQ-29212-4.5.25.2.7-003" "REQ-29212-4.5.25.2.7-006"]
def onAvailability (up : Bool) (other : RoutingAccess) (s : NbifomSession)
    (access : RoutingAccess) (rules : List AccessRule) : List AccessRule :=
  if up then rules
  else rules.map (fun r => if allowedAccess s r == access then { r with access := some other } else r)

/-- To report access network information the PCRF first asks on the 3GPP access, and only then
on the non-3GPP access. -/
@[req "REQ-29212-4.5.25.2.8-001" "REQ-29212-4.5.25.2.8-002"]
def netLocAccess (threeGppSupported : Bool) : RoutingAccess :=
  if threeGppSupported then .threeGppEps else .non3GppEps

/-- The SPR may give a total allowed usage per monitoring key, and with NBIFOM one key per
access; the PCRF puts the key in the rule of that access. -/
@[req "REQ-29212-4.5.25.2.9-001" "REQ-29212-4.5.25.2.9-002" "REQ-29212-4.5.25.2.9-003"]
def accessMonitoring (keys : RoutingAccess → Option (String × Nat)) (access : RoutingAccess)
    (r : Rule) : Rule × Option Nat :=
  match keys access with
  | some (k, limit) => ({ r with monitoringKey := some k }, some limit)
  | none => (r, none)

/-- A resource request and a routing rule for the same filter in one request are handled by the
routing rule procedure of the mode; a resource request from the default access alone uses the
UE initiated resource modification. -/
@[req "REQ-29212-4.5.25.2.10-001" "REQ-29212-4.5.25.2.10-002"]
def combinedClause (mode : NbifomMode) (withRouting : Bool) : String :=
  if !withRouting then "4.5.1"
  else match mode with
    | .ueInitiated => "4.5.25.2.5"
    | .networkInitiated => "4.5.25.2.6"

/-- The PCRF derives a rule with the default access, and provides it as the routing rule
procedure does. -/
@[req "REQ-29212-4.5.25.2.10-003" "REQ-29212-4.5.25.2.10-004"]
def defaultAccessRule (s : NbifomSession) (name : String) : AccessAction :=
  .install (networkRequestedRule s name)

end FiveGLean.TS29212
