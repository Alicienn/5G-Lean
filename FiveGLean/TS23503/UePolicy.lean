/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24526.Proofs

/-!
# TS 23.503 clauses 6.1.2.2, 6.6.1 and 6.6.2: UE policy information, ANDSP and URSP

How the PCF builds and delivers UE policy, how the UE stores it, and the structure and
evaluation of URSP rules. The evaluation is that of TS 24.526 (`FiveGLean.TS24526`): the
architecture statements about the order of evaluation are proved of that model.
-/

namespace FiveGLean.TS23503.Ue

open FiveGLean.Spec
open FiveGLean.TS24526
open FiveGLean.Core (Bytes)
open FiveGLean.TS24501.IE.Common2 (AccessType)

/-! ## The policy information (6.1.2.2.1) -/

/-- The kinds of UE policy information. -/
inductive PolicyKind where
  | andsp | ursp | v2x | proSe | a2x | ranging | nonSeamlessOffload | relayOffload
  deriving DecidableEq, Repr

/-- The 5GC can provide policy information from the PCF to the UE, through the AMF over N15
and N1. -/
@[req "REQ-23503-6.1.2.2.1-001" "REQ-23503-6.1.2.2.1-010"]
def deliveryPath : List (String × String × String) :=
  [("PCF", "N15", "AMF"), ("AMF", "N1", "UE")]

/-- The AMF forwards the UE policy of the PCF without changing it. -/
@[req "REQ-23503-6.1.2.2.1-011"]
def amfForward (container : List UInt8) : List UInt8 := container

theorem amfForward_unchanged (c : List UInt8) : amfForward c = c := rfl

/-- The offload indications of the policy: the matching traffic goes outside of a PDU
session to non-3GPP access, or through a ProSe layer-3 relay only when the indication is
there. -/
@[req "REQ-23503-6.1.2.2.1-002" "REQ-23503-6.1.2.2.1-003" "REQ-23503-6.1.2.2.1-004"]
def viaRelayOutsideSession (relayOffloadIndication : Bool) : Bool := relayOffloadIndication

theorem no_relay_without_indication : viaRelayOutsideSession false = false := rfl

/-- ANDSP and URSP may be preconfigured in the UE or provisioned by the PCF; a
preconfigured policy applies only while none of the same type came from the PCF. -/
@[req "REQ-23503-6.1.2.2.1-005" "REQ-23503-6.1.2.2.1-006"]
def effectivePolicy {α : Type} (preconfigured fromPcf : Option α) : Option α :=
  fromPcf.or preconfigured

theorem pcf_replaces_preconfigured {α : Type} (p q : α) :
    effectivePolicy (some p) (some q) = some q := rfl

theorem preconfigured_until_pcf {α : Type} (p : α) :
    effectivePolicy (some p) none = some p := rfl

/-- Roaming: the V-PCF retrieves the UE policy information from the H-PCF, and gives it the
application guidance on VPLMN specific URSP determination. -/
@[req "REQ-23503-6.1.2.2.1-007" "REQ-23503-6.1.2.2.1-008"]
def vPcfExchange (guidance : List String) : String × List String := ("N24/Npcf", guidance)

/-- A UE without support for VPLMN specific rules may still get an updated URSP from the
H-PCF when it registers in a VPLMN. -/
@[req "REQ-23503-6.1.2.2.1-009"]
def urspUpdateOnVplmn (supportsVps : Bool) (operatorWants : Bool) : Option String :=
  if operatorWants then some (if supportsVps then "VPS URSP" else "URSP") else none

/-- What the PCF does after a failed delivery: arm the connectivity state trigger, and retry
when the UE is connected. -/
inductive Delivery where
  | delivered | waitingConnected | retry
  deriving DecidableEq, Repr

/-- Delivery state after an event. -/
@[req "REQ-23503-6.1.2.2.1-012" "REQ-23503-6.1.2.2.1-013"]
def deliveryStep (s : Delivery) : String → Delivery
  | "failure" => .waitingConnected
  | "cmConnected" => if s = .waitingConnected then .retry else s
  | _ => s

theorem retry_after_failure (s : Delivery) :
    deliveryStep (deliveryStep s "failure") "cmConnected" = .retry := rfl

/-! ### Evaluating URSP: the order of TS 24.526 -/

/-- Local configuration that asks for non seamless offload or a relay is used at once,
without evaluating the URSP rules. -/
@[req "REQ-23503-6.1.2.2.1-014"]
theorem local_offload_skips_ursp (e : Env) (forced : TS24526.Route) (stages : List Stage) :
    e.route (some forced) stages = some forced := rfl

/-- Otherwise the order is: the rules other than the match-all one, then local configuration,
then the match-all rule, as TS 24.526 defines it (`stagesUe`). -/
@[req "REQ-23503-6.1.2.2.1-015"]
def selectionOrder (u : List TS24526.Rule) : List Stage := stagesUe u

theorem selectionOrder_is_24526 (u : List TS24526.Rule) :
    selectionOrder u = [.rules u, .localConfig, .default u] := rfl

/-- A rule other than the match-all one that applies to the traffic and gives a route is
used before local configuration and the match-all rule. -/
@[req "REQ-23503-6.1.2.2.1-016"]
theorem matching_rule_first (e : Env) (u : List TS24526.Rule) (r : TS24526.Route)
    (h : e.stageRoute (.rules u) = some r) : e.select (selectionOrder u) = some r := by
  simp [Env.select, selectionOrder, stagesUe, h]

/-- Without an applicable rule local configuration is applied. -/
@[req "REQ-23503-6.1.2.2.1-017"]
theorem local_config_second (e : Env) (u : List TS24526.Rule) (r : TS24526.Route)
    (h : e.stageRoute (.rules u) = none) (hl : e.localRoute = some r) :
    e.select (selectionOrder u) = some r := by
  have h2 : e.stageRoute .localConfig = e.localRoute := rfl
  simp [Env.select, selectionOrder, stagesUe, h, h2, hl]

/-- When local configuration is not there, or its PDU session is rejected, the match-all rule
decides. -/
@[req "REQ-23503-6.1.2.2.1-018" "REQ-23503-6.1.2.2.1-019"]
theorem match_all_last (e : Env) (u : List TS24526.Rule)
    (h : e.stageRoute (.rules u) = none) (hl : e.localRoute = none) :
    e.select (selectionOrder u) = e.stageRoute (.default u) := by
  have h2 : e.stageRoute .localConfig = e.localRoute := rfl
  cases hd : e.stageRoute (.default u) <;>
    simp [Env.select, selectionOrder, stagesUe, h, h2, hl, hd]

/-- The UE examines its URSP rules for its existing PDU sessions: a session that no rule's
descriptor matches is a candidate for release. -/
@[req "REQ-23503-6.1.2.2.1-020" "REQ-23503-6.1.2.2.1-021"]
def releasable (ctx : Ctx) (app : AppInfo) (u : List TS24526.Rule) (s : Session) : Bool :=
  !(u.any fun r => (r.rsds).any fun d => sessionMatches ctx app d s)

theorem releasable_no_rules (c : Ctx) (a : AppInfo) (s : Session) : releasable c a [] s = true :=
  rfl

/-- One multi-homed routing rule: traffic matching a destination prefix of the given length
uses the given source prefix. -/
structure RoutingRule where
  prefixLength : Nat
  destination : Nat
  sourcePrefix : Nat
  deriving DecidableEq, Repr

/-- Keep the rule with the longer destination prefix. -/
def longer (best : Option RoutingRule) (r : RoutingRule) : Option RoutingRule :=
  match best with
  | none => some r
  | some b => if b.prefixLength < r.prefixLength then some r else some b

/-- With several IPv6 prefixes in a session, the multi-homed routing rules of TS 23.501 choose
the source prefix of the application: the longest matching rule. -/
@[req "REQ-23503-6.1.2.2.1-022"]
def choosePrefix (rules : List RoutingRule) (matching : Nat → Bool) : Option Nat :=
  ((rules.filter fun r => matching r.destination).foldl longer none).map (·.sourcePrefix)

#guard choosePrefix [⟨32, 1, 10⟩, ⟨64, 1, 20⟩] (· == 1) == some 20
#guard choosePrefix [⟨32, 1, 10⟩] (· == 2) == none

/-- The PCF may subscribe to WLAN performance analytics and update the WLANSP rules on a
notification. -/
@[req "REQ-23503-6.1.2.2.1-023" "REQ-23503-6.1.2.2.1-024"]
def onWlanNotification (worst : List String) (rules : List (String × Nat)) :
    List (String × Nat) :=
  rules.filter fun r => !worst.contains r.1

/-- Spending limits may make the PCF install, update or delete URSP rules. -/
@[req "REQ-23503-6.1.2.2.1-025"]
inductive UrspOperation where
  | install (ruleId : Nat) | update (ruleId : Nat) | delete (ruleId : Nat)
  deriving DecidableEq, Repr

/-! ## Distribution and storage (6.1.2.2.2) -/

/-- UE policy is provided when the UE policy association is established or modified. -/
@[req "REQ-23503-6.1.2.2.2-001"]
def providesOn : List String := ["UE Policy Association Establishment",
  "UE Policy Association Modification"]

/-- The operator's policy depends on inputs such as the UE location and the time of day. -/
@[req "REQ-23503-6.1.2.2.2-002"]
def policyFor (rule : Nat → Nat → Bool) (location hour : Nat) : Bool := rule location hour

/-- A policy section: its identifier and the rules it holds; `none` rules mean the PSI
alone, which removes the section. -/
@[req "REQ-23503-6.1.2.2.2-003"]
structure Section where
  psi : Nat
  content : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The UE's stored sections. -/
abbrev Store := List (Nat × List UInt8)

/-- The UE applies one received section: the stored one with the same PSI is replaced, and
removed when the received information has only the PSI. -/
@[req "REQ-23503-6.1.2.2.2-004" "REQ-23503-6.1.2.2.2-005"]
def applySection (st : Store) (s : Section) : Store :=
  match s.content with
  | some c => (s.psi, c) :: st.filter (·.1 != s.psi)
  | none => st.filter (·.1 != s.psi)

theorem applySection_psi_only (st : Store) (p : Nat) :
    (applySection st ⟨p, none⟩).lookup p = none := by
  simp only [applySection]
  induction st with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = p
    · rw [List.filter_cons_of_neg (by simp [h])]
      exact ih
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]
      rw [List.lookup_cons]
      have : (p == x.1) = false := beq_false_of_ne fun e => h e.symm
      simp only [this]
      exact ih

theorem applySection_replaces (st : Store) (p : Nat) (c : List UInt8) :
    (applySection st ⟨p, some c⟩).lookup p = some c := by
  simp [applySection]

/-- When the stored policies exceed the maximum, the UE may remove earlier stored ones. -/
@[req "REQ-23503-6.1.2.2.2-006" "REQ-23503-6.6.2.2.2-008"]
def evict (max : Nat) (st : Store) : Store := st.take max

theorem evict_bound (m : Nat) (st : Store) : (evict m st).length ≤ m := List.length_take_le ..

/-- What the UE indicates to the PCF. -/
@[req "REQ-23503-6.1.2.2.2-007" "REQ-23503-6.1.2.2.2-009" "REQ-23503-6.1.2.2.2-010"
  "REQ-23503-6.1.2.2.2-011"]
structure UeIndications where
  andsp : Option Bool := none
  osId : Option String := none
  urspInEps : Option Bool := none
  enforcementReporting : Option Bool := none
  vpsUrsp : Option Bool := none
  pei : Option String := none
  deriving DecidableEq, Repr

/-- The PCF takes ANDSP support into account: a UE that says it does not support ANDSP gets
none. -/
@[req "REQ-23503-6.1.2.2.2-008" "REQ-23503-6.1.2.2.2-013"]
def provisionAndsp (ue : UeIndications) (operatorHasAndsp : Bool) : Bool :=
  operatorHasAndsp && ue.andsp != some false

theorem no_andsp_without_support (u : UeIndications) (h : u.andsp = some false) (b : Bool) :
    provisionAndsp u b = false := by
  simp [provisionAndsp, h]

/-- The PCF takes the URSP enforcement reporting capability into account. -/
@[req "REQ-23503-6.1.2.2.2-012"]
def askReports (ue : UeIndications) (operatorWants : Bool) : Bool :=
  operatorWants && ue.enforcementReporting == some true

/-- The UE may trigger an initial registration with its stored PSIs to ask for
synchronization. -/
@[req "REQ-23503-6.1.2.2.2-014"]
def registrationPsis (st : Store) : List Nat := st.map (·.1)

/-- Roaming: the V-PCF forwards the PSIs of the home PLMN given by the UE to the H-PCF. -/
@[req "REQ-23503-6.1.2.2.2-015"]
def forwardPsis (psis : List (String × Nat)) (hplmn : String) : List Nat :=
  (psis.filter (·.1 == hplmn)).map (·.2)

theorem forwardPsis_home (p : List (String × Nat)) (h : String) (n : Nat) (m : (h, n) ∈ p) :
    n ∈ forwardPsis p h :=
  List.mem_map.2 ⟨(h, n), List.mem_filter.2 ⟨m, by simp⟩, rfl⟩

/-- The PCF finds the operating system of the UE from the OS Id the UE provided, else from
the PEI given by the AMF. -/
@[req "REQ-23503-6.1.2.2.2-016"]
def operatingSystem (fromPei : String → Option String) (ue : UeIndications) : Option String :=
  ue.osId.or (ue.pei.bind fromPei)

/-- The list of tuples of VPLMN and the PSIs associated with it that the UE stores. -/
abbrev Tuples := List (String × List Nat)

/-- The PCF adds, updates or removes tuples, or replaces the whole list. -/
inductive TupleCommand where
  | set (vplmn : String) (psis : List Nat)
  | remove (vplmn : String)
  | replaceAll (all : Tuples)
  deriving Repr

/-- The UE applies the command of the PCF. -/
@[req "REQ-23503-6.1.2.2.2-017" "REQ-23503-6.1.2.2.2-018"]
def applyTuples (t : Tuples) : TupleCommand → Tuples
  | .set v p => (v, p) :: t.filter (·.1 != v)
  | .remove v => t.filter (·.1 != v)
  | .replaceAll a => a

theorem replaceAll_replaces (t a : Tuples) : applyTuples t (.replaceAll a) = a := rfl

/-- The UE may request the V2X, ProSe, A2X and ranging policies itself after
registration. -/
@[req "REQ-23503-6.1.2.2.2-019" "REQ-23503-6.1.2.2.2-020" "REQ-23503-6.1.2.2.2-021"
  "REQ-23503-6.1.2.2.2-022"]
def ueTriggeredProvisioning : List (PolicyKind × String) :=
  [(.v2x, "TS 23.287 6.2.4"), (.proSe, "TS 23.304 6.2.4"), (.a2x, "TS 23.256 6.3.2.3"),
    (.ranging, "TS 23.586 6.2.4")]

/-! ## URSP provisioning in EPS (6.1.2.2.3) -/

/-- The situations in EPS in which the PCF for the UE may have to update the URSP. -/
@[req "REQ-23503-6.1.2.2.3-001" "REQ-23503-6.1.2.2.3-002" "REQ-23503-6.1.2.2.3-003"
  "REQ-23503-6.1.2.2.3-004"]
inductive EpsReason where
  | firstAttachOrHandover | pendingGuidance | conditionsAtAttach | operatorPolicyChanged
  | newGuidance | conditionsChanged
  deriving DecidableEq, Repr

/-- Whether an EPS situation needs an update of the URSP of the UE. -/
@[req "REQ-23503-6.1.2.2.3-005" "REQ-23503-6.1.2.2.3-006"]
def epsNeedsUpdate (reason : EpsReason) (rulesDiffer : Bool) : Bool :=
  match reason with
  | .firstAttachOrHandover => rulesDiffer
  | .pendingGuidance | .conditionsAtAttach | .operatorPolicyChanged | .newGuidance
  | .conditionsChanged => rulesDiffer

/-! ## VPLMN specific URSP rules (6.1.2.2.4) -/

/-- The match of the VPLMN ID of a rule: specific MCC and MNC, a wildcard, or a rule that is
not VPLMN specific. -/
inductive VplmnMatch where
  | specific | wildcard | notVplmnSpecific
  deriving DecidableEq, Repr

/-- The evaluation rank: specific first, then wildcard, then the other rules. -/
def VplmnMatch.rank : VplmnMatch → Nat
  | .specific => 0
  | .wildcard => 1
  | .notVplmnSpecific => 2

/-- A rule with its VPLMN ID form and the precedence the H-PCF gives it. -/
structure VpsRule where
  vplmnIds : List (Option Nat × Option Nat) := []
  precedence : Nat
  deriving DecidableEq, Repr

/-- The form of a list of VPLMN IDs, where `none` is a wildcard MCC or MNC. -/
@[req "REQ-23503-6.1.2.2.4-007"]
def vplmnMatchOf (l : List (Option Nat × Option Nat)) : VplmnMatch :=
  if l.isEmpty then .notVplmnSpecific
  else if l.all fun i => i.1.isSome && i.2.isSome then .specific
  else .wildcard

/-- The H-PCF may provision VPLMN specific rules, using the application guidance of the
VPLMN or of the UDR as input. -/
@[req "REQ-23503-6.1.2.2.4-001" "REQ-23503-6.1.2.2.4-002" "REQ-23503-6.1.2.2.4-003"]
def composeVpsRules (guidance : List VpsRule) (existing : List VpsRule) : List VpsRule :=
  existing ++ guidance

/-- The NEF of the HPLMN may authorize a request for a GPSI or external group and map it to
a SUPI or internal group before storing it in the UDR. -/
@[req "REQ-23503-6.1.2.2.4-004"]
def nefStore (authorized : String → Bool) (supiOf : String → Option Nat) (gpsi : String) :
    Option Nat :=
  if authorized gpsi then supiOf gpsi else none

/-- The application guidance may name the VPLMNs where the parameters apply. -/
@[req "REQ-23503-6.1.2.2.4-005"]
def guidanceApplies (vplmns : List Nat) (current : Nat) : Bool :=
  vplmns.isEmpty || vplmns.contains current

/-- The V-PCF without the LBO information, or wanting to know its changes, sends the
trigger that reports it. -/
@[req "REQ-23503-6.1.2.2.4-006"]
def lboTrigger (hasLboInfo wantsChanges : Bool) : Option String :=
  if !hasLboInfo || wantsChanges then some "LBO_INFO" else none

/-- The H-PCF assigns precedence values so that the UE checks specific VPLMN IDs before
wildcarded ones, and those before rules that are not VPLMN specific. Lower values are
checked first. -/
def assignPrecedence (r : VpsRule) : VpsRule :=
  { r with precedence := (vplmnMatchOf r.vplmnIds).rank * 1000 + min r.precedence 999 }

@[req "REQ-23503-6.1.2.2.4-008" "REQ-23503-6.1.2.2.4-009"]
theorem assigned_order (a b : VpsRule)
    (h : (vplmnMatchOf a.vplmnIds).rank < (vplmnMatchOf b.vplmnIds).rank) :
    (assignPrecedence a).precedence < (assignPrecedence b).precedence := by
  have h1 := Nat.min_le_right a.precedence 999
  unfold assignPrecedence
  dsimp only
  omega

/-! ## ANDSP (6.6.1) -/

/-- The content of an access network discovery and selection policy. -/
@[req "REQ-23503-6.6.1.1-005" "REQ-23503-6.6.1.1-006"]
structure Andsp where
  wlanSelectionPolicies : List (List Nat)
  n3iwfSelection : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The policy is optional; in this release it has only WLAN selection rules, and at least
one. -/
@[req "REQ-23503-6.6.1.1-001" "REQ-23503-6.6.1.1-002"]
def Andsp.valid (a : Andsp) : Bool :=
  !a.wlanSelectionPolicies.isEmpty && a.wlanSelectionPolicies.all (!·.isEmpty)

/-- A selected WLAN may serve direct offload, or registering to 5GC over non-3GPP
access. -/
@[req "REQ-23503-6.6.1.1-003"]
inductive WlanUse where
  | directOffload | registration5gc
  deriving DecidableEq, Repr

/-- A UE that supports non-3GPP access to 5GC supports ANDSP. -/
@[req "REQ-23503-6.6.1.1-004"]
def supportsAndsp (supportsNon3gpp5gc supportsAndspAnyway : Bool) : Bool :=
  supportsNon3gpp5gc || supportsAndspAnyway

theorem non3gpp_implies_andsp (b : Bool) : supportsAndsp true b = true := rfl

/-- Where WLANSP rules can come from. -/
inductive Source where
  | hplmn | vplmn | subscribedSnpn | registeredSnpn | credentialHolder | via3gpp
  deriving DecidableEq, Repr

/-- The kinds of UE that hold WLANSP rules. -/
inductive Device where
  | plmnUe | snpnUe | n5cw
  deriving DecidableEq, Repr

/-- Which sources provision each kind of device: a UE outside SNPN access mode by the HPLMN
and, when roaming, the VPLMN; an SNPN enabled UE by its SNPNs or the credential holder; a
N5CW device by what it received. -/
@[req "REQ-23503-6.6.1.2-001" "REQ-23503-6.6.1.2-002" "REQ-23503-6.6.1.2-003"]
def sourcesFor (d : Device) (roaming : Bool) : List Source :=
  match d with
  | .plmnUe => if roaming then [.hplmn, .vplmn] else [.hplmn]
  | .snpnUe => [.subscribedSnpn, .registeredSnpn, .credentialHolder]
  | .n5cw => [.via3gpp]

/-- A roaming UE may have rules of both the VPLMN and the HPLMN; it is then neither in SNPN
access mode nor a N5CW device. -/
@[req "REQ-23503-6.6.1.3-006"]
theorem roaming_rules_both (d : Device) (h : .vplmn ∈ sourcesFor d true) : d = .plmnUe := by
  cases d <;> simp [sourcesFor] at h ⊢

/-- A WLAN as the UE sees it. -/
structure Wlan where
  ssid : String
  homeInterworking : Bool
  attributes : List String := []
  deriving DecidableEq, Repr

/-- The UE applies the procedure when it has WLANSP rules and either valid credentials or an
N5CW device's configuration. -/
@[req "REQ-23503-6.6.1.3-001" "REQ-23503-6.6.1.3-002"]
def appliesProcedure (hasRules validCredentials : Bool) : Bool := hasRules && validCredentials

/-- With the HomeNetwork attribute set the group of criteria applies to the WLANs that
directly interwork with the home operator, else to all available ones. -/
@[req "REQ-23503-6.6.1.3-003" "REQ-23503-6.6.1.3-004"]
def candidateWlans (homeNetworkSet : Bool) (ws : List Wlan) : List Wlan :=
  if homeNetworkSet then ws.filter (·.homeInterworking) else ws

theorem candidateWlans_home (ws : List Wlan) : ∀ w ∈ candidateWlans true ws,
    w.homeInterworking = true := by
  intro w hw
  exact (List.mem_filter.1 hw).2

theorem candidateWlans_all (ws : List Wlan) : candidateWlans false ws = ws := rfl

/-- The UE may have to query a WLAN to discover its attributes. -/
@[req "REQ-23503-6.6.1.3-005"]
def discoverAttributes (query : String → List String) (w : Wlan) : Wlan :=
  { w with attributes := w.attributes ++ query w.ssid }

/-! ## Structure of URSP rules (6.6.2.1) -/

/-- The descriptor's SSC mode, S-NSSAI, DNN and PDU session type are those of the session
it routes to. -/
@[req "REQ-23503-6.6.2.1-001" "REQ-23503-6.6.2.1-002" "REQ-23503-6.6.2.1-003"
  "REQ-23503-6.6.2.1-006"]
theorem session_satisfies_descriptor (x : Ctx) (a : AppInfo) (r : Rsd) (s : Session)
    (h : sessionMatches x a r s = true) :
    r.ssc.all (· == s.ssc) = true ∧
      (r.snssais.isEmpty = true ∨ s.snssai.any r.snssais.contains = true) ∧
      (r.dnns.isEmpty = true ∨ s.dnn.any r.dnns.contains = true) ∧
      r.pduType.all (typeMatches · s) = true := by
  simp only [sessionMatches, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.2⟩

/-- With DNN selection in the descriptor the UE requests one of its DNNs instead of the
application's one; without it, the application's DNN. -/
@[req "REQ-23503-6.6.2.1-004" "REQ-23503-6.6.2.1-005"]
def requestedDnn (descriptorDnns : List Bytes) (applicationDnn : Option Bytes) :
    List (Option Bytes) :=
  if descriptorDnns.isEmpty then [applicationDnn] else descriptorDnns.map some

theorem requestedDnn_without_component (d : Option Bytes) : requestedDnn [] d = [d] := rfl

/-- The offload indications exclude every other component. -/
@[req "REQ-23503-6.6.2.1-007" "REQ-23503-6.6.2.1-009"]
def offloadAlone (r : Rsd) : Bool :=
  (!r.has 0x20 && !r.has 0x81) || r.comps.length == 1

/-- Without the relay offload and multi path indications the traffic of the rule is not sent
through a relay outside of a PDU session. -/
@[req "REQ-23503-6.6.2.1-008" "REQ-23503-6.6.2.1-011"]
def mayUseRelayOutsideSession (r : Rsd) : Bool := r.has 0x81 || r.has 0x84

/-- With the multi path preference the traffic may go over Uu or through a relay when one
path is not available. -/
@[req "REQ-23503-6.6.2.1-010"]
def paths (r : Rsd) (uuAvailable relayAvailable : Bool) : List String :=
  if r.has 0x84 then
    (if uuAvailable then ["Uu"] else []) ++ (if relayAvailable then ["relay"] else [])
  else if uuAvailable then ["Uu"] else []

/-- The access type preference, which says on which access a new PDU session is set up;
multi access asks for a MA PDU session over both accesses. -/
@[req "REQ-23503-6.6.2.1-012" "REQ-23503-6.6.2.1-013"]
def sessionKind (preference : Option AccessType) (multiAccess : Bool) : List AccessType :=
  if multiAccess then [.threeGpp, .nonThreeGpp]
  else preference.toList

theorem multi_access_both (p) : sessionKind p true = [.threeGpp, .nonThreeGpp] := rfl

/-- After a rejection the UE may try another combination of the policy according to the
cause, as the request search of TS 24.526 does. -/
@[req "REQ-23503-6.6.2.1-014"]
theorem retry_after_rejection (est : Nas) (l : List Request) (q : Request)
    (h : tryRequests est l = some q) : q ∈ l ∧ est q = none :=
  tryRequests_sound est l q h

/-- The match all rule is evaluated after every other rule: it may be included once and has
one route selection descriptor. -/
@[req "REQ-23503-6.6.2.1-015" "REQ-23503-6.6.2.1-017"]
def matchAllWellFormed (u : List TS24526.Rule) : Bool :=
  decide ((u.filter (·.isDefault)).length ≤ 1) &&
    (u.filter (·.isDefault)).all (·.rsds.length == 1)

/-- The match all rule is only used when neither another rule nor local configuration gave a
route: it has the lowest priority. -/
@[req "REQ-23503-6.6.2.1-016"]
theorem match_all_lowest (e : Env) (u : List TS24526.Rule) (route : TS24526.Route)
    (h : e.select (stagesUe u) = some route) :
    e.stageRoute (.rules u) = some route ∨
    (e.stageRoute (.rules u) = none ∧ e.localRoute = some route) ∨
    (e.stageRoute (.rules u) = none ∧ e.localRoute = none ∧
      e.stageRoute (.default u) = some route) :=
  default_last e u route h

/-! ## Who provisions URSP (6.6.2.2) -/

/-- The sources of URSP rules of a UE. -/
inductive UrspSource where
  | hPcf | preconfigured | snpnPcf | credentialHolderConfiguration
  deriving DecidableEq, Repr

/-- The UE gets URSP from the PCF of the HPLMN, also in a VPLMN, and may be preconfigured. -/
@[req "REQ-23503-6.6.2.2.1-001" "REQ-23503-6.6.2.2.1-003" "REQ-23503-6.6.2.2.1-004"]
def plmnSources : List UrspSource := [.hPcf, .preconfigured]

/-- A roaming UE gets both VPLMN specific and other rules updated by the home PCF. -/
@[req "REQ-23503-6.6.2.2.1-002"]
def homeUpdates : List String := ["VPS URSP", "non VPS URSP"]

/-- The PCF verifies application guidance against the existing rules and composes the URSP
again. -/
@[req "REQ-23503-6.6.2.2.1-005"]
def recompose (verify : VpsRule → Bool) (existing guidance : List VpsRule) : List VpsRule :=
  existing ++ guidance.filter verify

theorem recompose_keeps (v e g) : ∀ r ∈ e, r ∈ recompose v e g :=
  fun _ h => List.mem_append_left _ h

/-- An SNPN enabled UE may get URSP from the PCF of the SNPN, also with credentials of a
credentials holder, and may be preconfigured. -/
@[req "REQ-23503-6.6.2.2.2-001" "REQ-23503-6.6.2.2.2-002" "REQ-23503-6.6.2.2.2-003"
  "REQ-23503-6.6.2.2.2-004"]
def snpnSources : List UrspSource := [.snpnPcf, .preconfigured]

/-- A credentials holder may forbid the UE to accept rules of an SNPN accessed with its
credentials, by configuration or by signalling when the UE is registered in it. -/
@[req "REQ-23503-6.6.2.2.2-005" "REQ-23503-6.6.2.2.2-006" "REQ-23503-6.6.2.2.2-007"]
def acceptsSnpnRules (forbiddenByConfiguration forbiddenBySignalling : Bool) : Bool :=
  !(forbiddenByConfiguration || forbiddenBySignalling)

/-! ## Associating applications with PDU sessions (6.6.2.3) -/

/-- The descriptors of an applicable rule are tried in precedence order, and local
configuration is not used. -/
@[req "REQ-23503-6.6.2.3-001" "REQ-23503-6.6.2.3-002"]
theorem descriptors_in_order (x : Ctx) (r : TS24526.Rule) :
    r.orderedRsds x = sortRsds (r.usableRsds.filter (·.forKind x)) := rfl

/-- A descriptor is valid only if the S-NSSAIs can be requested: each S-NSSAI of the rule
that is not in the allowed NSSAI may be asked for through a mobility registration update. -/
@[req "REQ-23503-6.6.2.3-003" "REQ-23503-6.6.2.3-004"]
def registrationUpdateNeeded (descriptorSnssais allowed : List Nat) : List Nat :=
  if descriptorSnssais.any allowed.contains then [] else descriptorSnssais

theorem registration_not_needed (s a : List Nat) (x : Nat) (h1 : x ∈ s) (h2 : x ∈ a) :
    registrationUpdateNeeded s a = [] := by
  unfold registrationUpdateNeeded
  rw [ite_eq_left]
  exact List.any_eq_true.2 ⟨x, h1, by simpa using h2⟩

/-- A descriptor is used only when it meets the conditions; local configuration is not
used instead. -/
@[req "REQ-23503-6.6.2.3-005"]
theorem no_local_fallback_within_rule (e : Env) (u : List TS24526.Rule) (route : TS24526.Route)
    (h : e.stageRoute (.rules u) = some route) : e.select (stagesUe u) = some route := by
  simp [Env.select, stagesUe, h]

/-- Why the UE evaluates the association of applications again. -/
@[req "REQ-23503-6.6.2.3-006" "REQ-23503-6.6.2.3-007" "REQ-23503-6.6.2.3-008"]
inductive Reevaluation where
  | rulesUpdated | validityChanged | periodic | sessionReleased | timeWindowExpired
  | leftLocation | plmnChanged
  deriving DecidableEq, Repr

/-- Reasons that call for re-evaluation. -/
@[req "REQ-23503-6.6.2.3-009" "REQ-23503-6.6.2.3-010" "REQ-23503-6.6.2.3-011"]
def reevaluates : List Reevaluation :=
  [.rulesUpdated, .validityChanged, .periodic, .sessionReleased, .timeWindowExpired,
    .leftLocation, .plmnChanged]

theorem every_reason_reevaluates (r : Reevaluation) : r ∈ reevaluates := by
  cases r <;> decide

/-- A change of association may be enforced when the implementation chooses, for example at
CM-IDLE. -/
@[req "REQ-23503-6.6.2.3-012"]
def enforceNow (immediate cmIdle : Bool) : Bool := immediate || cmIdle

/-! ## Reporting URSP rule enforcement (6.6.2.4) -/

/-- A URSP rule as far as reporting is concerned. -/
structure ReportRule where
  id : Nat
  reportIndication : Bool
  capabilities : List Nat
  dnn : Option String := none
  snssai : List Nat := []
  ssc : Option Nat := none
  pduType : Option Nat := none
  deriving DecidableEq, Repr

/-- The UE reports a rule to the SMF when it supports reporting, and the rule asks for it
and has connection capabilities. The report carries all of them. -/
@[req "REQ-23503-6.6.2.4-002" "REQ-23503-6.6.2.4-003"]
def reportFor (ueSupports : Bool) (r : ReportRule) : Option (List Nat) :=
  if ueSupports && r.reportIndication && !r.capabilities.isEmpty then some r.capabilities
  else none

theorem reportFor_all {r : ReportRule} {l} (h : reportFor true r = some l) : l = r.capabilities := by
  unfold reportFor at h
  split at h
  · simp only [Option.some.injEq] at h; exact h.symm
  · cases h

/-- The events at which the UE sends the report, and the message carrying it. -/
@[req "REQ-23503-6.6.2.4-004" "REQ-23503-6.6.2.4-005" "REQ-23503-6.6.2.4-006"
  "REQ-23503-6.6.2.4-007"]
def reportMessage : String → Option String
  | "newAppNewSession" => some "PDU Session Establishment Request"
  | "newAppExistingSession" => some "PDU Session Modification Request"
  | "associationChanged" => some "PDU Session Establishment or Modification Request"
  | "movedFromEps" => some "PDU Session Establishment or Modification Request"
  | _ => none

/-- Several reports for one established session may go in one modification request. -/
@[req "REQ-23503-6.6.2.4-008"]
def combinedReports (rules : List ReportRule) : List (List Nat) :=
  rules.filterMap (reportFor true)

/-- The UE may report enforcement to the PCF, which may act on it. -/
@[req "REQ-23503-6.6.2.4-001" "REQ-23503-6.6.2.4-010"]
def onReport (report : List Nat) (rules : List ReportRule) : Option ReportRule :=
  rules.find? fun r => r.reportIndication && r.capabilities == report

/-- The PCF identifies the rule by comparing the reported connection capabilities with
those of its provisioned rules that ask for reports. -/
@[req "REQ-23503-6.6.2.4-011"]
theorem identified_rule {rep : List Nat} {rules : List ReportRule} {r : ReportRule}
    (h : onReport rep rules = some r) :
    r ∈ rules ∧ r.reportIndication = true ∧ r.capabilities = rep := by
  unfold onReport at h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨List.mem_of_find?_eq_some h, h2.1, h2.2⟩

/-- The parameters of a PDU session as the PCF knows them. -/
structure SessionParameters where
  requestedDnn : String
  hplmnSnssai : Nat
  ssc : Nat
  pduType : Nat
  deriving DecidableEq, Repr

/-- The route selection descriptor that the session fits: requested DNN and HPLMN S-NSSAI
against the DNN selection and slice list, and SSC mode and PDU session type. -/
@[req "REQ-23503-6.6.2.4-012" "REQ-23503-6.6.2.4-013"]
def complies (r : ReportRule) (p : SessionParameters) : Bool :=
  r.dnn.all (· == p.requestedDnn) && (r.snssai.isEmpty || r.snssai.contains p.hplmnSnssai) &&
    r.ssc.all (· == p.ssc) && r.pduType.all (· == p.pduType)

/-- The PCF for the UE checks the report and the session parameters against the rule, and
may act on an inconsistency, for example by starting a slice replacement. -/
@[req "REQ-23503-6.6.2.4-009" "REQ-23503-6.6.2.4-014"]
def onCompliance (r : ReportRule) (p : SessionParameters) : Option String :=
  if complies r p then none else some "additional check"

theorem onCompliance_ok {r p} (h : complies r p = true) : onCompliance r p = none := by
  simp [onCompliance, h]

/-! ## Supplementary information of the UE policy association (6.6.7) -/

/-- Information for the AMF itself, such as a CHF address, that the H-PCF gives to the V-PCF
or AMF with the UE policy association. -/
@[req "REQ-23503-6.6.7-001"]
structure SupplementaryInformation where
  chfAddress : Option String := none
  deriving DecidableEq, Repr

end FiveGLean.TS23503.Ue
