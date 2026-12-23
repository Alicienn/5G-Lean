/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23003.Plmn

/-!
# TS 24.502 clause 5: WLAN, PLMN and SNPN selection

The WLAN selection procedure driven by the WLAN Selection Policy (WLANSP), the selection of
a PLMN or SNPN over trusted non-3GPP access, wireline access and 5G NSWO. IEEE 802.11,
ANQP and RFC 4284 discovery results are inputs.
-/

namespace FiveGLean.TS24502.Selection

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-! ## Where the WLANSP rules come from (5.2.2, 5.3.2.3) -/

/-- The PLMN or SNPN that provided WLANSP rules. -/
inductive Provider where
  | hplmn | visitedPlmn | equivalentPlmn (lastReceived : Bool)
  | subscribedSnpn | nonSubscribedSnpn
  deriving DecidableEq, Repr

/-- A WLANSP rule (TS 24.526), as far as this specification uses it. -/
structure Rule where
  provider : Provider
  priority : Nat
  /-- The validity conditions of the rule hold (true without conditions). -/
  valid : Bool := true
  /-- The group of selection criteria, best priority first. -/
  homeNetworkInd : Bool := false
  criteriaPriority : Nat := 0
  deriving DecidableEq, Repr

/-- Rules are obtained by pre-configuration or from the PCF; only valid ones are used. -/
@[req "REQ-24502-5.2.2-001" "REQ-24502-5.2.2-007" "REQ-24502-5.2.2-008"]
def validRules (rs : List Rule) : List Rule := rs.filter (·.valid)

/-- The provider order when not in SNPN access mode: the home PLMN at home; roaming, the
visited PLMN, then the equivalent PLMN that last sent WLANSP, then the home PLMN. -/
@[req "REQ-24502-5.2.2-002" "REQ-24502-5.3.2.3-002" "REQ-24502-5.3.2.3-003" "REQ-24502-5.3.2.1-002"]
def plmnOrder (roaming : Bool) : List Provider :=
  if roaming then [.visitedPlmn, .equivalentPlmn true, .hplmn] else [.hplmn]

/-- The provider order in SNPN access mode: in the subscribed SNPN its rules; elsewhere the
non-subscribed SNPN first, then the subscribed SNPN, CH or HPLMN. -/
@[req "REQ-24502-5.3.2.3-005" "REQ-24502-5.3.2.3-006" "REQ-24502-5.3.2.3-007" "REQ-24502-5.3.2.3-008"]
def snpnOrder (inSubscribedSnpn : Bool) : List Provider :=
  if inSubscribedSnpn then [.subscribedSnpn]
  else [.nonSubscribedSnpn, .subscribedSnpn, .hplmn]

@[req "REQ-24502-5.3.2.3-009" "REQ-24502-5.2.2-003" "REQ-24502-5.3.2.1-003"]
theorem snpnOrder_non_subscribed_first :
    snpnOrder false = [.nonSubscribedSnpn, .subscribedSnpn, .hplmn] := rfl

/-- Where rules for SNPN access mode are held: pre-configured in the selected subscriber
data entry, from the PCF of the subscribed SNPN, or from a non-subscribed SNPN's PCF. -/
inductive RuleSource where
  | preconfiguredSubscribed | pcfSubscribed | pcfNonSubscribed
  deriving DecidableEq, Repr

@[req "REQ-24502-5.2.2-004" "REQ-24502-5.2.2-005" "REQ-24502-5.2.2-006"]
def ruleSourceProvider : RuleSource → Provider
  | .preconfiguredSubscribed | .pcfSubscribed => .subscribedSnpn
  | .pcfNonSubscribed => .nonSubscribedSnpn

/-- The active rules: those of the best provider that has valid ones, by rule priority. -/
@[req "REQ-24502-5.3.2.3-001" "REQ-24502-5.4.2-001"]
def activeRules (order : List Provider) (rs : List Rule) : List Rule :=
  match order.find? fun p => (validRules rs).any (·.provider == p) with
  | some p => ((validRules rs).filter (·.provider == p)).mergeSort fun a b =>
      decide (a.priority ≤ b.priority)
  | none => []

theorem activeRules_valid (o : List Provider) (rs : List Rule) :
    ∀ r ∈ activeRules o rs, r.valid = true := by
  intro r hr
  unfold activeRules at hr
  split at hr
  · rw [List.mem_mergeSort, List.mem_filter] at hr
    simp [validRules, List.mem_filter] at hr
    exact hr.1.2
  · cases hr

/-- In SNPN access mode the UE picks one entry of the list of subscriber data, or the PLMN
subscription, in an implementation specific way. -/
@[req "REQ-24502-5.3.2.3-004"]
def selectEntry {α : Type} (pick : List α → Option α) (entries : List α) : Option α :=
  pick entries

/-! ## Manual or automatic mode (5.3.2.1) -/

inductive Mode where
  | manual | automatic
  deriving DecidableEq, Repr

/-- User preferences take precedence: manual mode when a user preferred WLAN is available,
automatic mode otherwise. -/
@[req "REQ-24502-5.3.2.1-001" "REQ-24502-5.3.2.1-004" "REQ-24502-5.3.2.1-005"]
def selectionMode (userPreferences preferredAvailable : Bool) : Mode :=
  if userPreferences && preferredAvailable then .manual else .automatic

theorem no_preference_automatic (b : Bool) : selectionMode false b = .automatic := rfl

/-- Reselection follows the procedure of the mode in use, with the WLANSP active rule. -/
@[req "REQ-24502-5.4.2-002"]
def reselectionMode (current : Mode) : Mode := current

/-! ## Automatic mode (5.3.2.3) -/

/-- A WLAN found by IEEE 802.11 scanning, with the ANQP answers if requested. -/
structure Wlan where
  ssid : Nat
  anqp : Bool := false
  plmns : List PlmnId := []
  domainOfHome : Bool := false
  /-- SNPNs listed by ANQP or in the AAA connectivity list. -/
  snpns : List Nat := []
  homeDomainSnpn : Bool := false
  /-- GINs of the SNPNs of the AAA connectivity list. -/
  gins : List Nat := []
  deriving DecidableEq, Repr

/-- The UE discovers WLANs with 802.11; ANQP is optional, and if supported the UE may ask
for domain names, PLMN and SNPN identities. -/
@[req "REQ-24502-5.3.2.3-010" "REQ-24502-5.3.2.3-011" "REQ-24502-5.3.2.3-012"]
def discover (scan : List Wlan) (supportsAnqp askAnqp : Bool) : List Wlan :=
  if supportsAnqp && askAnqp then scan.map ({ · with anqp := true }) else scan

/-- The rules are evaluated in priority order: an available WLAN is ranked by the first
rule whose criteria it meets. -/
@[req "REQ-24502-5.3.2.3-013" "REQ-24502-5.3.2.3-014"]
def rank (meets : Rule → Wlan → Bool) (rules : List Rule) (w : Wlan) : Option Nat :=
  rules.findIdx? fun r => meets r w

/-- The prioritized list: the WLANs meeting some rule, best rank first. There may be several
selected WLANs. -/
@[req "REQ-24502-5.3.2.3-009" "REQ-24502-5.3.2.3-016"]
def selectedWlans (meets : Rule → Wlan → Bool) (rules : List Rule) (ws : List Wlan) :
    List Wlan :=
  (ws.filter fun w => (rank meets rules w).isSome).mergeSort fun a b =>
    decide ((rank meets rules a).getD 0 ≤ (rank meets rules b).getD 0)

theorem selectedWlans_meet_a_rule (meets) (rules : List Rule) (ws : List Wlan) :
    ∀ w ∈ selectedWlans meets rules ws, w ∈ ws ∧ ∃ r ∈ rules, meets r w := by
  intro w hw
  rw [selectedWlans, List.mem_mergeSort, List.mem_filter] at hw
  obtain ⟨hw, hr⟩ := hw
  refine ⟨hw, ?_⟩
  unfold rank at hr
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨h, hm, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  exact ⟨rules[i], List.getElem_mem h, hm⟩

/-- What the UE knows for the home network indication (bit set to 1). -/
structure HomeNetwork where
  snpnMode : Bool
  nswo : Bool
  hplmn : PlmnId
  equivalentPlmns : List PlmnId
  equivalentDomain : Bool := false
  registeredSnpn3gpp : Option Nat := none
  subscribedSnpn : Option Nat := none
  /-- SNPNs of the preferred lists, reachable with credentials holder credentials. -/
  preferredSnpns : List Nat := []
  /-- GINs of the credentials holder controlled prioritized list of GINs. -/
  preferredGins : List Nat := []

/-- With the home network indication set, a WLAN is listed only if it also leads to the
home network: by PLMN or domain name lists outside SNPN access mode, by SNPN identities or
home domain in SNPN access mode, and by the AAA connectivity list for 5G NSWO. -/
@[req "REQ-24502-5.3.2.3-015"]
def inHomeList (h : HomeNetwork) (otherCriteria : Bool) (w : Wlan) : Bool :=
  otherCriteria &&
  (if h.nswo then
    (match h.registeredSnpn3gpp with | some s => w.snpns.contains s | none => false) ||
    (match h.subscribedSnpn with | some s => w.snpns.contains s | none => false) ||
    h.preferredSnpns.any w.snpns.contains || h.preferredGins.any w.gins.contains
   else if h.snpnMode then
    (match h.registeredSnpn3gpp with
     | some s => w.snpns.contains s
     | none => match h.subscribedSnpn with | some s => w.snpns.contains s | none => false) ||
    w.homeDomainSnpn
   else
    w.plmns.contains h.hplmn || h.equivalentPlmns.any w.plmns.contains ||
    w.domainOfHome || h.equivalentDomain)

theorem other_criteria_required (h : HomeNetwork) (w : Wlan) : inHomeList h false w = false := by
  simp [inHomeList]

/-! ### Slice-based TNGF selection -/

/-- A selection criteria sub entry of a slice-based TNAN list. -/
structure TnanSubEntry where
  snssais : List Nat
  ssids : List Nat
  tngfId : Option (List Char) := none
  deriving DecidableEq, Repr

def overlap (requested supported : List Nat) : Nat := (requested.filter supported.contains).length

/-- The sub entry whose S-NSSAI list matches the requested S-NSSAIs best. -/
@[req "REQ-24502-5.3.2.3-017"]
def bestSubEntry (requested : List Nat) : List TnanSubEntry → Option TnanSubEntry
  | [] => none
  | a :: l =>
    match bestSubEntry requested l with
    | none => some a
    | some b =>
      if overlap requested b.snssais ≤ overlap requested a.snssais then some a else some b

/-- WLANs whose SSID is not in the chosen sub entry are not added to the list. -/
@[req "REQ-24502-5.3.2.3-018"]
def sliceFilter (e : TnanSubEntry) (ws : List Wlan) : List Wlan :=
  ws.filter fun w => e.ssids.contains w.ssid

theorem sliceFilter_ssid (e : TnanSubEntry) (ws : List Wlan) :
    ∀ w ∈ sliceFilter e ws, w.ssid ∈ e.ssids := by
  intro w hw
  simp [sliceFilter, List.mem_filter] at hw
  exact hw.2

/-- The TNGF ID of the sub entry goes into the NAI (TS 23.003 clause 28.7.6). -/
@[req "REQ-24502-5.3.2.3-019"]
def naiTngfId (e : TnanSubEntry) (useTngfId : Bool) : Option (List Char) :=
  if useTngfId then e.tngfId else none

/-! ## PLMN selection over trusted access (5.3A) -/

/-- A list of networks learnt from a WLAN. -/
inductive ListSource where
  /-- Realms of an RFC 4284 EAP-Request/Identity. -/
  | rfc4284
  | s2a | trusted5g | trusted5gWithoutNas
  deriving DecidableEq, Repr

/-- How the list of realms of a WLAN is obtained: ANQP when both support it, otherwise the
alternative NAI exchange of RFC 4284. -/
inductive Solicitation where
  | anqpRequest
  | alternativeNai
  | none
  deriving DecidableEq, Repr

/-- The UE not in SNPN access mode solicits each WLAN of the list. -/
@[req "REQ-24502-5.3A.2-001" "REQ-24502-5.3A.2-002" "REQ-24502-5.3A.2-003" "REQ-24502-5.3A.2-004"]
def solicit (wlanAnqp ueAnqp haveRealms anqpAnswered identityWithRealms supports8021x : Bool) :
    Solicitation :=
  if wlanAnqp && ueAnqp && !haveRealms then .anqpRequest
  else if (!(wlanAnqp && ueAnqp) || !anqpAnswered) && !identityWithRealms && supports8021x then
    .alternativeNai
  else .none

/-- Received PLMN identities are converted into realms (TS 23.003); here the realm of a
PLMN is its identity, so realm comparison is identity comparison. -/
@[req "REQ-24502-5.3A.2-005" "REQ-24502-5.3A.2-006"]
def toRealms (ids : List PlmnId) : List (List Char) := ids.map PlmnId.labels

/-- Manual mode: the user chooses among the PLMNs available on the WLAN. -/
@[req "REQ-24502-5.3A.3-001"]
def manualPlmn (available : List PlmnId) (userChoice : PlmnId) : Option PlmnId :=
  if available.contains userChoice then some userChoice else none

structure PlmnContext where
  registered3gpp : Option PlmnId
  forbidden : List PlmnId
  /-- PLMNs of the N3AN node selection information. -/
  inN3anSelection : List PlmnId
  hplmn : PlmnId
  equivalentHplmns : List PlmnId
  atHome : Bool
  /-- Selection of a PLMN of the visited country is mandatory there. -/
  mandatory : Bool
  userList : List PlmnId
  operatorList : List PlmnId
  /-- Realms were obtained with RFC 4284, so only the HPLMN realm is required. -/
  onlyHomeRequired : Bool := false

inductive PlmnResult where
  | plmn (p : PlmnId)
  /-- The RPLMN is taken although not listed: select an N3AN node with it (clause 7.2). -/
  | n3anSelection (p : Option PlmnId)
  /-- Trusted non-3GPP IP access is abandoned. -/
  | abort
  deriving DecidableEq, Repr

/-- HPLMN, else an equivalent HPLMN, else abandon. -/
@[req "REQ-24502-5.3A.4.2-001" "REQ-24502-5.3A.4.2-002"]
def selectHomePlmn (c : PlmnContext) (realms : List PlmnId) : PlmnResult :=
  if realms.contains c.hplmn then .plmn c.hplmn
  else
    match c.equivalentHplmns.find? realms.contains with
    | some p => .plmn p
    | none => .abort

/-- Visited country where its PLMNs are mandatory: user list, then operator list, else N3AN
node selection. -/
@[req "REQ-24502-5.3A.4.1-007" "REQ-24502-5.3A.4.1-008"]
def selectMandatory (c : PlmnContext) (realms : List PlmnId) : PlmnResult :=
  match (c.userList ++ c.operatorList).find? realms.contains with
  | some p => .plmn p
  | none => .n3anSelection none

/-- Automatic PLMN selection over a WLAN. -/
@[req "REQ-24502-5.3A.4.1-001" "REQ-24502-5.3A.4.1-002" "REQ-24502-5.3A.4.1-005" "REQ-24502-5.3A.4.1-006"]
def selectPlmn (c : PlmnContext) (realms : List PlmnId) : PlmnResult :=
  let rplmn := c.registered3gpp.filter fun p => !c.forbidden.contains p
  match rplmn.filter realms.contains with
  | some p => .plmn p
  | none =>
    match rplmn.filter fun p => !realms.contains p && c.inN3anSelection.contains p with
    | some p => .n3anSelection (some p)
    | none =>
      if c.onlyHomeRequired || c.atHome || !c.mandatory then selectHomePlmn c realms
      else selectMandatory c realms

/-- The registered PLMN, when listed and allowed, wins. -/
@[req "REQ-24502-5.3A.4.1-003"]
theorem rplmn_first (c : PlmnContext) (realms : List PlmnId) (p : PlmnId)
    (hr : c.registered3gpp = some p) (hf : p ∉ c.forbidden) (hl : p ∈ realms) :
    selectPlmn c realms = .plmn p := by
  simp [selectPlmn, hr, Option.filter, hf, hl]

/-- Listed nowhere but in the N3AN node selection information: N3AN node selection with the
RPLMN. -/
@[req "REQ-24502-5.3A.4.1-004"]
theorem rplmn_n3an (c : PlmnContext) (realms : List PlmnId) (p : PlmnId)
    (hr : c.registered3gpp = some p) (hf : p ∉ c.forbidden) (hl : p ∉ realms)
    (hs : p ∈ c.inN3anSelection) : selectPlmn c realms = .n3anSelection (some p) := by
  simp [selectPlmn, hr, Option.filter, hf, hl, hs]

/-! ### The NAI for the selected network -/

inductive NaiForm where
  /-- TS 24.302 clause 5.2.3.2.3 (EPC style, TS 23.003). -/
  | ts24302
  /-- TS 23.003 clause 28.7.6 (5G connectivity). -/
  | fiveG
  /-- TS 23.003 clause 28.7.7 (5G connectivity without NAS). -/
  | fiveGWithoutNas
  deriving DecidableEq, Repr

/-- The NAI depends on the list the PLMN came from and the selected type of trusted
connectivity. -/
@[req "REQ-24502-5.3A.4.1-009" "REQ-24502-5.3A.4.1-010" "REQ-24502-5.3A.4.1-011" "REQ-24502-5.3A.1-001"]
def naiForPlmn : ListSource → NaiForm
  | .rfc4284 | .s2a => .ts24302
  | .trusted5g => .fiveG
  | .trusted5gWithoutNas => .fiveGWithoutNas

/-- The procedures of clause 5.3A apply to UEs and N5CW devices; an N5CW device not
registered over NG-RAN uses manual WLAN selection. -/
@[req "REQ-24502-5.3A.1-002"]
def n5cwMode (registeredViaNgRan : Bool) : Option Mode :=
  if registeredViaNgRan then none else some .manual

/-! ## Wireline access and 5G NSWO (5.3B, 5.3C, 5.3G, 5.3H) -/

/-- Over wireline access the HPLMN, or the subscribed SNPN, is available and selected. -/
@[req "REQ-24502-5.3B-001" "REQ-24502-5.3G-001"]
def wirelineNetwork {α : Type} (home : α) : α := home

/-- For 5G NSWO: the HPLMN if it is in the AAA connectivity list of the selected WLAN,
otherwise one of the listed PLMNs. -/
@[req "REQ-24502-5.3C-001" "REQ-24502-5.3C-002" "REQ-24502-5.3C-003" "REQ-24502-5.3C-004"]
def nswoPlmn (hplmn : PlmnId) (listed : List PlmnId) : Option PlmnId :=
  if listed.contains hplmn then some hplmn else listed.head?

theorem nswoPlmn_listed (h : PlmnId) (l : List PlmnId) (p : PlmnId)
    (hp : nswoPlmn h l = some p) : p ∈ l := by
  unfold nswoPlmn at hp
  split at hp
  · cases hp; simpa using ‹l.contains h = true›
  · exact List.mem_of_head? hp

/-- Why the WLAN was listed for 5G NSWO in SNPN access mode. -/
inductive NswoMatch where
  | registered (snpn : Nat)
  | subscribed (snpn : Nat)
  | credentialsHolder (snpn : Nat)
  deriving DecidableEq, Repr

@[req "REQ-24502-5.3H-001" "REQ-24502-5.3H-002" "REQ-24502-5.3H-003" "REQ-24502-5.3H-004"]
def nswoSnpn : NswoMatch → Nat
  | .registered s | .subscribed s | .credentialsHolder s => s

/-! ## SNPN selection (5.3D) -/

/-- Solicitation in SNPN access mode follows the same steps as for PLMNs. -/
@[req "REQ-24502-5.3D.2-001" "REQ-24502-5.3D.2-002" "REQ-24502-5.3D.2-003" "REQ-24502-5.3D.2-004"]
def solicitSnpn := solicit

/-- SNPN identities are converted into realms (by UE and N5CW device), and the selected
SNPN's identity gives the NAI for trusted access. -/
@[req "REQ-24502-5.3D.2-005" "REQ-24502-5.3D.2-006" "REQ-24502-5.3D.1-001" "REQ-24502-5.3D.1-002"]
def snpnRealm (toRealm : Nat → List Char) (ids : List Nat) : List (List Char) := ids.map toRealm

/-- Manual mode: after choosing a subscriber data entry or the PLMN subscription, the user
chooses among the SNPNs of the WLAN. -/
@[req "REQ-24502-5.3D.3-001"]
def manualSnpn (available : List Nat) (userChoice : Nat) : Option Nat :=
  if available.contains userChoice then some userChoice else none

/-- An SNPN found on a WLAN. -/
structure FoundSnpn where
  id : Nat
  /-- Access with credentials holder credentials is supported. -/
  chSupported : Bool := false
  gins : List Nat := []
  allowsUnconfigured : Bool := false
  onboardingAllowed : Bool := false
  deriving DecidableEq, Repr

structure SnpnContext where
  rsnpn : Option Nat
  forbidden : List Nat
  subscribed : Option Nat
  usesCredentialsHolder : Bool
  userPreferred : List Nat
  chPreferred : List Nat
  chGins : List Nat
  /-- SNPNs named by some SNPN selection parameters. -/
  configured : List Nat

/-- The credentials holder candidates, in priority order: user list, credentials holder
list, credentials holder GINs, then SNPNs open to unconfigured UEs. -/
def chCandidates (c : SnpnContext) (found : List FoundSnpn) : List Nat :=
  let ch := found.filter (·.chSupported)
  c.userPreferred.filter (fun i => ch.any (·.id == i)) ++
  c.chPreferred.filter (fun i => ch.any (·.id == i)) ++
  c.chGins.flatMap (fun g => (ch.filter (·.gins.contains g)).map (·.id)) ++
  (found.filter fun f => !c.configured.contains f.id && !(f.gins.any c.chGins.contains) &&
    f.allowsUnconfigured).map (·.id)

/-- Automatic SNPN selection: the registered SNPN if available and not forbidden, else the
subscribed SNPN, else the credentials holder candidates in order. -/
@[req "REQ-24502-5.3D.4.1-001" "REQ-24502-5.3D.4.1-002" "REQ-24502-5.3D.4.1-003" "REQ-24502-5.3D.4.1-005"]
def selectSnpnOverWlan (c : SnpnContext) (found : List FoundSnpn) : Option Nat :=
  let ids := found.map (·.id)
  match c.rsnpn.filter fun s => ids.contains s && !c.forbidden.contains s with
  | some s => some s
  | none =>
    match c.subscribed.filter ids.contains with
    | some s => some s
    | none => if c.usesCredentialsHolder then (chCandidates c found).head? else none

@[req "REQ-24502-5.3D.4.1-004"]
theorem rsnpn_first (c : SnpnContext) (found : List FoundSnpn) (s : Nat)
    (hr : c.rsnpn = some s) (hl : s ∈ found.map (·.id)) (hf : s ∉ c.forbidden) :
    selectSnpnOverWlan c found = some s := by
  unfold selectSnpnOverWlan
  have h : ∃ a, a ∈ found ∧ a.id = s := by simpa using hl
  simp [hr, Option.filter, h, hf]

@[req "REQ-24502-5.3D.4.1-006"]
theorem subscribed_next (c : SnpnContext) (found : List FoundSnpn) (s : Nat)
    (hr : c.rsnpn = none) (hs : c.subscribed = some s) (hl : s ∈ found.map (·.id)) :
    selectSnpnOverWlan c found = some s := by
  unfold selectSnpnOverWlan
  have h : ∃ a, a ∈ found ∧ a.id = s := by simpa using hl
  simp [hr, hs, Option.filter, h]

/-- The NAI for the selected SNPN. -/
@[req "REQ-24502-5.3D.4.1-007" "REQ-24502-5.3D.4.1-008" "REQ-24502-5.3D.4.1-009"]
def naiForSnpn (withoutNas : Bool) : NaiForm := if withoutNas then .fiveGWithoutNas else .fiveG

/-- Onboarding over trusted access: discover WLANs, take an SNPN that allows onboarding and
matches the optional pre-configured selection information, and after a failed registration
try another. -/
@[req "REQ-24502-5.3D.5-001" "REQ-24502-5.3D.5-002" "REQ-24502-5.3D.5-003"]
def onboardingSnpn (matchesConfig : FoundSnpn → Bool) (failed : List Nat)
    (found : List FoundSnpn) : Option FoundSnpn :=
  found.find? fun f => f.onboardingAllowed && matchesConfig f && !failed.contains f.id

theorem onboardingSnpn_allowed (m) (failed : List Nat) (found : List FoundSnpn) (s : FoundSnpn)
    (h : onboardingSnpn m failed found = some s) : s.onboardingAllowed ∧ s.id ∉ failed := by
  have := List.find?_some h
  simp at this
  exact ⟨this.1.1, this.2⟩

end FiveGLean.TS24502.Selection
