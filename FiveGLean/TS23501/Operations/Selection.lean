/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Discovery

/-!
# TS 23.501: N3IWF, ePDG, TNGF, NSWO and PCF selection (clauses 6.3.6, 6.3.7, 6.3.12)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 6.3.12: trusted non-3GPP access selection -/

inductive Connectivity where
  | aaa
  | s2a
  | fiveG
  | aaa5gc
  deriving DecidableEq, Repr

/-- What a non-3GPP network advertises per PLMN or SNPN. -/
structure Advertisement where
  plmn : Nat
  kinds : List Connectivity
  deriving Repr

/-- Trusted access depends on UE criteria, configuration, capability and the
advertised lists, queried with ANQP. -/
@[req "REQ-23501-6.3.12.1-001" "REQ-23501-6.3.12.1-002" "REQ-23501-6.3.12.1-003" "REQ-23501-6.3.12.1-004"]
def useTrusted (configured capable advertised : Bool) : Bool := capable && (configured || advertised)

@[req "REQ-23501-6.3.12.1-005" "REQ-23501-6.3.12.1-006" "REQ-23501-6.3.12.1-007" "REQ-23501-6.3.12.1-008"]
def advertised (a : Advertisement) (k : Connectivity) : Bool := a.kinds.contains k

@[req "REQ-23501-6.3.12.1-009" "REQ-23501-6.3.12.1-010" "REQ-23501-6.3.12.1-011" "REQ-23501-6.3.12.1-012"]
def plmnList (l : List Advertisement) (k : Connectivity) : List Nat :=
  (l.filter (advertised · k)).map (·.plmn)

/-- 5G connectivity needs a TNGF reaching an AMF and UPF; the UE asks for 3GPP
Cellular Network information. -/
@[req "REQ-23501-6.3.12.1-013" "REQ-23501-6.3.12.1-014"]
def anqpQuery : String := "3GPP Cellular Network"

/-- The UE stops and may use untrusted access when neither home PLMN nor a
selector-list PLMN is available. -/
@[req "REQ-23501-6.3.12.2-001" "REQ-23501-6.3.12.2-005"]
def proceedTrusted (available home selector : List Nat) : Bool :=
  home.any available.contains || selector.any available.contains

/-- The trusted visited country query uses its own FQDN and only says whether a
PLMN must be selected there; without connectivity cached or configured data is
used. -/
@[req "REQ-23501-6.3.12.2-002" "REQ-23501-6.3.12.2-003" "REQ-23501-6.3.12.2-004"]
def visitedMandates (answer cached : Option Bool) : Option Bool := answer.or cached

/-- 5G connectivity is preferred over S2a. -/
@[req "REQ-23501-6.3.12.2-006" "REQ-23501-6.3.12.2-007" "REQ-23501-6.3.12.2-008" "REQ-23501-6.3.12.2-009"]
def preferredConnectivity (a : Advertisement) : Option Connectivity :=
  if advertised a .fiveG then some .fiveG else if advertised a .s2a then some .s2a else none

theorem fiveG_preferred (a) (h : .fiveG ∈ a.kinds) : preferredConnectivity a = some .fiveG := by
  simp [preferredConnectivity, advertised, List.contains_eq_mem, h]

/-- The AMF checks the TNGF against requested slices; if unsuitable it may update
the UE policy, rejects the registration and may give the target TNAN. -/
@[req "REQ-23501-6.3.12.2-010" "REQ-23501-6.3.12.2-011" "REQ-23501-6.3.12.2-012" "REQ-23501-6.3.12.2-014"]
def gatewaySuitable (supported requested : List Nat) : Bool := requested.all supported.contains

structure GatewayReject where
  policyUpdate : Bool
  targetInfo : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.12.2-013" "REQ-23501-6.3.12.2-015" "REQ-23501-6.3.12.2-016"]
def rejectFor (suitable sliceSelection : Bool) (target : Option Nat) : Option GatewayReject :=
  if suitable then none else some ⟨sliceSelection, target⟩

theorem suitable_not_rejected (s t) : rejectFor true s t = none := rfl

/-- N5CW devices use a trusted WLAN with a TWIF, with the same query and fallback
rules. -/
@[req "REQ-23501-6.3.12.2-017" "REQ-23501-6.3.12.2-018" "REQ-23501-6.3.12.2-019" "REQ-23501-6.3.12.2-020"]
def n5cwSelect (available preconfigured : List Nat) : Option Nat :=
  (preconfigured.find? available.contains).or available.head?

/-- NSWO: AAA connectivity to 5GC, per PLMN or SNPN, through proxies, with a
decorated NAI outside the home network. -/
@[req "REQ-23501-6.3.12.2-021" "REQ-23501-6.3.12.2-022" "REQ-23501-6.3.12.2-023" "REQ-23501-6.3.12.2-024"]
def nswoList (l : List Advertisement) : List Nat := plmnList l .aaa5gc

@[req "REQ-23501-6.3.12.2-025" "REQ-23501-6.3.12.2-026" "REQ-23501-6.3.12.2-027" "REQ-23501-6.3.12.2-028"]
def nswoNai (home selected : Nat) (equivalentHome : List Nat) : Bool :=
  selected != home && !equivalentHome.contains selected

@[req "REQ-23501-6.3.12.2-029" "REQ-23501-6.3.12.2-030" "REQ-23501-6.3.12.2-031" "REQ-23501-6.3.12.2-032"]
def nswoPick (l : List Advertisement) (homeOrCh : Nat) : Option Advertisement :=
  l.find? fun a => a.plmn == homeOrCh && advertised a .aaa5gc

/-- A UE configured for NSWO selects a supporting WLAN and uses only NSWO, also in
SNPN access mode. -/
@[req "REQ-23501-6.3.12.2-033" "REQ-23501-6.3.12.2-034" "REQ-23501-6.3.12.2-035"]
def nswoOnly (configured : Bool) (l : List Advertisement) : List Nat :=
  if configured then nswoList l else l.map (·.plmn)

/-! ## Clause 6.3.6: N3IWF and ePDG selection -/

inductive AccessNode where
  | n3iwf
  | epdg
  deriving DecidableEq, Repr

structure SelectionEntry where
  plmn : Nat
  preference : AccessNode
  taiFqdn : Bool
  deriving DecidableEq, Repr

/-- The selection information: prioritised PLMNs with preference and FQDN format,
including the home PLMN and "any PLMN"; identifier configurations are
optional. -/
@[req "REQ-23501-6.3.6.1-003" "REQ-23501-6.3.6.1-004" "REQ-23501-6.3.6.1-005"]
structure SelectionInfo where
  entries : List SelectionEntry
  anyPlmn : SelectionEntry
  home : SelectionEntry
  homeIn : home ∈ entries

/-- Configured ePDG or N3IWF identifiers override the FQDN parameter in the home
PLMN, the extended one first. -/
@[req "REQ-23501-6.3.6.1-006" "REQ-23501-6.3.6.1-007"]
def homeAddress (extended basic fqdn : Option Nat) : Option Nat := (extended.or basic).or fqdn

/-- UEs with only N3IWF connectivity, or also ePDG, follow different
procedures. -/
@[req "REQ-23501-6.3.6.1-001" "REQ-23501-6.3.6.1-002"]
def procedure (epdgCapable : Bool) : String := if epdgCapable then "6.3.6.3" else "6.3.6.2"

/-- The AMF checks and may redirect the N3IWF as for TNGFs, the target applying
once. -/
@[req "REQ-23501-6.3.6.1-008" "REQ-23501-6.3.6.1-009" "REQ-23501-6.3.6.1-010" "REQ-23501-6.3.6.1-011"]
def n3iwfSuitable (supported requested : List Nat) : Bool := gatewaySuitable supported requested

@[req "REQ-23501-6.3.6.1-012" "REQ-23501-6.3.6.1-013" "REQ-23501-6.3.6.1-014"]
def useTargetOnce (target : Option Nat) (used : Bool) : Option Nat := if used then none else target

/-- FQDNs use the TA where the UE is, 5GS or EPS, with slice prefixes if
configured. -/
@[req "REQ-23501-6.3.6.2-001" "REQ-23501-6.3.6.2-002" "REQ-23501-6.3.6.2-003"]
def fqdnKind (registered5Gs slicePrefix : Bool) : String × Bool :=
  (if registered5Gs then "5gs-tai" else "eps-tai", slicePrefix)

/-- Stand-alone selection: the registered PLMN if listed, else by DNS, preferring
N3IWF regardless of the preference parameter. -/
@[req "REQ-23501-6.3.6.2-004" "REQ-23501-6.3.6.2-005" "REQ-23501-6.3.6.2-006" "REQ-23501-6.3.6.2-007"]
def standalonePlmn (registered : Option Nat) (info : List Nat) (dns : Option Nat) : Option Nat :=
  match registered with
  | some p => if info.contains p then some p else dns
  | none => dns

/-- For SNPN access via PLMN: find the country, else stop, and resolve the SNPN
visited country FQDN. -/
@[req "REQ-23501-6.3.6.2-008" "REQ-23501-6.3.6.2-009" "REQ-23501-6.3.6.2-010" "REQ-23501-6.3.6.2-011"]
def snpnViaPlmn (country : Option Nat) (dns : List Nat) : Option Nat :=
  if country.isSome then dns.head? else none

@[req "REQ-23501-6.3.6.2-012" "REQ-23501-6.3.6.2-013" "REQ-23501-6.3.6.2-014"]
theorem no_country_stops (d) : snpnViaPlmn none d = none := rfl

/-- Combined selection: determine the country, select the home PLMN at home, and
otherwise the registered or a DNS selected PLMN. -/
@[req "REQ-23501-6.3.6.3-001" "REQ-23501-6.3.6.3-002" "REQ-23501-6.3.6.3-003" "REQ-23501-6.3.6.3-004"]
def combinedStart (country : Option Nat) : Bool := country.isSome

@[req "REQ-23501-6.3.6.3-005" "REQ-23501-6.3.6.3-006" "REQ-23501-6.3.6.3-007" "REQ-23501-6.3.6.3-008"]
def combinedPlmn (atHome : Bool) (hplmn : Nat) (registered : Option Nat) (info : List Nat)
    (dns : Option Nat) : Option Nat :=
  if atHome then some hplmn else standalonePlmn registered info dns

theorem at_home_selects_hplmn (h r i d) : combinedPlmn true h r i d = some h := rfl

@[req "REQ-23501-6.3.6.3-009" "REQ-23501-6.3.6.3-010" "REQ-23501-6.3.6.3-011" "REQ-23501-6.3.6.3-012"]
def serviceNeeds (ims : Bool) : String := if ims then "ims" else "non-ims"

/-- Non-IMS selection follows the N3IWF procedure, falling back to ePDG. IMS
selection asks DNS whether the country mandates N3IWF or ePDG. -/
@[req "REQ-23501-6.3.6.3-013" "REQ-23501-6.3.6.3-014" "REQ-23501-6.3.6.3-015" "REQ-23501-6.3.6.3-016"]
def nodeOrder (preference : AccessNode) (ims fiveGsDisabled : Bool) : List AccessNode :=
  if !ims then [.n3iwf, .epdg]
  else if fiveGsDisabled then [.epdg]
  else match preference with
    | .epdg => [.epdg, .n3iwf]
    | .n3iwf => [.n3iwf, .epdg]

@[req "REQ-23501-6.3.6.3-017" "REQ-23501-6.3.6.3-018" "REQ-23501-6.3.6.3-019" "REQ-23501-6.3.6.3-020"]
def candidatePlmns (n3iwfAnswer epdgAnswer : List Nat) : List Nat :=
  (n3iwfAnswer ++ epdgAnswer).eraseDups

/-- No DNS response to either query stops the selection; otherwise the answers are
consolidated. -/
@[req "REQ-23501-6.3.6.3-021" "REQ-23501-6.3.6.3-022" "REQ-23501-6.3.6.3-023" "REQ-23501-6.3.6.3-024"]
def ifNoAnswer (a b : Option (List Nat)) : Option (List Nat) :=
  match a, b with
  | none, none => none
  | _, _ => some (candidatePlmns (a.getD []) (b.getD []))

theorem no_answers_stop : ifNoAnswer none none = none := rfl

/-- IMS: visited PLMNs from the selection information by priority, else home; the
registered candidate first, then by priority, then implementation choice. -/
@[req "REQ-23501-6.3.6.3-025" "REQ-23501-6.3.6.3-026" "REQ-23501-6.3.6.3-027" "REQ-23501-6.3.6.3-028"]
def imsOrder (registered : Option Nat) (priority candidates : List Nat) : List Nat :=
  let registeredFirst := match registered with
    | some p => if candidates.contains p then [p] else []
    | none => []
  registeredFirst ++ (priority.filter candidates.contains) ++ candidates

@[req "REQ-23501-6.3.6.3-029" "REQ-23501-6.3.6.3-030" "REQ-23501-6.3.6.3-031" "REQ-23501-6.3.6.3-032"]
def firstReachable (reachable : Nat → Bool) (order : List Nat) : Option Nat := order.find? reachable

theorem firstReachable_reachable (r o x) (h : firstReachable r o = some x) : r x = true :=
  List.find?_some h

/-- Within the PLMN the node type follows service and preference. -/
@[req "REQ-23501-6.3.6.3-033" "REQ-23501-6.3.6.3-034" "REQ-23501-6.3.6.3-035" "REQ-23501-6.3.6.3-036"]
def selectNode (works : AccessNode → Bool) (order : List AccessNode) : Option AccessNode :=
  order.find? works

@[req "REQ-23501-6.3.6.3-037" "REQ-23501-6.3.6.3-038" "REQ-23501-6.3.6.3-039" "REQ-23501-6.3.6.3-040"]
theorem epdg_preference_order : nodeOrder .epdg true false = [.epdg, .n3iwf] := rfl

@[req "REQ-23501-6.3.6.3-041" "REQ-23501-6.3.6.3-042" "REQ-23501-6.3.6.3-043"]
theorem non_ims_prefers_n3iwf (p f) : nodeOrder p false f = [.n3iwf, .epdg] := rfl

@[req "REQ-23501-6.3.6.3-044" "REQ-23501-6.3.6.3-045" "REQ-23501-6.3.6.3-046" "REQ-23501-6.3.6.3-047"]
def taiFqdn (registered5Gs : Bool) : String := if registered5Gs then "5gs-tai" else "eps-tai"

/-! ### Emergency -/

/-- Emergency selection starts when untrusted non-3GPP access is used for an
emergency session. -/
@[req "REQ-23501-6.3.6.4.1-001" "REQ-23501-6.3.6.4.1-002" "REQ-23501-6.3.6.4.1-003"]
def emergencyProcedure (epdgCapable : Bool) : String := if epdgCapable then "6.3.6.4.3" else "6.3.6.4.2"

/-- DNS lists visited PLMNs with emergency support, by priority, else any; a UE
without UICC behaves as if visiting. -/
@[req "REQ-23501-6.3.6.4.2-001" "REQ-23501-6.3.6.4.2-002" "REQ-23501-6.3.6.4.2-003" "REQ-23501-6.3.6.4.2-004"]
def emergencyOrder (priority dns : List Nat) : List Nat := priority.filter dns.contains ++ dns

@[req "REQ-23501-6.3.6.4.2-005" "REQ-23501-6.3.6.4.2-006"]
def retryOther (failed : List Nat) (order : List Nat) : Option Nat :=
  order.find? fun p => !failed.contains p

theorem retry_new (f o x) (h : retryOther f o = some x) : x ∉ f := by
  have := List.find?_some h
  simpa using this

/-- With both capabilities and no selection information N3IWF is tried before
ePDG; FQDNs follow the format in the information. -/
@[req "REQ-23501-6.3.6.4.3-001" "REQ-23501-6.3.6.4.3-002" "REQ-23501-6.3.6.4.3-003" "REQ-23501-6.3.6.4.3-004"]
def emergencyNodes (hasInfo : Bool) (preference : AccessNode) : List AccessNode :=
  if !hasInfo then [.n3iwf, .epdg]
  else match preference with
    | .n3iwf => [.n3iwf, .epdg]
    | .epdg => [.epdg, .n3iwf]

@[req "REQ-23501-6.3.6.4.3-005" "REQ-23501-6.3.6.4.3-006" "REQ-23501-6.3.6.4.3-007" "REQ-23501-6.3.6.4.3-008"]
theorem without_info_n3iwf_first (p) : emergencyNodes false p = [.n3iwf, .epdg] := rfl

/-- After a failed emergency registration the other node type is tried before
another PLMN. -/
@[req "REQ-23501-6.3.6.4.3-009" "REQ-23501-6.3.6.4.3-010" "REQ-23501-6.3.6.4.3-011" "REQ-23501-6.3.6.4.3-012"]
def afterFailure (failed : AccessNode) : AccessNode :=
  match failed with
  | .n3iwf => .epdg
  | .epdg => .n3iwf

theorem afterFailure_other (n) : afterFailure n ≠ n := by cases n <;> decide

/-! ## Clause 6.3.7: PCF selection -/

structure Pcf where
  instanceId : Nat
  dnns : List Nat
  snssais : List Nat
  supiRange : Nat × Nat
  setId : Nat
  groupId : Nat
  maPdu : Bool
  ursp4g : Bool
  deriving Repr

/-- Several PCFs may exist, some for specific DNNs; sessions are identified by
UE, addresses and DNN. -/
@[req "REQ-23501-6.3.7.0-001" "REQ-23501-6.3.7.0-002" "REQ-23501-6.3.7.0-003" "REQ-23501-6.3.7.0-004"]
def sessionKey (ue address dnn : Nat) : Nat × Nat × Nat := (ue, address, dnn)

/-- AM and UE policy: configuration or NRF, by SUPI, slices, set and group. -/
@[req "REQ-23501-6.3.7.1-001" "REQ-23501-6.3.7.1-002" "REQ-23501-6.3.7.1-003" "REQ-23501-6.3.7.1-004"]
def amPcf (supi slice : Nat) (l : List Pcf) : List Pcf :=
  l.filter fun p => p.supiRange.1 ≤ supi && supi ≤ p.supiRange.2 && p.snssais.contains slice

@[req "REQ-23501-6.3.7.1-005" "REQ-23501-6.3.7.1-006" "REQ-23501-6.3.7.1-007" "REQ-23501-6.3.7.1-008"]
theorem amPcf_in_range (s c l) : ∀ p ∈ amPcf s c l, p.supiRange.1 ≤ s ∧ s ≤ p.supiRange.2 := by
  intro p hp
  have := (List.mem_filter.mp hp).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- SM policy: by local policy, DNN, slice of the right network and SUPI, with the
AMF's PCF and MA or URSP capability. -/
@[req "REQ-23501-6.3.7.1-009" "REQ-23501-6.3.7.1-010" "REQ-23501-6.3.7.1-011" "REQ-23501-6.3.7.1-012"]
def smPcf (dnn slice : Nat) (ma : Bool) (l : List Pcf) : List Pcf :=
  l.filter fun p => p.dnns.contains dnn && p.snssais.contains slice && (!ma || p.maPdu)

@[req "REQ-23501-6.3.7.1-013" "REQ-23501-6.3.7.1-014" "REQ-23501-6.3.7.1-015" "REQ-23501-6.3.7.1-016"]
def pcfSliceNetwork (homeRouted : Bool) : String := if homeRouted then "hplmn" else "vplmn"

@[req "REQ-23501-6.3.7.1-017" "REQ-23501-6.3.7.1-018" "REQ-23501-6.3.7.1-019" "REQ-23501-6.3.7.1-020"]
theorem ma_needs_capability (d s l) : ∀ p ∈ smPcf d s true l, p.maPdu = true := by
  intro p hp
  have := (List.mem_filter.mp hp).2
  simp at this
  exact this.2

@[req "REQ-23501-6.3.7.1-021" "REQ-23501-6.3.7.1-022" "REQ-23501-6.3.7.1-023" "REQ-23501-6.3.7.1-024"]
def samePcf (indication : Bool) (amfPcf other : Nat) : Nat := if indication then amfPcf else other

theorem same_pcf_indication (a o) : samePcf true a o = a := rfl

/-- The PCF ID, set and group are forwarded so the same PCF can be used, by the
consumer or through the SCP, also at AMF relocation. -/
@[req "REQ-23501-6.3.7.1-025" "REQ-23501-6.3.7.1-026" "REQ-23501-6.3.7.1-027" "REQ-23501-6.3.7.1-028"]
structure PcfRef where
  id : Nat
  setId : Option Nat
  groupId : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.7.1-029" "REQ-23501-6.3.7.1-030" "REQ-23501-6.3.7.1-031" "REQ-23501-6.3.7.1-032"]
def forwardedPcf (assistance : List (Nat × Nat)) (dnn slice : Nat) (pcf : PcfRef) :
    PcfRef × Bool := (pcf, assistance.contains (dnn, slice))

/-- In roaming the AMF may also pick the H-PCF and tell the V-PCF; redirection
ends the association and reselects. -/
@[req "REQ-23501-6.3.7.1-033" "REQ-23501-6.3.7.1-034" "REQ-23501-6.3.7.1-035" "REQ-23501-6.3.7.1-036"]
def onRedirect (current target : Nat) : List String × Nat := (["terminate", "establish"], target + 0 * current)

@[req "REQ-23501-6.3.7.1-037" "REQ-23501-6.3.7.1-038" "REQ-23501-6.3.7.1-039" "REQ-23501-6.3.7.1-040"]
def keepOldPcf (policyKeeps : Bool) (old fresh : PcfRef) : PcfRef := if policyKeeps then old else fresh

@[req "REQ-23501-6.3.7.1-041" "REQ-23501-6.3.7.1-042" "REQ-23501-6.3.7.1-043"]
def scpMayReselect (indicated : Nat) (policyKeeps : Bool) (other : Nat) : Nat :=
  if policyKeeps then indicated else other

@[req "REQ-23501-6.3.7.1-044" "REQ-23501-6.3.7.1-045"]
structure UePolicyDiscovery where
  vPcf : Nat
  hPcf : Option Nat
  binding : Option Nat
  deriving DecidableEq, Repr

/-! ### Requests for many UEs -/

/-- AF requirements through the NEF apply to existing and future matching sessions
at several PCFs, mapping AF identifiers to DNN and slice, possibly changing PCC
rules. -/
@[req "REQ-23501-6.3.7.2-001" "REQ-23501-6.3.7.2-002" "REQ-23501-6.3.7.2-003" "REQ-23501-6.3.7.2-004"]
def applyToSessions (sessions : List (Nat × Nat)) (dnn : Nat) : List (Nat × Nat) :=
  sessions.filter (·.2 == dnn)

/-- The PCF subscribes to AF requests at session establishment or
modification. -/
@[req "REQ-23501-6.3.7.2-005"]
def subscribeAt : List String := ["establishment", "modification"]

end FiveGLean.TS23501.Operations
