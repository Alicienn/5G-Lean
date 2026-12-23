/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 5.1 to 5.3: access network, EPC and service provider selection

The selected WLANs (5.1.3.2.3), the service provider chosen among those reachable through them
and the NAI built for it (5.2.3.2), and the periodic return to the home network (5.3.4). ANQP,
802.1X and the ANDSF policy syntax (TS 24.312) are inputs.
-/

namespace FiveGLean.TS24302.Selection

open FiveGLean.Spec FiveGLean.TS24302
open FiveGLean.TS23003 (PlmnId)

/-- Who controls WLAN access selection and traffic routing (clause 6.10.2). -/
inductive Control where
  | andsf | ran
  deriving DecidableEq, Repr

/-! ## Selected WLANs (5.1.3.2.3) -/

/-- A discovered WLAN, with the attributes ANQP reports. -/
structure Wlan where
  ssid : String
  /-- Identifiers the RAN may list: SSID, BSSID, HESSID. -/
  identifiers : List String
  domainNames : List String
  trusted : Bool
  deriving DecidableEq, Repr

/-- The HomeNetworkPreference of the active WLANSP rule. -/
structure HomePreference where
  homeNetworkIndication : Bool
  /-- 3GPP_RPLMN_Preferred, `none` when not included. -/
  rplmnPreferred : Option Bool
  homeDomain : String
  equivalentHomeSps : List String
  deriving DecidableEq, Repr

/-- The home domain condition of a selection criterion: it applies when HomeNetworkIndication
is "1" and 3GPP_RPLMN_Preferred is absent or "0". -/
@[req "REQ-24302-5.1.3.2.3.3-005" "REQ-24302-5.1.3.2.3.3-006" "REQ-24302-5.1.3.2.3.3-007"]
def homeConditionApplies (p : HomePreference) : Bool :=
  p.homeNetworkIndication && p.rplmnPreferred != some true

/-- Such a WLAN qualifies when its domain name list has the home domain or a realm of the
EquivalentHomeSPs. -/
def qualifies (p : HomePreference) (otherCriteria : Wlan → Bool) (w : Wlan) : Bool :=
  otherCriteria w &&
    (!homeConditionApplies p ||
      w.domainNames.any fun d => d == p.homeDomain || p.equivalentHomeSps.contains d)

/-- The prioritized list of available WLANs under ANDSF rules: those meeting the criteria of the
active WLANSP rule. -/
@[req "REQ-24302-5.1.3.2.3.3-001" "REQ-24302-5.1.3.2.3.3-004"]
def andsfList (p : HomePreference) (otherCriteria : Wlan → Bool) (discovered : List Wlan) :
    List Wlan := discovered.filter (qualifies p otherCriteria)

/-- Under RAN rules a discovered WLAN is listed when it matches every WLAN identifier of one
entry of the list received with the move-traffic-to-WLAN indication. -/
@[req "REQ-24302-5.1.3.2.3.3-010"]
def ranList (entries : List (List String)) (discovered : List Wlan) : List Wlan :=
  discovered.filter fun w => entries.any fun e => e.all (w.identifiers.contains ·)

theorem mem_ranList (entries : List (List String)) (ws : List Wlan) (w : Wlan) :
    w ∈ ranList entries ws ↔ w ∈ ws ∧ ∃ e ∈ entries, ∀ i ∈ e, i ∈ w.identifiers := by
  simp [ranList, List.mem_filter, List.any_eq_true, List.all_eq_true]

/-- Lower priority criteria are tried when the highest priority ones leave no selected WLAN:
`criteria` is ordered by priority. -/
@[req "REQ-24302-5.1.3.2.3.3-008" "REQ-24302-5.1.3.2.3.3-011"]
def selectedByCriteria (criteria : List (Wlan → Bool)) (discovered : List Wlan) : List Wlan :=
  (criteria.map fun c => discovered.filter c).find? (!·.isEmpty) |>.getD []

theorem selectedByCriteria_first (c : Wlan → Bool) (cs : List (Wlan → Bool)) (ws : List Wlan)
    (h : (ws.filter c).isEmpty = false) : selectedByCriteria (c :: cs) ws = ws.filter c := by
  simp [selectedByCriteria, h]

/-! ## EPC identification and selection (5.2) -/

/-- The identification of an EPC. -/
inductive EpcId where
  | plmn (p : PlmnId)
  | realm (r : String)
  deriving DecidableEq, Repr

/-- The two forms of 5.2.2.1. -/
@[req "REQ-24302-5.2.2.1-001" "REQ-24302-5.2.2.1-002" "REQ-24302-5.2.2.1-003"]
def EpcId.isPlmnForm : EpcId → Bool
  | .plmn _ => true
  | .realm _ => false

/-- Manual selection presents the HPLMN and its equivalents first. -/
@[req "REQ-24302-5.2.2.2.2-001" "REQ-24302-5.2.2.2.2-002"]
def presentationOrder (isHome : EpcId → Bool) (available : List EpcId) : List EpcId :=
  available.filter isHome ++ available.filter (fun e => !isHome e)

/-- Every available network is presented, home ones before all others. -/
theorem presentationOrder_perm (isHome : EpcId → Bool) (l : List EpcId) :
    (presentationOrder isHome l).Perm l := List.filter_append_perm isHome l

theorem presentationOrder_home_first (isHome : EpcId → Bool) (l : List EpcId) (i j : Nat)
    (hi : i < j) (hj : j < (presentationOrder isHome l).length)
    (h : isHome ((presentationOrder isHome l)[j]) = true) :
    isHome ((presentationOrder isHome l)[i]'(by omega)) = true := by
  unfold presentationOrder at h hj ⊢
  by_cases hjl : j < (l.filter isHome).length
  · rw [List.getElem_append_left (by omega)]
    exact (List.mem_filter.1 (List.getElem_mem (by omega))).2
  · rw [List.getElem_append_right (by omega)] at h
    have := (List.mem_filter.1 (List.getElem_mem (l := l.filter fun e => !isHome e)
      (n := j - (l.filter isHome).length) (by simp at hj; omega))).2
    simp [h] at this

/-- How a network of a WiMAX list is shown: the network name of its MCC and MNC, or the pair
itself. -/
@[req "REQ-24302-5.2.3.1.2.2-002" "REQ-24302-5.2.3.1.2.2-003"]
def displayName (names : PlmnId → Option String) (p : PlmnId) : String ⊕ PlmnId :=
  match names p with
  | some n => .inl n
  | none => .inr p

/-! ## Service provider selection (5.2.3.2) -/

/-- What the UE knows when choosing a service provider among the realms reachable through the
selected WLANs. -/
structure SpConfig where
  /-- "3GPP RPLMN preferred". -/
  rplmnPreferred : Bool
  rplmnRealm : Option String
  equivalentVisited : List String
  hplmnRealm : String
  equivalentHome : List String
  /-- The PSPL, highest priority first. -/
  pspl : List String
  deriving Repr, DecidableEq

/-- The kind of provider chosen, which decides the NAI. -/
inductive SpKind where
  | rplmn | equivalentVisited | home | equivalentHome | preferred
  deriving DecidableEq, Repr

/-- Steps 3 and 4 of clause 5.2.3.2.3, over the realms `av` advertised. -/
@[req "REQ-24302-5.2.3.2.3-006" "REQ-24302-5.2.3.2.3-007" "REQ-24302-5.2.3.2.3-009"]
def selectSp (c : SpConfig) (av : List String) : Option (SpKind × String) :=
  (if c.rplmnPreferred then
    match c.rplmnRealm.filter (av.contains ·) with
    | some r => some (.rplmn, r)
    | none => (c.equivalentVisited.find? (av.contains ·)).map (.equivalentVisited, ·)
  else none).or
  (if av.contains c.hplmnRealm then some (.home, c.hplmnRealm)
   else ((c.equivalentHome.find? (av.contains ·)).map (.equivalentHome, ·)).or
     ((c.pspl.find? (av.contains ·)).map (.preferred, ·)))

/-- The RPLMN beats the equivalent visited providers. -/
@[req "REQ-24302-5.2.3.2.3-003" "REQ-24302-5.2.3.2.3-004" "REQ-24302-5.2.3.2.3-005"]
theorem rplmn_first (c : SpConfig) (av : List String) (r : String) (hp : c.rplmnPreferred = true)
    (hr : c.rplmnRealm = some r) (ha : r ∈ av) : selectSp c av = some (.rplmn, r) := by
  simp [selectSp, hp, hr, Option.filter, ha]

/-- Without the RPLMN preference the HPLMN is selected whenever it is available. -/
@[req "REQ-24302-5.2.3.2.3-010"]
theorem home_first (c : SpConfig) (av : List String) (hp : c.rplmnPreferred = false)
    (ha : c.hplmnRealm ∈ av) : selectSp c av = some (.home, c.hplmnRealm) := by
  simp [selectSp, hp, ha]

/-- An equivalent home provider beats the providers of the PSPL. -/
@[req "REQ-24302-5.2.3.2.3-011" "REQ-24302-5.2.3.2.3-014"]
theorem equivalentHome_before_pspl (c : SpConfig) (av : List String) (r : String)
    (hp : c.rplmnPreferred = false) (hh : c.hplmnRealm ∉ av)
    (hf : c.equivalentHome.find? (av.contains ·) = some r) :
    selectSp c av = some (.equivalentHome, r) := by
  simp only [selectSp, hp, Bool.false_eq_true, ite_false, Option.none_or]
  rw [ite_eq_right (by simpa using hh), hf]
  rfl

/-- The selected provider is one that is advertised. -/
theorem selectSp_available (c : SpConfig) (av : List String) (k : SpKind) (r : String)
    (h : selectSp c av = some (k, r)) : r ∈ av := by
  unfold selectSp at h
  rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
  · split at h
    · split at h
      next r' hr =>
        injection h with h; cases h
        have := (Option.filter_eq_some_iff.1 hr).2
        simpa using this
      next =>
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
        cases he; simpa using List.find?_some hx
    · cases h
  · split at h
    next hh => injection h with h; cases h; simpa using hh
    · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩ <;>
      · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
        cases he; simpa using List.find?_some hx

/-- The NAI of the selected provider. -/
inductive SpNai where
  | root
  | decorated (realm : String)
  | doubleDecorated (realm rplmnRealm : String)
  deriving DecidableEq, Repr

/-- Root NAI for the HPLMN advertised as a PLMN identity, double decoration for an equivalent
visited provider, single decoration otherwise. -/
@[req "REQ-24302-5.2.3.2.3-013"]
def spNai (c : SpConfig) (k : SpKind) (r : String) (advertisedAsPlmn : Bool) : SpNai :=
  match k with
  | .home => if advertisedAsPlmn then .root else .decorated r
  | .equivalentVisited => match c.rplmnRealm with
    | some rp => .doubleDecorated r rp
    | none => .decorated r
  | _ => .decorated r

/-- A trusted WLAN reached over S2a: the UE authenticates with the NAI of the selected
provider. -/
@[req "REQ-24302-5.2.3.2.1-001"]
def trustedWlanNai (c : SpConfig) (av : List String) (asPlmn : Bool) : Option SpNai :=
  (selectSp c av).map fun (k, r) => spNai c k r asPlmn

/-! ## Reselection (5.3) -/

/-- What triggers the network reselection procedure. -/
structure ReselectionTrigger where
  userRequest : Bool
  operatorPolicy : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-5.3.1-001"]
def reselect (t : ReselectionTrigger) : Bool := t.userRequest || t.operatorPolicy

/-- Periodic attempts to return to the HPLMN or an EHPLMN, in automatic mode. -/
structure ReturnState where
  automatic : Bool
  onHomeOrEquivalent : Bool
  /-- The EFHPPLMN value in minutes, when the UE has it. -/
  efHpplmn : Option Nat
  deriving DecidableEq, Repr

/-- The period of the attempts, in minutes: EFHPPLMN when available, otherwise a value chosen
by the implementation that is raised to 30 minutes. -/
@[req "REQ-24302-5.3.4-001" "REQ-24302-5.3.4-002" "REQ-24302-5.3.4-004"]
def returnPeriod (s : ReturnState) (implementationChoice : Nat) : Option Nat :=
  if s.automatic && !s.onHomeOrEquivalent then
    some (s.efHpplmn.getD (max implementationChoice 30))
  else none

theorem returnPeriod_min (s : ReturnState) (c p : Nat) (h : returnPeriod s c = some p)
    (hf : s.efHpplmn = none) : 30 ≤ p := by
  unfold returnPeriod at h
  split at h <;> simp_all <;> omega

theorem returnPeriod_home (s : ReturnState) (c : Nat) (h : s.onHomeOrEquivalent = true) :
    returnPeriod s c = none := by simp [returnPeriod, h]

end FiveGLean.TS24302.Selection
