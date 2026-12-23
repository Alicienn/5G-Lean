/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Andsf

/-!
# TS 23.402 clauses 4.8.6 and 4.8.7: RAN assistance, RAN rules and LWA or RCLWI

Evaluation of the RAN validity conditions of ANDSF rules, the choice between ANDSF rules
and RAN rules, and the co-existence with LWA and RCLWI signalling.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## RAN validity conditions -/

/-- A low threshold is met below it, a high threshold above it. -/
inductive Direction where
  | low | high
  deriving DecidableEq, Repr

/-- Where the threshold of a condition comes from. -/
inductive ThresholdSource where
  /-- A 3GPP access threshold given by the RAN. -/
  | ran3gpp (ran : Option Int)
  /-- A WLAN access threshold given by the RAN, by the ANDSF, or both. -/
  | wlan (ran andsf : Option Int)
  deriving Repr

/-- One threshold condition of a rule. -/
structure ThresholdCondition where
  direction : Direction
  source : ThresholdSource
  deriving Repr

/-- The threshold used: for a WLAN threshold given by both, the RAN one, and the ANDSF one
only when the RAN one is not available. -/
@[req "REQ-23402-4.8.6.3-012" "REQ-23402-4.8.6.3-013"]
def ThresholdSource.value : ThresholdSource → Option Int
  | .ran3gpp r => r
  | .wlan r a => r.orElse fun _ => a

theorem ran_beats_andsf (x y : Int) : (ThresholdSource.wlan (some x) (some y)).value = some x := rfl

theorem andsf_as_fallback (y : Int) : (ThresholdSource.wlan none (some y)).value = some y := rfl

/-- A threshold condition compares the measured value (3GPP) or the value of the selected
WLAN with the threshold: a low threshold holds when the value is smaller, a high one when it
is higher. A condition whose threshold is not available is false. -/
@[req "REQ-23402-4.8.6.3-004" "REQ-23402-4.8.6.3-005"
  "REQ-23402-4.8.6.3-007" "REQ-23402-4.8.6.3-010"]
def ThresholdCondition.holds (c : ThresholdCondition) (measured : Int) : Bool :=
  match c.source.value with
  | none => false
  | some t =>
    match c.direction with
    | .low => decide (measured < t)
    | .high => decide (t < measured)

@[req "REQ-23402-4.8.6.3-006" "REQ-23402-4.8.6.3-009"]
theorem missing_threshold_false (d : Direction) (m : Int) :
    (ThresholdCondition.mk d (.ran3gpp none)).holds m = false ∧
      (ThresholdCondition.mk d (.wlan none none)).holds m = false := ⟨rfl, rfl⟩

@[req "REQ-23402-4.8.6.3-008" "REQ-23402-4.8.6.3-011"]
theorem low_and_high_examples (t : Int) :
    (ThresholdCondition.mk .low (.wlan (some t) none)).holds (t - 1) = true ∧
      (ThresholdCondition.mk .high (.wlan (some t) none)).holds (t + 1) = true := by
  simp [ThresholdCondition.holds, ThresholdSource.value]
  omega

/-- The OPI condition: the bitwise AND of the RAN OPI and the provisioned OPI is non-zero;
false when the RAN gives no OPI. The meaning of the bits is operator specific. -/
@[req "REQ-23402-4.8.6.3-014" "REQ-23402-4.8.6.3-015"
  "REQ-23402-4.8.6.3-016" "REQ-23402-4.8.6.2-012"]
def opiHolds (provisioned : Nat) (fromRan : Option Nat) : Bool :=
  match fromRan with
  | none => false
  | some v => (v &&& provisioned) != 0

theorem opi_needs_value (p : Nat) : opiHolds p none = false := rfl

/-- The RAN validity conditions of a rule. -/
structure RanValidity where
  thresholds : List (ThresholdCondition × Int)
  opi : Option Nat
  /-- All thresholds must hold, or at least one. -/
  requireAll : Bool
  deriving Repr

/-- A rule that uses thresholds or OPI carries RAN validity conditions: each threshold is
tied to a 3GPP or WLAN threshold, the OPI condition carries the ANDSF bitmap, and an
indicator says whether all or one threshold suffices. -/
@[req "REQ-23402-4.8.6.2-007" "REQ-23402-4.8.6.2-008"
  "REQ-23402-4.8.6.2-010" "REQ-23402-4.8.6.2-011"]
def RanValidity.thresholdResults (v : RanValidity) : List Bool :=
  v.thresholds.map fun p => p.1.holds p.2

/-- The rule may carry several threshold conditions and one OPI condition; it is valid when the
OPI condition holds and, per the indicator, all or at least one of the thresholds hold. -/
@[req "REQ-23402-4.8.6.3-002" "REQ-23402-4.8.6.3-003" "REQ-23402-4.8.6.2-009"
  "REQ-23402-4.8.6.2-015"]
def RanValidity.valid (v : RanValidity) (ranOpi : Option Nat) : Bool :=
  (match v.opi with | some p => opiHolds p ranOpi | none => true) &&
    (if v.requireAll then v.thresholdResults.all id else v.thresholdResults.any id)

theorem all_implies_any (v : RanValidity) (o : Option Nat) (hne : v.thresholds ≠ [])
    (h : RanValidity.valid { v with requireAll := true } o = true) :
    RanValidity.valid { v with requireAll := false } o = true := by
  simp only [RanValidity.valid, RanValidity.thresholdResults, ite_true, Bool.false_eq_true,
    ite_false, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  have := h.2
  rw [hx] at this ⊢
  simp_all

/-- Whether a rule with RAN validity conditions is evaluated as valid. They are ignored (taken
as true) for an IARP rule used for internal APN routing, and for HPLMN rules applied while
roaming. -/
@[req "REQ-23402-4.8.6.3-001" "REQ-23402-4.8.6.3-017" "REQ-23402-4.8.6.4-006"]
def evaluateRule (ignoreRanConditions : Bool) (v : RanValidity) (ranOpi : Option Nat) : Bool :=
  ignoreRanConditions || v.valid ranOpi

theorem ignored_is_valid (v : RanValidity) (o : Option Nat) : evaluateRule true v o = true := rfl

/-! ## ANDSF rules or RAN rules (clause 4.8.6.4) -/

/-- The rules a UE holds from one PLMN. -/
structure RuleHolding where
  isrpFromHplmn : Bool
  isrpFromVplmn : Bool
  ismpFromHplmn : Bool
  ismpFromVplmn : Bool
  deriving DecidableEq, Repr

/-- The two controllers of the WLAN behaviour inside one PLMN: never a combination. -/
inductive Controller where
  | andsf | ran
  deriving DecidableEq, Repr

/-- A UE able to route simultaneously follows ANDSF when it has a valid ISRP rule of the
PLMN concerned, else the RAN rules. -/
@[req "REQ-23402-4.8.6.4-001" "REQ-23402-4.8.6.4-003"
  "REQ-23402-4.8.6.4-004" "REQ-23402-4.8.6.4-005"]
def controllerSimultaneous (roaming : Bool) (h : RuleHolding) : Controller :=
  if (if roaming then h.isrpFromVplmn else h.isrpFromHplmn) then .andsf else .ran

@[req "REQ-23402-4.8.6.4-007" "REQ-23402-4.8.6.4-008"]
theorem vplmn_isrp_decides (h : RuleHolding) :
    controllerSimultaneous true h = if h.isrpFromVplmn then .andsf else .ran := rfl

/-- A UE routing over one access follows ANDSF when it has an ISMP rule, else the RAN rules or
the RCLWI command. -/
@[req "REQ-23402-4.8.6.4-010" "REQ-23402-4.8.6.4-011"
  "REQ-23402-4.8.6.4-015" "REQ-23402-4.8.6.4-016"]
def controllerSingle (roaming : Bool) (h : RuleHolding) : Controller :=
  if (if roaming then h.ismpFromVplmn else h.ismpFromHplmn) then .andsf else .ran

/-- While applying the RAN rules the UE may still apply HPLMN IARP for APN rules to the
internal routing over its PDN connections, ignoring their RAN validity conditions. -/
@[req "REQ-23402-4.8.6.4-002"]
def appliedRuleSets (c : Controller) (hasHplmnIarpForApn : Bool) : List String :=
  match c with
  | .andsf => ["ANDSF"]
  | .ran => if hasHplmnIarpForApn then ["RAN", "IARP for APN"] else ["RAN"]

/-- When the RAN rules ask to move all PDN connections to WLAN, all move if each may move,
and none moves if one of them is not allowed to. -/
@[req "REQ-23402-4.8.6.4-012" "REQ-23402-4.8.6.4-013"]
def moveAllToWlan (connections : List Nat) (allowed : Nat → Bool) : List Nat :=
  if connections.all allowed then connections else []

theorem all_or_nothing (cs : List Nat) (a : Nat → Bool) :
    moveAllToWlan cs a = cs ∨ moveAllToWlan cs a = [] := by
  unfold moveAllToWlan; split <;> simp

/-! ## LWA, LWIP and RCLWI (clause 4.8.7) -/

/-- What made the UE choose its current WLAN. -/
inductive WlanChoice where
  | noneSelected | userPreference | andsfRule
  deriving DecidableEq, Repr

/-- The configuration of the UE about accepting LWA or RCLWI (and LWIP) signalling: always,
never, or with exceptions by PLMN. -/
structure SignallingConfig where
  acceptByDefault : Bool
  exceptPlmns : List String
  deriving Repr

/-- The configured behaviour in a PLMN; without configuration the UE always accepts. -/
@[req "REQ-23402-4.8.7.2-005" "REQ-23402-4.8.7.2-006" "REQ-23402-4.8.7.2-007"]
def configuredAccept (c : Option SignallingConfig) (plmn : String) : Bool :=
  match c with
  | none => true
  | some k => if k.exceptPlmns.contains plmn then !k.acceptByDefault else k.acceptByDefault

theorem unconfigured_accepts (p : String) : configuredAccept none p = true := rfl

/-- Co-existence of ANDSF, LWA or RCLWI and the user preferences: LWA or RCLWI signalling is
accepted with no WLAN selected, ignored when the user chose the WLAN, and per configuration
when ANDSF rules did. -/
@[req "REQ-23402-4.8.7.2-001" "REQ-23402-4.8.7.2-002" "REQ-23402-4.8.7.2-003"
  "REQ-23402-4.8.7.2-004"]
def acceptLwa (w : WlanChoice) (c : Option SignallingConfig) (plmn : String) : Bool :=
  match w with
  | .noneSelected => true
  | .userPreference => false
  | .andsfRule => configuredAccept c plmn

theorem user_choice_prevails (c : Option SignallingConfig) (p : String) :
    acceptLwa .userPreference c p = false := rfl

/-- LWIP follows the same configuration as LWA and RCLWI. -/
@[req "REQ-23402-4.8.7.3-001"]
def acceptLwip (c : Option SignallingConfig) (plmn : String) : Bool := configuredAccept c plmn

/-- In ECM-CONNECTED mode under LWA or RCLWI the UE applies no WLANSP, ISRP or IARP NSWO rules,
but still the IARP for APN rules for its connections. -/
@[req "REQ-23402-4.8.7.2-011" "REQ-23402-4.8.7.2-012"]
def rulesWhenLwa (ecmConnected hasIarp : Bool) : List String :=
  if ecmConnected then (if hasIarp then ["IARP for APN"] else [])
  else ["WLANSP", "ISRP", "IARP"]

theorem no_wlansp_under_lwa (b : Bool) : "WLANSP" ∉ rulesWhenLwa true b := by
  cases b <;> decide

/-- WLAN re-selection is rate limited, and switching between ECM-CONNECTED and ECM-IDLE does not
by itself trigger one. -/
@[req "REQ-23402-4.8.7.2-008" "REQ-23402-4.8.7.2-010"]
def mayReselect (sinceLast minInterval : Nat) (onlyEcmTransition : Bool) : Bool :=
  !onlyEcmTransition && decide (minInterval ≤ sinceLast)

theorem transition_never_reselects (a b : Nat) : mayReselect a b true = false := rfl

/-- The user preferences come before ANDSF rules and RAN rules. -/
@[req "REQ-23402-4.8.6.1-004"]
def effectiveDecision {α : Type} (user rules : Option α) : Option α := user.orElse fun _ => rules

theorem user_first {α : Type} (u : α) (r : Option α) : effectiveDecision (some u) r = some u := rfl

/-! ## What the RAN assistance information provides -/

/-- The RAN assistance information: 3GPP access thresholds, WLAN thresholds (beacon RSSI,
channel utilisation, backhaul rate) and the operator policy indication bitmap. -/
structure RanAssistance where
  thresholds3gpp : List Int
  wlanThresholds : List Int
  opi : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23402-4.8.6.1-001" "REQ-23402-4.8.6.1-002" "REQ-23402-4.8.6.2-004"
  "REQ-23402-4.8.6.2-005"]
def thresholdSourceFor (ran : Option RanAssistance) (i : Nat) (andsf : Option Int) :
    ThresholdSource :=
  .wlan (ran.bind fun r => r.wlanThresholds[i]?) andsf

/-- The thresholds given in a cell may change whether ANDSF rules are valid: ISRP and IARP
rules may use them. -/
@[req "REQ-23402-4.8.6.1-003" "REQ-23402-4.8.6.2-001" "REQ-23402-4.8.6.2-002"
  "REQ-23402-4.8.6.2-003"]
def ruleKindsUsingRanInfo : List String := ["ISRP for IFOM", "ISRP for MAPCON", "ISRP for NSWO",
  "IARP for APN", "IARP for NSWO"]

/-- A rule may combine them, and the meaning of the OPI bits is left to the operator: the bit
test uses no interpretation of them. -/
@[req "REQ-23402-4.8.6.2-006" "REQ-23402-4.8.6.2-013" "REQ-23402-4.8.6.2-014"]
theorem opi_bits_uninterpreted (p v : Nat) : opiHolds p (some v) = ((v &&& p) != 0) := rfl

/-- LWA, LWIP and RCLWI may be supported next to the ANDSF procedures. -/
inductive RanWlanProcedure where
  | lwa | lwip | rclwi
  deriving DecidableEq, Repr

@[req "REQ-23402-4.8.7.1-001" "REQ-23402-4.8.7.1-002" "REQ-23402-4.8.7.1-003"
  "REQ-23402-4.8.7.1-004"]
def supported (l : List RanWlanProcedure) (andsf : Bool) : List RanWlanProcedure × Bool := (l, andsf)

end FiveGLean.TS23402
