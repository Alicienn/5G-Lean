/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.General
import FiveGLean.TS29558.Procedures.Core
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clauses 6 and 7: constraints stated in the attribute descriptions

What the generated attribute tables cannot express: the reach of a BDT subscription, where the
notifications go, expiry, map keys, the criteria that may appear, the actions that exclude each
other, the decision to enter or leave the direct communication mode between UEs, and CAPIF.
-/

namespace FiveGLean.TS29548

open FiveGLean.Spec

/-! ## Notification URIs -/

/-- Notifications of a subscription, delivery, event or measurement go to the URI that the
consumer gave. -/
@[req "REQ-29548-6.1.6.2.8-004" "REQ-29548-6.1.6.2.14-004" "REQ-29548-6.2.6.2.7-001"
  "REQ-29548-6.2.6.2.11-001"]
def deliveryUri (notifUri : String) : String := notifUri

/-- The URI for ACR event and transmission quality measurement notifications. -/
@[req "REQ-29548-6.3.6.2.9-001" "REQ-29548-6.4.6.2.2-001"]
def eventDeliveryUri (notifUri : String) : String := deliveryUri notifUri

/-- A patch replaces the notification URI when it carries a new one. -/
@[req "REQ-29548-6.1.6.2.9-002" "REQ-29548-6.2.6.2.12-001" "REQ-29548-6.4.6.2.4-002"]
def patchedUri (old : String) (new : Option String) : String := new.getD old

theorem patchedUri_keeps (u : String) : patchedUri u none = u := rfl

/-! ## Background data transfer (clause 6.6.6) -/

/-- A `UsageThreshold` (TS 29.122): duration and volumes. -/
structure UsageThreshold where
  duration : Option Nat := none
  totalVolume : Option Nat := none
  downlinkVolume : Option Nat := none
  uplinkVolume : Option Nat := none
  deriving Repr, DecidableEq

/-- A `BdtSubscription`. -/
structure BdtSubscription where
  valServiceId : String
  valUeIds : List String := []
  valGroupId : Option String := none
  area : List String := []
  policyGuidances : List String := []
  notifUri : String
  /-- Size of the data to be stored. -/
  dataVolume : UsageThreshold
  /-- Present only when feature negotiation takes place. -/
  suppFeat : Option String := none
  deriving Repr, DecidableEq

/-- A transfer of a UE is covered by the subscription when it is of the VAL service, by one of
the UEs or a member of the group, within the location area. -/
@[req "REQ-29548-6.6.6.2.2-001" "REQ-29548-6.6.6.2.2-002" "REQ-29548-6.6.6.2.2-003"
  "REQ-29548-6.6.6.2.2-004"]
def bdtApplies (b : BdtSubscription) (service ue : String) (groups : List String)
    (location : String) : Bool :=
  service == b.valServiceId &&
    (b.valUeIds.contains ue || b.valGroupId.any groups.contains) && b.area.contains location

/-- The policy guidance applies to the covered transfers only. -/
@[req "REQ-29548-6.6.6.2.2-005" "REQ-29548-6.6.6.2.2-006"]
def bdtGuidance (b : BdtSubscription) (service ue : String) (groups : List String)
    (location : String) : Option (List String × String) :=
  if bdtApplies b service ue groups location then some (b.policyGuidances, b.notifUri) else none

/-- A transfer of another VAL service gets no guidance. -/
theorem bdtGuidance_other_service (b : BdtSubscription) (s u : String) (g : List String)
    (l : String) (h : s ≠ b.valServiceId) : bdtGuidance b s u g l = none := by
  simp [bdtGuidance, bdtApplies, h]

/-- A `BdtSubscriptionPatch`: what it carries replaces the old value. -/
@[req "REQ-29548-6.6.6.2.3-001" "REQ-29548-6.6.6.2.3-002" "REQ-29548-6.6.6.2.3-003"]
def bdtPatch (b : BdtSubscription) (area guidances : Option (List String))
    (notifUri : Option String) : BdtSubscription :=
  { b with area := area.getD b.area, policyGuidances := guidances.getD b.policyGuidances,
           notifUri := patchedUri b.notifUri notifUri }

theorem bdtPatch_empty (b : BdtSubscription) : bdtPatch b none none none = b := rfl

/-! ## Expiry -/

/-- A subscription or configuration with an expiration time has expired once the time has
passed; without one it never expires. -/
@[req "REQ-29548-6.4.6.2.2-003"]
def expired (now : Nat) (expiry : Option Nat) : Bool := expiry.any (· ≤ now)

/-- Without an expiration time a subscription lives until it is deleted. -/
@[req "REQ-29548-6.4.6.2.2-005"]
theorem expired_none (now : Nat) : expired now none = false := rfl

/-- The policy configuration without an expiration time does not expire. -/
@[req "REQ-29548-6.5.6.2.2-002" "REQ-29548-6.5.6.2.9-002"]
def policyExpired (now : Nat) (expiry : Option Nat) : Bool := expired now expiry

theorem policyExpired_none (now : Nat) : policyExpired now none = false := rfl

/-! ## Map keys and criteria -/

/-- The data access statistics and data management statistics are keyed by the name of the
SEALDD entity that they are about. -/
@[req "REQ-29548-6.2.6.2.9-001" "REQ-29548-6.2.6.2.10-001"]
def entityKeyed (names : List String) (m : List (String × Nat)) : Bool :=
  m.all fun e => names.contains e.1

/-- The keys of a map are unique strings. -/
@[req "REQ-29548-6.4.6.2.2-002" "REQ-29548-6.4.6.2.3-002"]
def uniqueKeys {β : Type} (m : List (String × β)) : Bool := decide (m.map Prod.fst).Nodup

theorem uniqueKeys_cons {β : Type} (k : String) (v : β) (m : List (String × β))
    (h : uniqueKeys ((k, v) :: m) = true) : k ∉ m.map Prod.fst := by
  simp only [uniqueKeys, decide_eq_true_eq, List.map_cons, List.nodup_cons] at h
  exact h.1

/-- An update keys an entry as at the creation of the subscription. -/
@[req "REQ-29548-6.4.6.2.4-001"]
def patchKeysExist {β : Type} (created patch : List (String × β)) : Bool :=
  uniqueKeys patch && patch.all fun e => (created.map Prod.fst).contains e.1

/-- Only criteria of the subscribed measurements are given; `ids` is the content of `measId`. -/
@[req "REQ-29548-6.4.6.2.3-003" "REQ-29548-6.5.6.2.6-001"]
def criteriaOfMeasurements (ids : List String) (criteriaMeasIds : List String) : Bool :=
  criteriaMeasIds.all ids.contains

theorem criteriaOfMeasurements_mem (ids cs : List String)
    (h : criteriaOfMeasurements ids cs = true) (c : String) (hc : c ∈ cs) : c ∈ ids :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h c hc)

/-- With no report that matches, the historical reports are an empty array. -/
@[req "REQ-29548-6.4.6.2.9-001"]
def historyReports {β : Type} (matches_ : β → Bool) (all : List β) : List β :=
  all.filter matches_

theorem historyReports_none {β : Type} (m : β → Bool) (l : List β)
    (h : ∀ r ∈ l, m r = false) : historyReports m l = [] :=
  List.filter_eq_nil_iff.mpr fun r hr => by simp [h r hr]

/-! ## Bandwidth control and offloading (clause 6.5.6) -/

/-- The bandwidth control actions must not contain a re-allocation and its refusal for the same
direction. -/
@[req "REQ-29548-6.5.6.2.4-001"]
def bandwidthActionsOk (actions : List String) : Bool :=
  !(actions.contains "REALLOCATE_DL" && actions.contains "NOT_REALLOCATE_DL") &&
  !(actions.contains "REALLOCATE_UL" && actions.contains "NOT_REALLOCATE_UL")

theorem bandwidthActionsOk_exclusive (a : List String) (h : bandwidthActionsOk a = true)
    (hd : "REALLOCATE_DL" ∈ a) : "NOT_REALLOCATE_DL" ∉ a := by
  intro hn
  simp [bandwidthActionsOk, hd, hn] at h

/-- The traffic is offloaded to WLAN during the time windows of the time thresholds. -/
@[req "REQ-29548-6.5.6.2.11-002"]
def offloadToWlan (windows : List (Nat × Nat)) (now : Nat) : Bool :=
  windows.any fun w => w.1 ≤ now && now ≤ w.2

/-! ## The direct communication mode between UEs (clause 6.5.6.2.16) -/

/-- A threshold with an optional minimum and maximum. -/
structure Threshold where
  min : Option Nat := none
  max : Option Nat := none
  deriving Repr, DecidableEq

/-- An entering threshold is crossed below the minimum or above the maximum. -/
def Threshold.entered (t : Threshold) (x : Nat) : Bool :=
  t.min.any (x < ·) || t.max.any (· < x)

/-- A leaving threshold is crossed above the minimum or below the maximum. -/
def Threshold.left (t : Threshold) (x : Nat) : Bool :=
  t.min.any (· < x) || t.max.any (x < ·)

/-- A measurement of the distance, the QoS or the QoE between two UEs. -/
structure Measurement where
  proximity : Nat
  qos : Nat
  qoe : Nat
  deriving Repr, DecidableEq

/-- The thresholds of a `UEToUEPolicy`. -/
structure UeToUePolicy where
  entProxThresh : Threshold := {}
  leavProxThresh : Threshold := {}
  entQoSThresh : Threshold := {}
  leavQoSThresh : Threshold := {}
  entQoEThresh : Threshold := {}
  leavQoEThresh : Threshold := {}
  deriving Repr, DecidableEq

/-- The direct mode is entered when one of the entering thresholds is crossed
(AMB-2954801). -/
@[req "REQ-29548-6.5.6.2.16-001" "REQ-29548-6.5.6.2.16-003" "REQ-29548-6.5.6.2.16-005"]
def UeToUePolicy.enter (p : UeToUePolicy) (m : Measurement) : Bool :=
  p.entProxThresh.entered m.proximity || p.entQoSThresh.entered m.qos ||
    p.entQoEThresh.entered m.qoe

/-- The direct mode is left when one of the leaving thresholds is crossed. -/
@[req "REQ-29548-6.5.6.2.16-002" "REQ-29548-6.5.6.2.16-004" "REQ-29548-6.5.6.2.16-006"]
def UeToUePolicy.leave (p : UeToUePolicy) (m : Measurement) : Bool :=
  p.leavProxThresh.left m.proximity || p.leavQoSThresh.left m.qos ||
    p.leavQoEThresh.left m.qoe

/-- The mode after a measurement: whether the UEs communicate directly. -/
def UeToUePolicy.step (p : UeToUePolicy) (direct : Bool) (m : Measurement) : Bool :=
  if direct then !p.leave m else p.enter m

/-- When a measurement does not both ask to enter and to leave, repeating it does not change
the mode again: there is no oscillation. -/
theorem UeToUePolicy.step_stable (p : UeToUePolicy) (d : Bool) (m : Measurement)
    (h : ¬(p.enter m = true ∧ p.leave m = true)) :
    p.step (p.step d m) m = p.step d m := by
  cases d <;> cases he : p.enter m <;> cases hl : p.leave m <;> simp_all [UeToUePolicy.step]

/-- Without thresholds the direct mode is never entered. -/
theorem UeToUePolicy.step_none (m : Measurement) : ({} : UeToUePolicy).step false m = false := by
  simp [UeToUePolicy.step, UeToUePolicy.enter, Threshold.entered]

/-! ## Identifiers and queries -/

/-- A hexadecimal digit. -/
def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A UUID of version 4: groups of 8, 4, 4, 4 and 12 hexadecimal digits, the third one starting
with 4 and the fourth with 8, 9, a or b. -/
def isUuidV4 (s : String) : Bool :=
  match s.splitOn "-" with
  | [a, b, c, d, e] =>
    a.length == 8 && b.length == 4 && c.length == 4 && d.length == 4 && e.length == 12 &&
      [a, b, c, d, e].all (·.all isHex) && c.toList.head? == some '4' &&
      d.toList.head?.any (fun x => "89abAB".toList.contains x)
  | _ => false

/-- An identifier that a consumer assigns is based on its own identifier, or is a version 4
UUID. -/
@[req "REQ-29548-6.2.6.3.2-002"]
def identifierOk (consumerId id : String) : Bool :=
  (consumerId != "" && id.startsWith consumerId) || isUuidV4 id

/-- The `supp-feat` query parameter is sent only when features are to be negotiated. -/
@[req "REQ-29548-6.2.3.2.3.1-002" "REQ-29548-6.3.3.2.3.2-003" "REQ-29548-6.4.3.4.3.1-002"]
def suppFeatParamOk (negotiating present : Bool) : Bool := !present || negotiating

/-- A collection query that matches no data storage returns an empty array. -/
@[req "REQ-29548-6.2.3.2.3.1-005"]
def storagesMatching {β : Type} (matches_ : β → Bool) (all : List β) : List β :=
  historyReports matches_ all

/-- A DD context pull that asks for the policies gets the configured ones with the context. -/
@[req "REQ-29548-6.3.3.2.3.2-002"]
def pulledContext (includePolicies : Bool) (context : String) (policies : List String) :
    String × List String :=
  (context, if includePolicies then policies else [])

/-! ## CAPIF (clause 7) -/

/-- The SEALDD Server APIs follow the CAPIF provisions of TS 29.549 clause 8. -/
@[req "REQ-29548-7-001"]
def capifOk (c : FiveGLean.TS29549.CapifSupport) : Bool := c.functionsOk && c.securityOk

end FiveGLean.TS29548
