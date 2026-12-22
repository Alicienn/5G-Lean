/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29519.Operation
import FiveGLean.TS29519.Conditions

/-!
# TS 29.519: subscriptions and notifications (clauses 5.3, 6.3, 7.6 and the subscription types)

The notification operations, the choice of the subscription expiry time, the immediate report and
the content rules of the change notifications.
-/

namespace FiveGLean.TS29519

open FiveGLean.TS29501 (Method)

/-! ## Notification operations -/

/-- The callback resource: the URI given at subscription. -/
def callback : Resource := ⟨"{notificationUri}", ["notificationUri"]⟩

/-- A notification: a POST with an array of the given type, acknowledged with 204. -/
def notification (bodyType : String) : Operation where
  resource := callback
  method := .post
  query := []
  requestBody := [⟨bodyType, .mandatory, "1..N"⟩]
  responses := [⟨204, "", .unspecified, ""⟩]
  headers := []

/-- Policy data change notification (clause 5.3.2). -/
@[req "REQ-29519-5.3.1-001" "REQ-29519-5.3.2-001" "REQ-29519-5.3.2-002" "REQ-29519-5.3.2-003"]
def policyDataNotification : Operation := notification "array(PolicyDataChangeNotification)"

/-- Traffic influence data change notification (clause 6.3.3): `TrafficInfluDataNotif` elements
with the feature `EnhancedInfluDataNotification`, `TrafficInfluData` elements otherwise. -/
@[req "REQ-29519-6.3.3.2-001" "REQ-29519-6.3.3.2-002" "REQ-29519-6.3.3.2-003"
  "REQ-29519-6.3.3.2-004"]
def influenceDataNotification (enhanced : Bool) : Operation :=
  notification (if enhanced then "array(TrafficInfluDataNotif)" else "array(TrafficInfluData)")

/-- Application data change notification (clause 6.3.4). -/
@[req "REQ-29519-6.3.1-001" "REQ-29519-6.3.4-001" "REQ-29519-6.3.4-002" "REQ-29519-6.3.4-003"]
def applicationDataNotification : Operation := notification "array(ApplicationDataChangeNotif)"

/-- Exposure data change notification (clause 7.6). -/
@[req "REQ-29519-7.6.1-001" "REQ-29519-7.6.2-001" "REQ-29519-7.6.2-002"]
def exposureDataNotification : Operation := notification "array(ExposureDataChangeNotification)"

/-- A notification is sent to the URI provided by the subscriber and accepted with 204 only. -/
theorem notification_acknowledged (t : String) (status : Nat) (d : String)
    (h : (notification t).responseAllowed status d = true) : status = 204 ∧ d = "" := by
  simp [notification, Operation.responseAllowed] at h
  exact ⟨h.1.symm, h.2⟩

/-! ## Expiry of a subscription -/

/-- The expiry the UDR confirms: not later than the suggested one, within the operator limit. -/
def confirmExpiry (suggested limit : Option Nat) : Option Nat :=
  match suggested, limit with
  | some s, some l => some (min s l)
  | some s, none => some s
  | none, l => l

/-- Policy data subscriptions. -/
@[req "REQ-29519-5.4.2.10-006" "REQ-29519-5.4.2.10-007" "REQ-29519-5.4.2.10-008"
  "REQ-29519-5.4.2.10-009"]
def policySubscriptionExpiry (suggested limit : Option Nat) : Option Nat :=
  confirmExpiry suggested limit

/-- Influence data subscriptions. -/
@[req "REQ-29519-6.4.2.2-025" "REQ-29519-6.4.2.2-026" "REQ-29519-6.4.2.2-027"
  "REQ-29519-6.4.2.2-028"]
def influenceSubscriptionExpiry (suggested limit : Option Nat) : Option Nat :=
  confirmExpiry suggested limit

/-- Application data subscriptions. -/
@[req "REQ-29519-6.4.2.10-001" "REQ-29519-6.4.2.10-002" "REQ-29519-6.4.2.10-003"
  "REQ-29519-6.4.2.10-004"]
def applicationSubscriptionExpiry (suggested limit : Option Nat) : Option Nat :=
  confirmExpiry suggested limit

/-- Exposure data subscriptions. -/
@[req "REQ-29519-7.3.2.4-001" "REQ-29519-7.3.2.4-002" "REQ-29519-7.3.2.4-003"
  "REQ-29519-7.3.2.4-004"]
def exposureSubscriptionExpiry (suggested limit : Option Nat) : Option Nat :=
  confirmExpiry suggested limit

/-- A suggestion is always confirmed, with a time not later than it. -/
theorem confirmExpiry_suggested (s : Nat) (limit : Option Nat) :
    ∃ c, confirmExpiry (some s) limit = some c ∧ c ≤ s := by
  cases limit with
  | none => exact ⟨s, rfl, Nat.le_refl s⟩
  | some l => exact ⟨min s l, rfl, Nat.min_le_left s l⟩

/-! ## Immediate report -/

/-- The response of a subscription creation or modification. -/
structure SubscriptionResponse where
  /-- The request asked for an immediate report (`immRep = true`). -/
  immRep : Bool
  /-- There is matching data to report. -/
  matching : Bool
  deriving DecidableEq, Repr

/-- `immReports` carries the matching data when an immediate report was asked for. -/
def immediateReport (r : SubscriptionResponse) (p : Attrs) : Bool :=
  onlyWhen r.immRep "immReports" p && requiredWhen (r.immRep && r.matching) "immReports" p

/-- Policy data subscriptions, on POST and on PUT. -/
@[req "REQ-29519-5.4.2.10-003" "REQ-29519-5.4.2.10-004" "REQ-29519-5.4.2.10-005"]
def policyImmediateReport (r : SubscriptionResponse) (p : Attrs) : Bool := immediateReport r p

/-- Influence data subscriptions. -/
@[req "REQ-29519-6.4.2.2-031" "REQ-29519-6.4.2.2-032"]
def influenceImmediateReport (r : SubscriptionResponse) (p : Attrs) : Bool := immediateReport r p

/-- Exposure data subscriptions. -/
@[req "REQ-29519-7.3.2.4-007" "REQ-29519-7.3.2.4-008"]
def exposureImmediateReport (r : SubscriptionResponse) (p : Attrs) : Bool := immediateReport r p

/-- Application data subscriptions: with `ImmediateReportPcc` the reports go in `immReports`,
otherwise AM influence data go in `amInfluEntries`, which needs an `AM` data filter. -/
@[req "REQ-29519-6.4.2.10-005" "REQ-29519-6.4.2.10-006" "REQ-29519-6.4.2.10-009"]
def applicationImmediateReport (immRep immediateReportPcc : Bool) (dataInds : List String)
    (p : Attrs) : Bool :=
  onlyWhen (immRep && dataInds.contains "AM") "amInfluEntries" p &&
    onlyWhen (immRep && immediateReportPcc) "immReports" p

/-- Without `immRep` no report is included. -/
theorem immediateReport_not_asked (matching : Bool) (p : Attrs)
    (h : immediateReport ⟨false, matching⟩ p = true) : "immReports" ∉ p := by
  simp [immediateReport, onlyWhen, requiredWhen] at h
  exact h

/-! ## Policy data subscriptions -/

/-- `notifId` with conditional subscriptions; `subsId` in a GET of the collection; `subsId` is read
only, so a request does not provide it. -/
@[req "REQ-29519-5.4.2.10-001" "REQ-29519-5.4.2.10-010" "REQ-29519-5.4.2.10-011"]
def policySubscriptionValid (conditionalSupported inCollectionGet request : Bool) (p : Attrs) :
    Bool :=
  requiredWhen conditionalSupported "notifId" p && requiredWhen inCollectionGet "subsId" p &&
    onlyWhen (!request) "subsId" p

theorem subsId_not_in_request (c g : Bool) (p : Attrs)
    (h : policySubscriptionValid c g true p = true) : "subsId" ∉ p := by
  simp [policySubscriptionValid, onlyWhen] at h
  exact h.2

/-- With `monResItems`, only changes of the monitored fragments are notified, and the notification
carries only those fragments. -/
@[req "REQ-29519-5.4.2.10-002"]
def monitoredChanges (monResItems : Option (List String)) (changed : List String) : List String :=
  match monResItems with
  | none => changed
  | some items => changed.filter items.contains

theorem monitoredChanges_subset (items changed : List String) (x : String)
    (h : x ∈ monitoredChanges (some items) changed) : x ∈ items := by
  simp [monitoredChanges] at h
  exact h.2

/-! ## Content of the change notifications -/

/-- `opSpecData` is used only when the receiver can identify the changed operator specific data. -/
@[req "REQ-29519-5.4.2.11-001"]
def opSpecDataUsable (identifiable : Bool) (p : Attrs) : Bool := onlyWhen identifiable "opSpecData" p

/-- The identifiers of a `PolicyDataChangeNotification` accompany the data they identify. -/
@[req "REQ-29519-5.4.2.11-002" "REQ-29519-5.4.2.11-003" "REQ-29519-5.4.2.11-004"
  "REQ-29519-5.4.2.11-005"]
def policyIdentifiers (p : Attrs) : Bool :=
  onlyWith "ueId" ["amPolicyData", "uePolicySet", "smPolicyData", "opSpecData", "usageMonData"] p &&
    onlyWith "sponsorId" ["sponsorConnectivityData"] p && onlyWith "bdtRefId" ["bdtData"] p &&
    onlyWith "usageMonId" ["usageMonData"] p

/-- The identifiers of PLMN, slice, PDTQ and group policy data. -/
@[req "REQ-29519-5.4.2.11-006" "REQ-29519-5.4.2.11-007" "REQ-29519-5.4.2.11-008"
  "REQ-29519-5.4.2.11-009"]
def otherPolicyIdentifiers (p : Attrs) : Bool :=
  onlyWith "plmnId" ["plmnUePolicySet"] p && onlyWith "snssai" ["slicePolicyData"] p &&
    onlyWith "pdtqRefId" ["pdtqData"] p && onlyWith "intGroupId" ["groupPolicyData"] p

/-- The notification of a deleted resource carries only its `resUri`. -/
@[req "REQ-29519-6.4.2.14-001" "REQ-29519-6.4.2.11-001"]
def deletionNotification (p : Attrs) : Bool := p.all (· == "resUri") && p.contains "resUri"

/-- Creation, update and immediate reports of influence data carry the data. -/
@[req "REQ-29519-6.4.2.14-002"]
def influenceNotification (deleted : Bool) (p : Attrs) : Bool :=
  if deleted then deletionNotification p
  else requiredWhen true "resUri" p && requiredWhen true "trafficInfluData" p

/-- `delResources` of an exposure data notification needs the feature
`ResourceNotificationExposureDataFix`. -/
@[req "REQ-29519-7.3.2.5-001"]
def deletedResourcesAllowed (feature : Bool) (p : Attrs) : Bool :=
  onlyWhen feature "delResources" p

theorem deletion_only_resUri (p : Attrs) (h : deletionNotification p = true) (a : String)
    (ha : a ∈ p) : a = "resUri" := by
  simp [deletionNotification] at h
  exact h.1 a ha

end FiveGLean.TS29519
