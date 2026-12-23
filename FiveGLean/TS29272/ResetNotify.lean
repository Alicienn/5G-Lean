/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Authentication

/-!
# TS 29.272 clauses 5.2.4 and 5.2.5: Reset and Notification
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## Reset (clause 5.2.4) -/

/-- The HSS uses Reset after a restart, and for planned maintenance or to update subscription
data shared by many subscribers. -/
@[req "REQ-29272-5.2.4.1.1-001" "REQ-29272-5.2.4.1.1-002"]
def resetReasons : List String := ["restart", "planned outage", "shared subscription data"]

/-- A Reset-Request. -/
structure Rsr where
  hssIdentity : String
  /-- Realm of the HSS (Origin-Realm): Reset-IDs are unique within it only. -/
  hssRealm : String := ""
  /-- Leading digits of the IMSIs of the affected subscribers. -/
  userIds : List String := []
  resetIds : List String := []
  /-- Shared subscription data to add or replace, and to delete. -/
  hasSubscriptionData : Bool := false
  hasDeletion : Bool := false
  deriving Repr

/-- A Reset request on shared subscription data names Reset-IDs, and either adds or replaces
data or deletes it, never both. -/
@[req "REQ-29272-5.2.4.1.1-013" "REQ-29272-5.2.4.1.1-014" "REQ-29272-5.2.4.1.1-015"
  "REQ-29272-5.2.4.1.1-016"]
def Rsr.sharedDataValid (q : Rsr) : Bool :=
  (!q.hasSubscriptionData || (!q.hasDeletion && !q.resetIds.isEmpty)) &&
    (!q.hasDeletion || !q.resetIds.isEmpty)

theorem Rsr.sharedData_exclusive (q : Rsr) (h : q.sharedDataValid = true) :
    ¬ (q.hasSubscriptionData = true ∧ q.hasDeletion = true) := by
  rintro ⟨hs, hd⟩
  simp [Rsr.sharedDataValid, hs, hd] at h

theorem Rsr.sharedData_needs_resetId (q : Rsr) (h : q.sharedDataValid = true)
    (hc : q.hasSubscriptionData = true ∨ q.hasDeletion = true) : q.resetIds.isEmpty = false := by
  unfold Rsr.sharedDataValid at h
  revert h hc
  cases q.hasSubscriptionData <;> cases q.hasDeletion <;> cases q.resetIds.isEmpty <;> simp

/-- User-Id is a UTF8String of leading IMSI digits (MCC, MNC, leading MSIN digits). -/
@[req "REQ-29272-7.3.50-001" "REQ-29272-7.3.50-002" "REQ-29272-5.2.4.1.1-003"]
def userIdMatches (userId imsi : String) : Bool := userId.toList.isPrefixOf imsi.toList

/-- A User-Id names exactly the IMSIs that begin with it. -/
theorem userIdMatches_iff (u i : String) : userIdMatches u i = true ↔ u.toList <+: i.toList := by
  simp [userIdMatches, List.isPrefixOf_iff_prefix]

/-- The HSS may limit the reset with User-Ids, and adds or deletes shared data. -/
@[req "REQ-29272-5.2.4.1.1-004" "REQ-29272-5.2.4.1.1-005" "REQ-29272-5.2.4.1.1-006"
  "REQ-29272-5.2.4.1.1-007"]
def resetPayload (userIds : List String) (addData deleteData : Bool) : Rsr :=
  { hssIdentity := "", userIds, hasSubscriptionData := addData, hasDeletion := deleteData }

/-- A record held by an MME or SGSN. -/
structure Record where
  imsi : String
  hssIdentity : String
  hssRealm : String := ""
  resetIds : List String := []
  confirmed : Bool := true
  deriving DecidableEq, Repr

/-- The HSS reports an identity with each answer: the Origin-Host of the Update Location
Answer. -/
@[req "REQ-29272-5.2.4.1.1-008" "REQ-29272-5.2.4.1.1-009" "REQ-29272-5.2.4.1.1-010"
  "REQ-29272-5.2.4.1.1-011"]
def rsaResult (c : ResultCode) : ResultAvps := c.avps

/-- Which records are impacted: by Reset-ID and HSS realm when the feature is supported and
received,
otherwise by the HSS identity of the request, narrowed by the User-Id list if present. -/
@[req "REQ-29272-5.2.4.1.2-010"]
def impacted (supportsResetId : Bool) (q : Rsr) (r : Record) : Bool :=
  if supportsResetId && !q.resetIds.isEmpty then
    r.hssRealm == q.hssRealm && r.resetIds.any (· ∈ q.resetIds)
  else r.hssIdentity == q.hssIdentity &&
    (q.userIds.isEmpty || q.userIds.any (userIdMatches · r.imsi))

/-- Without shared data, impacted records become "Not Confirmed"; with shared data they are
updated, and only those that cannot be updated become "Not Confirmed". -/
@[req "REQ-29272-5.2.4.1.2-001" "REQ-29272-5.2.4.1.2-002" "REQ-29272-5.2.4.1.2-003"
  "REQ-29272-5.2.4.1.2-004"]
def applyReset (supportsResetId : Bool) (q : Rsr) (canUpdate : Record → Bool) (r : Record) :
    Record :=
  if !impacted supportsResetId q r then r
  else if !q.hasSubscriptionData && !q.hasDeletion then { r with confirmed := false }
  else if canUpdate r then r else { r with confirmed := false }

/-- A Reset-ID of another HSS realm impacts nothing, even if the string is the same. -/
theorem impacted_other_realm (q : Rsr) (r : Record) (h : q.resetIds.isEmpty = false)
    (hr : r.hssRealm ≠ q.hssRealm) : impacted true q r = false := by
  have h' : (r.hssRealm == q.hssRealm) = false := by simpa using hr
  simp [impacted, h, h']

/-- Records that the reset does not impact are untouched. -/
theorem applyReset_unimpacted (s : Bool) (q : Rsr) (f : Record → Bool) (r : Record)
    (h : impacted s q r = false) : applyReset s q f r = r := by simp [applyReset, h]

/-- A record updated successfully stays confirmed. -/
theorem applyReset_updated (s : Bool) (q : Rsr) (f : Record → Bool) (r : Record)
    (hd : q.hasSubscriptionData = true) (hf : f r = true) : applyReset s q f r = r := by
  simp [applyReset, hd, hf]

/-- A reset without shared data marks every impacted record "Not Confirmed". -/
theorem applyReset_plain (s : Bool) (q : Rsr) (f : Record → Bool) (r : Record)
    (h : impacted s q r = true) (h1 : q.hasSubscriptionData = false) (h2 : q.hasDeletion = false) :
    (applyReset s q f r).confirmed = false := by simp [applyReset, h, h1, h2]

/-- Updates needing no other node are immediate; those signalling other nodes are immediate
when the UE is connected and deferred when idle, within an operator set maximum time. -/
@[req "REQ-29272-5.2.4.1.2-005" "REQ-29272-5.2.4.1.2-006" "REQ-29272-5.2.4.1.2-007"
  "REQ-29272-5.2.4.1.2-008"]
def updateTiming (needsSignalling connected : Bool) : String :=
  if !needsSignalling then "immediately"
  else if connected then "immediately, with signalling" else "at next authenticated contact"

/-- The load from shared data updates may be spread over a configurable maximum time. -/
@[req "REQ-29272-5.2.4.1.2-009"]
def spreadWithin (delay maximum : Nat) : Bool := delay ≤ maximum

/-- A "Not Confirmed" record triggers the restoration procedure at the next authenticated radio
contact. -/
@[req "REQ-29272-5.2.4.1.2-011"]
def restorationTriggered (authenticatedContact : Bool) (r : Record) : Bool :=
  authenticatedContact && !r.confirmed

/-- The HSS uses Reset to say it restarted and may have lost the serving node identities, or to
update shared data. -/
@[req "REQ-29272-5.2.4.1.3-001" "REQ-29272-5.2.4.1.3-002"]
def hssResetCause (restarted : Bool) : String :=
  if restarted then "serving node identities may be lost" else "shared subscription data updated"

/-- Which narrowing the HSS may include: User-Ids without the Reset-ID feature, Reset-IDs with
it. -/
@[req "REQ-29272-5.2.4.1.3-003" "REQ-29272-5.2.4.1.3-004"]
def resetScope (supportsResetId : Bool) (userIds resetIds : List String) :
    List String × List String :=
  if supportsResetId then ([], resetIds) else (userIds, [])

theorem resetScope_exclusive (s : Bool) (u r : List String) :
    (resetScope s u r).1 = [] ∨ (resetScope s u r).2 = [] := by
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A combined MME/SGSN is reset once even if subscribers attach through both accesses. -/
@[req "REQ-29272-5.2.4.1.3-005"]
def resetTargets (nodes : List String) : List String := nodes.eraseDups

/-! ## Notification (clause 5.2.5) -/

/-- What a Notify Request reports. -/
inductive NotifyEvent where
  | terminalInfoChange | newPgw | emergencyPgw | ueReachable | memoryAvailable
  | srvccChange | homogeneousImsVoice | smsRegistrationRemoval | cancelSgsn | sgsnAreaRestricted
  | monitoringStatus
  deriving DecidableEq, Repr

/-- The procedure informs the HSS between location updates, from the MME or SGSN. -/
@[req "REQ-29272-5.2.5.1.1-001" "REQ-29272-5.2.5.1.1-002" "REQ-29272-5.2.5.1.1-003"
  "REQ-29272-5.2.5.1.1-004"]
def notificationWhenNoLocationUpdate (locationUpdate : Bool) : Bool := !locationUpdate

/-- SMS related notifications (MME with "SMS in MME", SGSN after a failed delivery), UE
reachability. -/
@[req "REQ-29272-5.2.5.1.1-005" "REQ-29272-5.2.5.1.1-006" "REQ-29272-5.2.5.1.1-007"
  "REQ-29272-5.2.5.1.1-008"]
def smsNotificationEvents (mmeWithSms sgsnAfterFailedDelivery : Bool) : List NotifyEvent :=
  if mmeWithSms || sgsnAfterFailedDelivery then [.ueReachable, .memoryAvailable] else []

/-- Homogeneous IMS voice support and, for the MME, removal of its SMS registration. -/
@[req "REQ-29272-5.2.5.1.1-009" "REQ-29272-5.2.5.1.1-010" "REQ-29272-5.2.5.1.1-011"
  "REQ-29272-5.2.5.1.1-012"]
def otherEvents (node : NodeKind) : List NotifyEvent :=
  .homogeneousImsVoice :: (if node == .sgsn then [] else [.smsRegistrationRemoval])

theorem sgsn_cannot_remove_mme_sms : NotifyEvent.smsRegistrationRemoval ∉ otherEvents .sgsn := by
  decide

/-- The elements of a Notify Request (table 5.2.5.1.1/1). -/
structure Nor where
  imsi : String
  originHost : String
  interface : Interface
  flags : Nat := 0
  terminalInfo : Option String := none
  pgwIdentity : Option (Option String) := none
  pgwPlmn : Option String := none
  contextId : Option Nat := none
  apn : Option String := none
  emergency : Bool := false
  alertReason : Option String := none
  srvcc : Option Bool := none
  homogeneity : Option Bool := none
  monitoringStatus : List (Nat × Bool) := []
  deriving Repr

/-- Changes of terminal information go with the new information. -/
@[req "REQ-29272-5.2.5.1.1-013" "REQ-29272-5.2.5.1.1-014" "REQ-29272-5.2.5.1.1-015"
  "REQ-29272-5.2.5.1.1-016"]
def terminalElement (changed : Bool) (info : String) : Option String :=
  if changed then some info else none

/-- A newly selected PDN GW is reported when the subscriber may hand over to non-3GPP access or
to 5GS without N26, or for emergency connections. -/
@[req "REQ-29272-5.2.5.1.1-017" "REQ-29272-5.2.5.1.1-018" "REQ-29272-5.2.5.1.1-019"
  "REQ-29272-5.2.5.1.1-020"]
def pgwElement (newPgw handoverAllowed emergency : Bool) (identity : String) : Option String :=
  if newPgw && (handoverAllowed || emergency) then some identity else none

theorem pgw_only_when_new (h e : Bool) (i : String) : pgwElement false h e i = none := rfl

/-- The PLMN of the PGW accompanies an identity without FQDN; the Context-Identifier names the
APN configuration and may be given when specific to one APN. -/
@[req "REQ-29272-5.2.5.1.1-021" "REQ-29272-5.2.5.1.1-022" "REQ-29272-5.2.5.1.1-023"
  "REQ-29272-5.2.5.1.1-024"]
def pgwPlmnElement (hasFqdn pgwPresent : Bool) (plmn : String) : Option String :=
  if pgwPresent && !hasFqdn then some plmn else none

/-- Context identifiers are not zero; the APN is present for a specific non-emergency PGW and
absent for emergency connections. -/
@[req "REQ-29272-5.2.5.1.1-025" "REQ-29272-5.2.5.1.1-026" "REQ-29272-5.2.5.1.1-027"
  "REQ-29272-5.2.5.1.1-028"]
def apnElement (emergency specific : Bool) (apn : String) : Option String :=
  if emergency then none else if specific then some apn else none

theorem apn_absent_for_emergency (s : Bool) (a : String) : apnElement true s a = none := rfl

/-- A newly allocated emergency PDN GW is notified for a non roaming authenticated user when
operator policy asks for it and access restrictions and features allow it. -/
@[req "REQ-29272-5.2.5.1.1-055"]
def emergencyPgwNotification (allocated policy roaming authenticated allowed : Bool) : Bool :=
  allocated && policy && !roaming && authenticated && allowed

theorem emergencyPgw_not_roaming (a p u al : Bool) :
    emergencyPgwNotification a p true u al = false := by
  simp [emergencyPgwNotification]

/-- Failed monitoring configurations and configurations deleted in the SCEF (for example after
an SCEF restart) are reported to the HSS. -/
@[req "REQ-29272-5.2.5.1.1-056" "REQ-29272-5.2.5.1.1-057"]
def monitoringNotification (failed deletedInScef : List Nat) : Bool :=
  !failed.isEmpty || !deletedInScef.isEmpty

/-- The alert reason: UE presence or available memory. -/
@[req "REQ-29272-5.2.5.1.1-029" "REQ-29272-5.2.5.1.1-030"]
def alertReasonElement (uePresent memoryAvailable : Bool) : Option String :=
  if uePresent then some "UE_PRESENT" else if memoryAvailable then some "MEMORY_AVAILABLE"
  else none

/-- The SRVCC capability is included when it changed and SRVCC is supported; absence of
NOR-Flags means all bits zero. -/
@[req "REQ-29272-5.2.5.1.1-032" "REQ-29272-5.2.5.1.1-033" "REQ-29272-5.2.5.1.1-034"]
def norFlagsOf (flags : Option Nat) : Nat := flags.getD 0

theorem norFlags_absent : norFlagsOf none = 0 := rfl

/-- The NOR-Flags bits for each event. -/
@[req "REQ-29272-5.2.5.1.1-035" "REQ-29272-5.2.5.1.1-036" "REQ-29272-5.2.5.1.1-037"
  "REQ-29272-5.2.5.1.1-038"]
def eventFlag (node : NodeKind) : NotifyEvent → Option NorFlag
  | .cancelSgsn => some .singleRegistration
  | .sgsnAreaRestricted => some .sgsnAreaRestricted
  | .ueReachable => some (if node == .sgsn then .ueReachableSgsn else .ueReachableMme)
  | .memoryAvailable => some (if node == .sgsn then .readyForSmSgsn else .readyForSmMme)
  | _ => none

/-- A node only sets the bits it may send. -/
theorem eventFlag_sendable (n : NodeKind) (hn : n ≠ .combined) (e : NotifyEvent) (f : NorFlag)
    (h : eventFlag n e = some f) (he : e ≠ .cancelSgsn) (ha : e ≠ .sgsnAreaRestricted) :
    norFlagSendable n f = true := by
  cases e <;> cases n <;> simp [eventFlag] at h hn he ha <;> subst h <;> rfl

/-- The homogeneity, SMS removal and interface bits. -/
@[req "REQ-29272-5.2.5.1.1-039" "REQ-29272-5.2.5.1.1-040" "REQ-29272-5.2.5.1.1-041"]
def extraNorFlags (homogeneityUpdate smsRemoval combined s6a : Bool) : List NorFlag :=
  (if homogeneityUpdate then
    .homogeneousImsVoice :: (if combined && s6a then [.s6aIndicator] else []) else []) ++
  (if smsRemoval then [.removeMmeSms] else [])

/-- A last-activity-time element may be sent with "UE reachable" so the SMS Center can time its
retransmissions. -/
@[req "REQ-29272-5.2.5.1.1-042" "REQ-29272-5.2.5.1.1-043" "REQ-29272-5.2.5.1.1-044"]
def reachableUntil (powerSaving : Bool) (until_ : Nat) : Option Nat :=
  if powerSaving then some until_ else none

/-- Monitoring status elements: after a Configuration-Information-Answer only changed ones, and
failed or deleted configurations. -/
@[req "REQ-29272-5.2.5.1.1-045" "REQ-29272-5.2.5.1.1-046" "REQ-29272-5.2.5.1.1-047"
  "REQ-29272-5.2.5.1.1-048"]
def statusElement (lastReported current : List (Nat × Bool)) : List (Nat × Bool) :=
  current.filter (fun s => !(s ∈ lastReported))

theorem statusElement_new (l c) : ∀ s ∈ statusElement l c, s ∈ c ∧ s ∉ l := by
  intro s hs; simpa [statusElement, List.mem_filter] using hs

/-- The emergency PGW is notified with the Emergency-Indication flag. -/
@[req "REQ-29272-5.2.5.1.1-049" "REQ-29272-5.2.5.1.1-050" "REQ-29272-5.2.5.1.1-051"
  "REQ-29272-5.2.5.1.1-052"]
def emergencyNotify (pgwChanged : Bool) : Bool × Bool := (pgwChanged, pgwChanged)

/-- The NOR names the IMSI and both sides use the 3GPP experimental results. -/
@[req "REQ-29272-5.2.5.1.1-053" "REQ-29272-5.2.5.1.1-054"]
def noaResultAvps (c : ResultCode) : ResultAvps := c.avps

/-- No Notify for unauthenticated emergency attached UEs; for authenticated ones the MME
reports the emergency PGW when configured to use a dynamic one. -/
@[req "REQ-29272-5.2.5.1.2-001"]
def mayNotify (supportsEmergency emergencyUnauthenticated : Bool) : Bool :=
  !(supportsEmergency && emergencyUnauthenticated)

/-- No PGW report when non-3GPP access is forbidden or the APN is Non-IP. -/
@[req "REQ-29272-5.2.5.1.2-002"]
def mayNotifyPgw (non3gppForbidden : Bool) (category : PdnCategory) : Bool :=
  !non3gppForbidden && category != .nonIp

/-- The conditional AVPs follow table 5.2.5.1.1/1, and after a Notify the node clears the
URRP and MNRF/MNRG it served. -/
@[req "REQ-29272-5.2.5.1.2-003" "REQ-29272-5.2.5.1.2-004" "REQ-29272-5.2.5.1.2-005"
  "REQ-29272-5.2.5.1.2-006"]
def clearedAfterNotify (node : NodeKind) : List String :=
  match node with
  | .mme => ["URRP-MME", "MNRF"]
  | .sgsn => ["URRP-SGSN", "MNRG"]
  | .combined => ["URRP-MME", "URRP-SGSN", "MNRF", "MNRG"]

/-- The SGSN clears MNRG, not MNRF. -/
@[req "REQ-29272-5.2.5.1.2-007"]
theorem sgsn_clears_mnrg : "MNRG" ∈ clearedAfterNotify .sgsn ∧ "MNRF" ∉ clearedAfterNotify .sgsn := by
  decide

/-- The homogeneous support element: present when homogeneous, absent when not. -/
@[req "REQ-29272-5.2.5.1.2-008"]
def homogeneityNotify (all none_ : Bool) : Option Bool :=
  if all then some true else if none_ then some false else none

/-- Homogeneity must not contradict the "IMS voice over PS session indicator" sent to the UE:
a change in the other direction forces an immediate Notify. -/
@[req "REQ-29272-5.2.5.1.2-009" "REQ-29272-5.2.5.1.2-010" "REQ-29272-5.2.5.1.2-011"]
def mustNotifyNow (hssStatus : Option Bool) (indicatorSentToUe : Bool) : Bool :=
  hssStatus.any (· != indicatorSentToUe)

theorem no_contradiction_after (s : Option Bool) (i : Bool) (h : mustNotifyNow s i = false) :
    ∀ b, s = some b → b = i := by
  intro b hb
  subst hb
  simpa [mustNotifyNow] using h

/-- An MME leaving SMS sends a Notify with the removal flag. -/
@[req "REQ-29272-5.2.5.1.2-012"]
def removalFlags : Nat := maskOf [NorFlag.removeMmeSms.bit]

theorem removalFlags_bit : removalFlags.testBit NorFlag.removeMmeSms.bit = true := by decide

/-- The reaction to the result of a Notify: "unknown serving node" fails the procedure and
marks the record to be restored; "user unknown" detaches and removes the subscriber. -/
structure NotifyReaction where
  failed : Bool
  restore : Bool
  detach : Bool
  deriving DecidableEq, Repr

/-- A failure such as UNABLE_TO_COMPLY for a PGW report does not detach. -/
@[req "REQ-29272-5.2.5.1.2-013" "REQ-29272-5.2.5.1.2-014" "REQ-29272-5.2.5.1.2-016"]
def onNoa : ResultCode → NotifyReaction
  | .success => ⟨false, false, false⟩
  | .unknownServingNode => ⟨true, true, false⟩
  | .userUnknown => ⟨true, false, true⟩
  | _ => ⟨true, false, false⟩

theorem only_user_unknown_detaches (c : ResultCode) (h : (onNoa c).detach = true) :
    c = .userUnknown := by cases c <;> simp_all [onNoa]

/-- Configuration status is notified: for events whose detection failed to start, or changed
after the IWK-SCEF authorisation, or deleted (SCEF answered "reference id unknown"), with the
SCEF error. -/
@[req "REQ-29272-5.2.5.1.2-015" "REQ-29272-5.2.5.1.2-017" "REQ-29272-5.2.5.1.2-018"
  "REQ-29272-5.2.5.1.2-019"]
def statusToNotify (failedToStart changed deleted : Bool) : Bool :=
  failedToStart || changed || deleted

/-- Unless the source node is the registered one, "unknown serving node". -/
def noaCheck (known : Bool) (r : HssRecord) (q : Nor) : ResultCode :=
  if !known then .userUnknown
  else
    let registered := match q.interface with
      | .s6a => r.mmeIdentity == some q.originHost
      | .s6d => r.sgsnIdentity == some q.originHost
    if registered then .success else .unknownServingNode

/-- The HSS checks the IMSI then the sender. -/
@[req "REQ-29272-5.2.5.1.3-001" "REQ-29272-5.2.5.1.3-002" "REQ-29272-5.2.5.1.3-003"
  "REQ-29272-5.2.5.1.3-004"]
theorem noaCheck_registered (r : HssRecord) (q : Nor) (h : noaCheck true r q = .success) :
    (q.interface = .s6a → r.mmeIdentity = some q.originHost) ∧
      (q.interface = .s6d → r.sgsnIdentity = some q.originHost) := by
  unfold noaCheck at h
  cases hi : q.interface <;> simp [hi] at h ⊢ <;> exact h

/-- A new PDN GW is stored for the APN if it is subscribed and dynamically allocated, or if it
is not subscribed but the subscription holds the wild card APN; otherwise
DIAMETER_UNABLE_TO_COMPLY. -/
@[req "REQ-29272-5.2.5.1.3-005"]
def storePgw (r : HssRecord) (apn pgw : String) (subscribed dynamic wildcard : Bool) :
    HssRecord × ResultCode :=
  if (subscribed && dynamic) || (!subscribed && wildcard) then
    ({ r with dynamicPgw := (apn, pgw) :: r.dynamicPgw.filter (·.1 != apn) }, .success)
  else (r, .unableToComply)

theorem storePgw_reject (r : HssRecord) (a p : String) (d : Bool) :
    storePgw r a p false d false = (r, .unableToComply) := rfl

/-- A subscribed APN with a static PDN GW is never overwritten, wild card or not. -/
theorem storePgw_static (r : HssRecord) (a p : String) (w : Bool) :
    storePgw r a p true false w = (r, .unableToComply) := rfl

theorem storePgw_wildcard (r : HssRecord) (a p : String) (d : Bool) :
    (storePgw r a p false d true).2 = .success := rfl

/-- The emergency PGW is stored without an APN. -/
@[req "REQ-29272-5.2.5.1.3-006"]
def emergencyPgwStored (emergency : Bool) (pgw : String) : Option String :=
  if emergency then some pgw else none

/-- Reachability: the HSS clears URRP-MME (S6a) or URRP-SGSN (S6d) and informs the service
entities; with an alert reason it resets MNRF or MNRG and alerts the service centre. -/
@[req "REQ-29272-5.2.5.1.3-007" "REQ-29272-5.2.5.1.3-008" "REQ-29272-5.2.5.1.3-009"]
def onReachable (i : Interface) (r : HssRecord) (alertReason : Bool) :
    HssRecord × List String :=
  let cleared := match i with
    | .s6a => { r with urrpMme := false }
    | .s6d => { r with urrpSgsn := false }
  (cleared, "notify service entities" :: (if alertReason then
    [match i with | .s6a => "reset MNRF, alert SMS-IWMSC" | .s6d => "reset MNRG, alert SMS-IWMSC"]
    else []))

theorem onReachable_clears_mme (r : HssRecord) (a : Bool) :
    (onReachable .s6a r a).1.urrpMme = false := rfl

/-- The homogeneity update: stored with the element, "unknown" without it, ignored without the
flag. -/
@[req "REQ-29272-5.2.5.1.3-010" "REQ-29272-5.2.5.1.3-011" "REQ-29272-5.2.5.1.3-012"]
def storedHomogeneity (flagSet : Bool) (element : Option Bool) (previous : Option Bool) :
    Option Bool :=
  if flagSet then element else previous

theorem homogeneity_ignored (e p : Option Bool) : storedHomogeneity false e p = p := rfl

/-- Removal of the MME registration for SMS removes the "MME number for SMS". -/
@[req "REQ-29272-5.2.5.1.3-013"]
def removeSmsRegistration (removal : Bool) (number : Option String) : Option String :=
  if removal then none else number

/-- Monitoring status reports: failed authorisation cancels, failed configuration suspends the
event (TS 29.336 7.2.2.2), a deletion in the SCEF removes it locally without cancellation. -/
inductive EventReport where | notAuthorised | notConfigured | deletedInScef
  deriving DecidableEq, Repr

/-- The HSS action for each report. -/
@[req "REQ-29272-5.2.5.1.3-014" "REQ-29272-5.2.5.1.3-015" "REQ-29272-5.2.5.1.3-016"]
def onEventReport : EventReport → String
  | .notAuthorised => "monitoring event cancellation"
  | .notConfigured => "monitoring event suspension"
  | .deletedInScef => "delete locally"

end FiveGLean.TS29272
