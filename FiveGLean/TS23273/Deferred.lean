/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23273.Privacy
import FiveGLean.TS23273.Requests

/-!
# TS 23.273 clauses 6.3, 6.4, 6.7 and 6.16: deferred location (periodic and triggered)

The deferred 5GC-MT-LR: the request parameters, the choice of LMF, event detection by the
UE, event reports and their resending, cancellation after a change of privacy, the change
of serving LMF, the low power procedure and user plane reporting.

Main properties: `recheck_authorised` (after a privacy change every surviving deferred
request is still allowed), `report_bounded` (a UE never sends a report more than the maximum
number of times) and `lowPower_nas_after_limit` (no more than the configured number of
consecutive reports over the control plane CIoT path).
-/

namespace FiveGLean.TS23273.Deferred

open FiveGLean.Spec
open FiveGLean.TS23273.Privacy
open FiveGLean.TS23273.Requests

/-! ## The request (6.3.1 steps 1 to 4, 8.4.2.2) -/

/-- The events of a deferred request. -/
inductive Trigger where
  | periodic
  | area
  | motion
  | ueAvailable
  deriving DecidableEq, Repr

/-- The area event of a request: entering, leaving or being inside. -/
inductive AreaTrigger where
  | inside | entering | leaving
  deriving DecidableEq, Repr

/-- Parameters of a periodic request: interval, number of reports, optional location QoS and
scheduled time of the first report. -/
@[req "REQ-23273-6.3.1-001" "REQ-23273-6.3.1-002"]
structure PeriodicRequest where
  interval : Nat
  total : Nat
  qos : Option Qos := none
  scheduledFirst : Option Nat := none
  deriving Repr

/-- Parameters of an area event: the area (with optional per area QoS), the event, the
duration, the interval bounds and sampling, whether estimates are included and whether one
report or several is wanted. -/
@[req "REQ-23273-6.3.1-003" "REQ-23273-8.4.2.2-001"]
structure AreaRequest where
  area : List Nat
  trigger : AreaTrigger
  checkArea : Bool := false
  duration : Nat
  minInterval : Nat
  maxInterval : Nat
  maxSampling : Nat
  includeEstimate : Bool := false
  estimateQos : Option Qos := none
  /-- A QoS required for particular target areas. -/
  areaQos : List (Nat × Qos) := []
  repetition : Repetition := .once
  deriving Repr

/-- Parameters of a motion event: the threshold distance, the duration, the interval bounds
and sampling, estimates and repetition. -/
@[req "REQ-23273-6.3.1-005" "REQ-23273-8.4.2.2-002"]
structure MotionRequest where
  threshold : Nat
  duration : Nat
  minInterval : Nat
  maxInterval : Nat
  maxSampling : Nat
  includeEstimate : Bool := false
  estimateQos : Option Qos := none
  repetition : Repetition := .once
  deriving Repr

/-- A target area in local coordinates or by name is converted into a shape before use. -/
@[req "REQ-23273-6.3.1-004"]
def normaliseArea (ofName ofLocal : String → List (Int × Int)) :
    Sum (List (Int × Int)) (Sum String String) → List (Int × Int)
  | .inl shape => shape
  | .inr (.inl name) => ofName name
  | .inr (.inr local_) => ofLocal local_

/-- Whether the GMLC accepts an area event given the area in which the UE expects to report:
no overlap means a failure. -/
def overlaps (expected requested : List Nat) : Bool := requested.any (expected.contains ·)

/-- The event report allowed area: the cells of both, when there is an overlap. -/
def allowedArea (expected requested : List Nat) : Option (List Nat) :=
  if overlaps expected requested then some (requested.filter (expected.contains ·)) else none

/-- The allowed area is within both areas. -/
theorem allowedArea_sound (e r a : List Nat) (h : allowedArea e r = some a) :
    ∀ c ∈ a, c ∈ e ∧ c ∈ r := by
  unfold allowedArea at h
  split at h
  · cases h
    intro c hc
    simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1⟩
  · simp at h

/-- What the (H)GMLC may do at the start of the procedure: check privacy, subscribe to
profile updates, receive the expected area and its usage, and include the allowed area in
the request it forwards. -/
@[req "REQ-23273-6.3.1-006" "REQ-23273-6.3.1-007" "REQ-23273-6.3.1-008"
  "REQ-23273-6.3.1-011"]
structure GmlcSetup where
  privacy : Decision
  subscribeUpdates : Bool
  expectedArea : Option (List Nat) := none
  outsideReporting : Bool := false
  allowedArea : Option (List Nat) := none
  /-- The area of an area event does not overlap the area where the UE expects to report. -/
  noOverlap : Bool := false
  deriving Repr

/-- The setup of the GMLC. A privacy refusal stops the procedure, and so does an area event
whose area (`requested`, empty for other events) misses the expected area. -/
def gmlcSetup (profile : Profile) (r : Privacy.Requester) (now : Nat)
    (expected : Option (List Nat)) (outside : Bool) (requested : List Nat)
    (inHplmn : Bool := true) : GmlcSetup :=
  let missed := expected.any (fun e => !requested.isEmpty && !overlaps e requested)
  { privacy := authorize profile r now inHplmn
    subscribeUpdates := authorize profile r now inHplmn != .refused && !missed
    expectedArea := expected
    outsideReporting := outside
    allowedArea := expected.bind (fun e => allowedArea e requested)
    noOverlap := missed }

/-- A refused request is never subscribed for updates. -/
theorem setup_refused_not_subscribed (p : Profile) (r : Privacy.Requester) (t : Nat)
    (e : Option (List Nat)) (o : Bool) (a : List Nat)
    (h : (gmlcSetup p r t e o a).privacy = .refused) :
    (gmlcSetup p r t e o a).subscribeUpdates = false := by
  simp only [gmlcSetup] at h ⊢
  simp [h]

/-- A deferred request that passes the check, and is not rejected for its area, subscribes to
changes of the privacy profile at its start. -/
@[req "REQ-23273-5.4.6-001"]
theorem setup_allowed_subscribed (p : Profile) (r : Privacy.Requester) (t : Nat)
    (e : Option (List Nat)) (o : Bool) (a : List Nat)
    (hp : (gmlcSetup p r t e o a).privacy ≠ .refused)
    (hn : (gmlcSetup p r t e o a).noOverlap = false) :
    (gmlcSetup p r t e o a).subscribeUpdates = true := by
  simp only [gmlcSetup] at hp hn ⊢
  rw [hn]
  simpa using hp

/-- An area event in an area that misses the expected one gets no subscription. -/
theorem setup_no_overlap (p : Profile) (r : Privacy.Requester) (t : Nat) (e a : List Nat)
    (o : Bool) (ha : a ≠ []) (h : overlaps e a = false) :
    (gmlcSetup p r t (some e) o a).noOverlap = true ∧
      (gmlcSetup p r t (some e) o a).subscribeUpdates = false := by
  have hm : (some e).any (fun x => !a.isEmpty && !overlaps x a) = true := by
    simp [h, ha]
  refine ⟨hm, ?_⟩
  simp only [gmlcSetup]
  rw [hm]
  simp

/-- The LMF identity given by the GMLC: from the LCS client data, or a configured one. -/
@[req "REQ-23273-6.3.1-009" "REQ-23273-6.3.1-010"]
def gmlcLmf (ofClient : Option String) (configured : Option String) : Option String :=
  ofClient.orElse (fun _ => configured)

/-! ## Procedure steps at AMF, LMF and VGMLC (6.3.1 steps 6 to 21) -/

/-- The VGMLC and AMF may release resources once their part is over. -/
@[req "REQ-23273-6.3.1-012" "REQ-23273-6.3.1-022" "REQ-23273-6.3.1-023"]
structure Resources where
  vgmlc : Bool := true
  amf : Bool := true
  deriving DecidableEq, Repr

/-- The VGMLC that returns the response may differ from the one that forwarded it. -/
@[req "REQ-23273-6.3.1-021"]
def responseVgmlc (first : String) (chosen : Option String) : String := chosen.getD first

/-- The LMF selection of the AMF may use the type and the parameters of the deferred
request. -/
@[req "REQ-23273-6.3.1-013"]
def lmfSuits (supports : Trigger → Bool) (maxReports : Nat) (t : Trigger) (total : Nat) :
    Bool :=
  supports t && decide (total ≤ maxReports)

/-- The information of the DetermineLocation request the AMF sends to the LMF for a
periodic or triggered location; for UE availability the GMLC address and reference are left
out. -/
@[req "REQ-23273-6.3.1-014" "REQ-23273-6.3.1-015" "REQ-23273-6.3.1-016"]
structure LmfRequest where
  correlationId : Nat
  amfId : String
  servingCell : Nat
  clientType : ClientType
  trigger : Trigger
  gmlcAddress : Option String := none
  ldrReference : Option Nat := none
  supi : Option String := none
  lppSupported : Bool := false
  allowedAccess : List String := []
  qos : Option Qos := none
  supportedShapes : List String := []
  ueCapability : Option String := none
  scheduledTime : Option Nat := none
  deriving Repr

/-- Build the request: the GMLC address and reference number go only with periodic or
triggered location. -/
def lmfRequest (corr : Nat) (amf : String) (cell : Nat) (c : ClientType) (t : Trigger)
    (gmlc : String) (ldr : Nat) : LmfRequest :=
  { correlationId := corr, amfId := amf, servingCell := cell, clientType := c, trigger := t,
    gmlcAddress := if t = .ueAvailable then none else some gmlc,
    ldrReference := if t = .ueAvailable then none else some ldr }

/-- A UE available request carries neither the GMLC address nor the reference number. -/
theorem ueAvailable_no_gmlc (corr amf cell c gmlc ldr) :
    (lmfRequest corr amf cell c .ueAvailable gmlc ldr).gmlcAddress = none := by
  simp [lmfRequest]

/-- At step 15 the LMF may obtain the UE capabilities and, for UE availability or an initial
location, a location. -/
@[req "REQ-23273-6.3.1-017" "REQ-23273-6.3.1-018"]
def lmfNeedsLocation (t : Trigger) (initialWanted : Bool) : Bool :=
  t == .ueAvailable || initialWanted

/-- The periodic and triggered invoke carries the allowed access types for event reporting
and may include positioning messages. -/
@[req "REQ-23273-6.3.1-019"]
structure PeriodicInvoke where
  deferredRoutingId : String
  allowedAccess : List String := []
  embeddedPositioning : List String := []
  gmlcAddress : String
  ldrReference : Nat
  deriving Repr

/-- The answer of the LMF to the AMF. -/
inductive LmfAnswer where
  | activated (servingLmf : Option String)
  | failure (cause : String)
  deriving DecidableEq, Repr

/-- If the UE cannot support the periodic and triggered location, the LMF returns an error
cause. -/
@[req "REQ-23273-6.3.1-020"]
def lmfAnswer (ueSupports : Bool) (servingLmf : Option String) : LmfAnswer :=
  if ueSupports then .activated servingLmf else .failure "UE does not support"

/-- A UE that cannot support the request yields a failure, never an activation. -/
theorem unsupported_is_failure (l : Option String) :
    ∃ c, lmfAnswer false l = .failure c := ⟨_, rfl⟩

/-! ## Event detection and reporting by the UE (6.3.1 steps 22 to 30) -/

/-- The three ways an event trigger is detected: the event itself once the minimum interval
since the last report elapsed, a periodic instant, or the expiry of the maximum reporting
time. -/
def detected (matched : Bool) (periodicDue : Bool) (lastReport : Option Nat) (now
    minInterval maxInterval : Nat) : Bool :=
  (matched && lastReport.all (fun l => decide (l + minInterval ≤ now))) || periodicDue ||
    lastReport.any (fun l => decide (l + maxInterval ≤ now))

/-- A new matching event does not trigger before the minimum interval. -/
theorem no_early_event (l now mi ma : Nat) (h1 : now < l + mi) (h2 : now < l + ma) :
    detected true false (some l) now mi ma = false := by
  simp only [detected, Option.all_some, Option.any_some, Bool.true_and, Bool.or_false]
  rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  rfl

/-- On an access type that is not allowed, the UE may skip the event or keep it for later. -/
@[req "REQ-23273-6.3.1-024"]
inductive Disallowed where
  | skip | reportLater
  deriving DecidableEq, Repr

/-- What the UE does with a detected event, according to the access it is on and the
requirement of the LMF. -/
def onDetected (accessAllowed : Bool) (p : Disallowed) : Option Disallowed :=
  if accessAllowed then none else some p

/-- With a scheduled time, the UE starts some time ahead of the report instant: the `n`th
report is due at `first + (n - 1) * interval`. -/
def scheduledAt (first interval n : Nat) : Nat := first + (n - 1) * interval

/-- The UE starts the measurement `lead` seconds before the scheduled time. -/
@[req "REQ-23273-6.3.1-025"]
def startMeasurementAt (first interval n lead : Nat) : Nat := scheduledAt first interval n - lead

/-- The measurement starts no later than the scheduled time. -/
theorem measurement_before_schedule (first interval n lead : Nat) :
    startMeasurementAt first interval n lead ≤ scheduledAt first interval n :=
  Nat.sub_le _ _

/-- An event report from the UE, sent through the serving AMF, which may have changed, to the
LMF named by the deferred routing identifier. -/
@[req "REQ-23273-6.3.1-026" "REQ-23273-6.3.1-027"]
structure EventReportMessage where
  event : Trigger
  maxIntervalExpiry : Bool := false
  measurements : Option (Nat × Nat) := none
  deferredRoutingId : String
  ldrReference : Nat
  gmlcAddress : String
  deriving Repr

/-- The default LMF receives the SUPI of the UE; acknowledgements to the AMF carry it too,
as do the positioning transfers of clauses 6.11.1 and 6.11.2. -/
@[req "REQ-23273-6.3.1-028" "REQ-23273-6.3.1-030" "REQ-23273-6.3.1-036"]
def supiNeeded (defaultLmf acknowledging positioning : Bool) : Bool :=
  defaultLmf || acknowledging || positioning

/-- The acknowledgement may give a new deferred routing identifier. -/
@[req "REQ-23273-6.3.1-029"]
def nextRoutingId (current : String) (fromAck : Option String) : String := fromAck.getD current

/-! ## Resending an event report (6.3.1 step 26) -/

/-- The state of the UE for a report without acknowledgement. -/
structure ReportState where
  sent : Nat := 1
  maxResend : Nat
  /-- The report was given up and kept, with the flag set. -/
  flagged : Bool := false
  deriving DecidableEq, Repr

/-- No answer within the predefined time: the UE resends, up to the maximum number of times;
then it stops, keeps the report and records the flag. -/
@[req "REQ-23273-6.3.1-031" "REQ-23273-6.3.1-032"]
def noAnswer (s : ReportState) : ReportState :=
  if s.flagged then s
  else if s.sent ≤ s.maxResend then { s with sent := s.sent + 1 }
  else { s with flagged := true }

/-- One timeout keeps the number of sends within one plus the maximum number of resends. -/
theorem noAnswer_bounded (s : ReportState) (h : s.sent ≤ s.maxResend + 1) :
    (noAnswer s).sent ≤ (noAnswer s).maxResend + 1 ∧ (noAnswer s).maxResend = s.maxResend := by
  unfold noAnswer
  split
  · exact ⟨h, rfl⟩
  · split <;> refine ⟨?_, rfl⟩ <;> simp <;> omega

/-- The state after `n` timeouts. -/
def timeouts : Nat → ReportState → ReportState
  | 0, s => s
  | n + 1, s => timeouts n (noAnswer s)

/-- However many timeouts occur, the report is never sent more than once plus the maximum
number of resends. -/
@[req "REQ-23273-6.3.1-032"]
theorem report_bounded (n : Nat) (s : ReportState) (h : s.sent ≤ s.maxResend + 1) :
    (timeouts n s).sent ≤ s.maxResend + 1 := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    have step := noAnswer_bounded s h
    have := ih (noAnswer s) step.1
    rw [step.2] at this
    exact this

/-- A flagged report is resent after a PLMN change, to the new AMF; success clears the flag. -/
@[req "REQ-23273-6.3.1-033"]
def onPlmnChange (s : ReportState) (plmnChanged success : Bool) : ReportState :=
  if s.flagged && plmnChanged && success then { s with flagged := false, sent := 1 } else s

/-- A successful resend after a PLMN change clears the flag. -/
theorem flag_cleared (s : ReportState) (h : s.flagged = true) :
    (onPlmnChange s true true).flagged = false := by
  simp [onPlmnChange, h]

/-- Without a PLMN change the flag stays. -/
theorem flag_kept (s : ReportState) (b : Bool) : onPlmnChange s false b = s := by
  simp [onPlmnChange]

/-! ## Positioning and reporting by the LMF (6.3.1 steps 27 to 30) -/

/-- The procedures the LMF may use for the estimate of an event report. -/
@[req "REQ-23273-6.3.1-034"]
inductive Procedure where
  | ueAssisted | networkAssisted | nonUeAssociated | userPlane
  deriving DecidableEq, Repr

/-- The LMF may determine the time of the estimate. -/
@[req "REQ-23273-6.3.1-035"]
def stamp (estimate : (Int × Int)) (at_ : Option Nat) : (Int × Int) × Option Nat :=
  (estimate, at_)

/-- When roaming, the LMF sends the event to a VGMLC, possibly not the one used before,
with the GMLC address, the reference number, a serving LMF identity and the estimate. -/
@[req "REQ-23273-6.3.1-037"]
structure EventNotify where
  event : Trigger
  gmlcAddress : String
  ldrReference : Nat
  lmfId : Option String := none
  estimate : Option (Int × Int) := none
  timestamp : Option Nat := none
  deriving Repr

/-- The GMLC may check privacy again before reporting the event, and always checks it for
each location result it returns, against the most recent profile. A result outside a
permitted area is discarded without telling the client; `inArea` says whether the estimate
of a report lies in an area, and by default no estimate is known to. -/
@[req "REQ-23273-6.3.1-038" "REQ-23273-5.4.6-001"]
def reportToClient (profile : Profile) (r : Privacy.Requester) (now : Nat)
    (n : EventNotify) (inArea : Area → EventNotify → Bool := fun _ _ => false)
    (inHplmn : Bool := true) : Option EventNotify :=
  match authorize profile r now inHplmn with
  | .refused => none
  | .forward _ area =>
    if area.all (fun a => n.estimate.isNone || inArea a n) then some n else none

/-- A profile that disallows the client stops the report. -/
theorem refused_report_stopped (p : Profile) (r : Privacy.Requester) (t : Nat)
    (n : EventNotify) (f : Area → EventNotify → Bool) (b : Bool)
    (h : authorize p r t b = .refused) : reportToClient p r t n f b = none := by
  simp [reportToClient, h]

/-- A reported location estimate lies in the permitted area of the current profile. -/
@[req "REQ-23273-5.4.6-001"]
theorem report_in_area (p : Profile) (r : Privacy.Requester) (t : Nat) (n m : EventNotify)
    (f : Area → EventNotify → Bool) (b : Bool) (ind : Indication) (a : Area)
    (ha : authorize p r t b = .forward ind (some a)) (he : n.estimate.isSome = true)
    (h : reportToClient p r t n f b = some m) : f a n = true := by
  have hn : n.estimate.isNone = false := by
    cases hx : n.estimate <;> simp [hx] at he ⊢
  simp only [reportToClient, ha, Option.all_some, hn, Bool.false_or] at h
  split at h
  · assumption
  · cases h

/-! ## Cancellation and privacy changes (6.3.3, 6.5.1) -/

/-- A deferred request held by a GMLC or NEF. -/
structure Outstanding where
  ldrReference : Nat
  target : String
  requester : Privacy.Requester
  deriving Repr

/-- A request to cancel carries the identity of the deferred request. -/
@[req "REQ-23273-6.3.3-001"]
structure CancelRequest where
  ldrReference : Nat
  deriving DecidableEq, Repr

/-- Cancel by reference number. -/
def cancel (c : CancelRequest) (l : List Outstanding) : List Outstanding :=
  l.filter (fun o => o.ldrReference != c.ldrReference)

/-- The request still passes the privacy check of the new profile. -/
def stillAllowed (profile : Profile) (now : Nat) (o : Outstanding)
    (inHplmn : Bool := true) : Bool :=
  authorize profile o.requester now inHplmn != .refused

/-- On notification of a changed profile, every outstanding request against the UE is
checked again: those still allowed continue, the others are cancelled. The HGMLC (or the
NEF) initiates that cancellation itself. -/
@[req "REQ-23273-6.3.3-002" "REQ-23273-6.3.3-003" "REQ-23273-6.3.3-004"
  "REQ-23273-6.3.3-005"]
def recheck (profile : Profile) (now : Nat) (ue : String) (l : List Outstanding)
    (inHplmn : Bool := true) : List Outstanding × List CancelRequest :=
  (l.filter (fun o => o.target != ue || stillAllowed profile now o inHplmn),
   (l.filter (fun o => o.target == ue && !stillAllowed profile now o inHplmn)).map
     (fun o => ⟨o.ldrReference⟩))

/-- Every surviving request on the UE is allowed by the new profile. -/
@[req "REQ-23273-6.3.3-004"]
theorem recheck_authorised (p : Profile) (t : Nat) (ue : String) (l : List Outstanding)
    (b : Bool) (o : Outstanding) (ho : o ∈ (recheck p t ue l b).1) (hu : o.target = ue) :
    authorize p o.requester t b ≠ .refused := by
  simp only [recheck, List.mem_filter] at ho
  have h := ho.2
  simp [hu, stillAllowed] at h
  exact h

/-- Every request on the UE that the new profile refuses is cancelled. -/
@[req "REQ-23273-6.3.3-005"]
theorem recheck_cancels (p : Profile) (t : Nat) (ue : String) (l : List Outstanding)
    (b : Bool) (o : Outstanding) (ho : o ∈ l) (hu : o.target = ue)
    (hr : authorize p o.requester t b = .refused) :
    (⟨o.ldrReference⟩ : CancelRequest) ∈ (recheck p t ue l b).2 := by
  simp only [recheck, List.mem_map, List.mem_filter]
  refine ⟨o, ⟨ho, ?_⟩, rfl⟩
  simp [hu, stillAllowed, hr]

/-- Requests on other UEs are left alone. -/
theorem recheck_others (p : Profile) (t : Nat) (ue : String) (l : List Outstanding)
    (b : Bool) (o : Outstanding) (ho : o ∈ l) (hu : o.target ≠ ue) :
    o ∈ (recheck p t ue l b).1 := by
  simp [recheck, ho, hu]

/-- The NEF performs the same check: it releases what is refused and notifies the consumer
of the cancellation. -/
@[req "REQ-23273-6.5.1-006" "REQ-23273-6.5.1-007" "REQ-23273-6.5.1-008"
  "REQ-23273-6.5.1-009"]
def nefRecheck (profile : Profile) (now : Nat) (ue : String) (l : List Outstanding)
    (inHplmn : Bool := true) : List Outstanding × List CancelRequest :=
  recheck profile now ue l inHplmn

/-- The consumers told that their deferred request was cancelled by the NEF, after the AMF
released its resources. -/
@[req "REQ-23273-6.5.1-010" "REQ-23273-6.5.1-011"]
def cancellationNotices (profile : Profile) (now : Nat) (ue : String)
    (l : List Outstanding) (inHplmn : Bool := true) : List (String × Nat) :=
  (l.filter (fun o => o.target == ue && !stillAllowed profile now o inHplmn)).map
    (fun o => (o.requester.clientId, o.ldrReference))

/-- One notice per cancellation. -/
theorem notices_match (p : Profile) (t : Nat) (ue : String) (l : List Outstanding)
    (b : Bool) :
    (cancellationNotices p t ue l b).map Prod.snd =
      (nefRecheck p t ue l b).2.map CancelRequest.ldrReference := by
  simp [cancellationNotices, nefRecheck, recheck, List.map_map, Function.comp_def]

/-! ## NRPPa periodic measurements and change of serving LMF (6.3.5.1, 6.4) -/

/-- The LMF, once it decides to use NRPPa periodic measurements, performs the positioning
information exchange, and may request them again after the AMF reports a change of RAN
node. -/
@[req "REQ-23273-6.3.5.1-001" "REQ-23273-6.3.5.1-002"]
inductive NrppaPeriodic where
  | idle
  | running (remaining : Nat)
  | terminatedByRan
  deriving DecidableEq, Repr

/-- The RAN cannot provide the measurements, then the LMF re-triggers after a change of RAN
node, with the remaining number of reports. -/
def NrppaPeriodic.retrigger (remaining : Nat) : NrppaPeriodic → NrppaPeriodic
  | .terminatedByRan => .running remaining
  | s => s

/-- The LMF serving a periodic or triggered session may have to change as the UE moves: the
serving AMF changed, the old LMF is far, or it has no information on the access network. -/
@[req "REQ-23273-6.4.0-001" "REQ-23273-6.4.0-002" "REQ-23273-6.4.0-003"
  "REQ-23273-6.4.1-001"]
structure LmfSuitability where
  supportsAccess : Bool
  servesCell : Bool
  aiMlWanted : Bool := false
  aiMlAvailable : Bool := true
  deriving DecidableEq, Repr

/-- The serving LMF no longer suits the UE. -/
def LmfSuitability.unsuitable (s : LmfSuitability) : Bool :=
  !s.supportsAccess || !s.servesCell || (s.aiMlWanted && !s.aiMlAvailable)

/-- The status of the steps already performed before the LMF change. -/
@[req "REQ-23273-6.4.0-004"]
structure ContextPrecondition where
  stepsDone : Nat
  deriving DecidableEq, Repr

/-- The AMF, by operator policy, may find LMF1 unsuitable and pick LMF2, from its knowledge
or from the NRF; it then tells LMF1. -/
@[req "REQ-23273-6.4.0-005" "REQ-23273-6.4.0-006" "REQ-23273-6.4.0-007"]
def amfNewLmf (suit : LmfSuitability) (known : List String) (fromNrf : List String)
    (current : String) : Option String :=
  if suit.unsuitable then
    (known.find? (· != current)).orElse (fun _ => fromNrf.find? (· != current))
  else none

/-- A new LMF is never the current one. -/
theorem amfNewLmf_differs (s : LmfSuitability) (k f : List String) (c l : String)
    (h : amfNewLmf s k f c = some l) : l ≠ c := by
  unfold amfNewLmf at h
  split at h
  · cases hk : k.find? (· != c) with
    | some x =>
      rw [hk] at h
      simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      simpa using List.find?_some hk
    | none =>
      rw [hk] at h
      simp only [Option.orElse_none] at h
      simpa using List.find?_some h
  · simp at h

/-- If the AMF did not indicate a new LMF, LMF1 itself may decide, for the same reasons or
because AI/ML positioning is temporarily unavailable. -/
@[req "REQ-23273-6.4.0-008" "REQ-23273-6.4.0-009" "REQ-23273-6.4.1-003"
  "REQ-23273-6.4.1-004"]
def lmfNewLmf (fromAmf : Option String) (suit : LmfSuitability) (known fromNrf : List String)
    (current : String) : Option String :=
  match fromAmf with
  | some l => some l
  | none => amfNewLmf suit known fromNrf current

/-- The AMF may notify the LMF of the change of NG-RAN node or serving AMF. -/
@[req "REQ-23273-6.4.1-002"]
def amfNotifiesLmf (subscribed changed : Bool) : Bool := subscribed && changed

/-- The context passed from LMF1 to LMF2: the original request, the number of reports so
far, the duration so far and a previous location. -/
@[req "REQ-23273-6.4.0-010" "REQ-23273-6.4.0-011"]
structure LocationContext where
  request : LmfRequest
  reportsSoFar : Nat := 0
  elapsed : Nat := 0
  previousLocation : Option (Int × Int) := none
  deriving Repr

/-- The transfer keeps the request and the reports counted, and releases LMF1. -/
def transferContext (c : LocationContext) (newReport : Bool) : LocationContext :=
  { c with reportsSoFar := c.reportsSoFar + (if newReport then 1 else 0) }

/-- The transfer keeps the original request. -/
theorem transferContext_request (c : LocationContext) (b : Bool) :
    (transferContext c b).request = c.request := rfl

/-! ## Low power periodic and triggered location (6.7) -/

/-- The low power procedure is an alternative to the standard one, for periodic or triggered
events, on E-UTRA access to 5GC. -/
@[req "REQ-23273-6.7-001" "REQ-23273-6.7-002"]
def lowPowerApplicable (eutraTo5gc : Bool) (t : Trigger) : Bool :=
  eutraTo5gc && (t == .periodic || t == .area || t == .motion)

/-- The criteria the LMF gives for using the control plane CIoT optimisation. -/
@[req "REQ-23273-6.7.1-001" "REQ-23273-6.7.1-002"]
structure CiotCriteria where
  maxDuration : Option Nat := none
  maxConsecutive : Option Nat := none
  deriving DecidableEq, Repr

/-- The path of an event report. -/
inductive ReportPath where
  | nas
  | ciot
  deriving DecidableEq, Repr

/-- What the UE remembers: the number of consecutive reports over CIoT and the time of the
last report over a NAS signalling connection. -/
structure LowPowerUe where
  consecutiveCiot : Nat := 0
  lastNas : Option Nat := none
  deriving DecidableEq, Repr

/-- The path of the report at time `now`. Connected, or not on E-UTRA to 5GC, means NAS.
Otherwise the criteria: NAS if no NAS report within the maximum duration, or after the
maximum number of consecutive CIoT reports; else CIoT if the access supports it. -/
@[req "REQ-23273-6.7.1-003" "REQ-23273-6.7.1-004" "REQ-23273-6.7.1-005"
  "REQ-23273-6.7.1-006"]
def choosePath (cmConnected eutraTo5gc supportsCiot : Bool) (c : CiotCriteria)
    (u : LowPowerUe) (now : Nat) : ReportPath :=
  if cmConnected || !eutraTo5gc then .nas
  else if c.maxDuration.any (fun d => u.lastNas.all (fun l => decide (l + d ≤ now))) then .nas
  else if c.maxConsecutive.any (fun n => decide (n ≤ u.consecutiveCiot)) then .nas
  else if supportsCiot then .ciot else .nas

/-- Update the memory of the UE after sending on a path. -/
def LowPowerUe.after (u : LowPowerUe) (p : ReportPath) (now : Nat) : LowPowerUe :=
  match p with
  | .nas => { consecutiveCiot := 0, lastNas := some now }
  | .ciot => { u with consecutiveCiot := u.consecutiveCiot + 1 }

/-- CIoT is used only when the access type supports it. -/
@[req "REQ-23273-6.7.1-007"]
theorem ciot_needs_support (a b s : Bool) (c : CiotCriteria) (u : LowPowerUe) (t : Nat)
    (h : choosePath a b s c u t = .ciot) : s = true := by
  cases s
  · simp [choosePath] at h
  · rfl

/-- After the maximum number of consecutive CIoT reports, the next one goes over NAS. -/
@[req "REQ-23273-6.7.1-006"]
theorem lowPower_nas_after_limit (a b s : Bool) (c : CiotCriteria) (u : LowPowerUe)
    (t n : Nat) (hn : c.maxConsecutive = some n) (h : n ≤ u.consecutiveCiot) :
    choosePath a b s c u t = .nas := by
  simp only [choosePath, hn, Option.any_some, decide_eq_true h, ite_true]
  split
  · rfl
  · split <;> rfl

/-- Whatever the count was before, after a report it is within the configured maximum. -/
theorem lowPower_count_bounded (a b s : Bool) (c : CiotCriteria) (u : LowPowerUe) (t n : Nat)
    (hn : c.maxConsecutive = some n) :
    (u.after (choosePath a b s c u t) t).consecutiveCiot ≤ n := by
  cases hp : choosePath a b s c u t with
  | nas => simp [LowPowerUe.after]
  | ciot =>
    have hlt : u.consecutiveCiot < n := by
      rcases Nat.lt_or_ge u.consecutiveCiot n with hlt | hge
      · exact hlt
      · rw [lowPower_nas_after_limit a b s c u t n hn hge] at hp
        cases hp
    simp only [LowPowerUe.after]
    omega

/-- Before the low power procedure 6.7.2, step 1 of 6.7.1 has been performed. -/
@[req "REQ-23273-6.7.2-001"]
def lmfChangeAllowed (step1Done : Bool) : Bool := step1Done

/-- To announce that uplink positioning may be used in RRC inactive, the LMF sends an
invoke without an LPP message. -/
@[req "REQ-23273-6.7.4-001"]
def uplinkPositioningAnnounced (lppInInvoke : Option String) : Bool := lppInInvoke.isNone

/-! ## Reporting over a user plane connection to the client (6.16) -/

/-- The request for user plane reporting of a deferred MT-LR: address and security
information of the client, or the defaults of its subscription. -/
@[req "REQ-23273-6.16.1-001"]
def userPlaneEndpoint (supplied : Option String × Option String)
    (defaults : String × String) : String × String :=
  (supplied.1.getD defaults.1, supplied.2.getD defaults.2)

/-- The client may acknowledge an event report over the user plane. -/
@[req "REQ-23273-6.16.1-002"]
structure UpAck where
  ldrReference : Nat
  deriving DecidableEq, Repr

/-- The cumulative report criteria and the counters of the UE. -/
structure Cumulative where
  maxReports : Option Nat := none
  timer : Option Nat := none
  count : Nat := 0
  since : Nat := 0
  deriving DecidableEq, Repr

/-- A cumulative report is due when the timer expired or the count reached the maximum. It
says that the control plane part is still active and may give statistics. -/
@[req "REQ-23273-6.16.1-003"]
def cumulativeDue (c : Cumulative) (now : Nat) : Bool :=
  c.timer.any (fun d => decide (c.since + d ≤ now)) ||
    c.maxReports.any (fun n => decide (n ≤ c.count))

/-- Sending a cumulative report restarts the count and the timer. -/
def Cumulative.restart (c : Cumulative) (now : Nat) : Cumulative :=
  { c with count := 0, since := now }

/-- A UE may put a request for assistance data in the cumulative report; the LMF answers it
and forwards the report without that request. -/
@[req "REQ-23273-6.16.1-004"]
def forwardCumulative (withRequest : Bool) (report : List String) : List String :=
  if withRequest then report.filter (· != "LPP assistance request") else report

/-- The LMF change procedure may carry a cumulative report to another LMF. -/
@[req "REQ-23273-6.16.1-005"]
def cumulativeLmf (current : String) (suitable : Bool) (other : String) : String :=
  if suitable then current else other

/-- After the last report is acknowledged, or the cancellation, the UE releases the user
plane connection, unless the client already started releasing it. -/
@[req "REQ-23273-6.16.1-006" "REQ-23273-6.16.2-002" "REQ-23273-6.16.2-004"]
def ueReleases (connectionOpen done clientReleasing : Bool) : Bool :=
  connectionOpen && done && !clientReleasing

/-- Either side of a session with a user plane connection may cancel it: the UE through
6.3.2, the client or GMLC through 6.3.3. -/
@[req "REQ-23273-6.16.2-001" "REQ-23273-6.16.2-003"]
inductive Canceller where
  | ue | clientOrGmlc
  deriving DecidableEq, Repr

end FiveGLean.TS23273.Deferred
