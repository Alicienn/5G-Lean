/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Forwarding
import FiveGLean.TS29244.Urr

/-!
# TS 29.244 clause 5.2: usage reporting and downlink data notification

What the UP function puts in a PFCP Session Report Request or Session Modification
Response, and what the CP function puts in a Session Modification Request, on top of
the measurement model of `Urr` and the packet model of `Forwarding`.
-/

namespace FiveGLean.TS29244.UsageProc

open FiveGLean.Spec FiveGLean.TS29244 FiveGLean.TS29244.Urr

/-- The content of a PFCP Session Report Request sent by the UP function. -/
structure UpReport where
  /-- Usage Report IEs. -/
  usageReports : List UrrUsageReport := []
  /-- PDRs identified by the Downlink Data Report IE. -/
  downlinkDataPdrs : List RuleId := []
  deriving DecidableEq, Repr

/-! ## Usage reports started by the UP function (5.2.2.3.1, 5.2.2.5) -/

/-- A reporting trigger that occurs makes the UP function generate a Usage Report for the
URR and send it in a PFCP Session Report Request. -/
@[req "REQ-29244-5.2.2.3.1-001"]
def reportOnTrigger (features : UrrFeatures) (st : UrrState) (periodicDue : Bool := false) :
    Option UpReport × UrrState :=
  if detectReportingTriggers st periodicDue = {} then (none, st)
  else
    let r := generateReport features st (detectReportingTriggers st periodicDue)
    (some { usageReports := [r.1] }, r.2)

/-- A Usage Report carries the UR-SEQN that orders it: the URR moves to a larger number. -/
theorem reportOnTrigger_orders (features : UrrFeatures) (st st' : UrrState) (due : Bool)
    (m : UpReport) (h : reportOnTrigger features st due = (some m, st')) :
    (∀ r ∈ m.usageReports, r.urSeqn = st.nextSeqn) ∧
      (generateReport features st (detectReportingTriggers st due)).2 = st' := by
  unfold reportOnTrigger at h
  split at h
  · simp at h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [generateReport]

/-- With the Envelope Closure trigger set, the UP function reports the time and volume of the
Measurement Method when the Inactivity Detection Time expires, when the first Base Time
Interval of CTP sees no usage, or at the end of each Base Time Interval of DTP. -/
@[req "REQ-29244-5.2.2.3.1-043"]
def reportOnEnvelopeClosure (features : UrrFeatures) (st : UrrState)
    (idtExpired ctpEmptyBti dtpBtiEnd : Bool) : Option UpReport × UrrState :=
  if checkEnvelopeClosure st idtExpired ctpEmptyBti dtpBtiEnd then
    let r := generateReport features st { envcl := true }
    (some { usageReports := [r.1] }, r.2)
  else (none, st)

/-- An End Marker from the old I-UPF is discarded, and the SMF is told by a Session Report
Request whose Usage Report has the EMRRE trigger. The first component says that the packet
was discarded. -/
@[req "REQ-29244-5.2.2.5-006"]
def reportEndMarker (features : UrrFeatures) (st : UrrState) (obs : PacketObservation) :
    Bool × Option UpReport × UrrState :=
  let r := handleEndMarkerReception features st obs
  (r.packetDiscarded, r.report.map fun rep => { usageReports := [rep] }, r.state)

/-- When the packet just handled is the first one notified for its FAR (EPC) or for its QoS
flow and FAR (5GC), the Session Report Request carries a Downlink Data Report naming the PDR. -/
def downlinkDataReport (result : Forwarding.PacketHandlingResult) : Option UpReport :=
  match result.farOutput with
  | some out =>
    if out.notifications.contains .firstDlBuffered then
      some { downlinkDataPdrs := result.matchedPdr.toList }
    else none
  | none => none

/-- A UP function instructed to buffer and notify handles a downlink packet and, when it is
the first one notified for its FAR (EPC) or QoS flow and FAR (5GC), sends the Session Report
Request with the Downlink Data Report naming the PDR. -/
@[req "REQ-29244-5.2.3.1-020"]
def notifyDownlinkData (caps : Forwarding.UpForwardingFeatures)
    (s : Forwarding.ForwardingSession) (pkt : Forwarding.UserPacket) : Option UpReport :=
  downlinkDataReport (Forwarding.handlePacketInSession caps s pkt)

/-! ## Session Modification (5.2.2.2.1, 5.2.2.3.1) -/

/-- The parts of an Update URR IE modelled here. -/
structure UrrUpdate where
  urrId : RuleId
  /-- Reporting Triggers IE: the complete new list. -/
  reportingTriggers : Option ReportingTriggers := none
  volumeThreshold : Option Nat := none
  timeThreshold : Option Nat := none
  /-- `CIAM` flag of the Measurement Information IE. -/
  ciam : Bool := false
  /-- `INAM` flag of the Measurement Information IE. -/
  inactiveMeasurement : Option Bool := none
  numberOfReports : NumberOfReportsUpdate := .unchanged
  deriving DecidableEq, Repr

/-- The usage related content of a PFCP Session Modification Request. -/
structure UsageModification where
  updates : List UrrUpdate := []
  removeUrrs : List RuleId := []
  removePdrs : List RuleId := []
  /-- Query URR IEs. -/
  queried : List RuleId := []
  /-- Query URR Reference IE. -/
  queryRef : Option Nat := none
  deriving DecidableEq, Repr

/-- The UP function applies one Update URR IE. -/
def applyUrrUpdate (features : UrrFeatures) (st : UrrState) (u : UrrUpdate) : UrrState :=
  let st1 := match u.reportingTriggers with
    | some t => updateReportingTriggers st t
    | none => st
  let st2 := match u.inactiveMeasurement with
    | some inam =>
      if u.ciam then applyCiamFlag features st1 true inam
      else if inam then (setInactiveMeasurement st1 true).2
      else resumeFromInam st1 u.numberOfReports
    | none => st1
  let st3 := updateNumberOfReports st2 u.numberOfReports
  { st3 with
    activeVolumeThreshold := u.volumeThreshold.or st3.activeVolumeThreshold
    activeTimeThreshold := u.timeThreshold.or st3.activeTimeThreshold }

/-- The URRs after the removal of one PDR, with the reports of the URRs for which it was the
last PDR. -/
def removePdrFromAll (features : UrrFeatures) (urrs : List UrrState) (pdr : RuleId) :
    List UrrUsageReport × List UrrState :=
  let rs := urrs.map fun st =>
    if st.associatedPdrs.contains pdr then removePdr features st pdr else (none, st)
  (rs.filterMap (·.1), rs.map (·.2))

/-- The UP function handles the usage part of a Session Modification Request. Queried URRs
are reported first, with their definition before any update. A removed URR, or one that loses
its last PDR, stops measuring and its non-null measurements are reported in the response.
The updates are applied last. -/
@[req "REQ-29244-5.2.2.3.1-027" "REQ-29244-5.2.2.3.1-031"]
def handleUsageModification (features : UrrFeatures) (urrs : List UrrState)
    (m : UsageModification) : List UrrUsageReport × List UrrState :=
  let q := queryUrrs features urrs m.queried m.queryRef
  let removed := q.2.filter fun st => m.removeUrrs.contains st.rule.urrId
  let kept := q.2.filter fun st => !m.removeUrrs.contains st.rule.urrId
  let p := m.removePdrs.foldl
    (fun acc pdr =>
      let r := removePdrFromAll features acc.2 pdr
      (acc.1 ++ r.1, r.2))
    (([] : List UrrUsageReport), kept)
  let updated := p.2.map fun st =>
    (m.updates.filter (·.urrId == st.rule.urrId)).foldl (applyUrrUpdate features) st
  (q.1 ++ removed.filterMap (fun st => (removeUrr features st).1) ++ p.1, updated)

/-! ## What the CP function sends (5.2.2.2.1, 5.2.2.5) -/

/-- To add or remove reporting triggers, the CP function provides the new complete list in the
Reporting Triggers IE of a Session Modification Request. -/
@[req "REQ-29244-5.2.2.2.1-002"]
def cpChangeTriggers (urrId : RuleId) (provisioned : ReportingTriggers)
    (change : ReportingTriggers → ReportingTriggers) : UsageModification :=
  { updates := [{ urrId := urrId, reportingTriggers := some (change provisioned) }] }

/-- To lift the limit on the number of reports of a URR, the CP function sends the Number of
Reports IE with a null length in an Update URR. -/
@[req "REQ-29244-5.2.2.2.1-052"]
def cpUnlimitReports (urrId : RuleId) : UsageModification :=
  { updates := [{ urrId := urrId, numberOfReports := .nullLength }] }

/-- The CP function may resume a URR that was deactivated with `INAM` set to 1
(`deactivatedByInam`) by setting `INAM` to 0 in an Update URR, with or without the Number of
Reports IE. -/
@[req "REQ-29244-5.2.2.2.1-047"]
def cpResumeInactiveUrr (urrId : RuleId) (deactivatedByInam : Bool)
    (numberOfReports : NumberOfReportsUpdate := .unchanged) : Option UsageModification :=
  if deactivatedByInam then
    some { updates := [{ urrId := urrId, inactiveMeasurement := some false,
                         numberOfReports := numberOfReports }] }
  else none

/-- A URR with `ASPOC` stopped by the `SUMPC` flag is resumed by `CIAM` set to 1 and `INAM`
set to 0 in an Update URR. -/
@[req "REQ-29244-5.2.2.2.1-050"]
def cpResumeAfterPause (urrId : RuleId) (aspoc stoppedBySumpc : Bool) :
    Option UsageModification :=
  if aspoc && stoppedBySumpc then
    some { updates := [{ urrId := urrId, ciam := true, inactiveMeasurement := some false }] }
  else none

/-- The FARs updated by a Session Modification Request. -/
structure ForwardModification where
  updateFars : List SimpleFar
  deriving DecidableEq, Repr

/-- The SMF starts the delivery of the buffered downlink data identified by the given FARs by
sending a Session Modification Request that changes their Apply Action from `BUFF` to `FORW`. -/
@[req "REQ-29244-5.2.2.5-007"]
def cpForwardBuffered (fars : List SimpleFar) (bufferedFarIds : List RuleId) :
    ForwardModification :=
  ⟨(fars.filter fun f => bufferedFarIds.contains f.farId && f.applyAction == .buff).map
    fun f => { f with applyAction := .forw }⟩

end FiveGLean.TS29244.UsageProc
