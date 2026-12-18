/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# Location reporting (TS 38.413 clause 8.12)

Location Reporting Control, Location Reporting Failure Indication and Location
Report. The NG-RAN node keeps, for each UE, the reporting requested by the AMF
(`NodeState.locs`); a new location (`Env.location`) triggers a Location Report
when the request calls for one.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-- The Location Report message (it may be used as a response to the Location
Reporting Control, clause 8.12.3.2). -/
@[req "REQ-38413-8.12.3.2-001"]
def mkLocReport (amfUe ranUe : Nat) (uli reqType : Val) (presence : Option Val) : NgMsg :=
  mkMsg .locationReport .initiating
    ([(idUserLocationInformation, uli), (idLocationReportingRequestType, reqType)] ++
      (match presence with | some p => [(idUEPresenceInAreaOfInterestList, p)] | none => []))
    (some amfUe) (some ranUe)

/-- The Location Reporting Failure Indication message. -/
def mkLocFailure (amfUe ranUe : Nat) (cause : Cause) (aerial : Option Val) : NgMsg :=
  mkMsg .locationReportingFailureIndication .initiating
    ([(idCause, causeVal cause)] ++
      (match aerial with | some a => [(idAerialUEFlightInformationOngoingReportingfailed, a)] | none => []))
    (some amfUe) (some ranUe)

/-- The area of interest is only meaningful for the events that report UE
presence. -/
def aoiRelevant : EventType → Bool
  | .uePresenceInAoI | .changeOfServingCellAndUePresenceInAoI => true
  | _ => false

/-- The reference IDs received in a request to stop UE presence reporting: the
one to be cancelled and, if supported, those of the Additional Cancelled
Location Reporting Reference ID List. -/
@[req "REQ-38413-8.12.1.2-006"]
def cancelledRefs (cfg : Cfg) (t : LocReqType) : List Nat :=
  (t.toBeCancelled.toList) ++
    (if cfg.supported idAdditionalCancelledlocationReportingReferenceIDList then
      (match t.additionalCancelled with | some v => (V.elems v).filterMap V.nat? | none => [])
     else [])

/-- Replaces the reporting record of a UE. -/
def setLoc (st : NodeState) (r : LocRec) : NodeState :=
  { st with locs := st.locs.filter (·.ranUe != r.ranUe) ++ [r] }

def dropLoc (st : NodeState) (ranUe : Nat) : NodeState :=
  { st with locs := st.locs.filter (·.ranUe != ranUe) }

/-- Handling of a LOCATION REPORTING CONTROL by the NG-RAN node: the requested
action is performed for the UE. Several equal Location Reporting Reference IDs
raise a Location Reporting Failure Indication; an Area of Interest List with an
event that does not concern the presence is ignored. -/
@[req "REQ-38413-8.12.1.2-001" "REQ-38413-8.12.1.2-002" "REQ-38413-8.12.1.2-003"
  "REQ-38413-8.12.1.2-004" "REQ-38413-8.12.1.2-005" "REQ-38413-8.12.1.2-006"
  "REQ-38413-8.12.1.2-007" "REQ-38413-8.12.1.3-001" "REQ-38413-8.12.1.3-002"]
def locControlRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match locControl? m, m.amfUeId, m.ranUeId, m.find? idLocationReportingRequestType with
  | some lc, some a, some r, some rv =>
    let t := lc.reqType
    if hasDup t.aoiRefs then (st, [.inl (mkLocFailure a r cfg.locCause none)])
    else
      let ignoreAoi := t.aoiPresent && !aoiRelevant t.event
      let refs := if ignoreAoi then [] else t.aoiRefs
      let ps := t.includePSCell
      let act : List Eff := [.locationAction r t.event ps]
      let store : List Eff := if refs.isEmpty then [] else [.locationStore r refs]
      let ign : List Eff := if ignoreAoi then [.ignored m .aoiList] else []
      let rec_ : LocRec := ⟨r, rv, t.event, refs, ps⟩
      match t.event with
      | .direct | .changeOfServeCell | .uePresenceInAoI
      | .changeOfServingCellAndUePresenceInAoI =>
        (setLoc st rec_, effs (ign ++ act ++ store))
      | .stopChangeOfServeCell =>
        let st' := match st.locs.find? (·.ranUe == r) with
          | some l => if l.event == .changeOfServeCell then dropLoc st r
              else if l.event == .changeOfServingCellAndUePresenceInAoI
              then setLoc st { l with event := .uePresenceInAoI } else st
          | none => st
        (st', effs (ign ++ act))
      | .stopUePresenceInAoI =>
        let gone := cancelledRefs cfg t
        let st' := match st.locs.find? (·.ranUe == r) with
          | some l =>
            let rest := l.refs.filter fun x => !gone.contains x
            if l.event == .uePresenceInAoI && rest.isEmpty then dropLoc st r
            else if l.event == .changeOfServingCellAndUePresenceInAoI && rest.isEmpty then
              setLoc st { l with event := .changeOfServeCell, refs := [] }
            else setLoc st { l with refs := rest }
          | none => st
        (st', effs (ign ++ act ++ [.locationStop r gone]))
      | .cancelLocationReporting => (dropLoc st r, effs (ign ++ act))
      | .reportAerialUeFlightInfo =>
        (setLoc st rec_,
          effs (ign ++ act ++ (match t.aerialControl with
            | some v => if cfg.supported idAerialUEFlightInformationReportingControlList
                then [.use .locationReportingControl idAerialUEFlightInformationReportingControlList v]
                else []
            | none => [])))
      | .cancelAerialUeFlightInfo => (dropLoc st r, effs (ign ++ act))
  | _, _, _, _ => (st, effs [.ignored m .logicalError])

/-- Whether a new location triggers a report for the record. -/
def reportsOn (l : LocRec) (presence : Option Val) (pscell : Bool) : Bool :=
  -- a PSCell change also triggers a report of a change-of-serving-cell request (8.12.1.2)
  let rel := true || pscell
  match l.event with
  | .direct => true
  | .changeOfServeCell => rel
  | .changeOfServingCellAndUePresenceInAoI => rel || presence.isSome
  | .uePresenceInAoI => presence.isSome
  | _ => false

/-- A new location of a UE: the Location Report of the active request. A direct
report is sent once. -/
@[req "REQ-38413-8.12.1.2-003" "REQ-38413-8.12.1.2-004" "REQ-38413-8.12.1.2-005"
  "REQ-38413-8.12.3.2-001"]
def locationEnv (st : NodeState) (ranUe : Nat) (uli : Val) (presence : Option Val)
    (pscell : Bool) : R :=
  match st.locs.find? (·.ranUe == ranUe), amfOfRan st ranUe with
  | some l, some a =>
    if reportsOn l presence pscell then
      ((if l.event == .direct then dropLoc st ranUe else st),
        [.inl (mkLocReport a ranUe uli l.reqType presence)])
    else (st, [])
  | _, _ => (st, [])

/-- A failure of location reporting detected by the NG-RAN node (a request of the
Handover Resource Allocation or Initial Context Setup procedure, or an ongoing
aerial UE flight information reporting) is reported to the AMF. -/
def locationFailedEnv (st : NodeState) (ranUe : Nat) (cause : Cause) (aerial : Option Val) : R :=
  match amfOfRan st ranUe with
  | some a => (st, [.inl (mkLocFailure a ranUe cause aerial)])
  | none => (st, effs [.refused .noConnection])

/-- Reception by the AMF of the location reporting messages: the AMF takes the
appropriate action from the cause, or from the Aerial UE Flight Information
Ongoing Reporting Failed IE. -/
@[req "REQ-38413-8.12.2.2-001" "REQ-38413-8.12.2.2-002"]
def locAmfRx (st : NodeState) (m : NgMsg) : R := (st, effs [.act m])

def locRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep, side with
  | .locationReportingControl, .gnb => locControlRx cfg st m
  | .locationReportingFailureIndication, .amf | .locationReport, .amf => locAmfRx st m
  | _, _ => (st, effs [.unexpected m])

end FiveGLean.TS38413.Misc
