/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.ProcUpdate

/-!
# TS 29.502 clauses 5.2.2.8.1 and 5.2.2.8.3: Update towards the V-SMF or I-SMF

The request the H-SMF or SMF builds in each case and what the V-SMF or I-SMF does with it.
-/

namespace FiveGLean.TS29502.Procedures.UpdateDown

open FiveGLean.Spec FiveGLean.TS29502.Enums FiveGLean.TS29502.Procedures

/-- The uses of the Update service operation. -/
@[req "REQ-29502-5.2.2.8.1-001" "REQ-29502-5.2.2.8.1-002"
  "REQ-29502-5.2.2.8.1-003" "REQ-29502-5.2.2.8.1-004"]
inductive Purpose where
  | updateAnchor | addMaAccess | releaseMaAccess | updateIntermediate
  deriving DecidableEq, Repr

/-- Whether the request goes towards the V-SMF or I-SMF. -/
@[req "REQ-29502-5.2.2.8.1-005"]
def towardsIntermediate : Purpose → Bool
  | .updateIntermediate => true
  | _ => false

/-- A N4 information element with the DNAI it targets. -/
structure N4Info where
  content : String
  dnai : Option String := none
  deriving DecidableEq, Repr

/-- The content of the POST request to the V-SMF or I-SMF. -/
structure Request where
  method : String := "POST"
  resource : String := ""
  requestIndication : Option RequestIndication := some .nwReqPduSesMod
  modifications : List String := []
  hsmfPduSessionUri : Option String := none
  supportedFeatures : Option Nat := none
  pendingUpdateInfoList : List String := []
  epsPdnCnxInfo : Option String := none
  smfInstanceId : Option String := none
  hrsboInfo : Option String := none
  localOffloadMgtInfo : Option String := none
  qosFlowsAddMod : List Nat := []
  qosFlowsRel : List Nat := []
  alternativeQos : List (Nat × List Nat) := []
  epsBearerInfo : List Nat := []
  modifiedEbiList : List Nat := []
  revokeEbiList : List Nat := []
  assignEbiList : List Nat := []
  cause : Option Cause := none
  n4 : List N4Info := []
  dnaiNoChange : Bool := false
  localPsaNoChange : Bool := false
  n9DataForwardingInd : Bool := false
  n9UlPdrIdList : List Nat := []
  n9InactivityTimer : Option Nat := none
  dnaiList : Option (List String) := none
  altHplmnSnssai : Option String := none
  pduSessionRetainInd : Bool := false
  netLocInfoReqInd : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.3.1-001" "REQ-29502-5.2.2.8.3.1-002"
  "REQ-29502-5.2.2.8.3.1-003" "REQ-29502-5.2.2.8.3.1-004"]
def common (sessionUri : String) : Request := { resource := sessionUri ++ "/modify" }

structure CommonData where
  modifications : List String := []
  beforeCreateResponse : Bool := false
  uriProvided : Bool := false
  anchorUri : String := ""
  features : Nat := 0
  pendingInfo : List String := []
  movableWithN26 : Bool := false
  oldEps : Option String := none
  newEps : Option String := none
  anchorChangeUnsignalled : Bool := false
  newSmfId : Option String := none
  hrSbo : Bool := false
  hrsbo : Option String := none
  ismfOffload : Option String := none

@[req "REQ-29502-5.2.2.8.3.1-005" "REQ-29502-5.2.2.8.3.1-006"
  "REQ-29502-5.2.2.8.3.1-008" "REQ-29502-5.2.2.8.3.1-009"]
def fill (r : Request) (d : CommonData) : Request :=
  { r with
    modifications := d.modifications
    hsmfPduSessionUri :=
      if d.beforeCreateResponse && !d.uriProvided then some d.anchorUri else none
    supportedFeatures :=
      if d.beforeCreateResponse && !d.uriProvided && d.features != 0 then some d.features
      else none
    pendingUpdateInfoList := d.pendingInfo
    epsPdnCnxInfo := if d.movableWithN26 && d.newEps != d.oldEps then d.newEps else none
    smfInstanceId := if d.anchorChangeUnsignalled then d.newSmfId else none
    hrsboInfo := if d.hrSbo then d.hrsbo else none
    localOffloadMgtInfo := d.ismfOffload }

@[req "REQ-29502-5.2.2.8.3.1-007" "REQ-29502-5.2.2.8.3.1-011"
  "REQ-29502-5.2.2.8.3.1-012" "REQ-29502-5.2.2.8.3.1-014"]
theorem optional_contents (r : Request) (d : CommonData) :
    (fill r d).pendingUpdateInfoList = d.pendingInfo ∧
      (fill r d).localOffloadMgtInfo = d.ismfOffload := ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.3.1-010"]
theorem eps_overwritten (s n : String) : overwriteEpsContext s (some n) = n := rfl

/-- On a change of offload information, the anchor picks one session per service instance using
the offload identifier. -/
@[req "REQ-29502-5.2.2.8.3.1-013" "REQ-29502-5.2.2.8.3.1-015"]
def oneSessionPerInstance (sessions : List (Nat × Nat)) : List (Nat × Nat) :=
  sessions.foldl (fun acc s => if acc.any (·.1 == s.1) then acc else acc ++ [s]) []

#guard oneSessionPerInstance [(1, 10), (1, 11), (2, 12)] == [(1, 10), (2, 12)]

structure Response where
  status : Nat
  info : List String := []
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.3.1-016"]
def respond (info : List String) : Response := ⟨if info.isEmpty then 204 else 200, info⟩

/-- A failure is a `VsmfUpdateError`. -/
structure ErrorResponse where
  status : Nat
  cause : String
  n1SmCause : Option Nat := none
  n1SmInfoFromUe : Option String := none
  unknownN1SmInfo : Option String := none
  pti : Option Nat := none
  n4 : List N4Info := []
  failedToAssignEbiList : List Nat := []
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.3.1-017" "REQ-29502-5.2.2.8.3.1-018"
  "REQ-29502-5.2.2.8.3.1-019" "REQ-29502-5.2.2.8.3.1-020"]
def errorResponse (status : Nat) (cause : String) (ueCause : Option Nat) : ErrorResponse :=
  { status := status, cause := cause, n1SmCause := ueCause }

@[req "REQ-29502-5.2.2.8.3.1-021" "REQ-29502-5.2.2.8.3.1-022"]
def withUeInformation (e : ErrorResponse) (n1 unknown : Option String) (pti : Option Nat) :
    ErrorResponse :=
  { e with n1SmInfoFromUe := n1, unknownN1SmInfo := unknown, pti := pti }

/-! ### QoS modification, clause 5.2.2.8.3.2 -/

@[req "REQ-29502-5.2.2.8.3.2-001" "REQ-29502-5.2.2.8.3.2-002"
  "REQ-29502-5.2.2.8.3.2-003" "REQ-29502-5.2.2.8.3.2-004"]
def qosModification (uri : String) (mods : List String) (addMod release : List Nat) : Request :=
  { common uri with modifications := mods, qosFlowsAddMod := addMod, qosFlowsRel := release }

@[req "REQ-29502-5.2.2.8.3.2-005" "REQ-29502-5.2.2.8.3.2-007"
  "REQ-29502-5.2.2.8.3.2-008" "REQ-29502-5.2.2.8.3.2-009"]
def withBearers (r : Request) (alternative : List (Nat × List Nat)) (bearers modified
    revoked : List Nat) : Request :=
  { r with alternativeQos := alternative, epsBearerInfo := bearers,
           modifiedEbiList := modified, revokeEbiList := revoked }

/-- A new list of alternative QoS profiles of a flow replaces the stored one. -/
@[req "REQ-29502-5.2.2.8.3.2-006"]
def storeAlternativeQos (stored : List (Nat × List Nat)) (flow : Nat) (profiles : List Nat) :
    List (Nat × List Nat) :=
  (flow, profiles) :: stored.filter (·.1 != flow)

theorem alternative_replaced (s : List (Nat × List Nat)) (f : Nat) (p : List Nat) :
    (storeAlternativeQos s f p).lookup f = some p := by
  simp [storeAlternativeQos]

/-- The V-SMF or I-SMF removes the association of the revoked EBIs with their QFIs. -/
@[req "REQ-29502-5.2.2.8.3.2-010"]
def disassociate (assoc : List (Nat × Nat)) (revoked : List Nat) : List (Nat × Nat) :=
  Update.disassociate assoc revoked

structure HrSboUpdate where
  info : Option String
  deriving DecidableEq, Repr

/-- The H-SMF sends the complete HR-SBO information, which replaces the earlier one. -/
@[req "REQ-29502-5.2.2.8.3.2-011" "REQ-29502-5.2.2.8.3.2-012"]
def replaceHrSbo (stored : Option String) (complete : Option String) : Option String :=
  complete.orElse fun _ => stored

structure FlowOutcome where
  added : List Nat
  failedToAdd : List Nat
  vsmfRejected : List Nat
  released : List Nat
  failedToRelease : List Nat
  deriving DecidableEq, Repr

/-- The V-SMF or I-SMF accepts all or a subset of the requested flows and reports both lists. -/
@[req "REQ-29502-5.2.2.8.3.2-013" "REQ-29502-5.2.2.8.3.2-014"
  "REQ-29502-5.2.2.8.3.2-015" "REQ-29502-5.2.2.8.3.2-018"]
def outcome (r : Request) (ranAccepts vsmfAccepts releasable : Nat → Bool) : FlowOutcome :=
  { added := r.qosFlowsAddMod.filter fun q => ranAccepts q && vsmfAccepts q
    failedToAdd := r.qosFlowsAddMod.filter fun q => !(ranAccepts q && vsmfAccepts q)
    vsmfRejected := r.qosFlowsAddMod.filter fun q => !vsmfAccepts q
    released := r.qosFlowsRel.filter releasable
    failedToRelease := r.qosFlowsRel.filter fun q => !releasable q }

/-- The current alternative profile, or none when the NG-RAN fulfils none. -/
@[req "REQ-29502-5.2.2.8.3.2-016"]
def currentProfile (fulfilled : Option Nat) : Option Nat × Bool :=
  (fulfilled, fulfilled.isNone)

/-- A voice flow rejected for EPS Fallback returns that cause. -/
@[req "REQ-29502-5.2.2.8.3.2-017"]
def rejectionCause (voice epsFallback : Bool) : Option Cause :=
  if voice && epsFallback then some .epsFallback else none

/-- A flow that failed to be modified keeps its earlier configuration. -/
@[req "REQ-29502-5.2.2.8.3.2-019"]
def configurationAfter (before requested : String) (failed : Bool) : String :=
  if failed then before else requested

@[req "REQ-29502-5.2.2.8.3.2-020" "REQ-29502-5.2.2.8.3.2-021"]
def bearersAfter (stored received revoked : List Nat) : List Nat :=
  (stored ++ received).filter fun e => !revoked.contains e

/-- With the EAEA feature on both sides, the AMF updates the EBI to ARP mapping. -/
@[req "REQ-29502-5.2.2.8.3.2-022" "REQ-29502-5.2.2.8.3.2-023"]
def eaeaUpdate (modified : List Nat) (amfEaea vsmfEaea : Bool) : Bool :=
  !modified.isEmpty && amfEaea && vsmfEaea

/-- The anchor may retry after `UE_NOT_RESPONDING` or `UNABLE_TO_PAGE_UE` with a waiting time. -/
@[req "REQ-29502-5.2.2.8.3.2-024"]
def mayRetry (cause : String) (retryAfter maxWaitingTime : Option Nat) : Bool :=
  (cause == "UNABLE_TO_PAGE_UE" || cause == "UE_NOT_RESPONDING") &&
    (retryAfter.isSome || maxWaitingTime.isSome)

/-! ### Release and relocation, clauses 5.2.2.8.3.3 and 5.2.2.8.3.4 -/

@[req "REQ-29502-5.2.2.8.3.3-001" "REQ-29502-5.2.2.8.3.3-002"]
def releaseRequest (uri : String) (ueRequested : Bool) : Request :=
  { common uri with
    requestIndication := some (if ueRequested then .ueReqPduSesRel else .nwReqPduSesRel) }

structure ReleaseActions where
  releaseRan : Bool
  releaseCommandToUe : Bool
  releaseSmContext : Bool
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.3.3-003" "REQ-29502-5.2.2.8.3.3-004"]
def onRelease (ranAllocated : Bool) : ReleaseActions := ⟨ranAllocated, true, false⟩

/-- The handovers that move the session out of the VPLMN. -/
inductive Relocation where
  | untrustedNon3gppToHplmnN3iwf | n3iwfToEps | fivegsToEpcEpdg
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.3.4-003" "REQ-29502-5.2.2.8.3.4-004" "REQ-29502-5.2.2.8.3.4-005"]
def relocations : List Relocation :=
  [.untrustedNon3gppToHplmnN3iwf, .n3iwfToEps, .fivegsToEpcEpdg]

/-- The source V-SMF or I-SMF releases the VPLMN resources without a release command to the UE. -/
@[req "REQ-29502-5.2.2.8.3.4-001" "REQ-29502-5.2.2.8.3.4-002"]
def relocationRelease (uri : String) : Request :=
  { common uri with requestIndication := some .nwReqPduSesRel, cause := some .relDueToHo }

@[req "REQ-29502-5.2.2.8.3.4-006" "REQ-29502-5.2.2.8.3.4-007" "REQ-29502-5.2.2.8.3.4-008"]
def onRelocationRelease (ranReserved : Bool) : ReleaseActions := ⟨ranReserved, false, false⟩

theorem no_command_no_context_release (b : Bool) :
    (onRelocationRelease b).releaseCommandToUe = false ∧
      (onRelocationRelease b).releaseSmContext = false := ⟨rfl, rfl⟩

/-! ### EBI assignment, clause 5.2.2.8.3.5 -/

@[req "REQ-29502-5.2.2.8.3.5-001" "REQ-29502-5.2.2.8.3.5-002"
  "REQ-29502-5.2.2.8.3.5-003" "REQ-29502-5.2.2.8.3.5-004"]
def ebiAssignment (uri : String) (assign revoke : List Nat) : Request :=
  { common uri with requestIndication := some .ebiAssignmentReq, assignEbiList := assign,
                    revokeEbiList := revoke }

structure EbiResult where
  status : Nat
  assigned : List Nat
  failed : List Nat
  released : List Nat
  deriving DecidableEq, Repr

/-- The V-SMF or I-SMF asks the AMF, disassociates the revoked EBIs and answers 200 with what
was allocated, or a failure listing what was not. -/
@[req "REQ-29502-5.2.2.8.3.5-005" "REQ-29502-5.2.2.8.3.5-006"
  "REQ-29502-5.2.2.8.3.5-007" "REQ-29502-5.2.2.8.3.5-008"]
def ebiResult (r : Request) (amfAssigns : Nat → Bool) (amfReleased : List Nat) : EbiResult :=
  let ok := r.assignEbiList.filter amfAssigns
  let ko := r.assignEbiList.filter fun a => !amfAssigns a
  if ok.isEmpty && !r.assignEbiList.isEmpty then ⟨403, [], ko, amfReleased⟩
  else ⟨200, ok, ko, amfReleased⟩

/-! ### Local offloading with PSA changes, clauses 5.2.2.8.3.6 to 5.2.2.8.3.10 -/

@[req "REQ-29502-5.2.2.8.3.6-001" "REQ-29502-5.2.2.8.3.6-002"
  "REQ-29502-5.2.2.8.3.6-003" "REQ-29502-5.2.2.8.3.6-004"]
def offloadInsertion (uri : String) (psaRules ulClRules : String) (dnai : Option String) :
    Request :=
  { common uri with n4 := [⟨psaRules, dnai⟩, ⟨ulClRules, none⟩] }

@[req "REQ-29502-5.2.2.8.3.6-005" "REQ-29502-5.2.2.8.3.6-006"
  "REQ-29502-5.2.2.8.3.6-007" "REQ-29502-5.2.2.8.3.6-008"]
def withNoChange (r : Request) (dnai psa : Bool) : Request :=
  { r with dnaiNoChange := dnai, localPsaNoChange := psa }

/-- For a simultaneous change controlled by different I-SMFs, N9 forwarding information. -/
@[req "REQ-29502-5.2.2.8.3.6-009" "REQ-29502-5.2.2.8.3.6-010"
  "REQ-29502-5.2.2.8.3.6-011" "REQ-29502-5.2.2.8.3.6-012"]
def withN9Forwarding (r : Request) (needed : Bool) (pdrs : List Nat) (timer : Nat) : Request :=
  if needed then
    { r with n9DataForwardingInd := true, n9UlPdrIdList := pdrs, n9InactivityTimer := some timer }
  else r

/-- The response carries the N4 responses with the DNAI of a local PSA. -/
@[req "REQ-29502-5.2.2.8.3.6-013" "REQ-29502-5.2.2.8.3.6-014" "REQ-29502-5.2.2.8.3.6-015"]
def n4Responses (r : Request) : List N4Info :=
  r.n4.map fun i => ⟨"N4 response", i.dnai⟩

@[req "REQ-29502-5.2.2.8.3.6-016"]
def n4Failure (status : Nat) (cause : String) (responses : List N4Info) : ErrorResponse :=
  { status := status, cause := cause, n4 := responses }

@[req "REQ-29502-5.2.2.8.3.7-001" "REQ-29502-5.2.2.8.3.7-002"
  "REQ-29502-5.2.2.8.3.7-003" "REQ-29502-5.2.2.8.3.7-004"]
def offloadRemoval (uri : String) (rules : String) (dnai : Option String) : Request :=
  { common uri with n4 := [⟨rules, dnai⟩] }

@[req "REQ-29502-5.2.2.8.3.7-005" "REQ-29502-5.2.2.8.3.7-006"
  "REQ-29502-5.2.2.8.3.7-007" "REQ-29502-5.2.2.8.3.7-008"]
def removalResponse (r : Request) : List N4Info := n4Responses r

@[req "REQ-29502-5.2.2.8.3.7-009"]
def removalFailure := n4Failure

@[req "REQ-29502-5.2.2.8.3.8-001" "REQ-29502-5.2.2.8.3.8-002"
  "REQ-29502-5.2.2.8.3.8-003" "REQ-29502-5.2.2.8.3.8-004"]
def psaRelocation (uri removed inserted update : String) (oldDnai newDnai : Option String) :
    Request :=
  { common uri with n4 := [⟨removed, oldDnai⟩, ⟨inserted, newDnai⟩, ⟨update, none⟩] }

@[req "REQ-29502-5.2.2.8.3.8-005" "REQ-29502-5.2.2.8.3.8-006"
  "REQ-29502-5.2.2.8.3.8-007" "REQ-29502-5.2.2.8.3.8-008"]
theorem relocation_contents (u a b c : String) (o n : Option String) :
    (psaRelocation u a b c o n).n4.map (·.dnai) = [o, n, none] := rfl

@[req "REQ-29502-5.2.2.8.3.8-009" "REQ-29502-5.2.2.8.3.8-010" "REQ-29502-5.2.2.8.3.8-011"]
theorem relocation_responses (u a b c : String) (o n : Option String) :
    (n4Responses (psaRelocation u a b c o n)).map (·.dnai) = [o, n, none] := rfl

@[req "REQ-29502-5.2.2.8.3.9-001" "REQ-29502-5.2.2.8.3.9-002"
  "REQ-29502-5.2.2.8.3.9-003" "REQ-29502-5.2.2.8.3.9-004"]
def offloadUpdate (uri : String) (rules : Option N4Info) (dnais : Option (List String)) :
    Request :=
  { common uri with n4 := rules.toList, dnaiList := dnais }

@[req "REQ-29502-5.2.2.8.3.9-005" "REQ-29502-5.2.2.8.3.9-006"
  "REQ-29502-5.2.2.8.3.9-007" "REQ-29502-5.2.2.8.3.9-008"]
theorem update_response_only_with_n4 (u : String) (d : Option (List String)) :
    n4Responses (offloadUpdate u none d) = [] := rfl

@[req "REQ-29502-5.2.2.8.3.9-009" "REQ-29502-5.2.2.8.3.9-010"]
theorem update_response_dnai (u : String) (i : N4Info) (d : Option (List String)) :
    (n4Responses (offloadUpdate u (some i) d)).map (·.dnai) = [i.dnai] := rfl

@[req "REQ-29502-5.2.2.8.3.10-001" "REQ-29502-5.2.2.8.3.10-002"
  "REQ-29502-5.2.2.8.3.10-003" "REQ-29502-5.2.2.8.3.10-004"]
def branchingPointChange (uri removedPsa insertedPsa removedUlCl insertedUlCl : String)
    (oldDnai newDnai : Option String) : Request :=
  { common uri with
    n4 := [⟨removedPsa, oldDnai⟩, ⟨insertedPsa, newDnai⟩, ⟨removedUlCl, none⟩,
      ⟨insertedUlCl, none⟩] }

@[req "REQ-29502-5.2.2.8.3.10-005" "REQ-29502-5.2.2.8.3.10-006"
  "REQ-29502-5.2.2.8.3.10-007" "REQ-29502-5.2.2.8.3.10-008"]
theorem change_has_four (u a b c d : String) (o n : Option String) :
    (branchingPointChange u a b c d o n).n4.length = 4 := rfl

@[req "REQ-29502-5.2.2.8.3.10-009" "REQ-29502-5.2.2.8.3.10-010"
  "REQ-29502-5.2.2.8.3.10-011" "REQ-29502-5.2.2.8.3.10-012"]
def withOptionalForwarding := withN9Forwarding

/-- If the I-SMF only reported the new PSA and UL CL or BP, only their rules are sent. -/
@[req "REQ-29502-5.2.2.8.3.10-013"]
def onlyInserted (r : Request) (onlyNewReported : Bool) (inserted : List N4Info) : Request :=
  if onlyNewReported then { r with n4 := inserted } else r

@[req "REQ-29502-5.2.2.8.3.10-014" "REQ-29502-5.2.2.8.3.10-015" "REQ-29502-5.2.2.8.3.10-016"]
def changeResponse (r : Request) : List N4Info := n4Responses r

@[req "REQ-29502-5.2.2.8.3.10-017"]
def changeFailure := n4Failure

/-! ### Slice replacement and location retrieval -/

@[req "REQ-29502-5.2.2.8.3.11-001" "REQ-29502-5.2.2.8.3.11-002"
  "REQ-29502-5.2.2.8.3.11-003" "REQ-29502-5.2.2.8.3.11-004"]
def retainForAlternativeSlice (uri snssai : String) : Request :=
  { common uri with altHplmnSnssai := some snssai, pduSessionRetainInd := true }

@[req "REQ-29502-5.2.2.8.3.11-005" "REQ-29502-5.2.2.8.3.11-006"]
theorem retain_contents (u s : String) :
    (retainForAlternativeSlice u s).altHplmnSnssai = some s ∧
      (retainForAlternativeSlice u s).pduSessionRetainInd = true := ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.3.12-001" "REQ-29502-5.2.2.8.3.12-002"
  "REQ-29502-5.2.2.8.3.12-003" "REQ-29502-5.2.2.8.3.12-004"]
def netLocRequest (uri : String) : Request :=
  { common uri with netLocInfoReqInd := true }

/-- The V-SMF or I-SMF takes a one time report from the AMF and answers with location and time
zone. -/
@[req "REQ-29502-5.2.2.8.3.12-005" "REQ-29502-5.2.2.8.3.12-006"]
def netLocResponse (location timeZone : String) : Response :=
  ⟨200, [location, timeZone]⟩

end FiveGLean.TS29502.Procedures.UpdateDown
