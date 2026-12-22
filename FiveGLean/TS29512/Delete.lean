/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Create

/-!
# TS 29.512 clause 4.2.5: SM Policy Association termination
-/

namespace FiveGLean.TS29512

/-- Usage accumulated for a monitoring key. -/
structure AccuUsageReport where
  monitoringKey : String
  volume : Nat
  deriving DecidableEq, Repr

/-- The "SmPolicyDeleteData" data structure. -/
structure SmPolicyDeleteData where
  accuUsageReports : List AccuUsageReport := []
  userLocationInfo : Option String := none
  userLocationInfoTime : Option Nat := none
  servingNetwork : Option String := none
  ueTimeZone : Option String := none
  ranNasRelCauses : List String := []
  servSatId : Option String := none
  pduSessRelCause : Option String := none
  deriving DecidableEq, Repr

/-- What the SMF knows at PDU session termination. -/
structure SmfTerminationInfo where
  /-- Monitoring keys for which usage monitoring was enabled. -/
  monitoredKeys : List String := []
  /-- Reports received from the UPF. -/
  upfReports : List AccuUsageReport := []
  userLocationInfo : Option String := none
  userLocationInfoTime : Option Nat := none
  servingNetwork : Option String := none
  ueTimeZone : Option String := none
  ranNasRelCauses : List String := []
  servSatId : Option String := none
  /-- The release is due to a PS to CS handover. -/
  psToCsHandover : Bool := false
  /-- The release is due to a failed enforcement of a session rule. -/
  sessionRuleError : Bool := false

/-- Request URI of the Delete operation. -/
@[req "REQ-29512-4.2.5.2-001" "REQ-29512-4.2.5.2-002"]
def deleteUri (apiRoot : String) (id : Nat) : String := smPolicyUri apiRoot id ++ "/delete"

/-- Usage reports of the monitoring keys that were enabled, as received from the UPF. -/
@[req "REQ-29512-4.2.5.3-001" "REQ-29512-4.2.5.3-002"]
def terminationUsage (f : Features) (i : SmfTerminationInfo) : List AccuUsageReport :=
  if f.has "UMC" then i.upfReports.filter fun r => i.monitoredKeys.contains r.monitoringKey
  else []

/-- Every enabled key reported by the UPF appears in the request. -/
theorem terminationUsage_complete {f i} (h : f.has "UMC" = true) :
    ∀ r ∈ i.upfReports, r.monitoringKey ∈ i.monitoredKeys → r ∈ terminationUsage f i := by
  intro r hr hk
  simp [terminationUsage, h, List.mem_filter, hr, hk]

/-- Content of the Delete request: usage and access network information. -/
@[req "REQ-29512-4.2.5.2-003" "REQ-29512-4.2.5.2-004" "REQ-29512-4.2.5.2-005"]
def buildDeleteData (f : Features) (i : SmfTerminationInfo) : SmPolicyDeleteData :=
  let access := f.has "RAN-NAS-Cause" || f.has "NetLoc"
  { accuUsageReports := terminationUsage f i
    userLocationInfo := if access then i.userLocationInfo else none
    userLocationInfoTime := if access then i.userLocationInfoTime else none
    ueTimeZone := if access then i.ueTimeZone else none
    servSatId := if access && f.has "UeSatUeComm" then i.servSatId else none
    servingNetwork :=
      if f.has "NetLoc" && i.userLocationInfo.isNone then i.servingNetwork else none
    ranNasRelCauses := if f.has "RAN-NAS-Cause" then i.ranNasRelCauses else []
    pduSessRelCause :=
      if i.psToCsHandover && f.has "PDUSessionRelCause" then some "PS_TO_CS_HO"
      else if i.sessionRuleError && f.has "ImmediateTermination" then some "RULE_ERROR"
      else none }

@[req "REQ-29512-4.2.5.4-001"]
theorem buildDeleteData_location {f i} (h : f.has "NetLoc" = true) :
    (buildDeleteData f i).userLocationInfo = i.userLocationInfo ∧
    (buildDeleteData f i).userLocationInfoTime = i.userLocationInfoTime ∧
    (buildDeleteData f i).ueTimeZone = i.ueTimeZone := by
  simp [buildDeleteData, h]

@[req "REQ-29512-4.2.5.4-002"]
theorem buildDeleteData_fallback {f i} (h : f.has "NetLoc" = true)
    (hr : f.has "RAN-NAS-Cause" = true) (hl : i.userLocationInfo = none) :
    (buildDeleteData f i).servingNetwork = i.servingNetwork ∧
    (buildDeleteData f i).ranNasRelCauses = i.ranNasRelCauses := by
  simp [buildDeleteData, h, hr, hl]

/-- Answer to the Delete request. -/
inductive DeleteResponse where
  | noContent
  | redirect (location : String)
  | notFound
  deriving DecidableEq, Repr

def DeleteResponse.status : DeleteResponse → Nat
  | .noContent => 204
  | .redirect _ => 307
  | .notFound => 404

/-- Processing of the Delete request: redirection when the PCF determines it and
"ES3XX" is supported, otherwise removal of the resource and acknowledgement. -/
@[req "REQ-29512-4.2.5.2-006" "REQ-29512-4.2.5.2-007" "REQ-29512-4.2.5.2-008"
  "REQ-29512-4.2.5.2-009"]
def pcfDelete (f : Features) (redirectTo : Option String) (s : PcfState) (id : Nat) :
    PcfState × DeleteResponse :=
  match redirectTo, f.has "ES3XX" with
  | some uri, true => (s, .redirect uri)
  | _, _ =>
    if s.resources.any (·.smPolicyId == id) then
      ({ s with resources := s.resources.filter (·.smPolicyId != id) }, .noContent)
    else (s, .notFound)

/-- After a successful deletion the resource no longer exists. -/
theorem pcfDelete_removes {f r s id} (h : (pcfDelete f r s id).2 = .noContent) :
    ∀ x ∈ (pcfDelete f r s id).1.resources, x.smPolicyId ≠ id := by
  intro x hx
  unfold pcfDelete at h hx
  split at h
  · simp at h
  · split at h
    · simp_all
    · simp at h

theorem pcfDelete_wellFormed {f r s id} (h : s.wellFormed) :
    (pcfDelete f r s id).1.wellFormed := by
  unfold pcfDelete
  split
  · exact h
  · split
    · exact ⟨fun x hx => h.1 x (List.mem_filter.1 hx).1,
        h.2.sublist (List.Sublist.map _ List.filter_sublist)⟩
    · exact h

/-- When all PDU sessions of a user with the same DNN and S-NSSAI are gone, the
remaining allowed usage is stored in the UDR. -/
@[req "REQ-29512-4.2.5.3-003"]
def usageToStore (s : PcfState) (supi dnn slice : Option String) (remaining : Nat) :
    Option Nat :=
  if s.resources.any fun r =>
      r.context.supi == supi && r.context.dnn == dnn && r.context.sliceInfo == slice
  then none else some remaining

/-- Slice and group data rate control updated at termination. -/
@[req "REQ-29512-4.2.5.6-001" "REQ-29512-4.2.5.6-002" "REQ-29512-4.2.5.7-001"]
def releaseRateControl (controlled : String → Bool) (groupControlled : String → Bool)
    (c : SmPolicyContextData) : List String :=
  (c.sliceInfo.toList.filter controlled) ++ (c.interGrpIds.filter groupControlled)

/-- The PCF may release the associations of an SMF that is reported down (the
"smfId" attribute), or that restarted after creating them ("recoveryTime"). -/
@[req "REQ-29512-4.2.2.16-002"]
def pcfCleanupSmf (s : PcfState) (smfId : String) (restartedAt : Option Nat) : PcfState :=
  { s with resources := s.resources.filter fun r =>
      !(r.context.smfId == some smfId &&
        match restartedAt, r.context.recoveryTime with
        | some now, some previous => decide (previous < now)
        | some _, none => false
        | none, _ => true) }

end FiveGLean.TS29512
