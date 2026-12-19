/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModCore

/-!
# TS 24.501 clause 6.3.2.2: the Received MBS container of the PDU SESSION MODIFICATION COMMAND

The SMF answers a join of multicast MBS sessions (accepted or rejected), removes a UE from
multicast MBS sessions, and updates the MBS security information or the MBS service area.
Each session gives one Received MBS information entry (`MbsInfo`); the contents that clause
6.3.2.2 mandates or allows for each decision are computed by the builders below. Optional
contents (`may`) are parameters of the SMF.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The MBS decision of a Received MBS information. -/
inductive MbsDecision where
  | joinAccepted | joinRejected | removed | securityUpdate | serviceAreaUpdate
  deriving DecidableEq, Repr

/-- The rejection cause of a Received MBS information (the values the clause names). -/
inductive MbsRejCause where
  | outsideLocalArea
  | notStarted
  | released
  | other (n : Nat)
  deriving DecidableEq, Repr

/-- One Received MBS information. `srcDst` is the Source IP address information and the
Destination IP address information. -/
structure MbsInfo where
  tmgi : Nat
  decision : MbsDecision
  rejection : Option MbsRejCause := none
  backoff : Option BoVal := none
  startTime : Bool := false
  securityContainer : Bool := false
  serviceArea : Bool := false
  srcDst : Bool := false
  deriving DecidableEq, Repr

/-- A join request of the UE for one multicast MBS session, with the SMF's decision. -/
structure JoinReq where
  tmgi : Nat
  /-- The UE set the type of multicast MBS session ID to "Source specific IP multicast address". -/
  sourceSpecific : Bool := false
  /-- `none`: the UE is allowed to join; `some c`: it is rejected with the cause `c`. -/
  rejected : Option MbsRejCause := none
  /-- Security protection applies and the control plane security procedure is used. -/
  secured : Bool := false
  /-- Optional contents chosen by the SMF. -/
  startTime : Bool := false
  serviceArea : Bool := false
  backoff : Option BoVal := none
  deriving DecidableEq, Repr

/-- The Received MBS information for a join request: accepted joins carry the TMGI, the
decision, optionally the start time and the service area, and the security container when
security applies; rejected joins carry the decision, the rejection cause and, only for "has
not started", optionally an MBS back-off timer value. A source specific request also gets the
source and destination IP address information. -/
@[req "REQ-24501-6.3.2.2-036" "REQ-24501-6.3.2.2-037" "REQ-24501-6.3.2.2-038"
  "REQ-24501-6.3.2.2-039"]
def joinInfo (r : JoinReq) : MbsInfo :=
  match r.rejected with
  | none =>
    { tmgi := r.tmgi, decision := .joinAccepted, startTime := r.startTime,
      securityContainer := r.secured, serviceArea := r.serviceArea, srcDst := r.sourceSpecific }
  | some c =>
    { tmgi := r.tmgi, decision := .joinRejected, rejection := some c,
      backoff := if c == .notStarted then r.backoff else none,
      serviceArea := r.serviceArea, srcDst := r.sourceSpecific }

/-- The Received MBS information of a removal: the decision "Remove UE from multicast MBS
session", the rejection cause (always present; "multicast MBS session is released" when the
removal is due to the release of the MBS session) and optionally the updated service area. -/
@[req "REQ-24501-6.3.2.2-040" "REQ-24501-6.3.2.2-041" "REQ-24501-6.3.2.2-043"
  "REQ-24501-6.3.2.2-044"]
def removeInfo (tmgi : Nat) (sessionReleased : Bool) (reason : MbsRejCause) (area : Bool) :
    MbsInfo :=
  { tmgi := tmgi, decision := .removed, serviceArea := area,
    rejection := some (if sessionReleased then .released else reason) }

/-- The SMF may delete the QoS flows dedicated to the multicast session by including the
Authorized QoS flow descriptions IE: the permission is a parameter. -/
@[req "REQ-24501-6.3.2.2-042"]
def mayDeleteMulticastFlows (smfChoice : Bool) (i : MbsInfo) : Bool :=
  smfChoice && i.decision == .removed

/-- Update of the MBS security information: the session ID and the MBS security container. -/
@[req "REQ-24501-6.3.2.2-045"]
def securityInfo (tmgi : Nat) : MbsInfo :=
  { tmgi := tmgi, decision := .securityUpdate, securityContainer := true }

/-- Update of the MBS service area: the session ID and the updated service area. -/
@[req "REQ-24501-6.3.2.2-046"]
def areaInfo (tmgi : Nat) : MbsInfo :=
  { tmgi := tmgi, decision := .serviceAreaUpdate, serviceArea := true }

theorem joinInfo_accepted (r : JoinReq) (h : r.rejected = none) :
    (joinInfo r).decision = .joinAccepted ∧ (joinInfo r).rejection = none := by
  simp [joinInfo, h]

theorem joinInfo_rejected_has_cause (r : JoinReq) (c : MbsRejCause) (h : r.rejected = some c) :
    (joinInfo r).decision = .joinRejected ∧ (joinInfo r).rejection = some c := by
  simp [joinInfo, h]

/-- The back-off value is only ever sent for the cause "has not started". -/
theorem joinInfo_backoff_only_not_started (r : JoinReq) (v : BoVal)
    (h : (joinInfo r).backoff = some v) : r.rejected = some .notStarted := by
  unfold joinInfo at h
  cases hr : r.rejected with
  | none => simp [hr] at h
  | some c =>
    simp only [hr] at h
    by_cases hc : c = .notStarted
    · subst hc; rfl
    · simp [hc] at h

theorem removeInfo_has_cause (t : Nat) (rel : Bool) (c : MbsRejCause) (a : Bool) :
    (removeInfo t rel c a).rejection.isSome := by simp [removeInfo]

theorem removeInfo_released (t : Nat) (c : MbsRejCause) (a : Bool) :
    (removeInfo t true c a).rejection = some .released := by simp [removeInfo]

end FiveGLean.TS24501.SM.NetMod
