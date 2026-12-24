/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject3

/-!
# TS 24.301: tracking area updating behaviour shared with other procedures

Several sentences of the tracking area updating clauses state, for TRACKING AREA UPDATE ACCEPT or
REJECT, what another clause states for the attach or service request messages. The declarations
here state those sentences by delegating to the model of the other procedure.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec

/-- S&F satellite operation parameters of a reject with #83: a wait time, a monitoring list, the
indication to delete the list, or a wait time with either of them. -/
@[req "REQ-24301-5.5.3.2.5-012" "REQ-24301-5.5.3.2.5-013" "REQ-24301-5.5.3.2.5-014" "REQ-24301-5.5.3.2.5-015"]
abbrev RejectSfParams := AttachReject.SfRejectParams

/-- A normal or periodic update of an S&F UE that cannot proceed without a feeder link is rejected
with #83, optionally with the S&F parameters. -/
@[req "REQ-24301-5.5.3.2.5-011"]
def mmeSfReject (ueSf mmeSfMode noFeederLink : Bool) (params : Option RejectSfParams) :
    Option AttachReject.AttachRejectMsg :=
  AttachReject.mmeSfAttachReject ueSf mmeSfMode noFeederLink params

/-- Cause and T3346 assignment of a reject for congestion control or operator determined
barring. -/
structure CongestionReject where
  emmCause : Nat
  assignsT3346 : Bool
  deriving DecidableEq, Repr

/-- General NAS level congestion control and NB-S1 operator determined barring give #22 with a
back-off timer T3346. -/
@[req "REQ-24301-5.5.3.2.5-002" "REQ-24301-5.5.3.2.5-003" "REQ-24301-5.5.3.3.5-003"]
def mmeCongestionReject (reason : MmeRejectReason) : Option CongestionReject :=
  if reason == .generalCongestion || reason == .nbS1OperatorBarring then
    some ⟨mmeRejectCause reason, mmeAssignsT3346 reason⟩
  else none

/-- Forbidden TAI(s) of a reject when all the TAIs received from satellite E-UTRAN are
forbidden. -/
@[req "REQ-24301-5.5.3.2.5-026" "REQ-24301-5.5.3.2.5-027" "REQ-24301-5.5.3.2.5-028"]
def rejectForbiddenTaiReport (fromSatellite : Bool) (tais : List Nat)
    (forRoaming forRegional : Nat → Bool) : AttachReject.ForbiddenTaiIes :=
  AttachReject.mmeForbiddenTaiReport fromSatellite tais forRoaming forRegional

/-- Forbidden TAI(s) of an accept when some but not all the TAIs received from satellite E-UTRAN
are forbidden. -/
@[req "REQ-24301-5.5.3.2.4-155" "REQ-24301-5.5.3.2.4-156" "REQ-24301-5.5.3.2.4-157"]
def acceptForbiddenTaiReport (fromSatellite : Bool) (tais : List Nat)
    (forRoaming forRegional : Nat → Bool) : Option AttachAccept.ForbiddenTais :=
  AttachAccept.mmeForbiddenTaiReport fromSatellite tais forRoaming forRegional

/-- #15 with the Extended EMM cause IE: E-UTRA or NB-IoT disabling and the cell search that
follows. -/
@[req "REQ-24301-5.5.3.2.5-107" "REQ-24301-5.5.3.3.5-091"]
def cause15ExtendedReaction (cause : Nat) (wbS1 nbS1 eutraDisablingSupported eutraDisablingEnabled
    satelliteDisablingConfigured integrityOk : Bool)
    (extended : Option AttachReject.ExtendedEmmCause) : AttachReject.ExtendedReaction :=
  AttachCombined.cr15Extended cause wbS1 nbS1 eutraDisablingSupported eutraDisablingEnabled
    satelliteDisablingConfigured integrityOk extended

/-- A requested paging restriction is accepted and stored by the MME, or rejected and
discarded. -/
@[req "REQ-24301-5.5.3.2.4-108" "REQ-24301-5.5.3.2.4-109" "REQ-24301-5.5.3.2.4-110"]
def pagingRestriction (requested : Option Nat) (acceptable : Bool) :
    Option ServiceRequest.PagingDecision × Option Nat :=
  ServiceRequest.pagingRestrictionDecision requested acceptable

/-- The equivalent PLMN list that the MME may include in the accept. -/
@[req "REQ-24301-5.5.3.2.4-133"]
def eplmnList (received : Option (List Nat)) (forbidden : List Nat) (registered : Nat)
    (special : Bool) : List Nat :=
  AttachAccept.ueEplmnList received forbidden registered special

end FiveGLean.TS24301.Tau

namespace FiveGLean.TS24301.ServiceRequest

open FiveGLean.Spec

/-- The S&F satellite operation parameters of a SERVICE ACCEPT: any combination of the items. -/
@[req "REQ-24301-5.6.1.4.3-018"]
abbrev TransportSfParams := AttachAccept.SfParams

end FiveGLean.TS24301.ServiceRequest
