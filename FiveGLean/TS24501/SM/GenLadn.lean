/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.501 clause 6.2.6: local area data network (LADN)

The UE receives LADN information (LADN DNNs with their LADN service area, a set of tracking
areas of the registration area) and, if it supports LADN per DNN and S-NSSAI, extended LADN
information (DNN, S-NSSAI and service area) in the registration procedure or the generic UE
configuration update procedure.

* UE side: `ueInside` (the UE considers itself inside the LADN service area, or outside when it
  has no service area information for the DNN), `ueMayInitiate` (the procedures allowed inside
  and outside the area), `onDeregistered` (the stored information is deleted), `mayTransferToEps`;
* AMF side: `amfOutside` (the four cases in which the AMF determines the UE as out of the LADN
  service area), `amfRegistrationArea` (the TAIs of the equivalent PLMNs of the LADN service
  area are part of the registration area), `amfReleaseExtended` (the two cases in which the AMF
  requests the SMF to release a PDU session);
* SMF side: `smfOnMovedOut`, `smfOnReturn`, `smfAfterPeriod`.

A TAI, a DNN and an S-NSSAI are opaque identifiers; the PLMN of a TAI (registered or
equivalent) is not modelled: the service area information of the registered PLMN and of its
equivalent PLMNs is one list of TAIs.
-/

namespace FiveGLean.TS24501.SM.Gen

/-- Opaque identifiers. -/
abbrev Tai := Nat
abbrev Dnn := String
abbrev SnssaiId := Nat

/-- LADN information: a LADN DNN and its LADN service area (a set of TAIs). -/
structure LadnEntry where
  dnn : Dnn
  area : List Tai
  deriving DecidableEq, Repr

/-- Extended LADN information: DNN, S-NSSAI and the LADN service area per DNN and S-NSSAI. -/
structure ExtLadnEntry where
  dnn : Dnn
  snssai : SnssaiId
  area : List Tai
  deriving DecidableEq, Repr

/-- The LADN information stored in the UE or known to the AMF. -/
structure LadnInfo where
  ladn : List LadnEntry := []
  ext : List ExtLadnEntry := []
  deriving DecidableEq, Repr

/-! ## UE side -/

/-- Is the DNN a LADN DNN (in the LADN information or in the extended LADN information)? -/
def LadnInfo.isLadnDnn (i : LadnInfo) (d : Dnn) : Bool :=
  i.ladn.any (·.dnn == d) || i.ext.any (·.dnn == d)

/-- The UE considers itself inside the LADN service area of a PDU session for LADN, from the
LADN service area information: for the DNN in the LADN information, the current TAI is one of
its tracking areas; otherwise for the DNN and S-NSSAI of the extended LADN information. "If the
UE does not have an LADN service area information for the LADN DNN, the UE shall consider itself
to be located outside the LADN service area." -/
@[req "REQ-24501-6.2.6-002" "REQ-24501-6.2.6-003"]
def ueInside (i : LadnInfo) (d : Dnn) (s : Option SnssaiId) (cur : Tai) : Bool :=
  match i.ladn.find? (·.dnn == d) with
  | some e => e.area.contains cur
  | none =>
    match s with
    | some n =>
      match i.ext.find? (fun e => e.dnn == d && e.snssai == n) with
      | some e => e.area.contains cur
      | none => false
    | none => false

/-- The procedures that concern a PDU session for LADN. -/
inductive LadnProc where
  | establishment
  /-- Establishment with an LADN DNN and an S-NSSAI associated with the LADN, if the extended
  LADN information is available at the UE. -/
  | establishmentWithSnssai
  | modification
  | serviceRequestUserPlane
  | ciotUserData
  | release
  | modificationDataOffStatus
  deriving DecidableEq, Repr

/-- The procedures allowed outside the service area: the release of a PDU session for LADN and the
modification that indicates a change of the 3GPP PS data off UE status. -/
def LadnProc.allowedOutside : LadnProc → Bool
  | .release | .modificationDataOffStatus => true
  | _ => false

/-- May the UE initiate the procedure for a PDU session for LADN? Inside the service area, the UE
in substate 5GMM-REGISTERED.NORMAL-SERVICE may initiate the establishment (with S-NSSAI only if
the extended LADN information is available), the modification, the service request for the
user-plane resources and the sending of CIoT user data; the release and the data-off modification
are not restricted by this clause. Outside, only the procedures of `allowedOutside`. -/
@[req "REQ-24501-6.2.6-004" "REQ-24501-6.2.6-005" "REQ-24501-6.2.6-006" "REQ-24501-6.2.6-007"
  "REQ-24501-6.2.6-008" "REQ-24501-6.2.6-009"]
def ueMayInitiate (inside normalService extAvailable : Bool) (p : LadnProc) : Bool :=
  if inside then
    p.allowedOutside ||
      (normalService && (match p with
        | .establishmentWithSnssai => extAvailable
        | _ => true))
  else p.allowedOutside

/-- When the UE moves to 5GMM-DEREGISTERED it deletes the stored LADN and extended LADN
information. -/
@[req "REQ-24501-6.2.6-017"]
def onDeregistered (_ : LadnInfo) : LadnInfo := {}

/-- On inter-system change from N1 mode to S1 mode in EMM-IDLE mode, a PDU session for LADN is not
transferred to EPS. -/
@[req "REQ-24501-6.2.6-018"]
def mayTransferToEps (isLadnSession idleMode : Bool) : Bool := !(isLadnSession && idleMode)

/-! ## AMF side -/

/-- The AMF determines the UE as out of the LADN service area in the following cases: the LADN DNN
is in the LADN information and the UE is outside its area; the DNN and S-NSSAI are in the extended
LADN information and the UE is outside its area; the DNN is in the extended LADN information and
the UE provided no S-NSSAI; the DNN is in the extended LADN information and the S-NSSAI provided
is not associated with that LADN. -/
@[req "REQ-24501-6.2.6-010"]
def amfOutside (i : LadnInfo) (d : Dnn) (s : Option SnssaiId) (cur : Tai) : Bool :=
  i.ladn.any (fun e => e.dnn == d && !e.area.contains cur) ||
  i.ext.any (fun e => e.dnn == d && s == some e.snssai && !e.area.contains cur) ||
  (i.ext.any (·.dnn == d) && s.isNone) ||
  (i.ext.any (·.dnn == d) &&
    match s with
    | some n => !i.ext.any (fun e => e.dnn == d && e.snssai == n)
    | none => false)

/-- The registration area includes the TAIs of the equivalent PLMNs that are in the LADN service
area information provided to the UE. -/
@[req "REQ-24501-6.2.6-001"]
def amfRegistrationArea (base ladnEquivalentTais : List Tai) : List Tai :=
  base ++ ladnEquivalentTais.filter (fun t => !base.contains t)

/-- The AMF requests the SMF to release a PDU session of a UE that supports LADN per DNN and
S-NSSAI when (a) the session uses a DNN and S-NSSAI that are not associated with any LADN service
area of the extended LADN information, an LADN service area is configured for that DNN and
S-NSSAI, and the UE is out of it; or (b) the LADN service area associated with the DNN and
S-NSSAI of a session for LADN has been removed from the extended LADN information. -/
inductive AmfRelease where
  | outOfNewlyConfiguredArea
  | areaRemoved
  deriving DecidableEq, Repr

/-- Case (a): the session was established when `before` had no LADN service area for it, `after`
has one for the DNN and S-NSSAI, and the AMF determines the UE as outside. Case (b): `before` had
an area for the DNN and S-NSSAI and `after` has not. -/
def amfReleaseExtended (supportsPerDnnSnssai : Bool) (before after : LadnInfo) (d : Dnn)
    (n : SnssaiId) (cur : Tai) : Option AmfRelease :=
  let has (i : LadnInfo) := i.ext.any (fun e => e.dnn == d && e.snssai == n)
  if !supportsPerDnnSnssai then none
  else if !has before && has after && amfOutside after d (some n) cur then
    some .outOfNewlyConfiguredArea
  else if has before && !has after then some .areaRemoved
  else none

/-! ## SMF side -/

/-- The operator's policy for a UE that moved out of the LADN service area. -/
inductive MovedOutPolicy where
  | releaseSession
  | releaseUserPlaneKeepSession
  deriving DecidableEq, Repr

inductive SmfLadnAction where
  | releasePduSession
  | releaseUserPlaneKeepSession
  /-- The SMF does not initiate the transfer of CIoT user data over the control plane. -/
  | noCiotTransfer
  | reestablishUserPlane
  | startCiotTransfer
  deriving DecidableEq, Repr

/-- The SMF releases the PDU session or the user-plane resources only, according to the
operator's policy, and in both cases does not initiate the transfer of CIoT user data. -/
@[req "REQ-24501-6.2.6-011" "REQ-24501-6.2.6-012" "REQ-24501-6.2.6-013" "REQ-24501-6.2.6-014"]
def smfOnMovedOut : MovedOutPolicy → List SmfLadnAction
  | .releaseSession => [.releasePduSession, .noCiotTransfer]
  | .releaseUserPlaneKeepSession => [.releaseUserPlaneKeepSession, .noCiotTransfer]

/-- The UE has returned to the LADN service area within the operator's period, and the session was
kept: user-plane resources are re-established when downlink data is pending; the SMF initiates the
CIoT user data transfer when downlink CIoT user data is pending. -/
@[req "REQ-24501-6.2.6-015"]
def smfOnReturn (dlDataPending dlCiotPending : Bool) : List SmfLadnAction :=
  (if dlDataPending then [.reestablishUserPlane] else []) ++
  (if dlCiotPending then [.startCiotTransfer] else [])

/-- The SMF may release the PDU session when the UE has not returned within the period; `release`
is the operator's choice. -/
@[req "REQ-24501-6.2.6-016"]
def smfAfterPeriod (notReturned release : Bool) : Option SmfLadnAction :=
  if notReturned && release then some .releasePduSession else none

/-- Whatever the policy, the SMF never initiates CIoT user data transfer to a UE out of the area. -/
@[req "REQ-24501-6.2.6-014"]
theorem smfOnMovedOut_noCiot (p : MovedOutPolicy) :
    SmfLadnAction.noCiotTransfer ∈ smfOnMovedOut p ∧ SmfLadnAction.startCiotTransfer ∉ smfOnMovedOut p := by
  cases p <;> decide

/-- Outside the service area, the UE can only release or report the data off status change. -/
@[req "REQ-24501-6.2.6-004"]
theorem ueMayInitiate_outside (n e : Bool) (p : LadnProc) (h : ueMayInitiate false n e p = true) :
    p = .release ∨ p = .modificationDataOffStatus := by
  cases p <;> simp_all [ueMayInitiate, LadnProc.allowedOutside]

/-- Inside the area a UE that is not in NORMAL-SERVICE can only release or report the data off
status; with NORMAL-SERVICE, every procedure of the list is allowed (the establishment with S-NSSAI
needs the extended LADN information). -/
theorem ueMayInitiate_inside_normal (e : Bool) (p : LadnProc) (h : p ≠ .establishmentWithSnssai) :
    ueMayInitiate true true e p = true := by
  cases p <;> simp_all [ueMayInitiate, LadnProc.allowedOutside]

/-- No LADN service area information for the DNN means outside. -/
@[req "REQ-24501-6.2.6-003"]
theorem ueInside_no_info (i : LadnInfo) (d : Dnn) (s : Option SnssaiId) (cur : Tai)
    (h1 : i.ladn.find? (·.dnn == d) = none) (h2 : ∀ n, s = some n → i.ext.find? (fun e => e.dnn == d && e.snssai == n) = none) :
    ueInside i d s cur = false := by
  unfold ueInside
  rw [h1]
  cases s with
  | none => rfl
  | some n => simp [h2 n rfl]

/-- The deleted information is empty. -/
theorem onDeregistered_empty (i : LadnInfo) : (onDeregistered i).ladn = [] ∧ (onDeregistered i).ext = [] :=
  ⟨rfl, rfl⟩

/-- The registration area always covers the LADN service area TAIs of equivalent PLMNs. -/
@[req "REQ-24501-6.2.6-001"]
theorem amfRegistrationArea_covers (base l : List Tai) : ∀ t ∈ l, t ∈ amfRegistrationArea base l := by
  intro t ht
  by_cases h : t ∈ base
  · simp [amfRegistrationArea, h]
  · simp [amfRegistrationArea, h, ht]

/-- A UE whose LADN information is empty is not out of any LADN service area for the AMF. -/
theorem amfOutside_empty (d : Dnn) (s : Option SnssaiId) (cur : Tai) : amfOutside {} d s cur = false := rfl

/-! ## Tests -/

private def info : LadnInfo :=
  { ladn := [⟨"ladn1", [1, 2]⟩], ext := [⟨"ladn2", 7, [3]⟩, ⟨"ladn2", 8, [4]⟩] }

#guard ueInside info "ladn1" none 1 && !ueInside info "ladn1" none 3
#guard ueInside info "ladn2" (some 7) 3 && !ueInside info "ladn2" (some 7) 4
#guard !ueInside info "ladn2" none 3                  -- no S-NSSAI: no service area information
#guard !ueInside info "other" none 1                  -- no information for the DNN
#guard ueMayInitiate true true true .modification && !ueMayInitiate true false true .modification
#guard ueMayInitiate true true true .establishmentWithSnssai && !ueMayInitiate true true false .establishmentWithSnssai
#guard ueMayInitiate false false false .release && !ueMayInitiate false true true .establishment
#guard ueMayInitiate false true true .modificationDataOffStatus && !ueMayInitiate false true true .ciotUserData
#guard (onDeregistered info).ladn.isEmpty
#guard !mayTransferToEps true true && mayTransferToEps true false && mayTransferToEps false true
#guard amfOutside info "ladn1" none 9 && !amfOutside info "ladn1" none 1
#guard amfOutside info "ladn2" (some 7) 4 && !amfOutside info "ladn2" (some 7) 3
#guard amfOutside info "ladn2" none 3                  -- no S-NSSAI for an extended LADN DNN
#guard amfOutside info "ladn2" (some 9) 3              -- S-NSSAI not associated with that LADN
#guard !amfOutside info "plain" (some 9) 3
#guard amfRegistrationArea [1, 2] [2, 5] = [1, 2, 5]
#guard amfReleaseExtended true {} info "ladn2" 7 9 = some .outOfNewlyConfiguredArea
#guard amfReleaseExtended true {} info "ladn2" 7 3 = none
#guard amfReleaseExtended true info {} "ladn2" 7 3 = some .areaRemoved
#guard amfReleaseExtended false info {} "ladn2" 7 3 = none
#guard smfOnMovedOut .releaseUserPlaneKeepSession = [.releaseUserPlaneKeepSession, .noCiotTransfer]
#guard smfOnReturn true true = [.reestablishUserPlane, .startCiotTransfer]
#guard smfAfterPeriod true true = some .releasePduSession && smfAfterPeriod true false = none

end FiveGLean.TS24501.SM.Gen
