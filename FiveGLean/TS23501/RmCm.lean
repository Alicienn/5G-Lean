/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.501: registration and connection management

Computable per-access RM and CM state machines and a checker for registration
area tracking-area constraints.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-- Access types supported by the dual-access state models. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Registration state of one UE access. -/
inductive RmState where
  | deregistered
  | registered
  deriving DecidableEq, Repr

/-- Events in the registration management state models. -/
inductive RmEvent where
  | initialRegistration
  | registrationAccept
  | registrationReject
  | mobilityUpdate
  | ueDeregister
  | networkDeregister
  | implicitDeregister
  deriving DecidableEq, Repr

/-- UE-side RM transition, applied independently to each access. A registered UE
leaves RM-REGISTERED when it deregisters, and when it receives a Registration Reject
or a Deregistration message from the network. An implicit deregistration is not
signalled to the UE. TS 24.501 keeps the UE registered for some reject causes, for
example congestion (see `docs/findings/F6-reject-keeps-registration.md`). -/
@[req "REQ-23501-5.3.2.2.2-004" "REQ-23501-5.3.2.2.2-005" "REQ-23501-5.3.2.2.3-003"]
def ueRmStep : RmState → RmEvent → RmState
  | .deregistered, .registrationAccept => .registered
  | .registered, .ueDeregister => .deregistered
  | .registered, .registrationReject => .deregistered
  | .registered, .networkDeregister => .deregistered
  | s, _ => s

/-- AMF-side registration state, including the location/routing validity property. -/
structure AmfRmState where
  state : RmState
  hasValidLocationOrRouting : Bool
  /-- Retained UE context can survive deregistration for later procedures. -/
  hasRetainedUeContext : Bool := false
  /-- Whether the AMF has supplied a periodic registration timer. -/
  periodicRegistrationTimer : Option Nat := none
  /-- Remaining mobile-reachable timer ticks. -/
  mobileReachableTimer : Nat := 0
  /-- Remaining implicit-deregistration timer ticks. -/
  implicitDeregistrationTimer : Nat := 0
  deriving DecidableEq, Repr

/-- AMF RM transition. Registration acceptance establishes valid routing context;
deregistration removes it. A Registration Reject leaves the AMF in RM-DEREGISTERED, as
the UE that receives it (the congestion case of TS 24.501 is not modelled). -/
@[req "REQ-23501-5.3.2.2.3-004" "REQ-23501-5.3.2.2.3-005"
  "REQ-23501-5.3.2.2.3-007" "REQ-23501-5.3.2.2.3-008"]
def amfRmStep (s : AmfRmState) (e : RmEvent) : AmfRmState :=
  match s.state, e with
  | .deregistered, .registrationAccept => ⟨.registered, true, s.hasRetainedUeContext,
      s.periodicRegistrationTimer, s.mobileReachableTimer, s.implicitDeregistrationTimer⟩
  | .registered, .ueDeregister => { s with state := .deregistered, hasValidLocationOrRouting := false }
  | .registered, .networkDeregister => { s with state := .deregistered, hasValidLocationOrRouting := false }
  | .registered, .implicitDeregister => { s with state := .deregistered, hasValidLocationOrRouting := false }
  | .registered, .registrationReject => { s with state := .deregistered, hasValidLocationOrRouting := false }
  | _, _ => s

/-- The AMF has no valid location or routing information in RM-DEREGISTERED. -/
@[req "REQ-23501-5.3.2.2.2-006"]
def deregisteredHasNoValidRouting (s : AmfRmState) : Prop :=
  s.state = .deregistered → s.hasValidLocationOrRouting = false

/-- Every AMF transition satisfies the deregistered routing invariant. -/
@[req "REQ-23501-5.3.2.2.2-006"]
theorem amfRmStep_deregistered_no_routing (s : AmfRmState) (e : RmEvent)
    (h : deregisteredHasNoValidRouting s) :
    deregisteredHasNoValidRouting (amfRmStep s e) := by
  cases s with
  | mk st valid retained periodic mobile implicit =>
    cases st <;> cases e <;> simp_all [deregisteredHasNoValidRouting, amfRmStep]

/-- Deregistration over one access does not change the other access. -/
@[req "REQ-23501-5.3.2.4-011" "REQ-23501-5.3.2.4-012"]
theorem ueRm_deregister_other_access_unchanged (a b : Access) (ha : a ≠ b)
    (states : Access → RmState) :
    (fun x => if x = a then ueRmStep (states x) .ueDeregister else states x) b = states b := by
  by_cases hb : b = a
  · exact False.elim (ha hb.symm)
  · simp [hb]

/-- A tracking area identifier with its access applicability and RAT family. -/
structure TrackingArea where
  id : Nat
  access : Access
  nbIot : Bool
  deriving DecidableEq, Repr

/-- A registration area is either a list of TAIs or the whole-PLMN marker. -/
inductive RegistrationArea where
  | taiList (areas : List TrackingArea)
  | allPlmn
  deriving DecidableEq, Repr

/-- Violations of the per-access and NB-IoT TAI list constraints. -/
inductive AreaViolation where
  | wrongAccess
  | mixedNbIotRats
  deriving DecidableEq, Repr

/-- Check that a list contains only TAIs for its destination access and does not mix
NB-IoT tracking areas with other RAT tracking areas. -/
@[req "REQ-23501-5.3.2.3-004" "REQ-23501-5.3.2.3-005" "REQ-23501-5.3.2.3-008" "REQ-23501-5.3.2.3-009"]
def checkTaiList (access : Access) (areas : List TrackingArea) : List AreaViolation :=
  (if areas.all (fun a => a.access == access) then [] else [.wrongAccess]) ++
  (if areas.all (fun a => a.nbIot) || areas.all (fun a => !a.nbIot) then []
   else [.mixedNbIotRats])

/-- Inputs the AMF may use when selecting a registration area. -/
structure AreaAllocationInputs where
  mobilityPattern : Option Nat := none
  allowedArea : List Nat := []
  nonAllowedArea : List Nat := []
  disasterArea : List Nat := []
  wholePlmnServing : Bool := false
  micoMode : Bool := false
  deriving DecidableEq, Repr

/-- The TAIs the AMF may put in a list: those of the destination access, restricted to
the disaster area when there is one. -/
def areaCandidates (inputs : AreaAllocationInputs) (access : Access)
    (areas : List TrackingArea) : List TrackingArea :=
  areas.filter fun area => area.access == access &&
    (inputs.disasterArea.isEmpty || inputs.disasterArea.contains area.id)

/-- Keep only the TAIs of the same RAT family as the first one (NB-IoT or not), so that a
list never mixes NB-IoT and other RATs. -/
def sameRatFamily : List TrackingArea → List TrackingArea
  | [] => []
  | a :: rest => a :: rest.filter fun b => b.nbIot == a.nbIot

/-- Registration-area allocation, with explicit whole-PLMN representation. `areas` is
ordered by the AMF preference; its first usable TAI (normally the serving one) fixes the
RAT family of the list. "All PLMN" is only for a MICO UE over 3GPP access. -/
@[req "REQ-23501-5.3.2.3-001" "REQ-23501-5.3.2.3-002" "REQ-23501-5.3.2.3-003"
  "REQ-23501-5.3.2.3-009"]
def allocateArea (inputs : AreaAllocationInputs) (access : Access)
    (areas : List TrackingArea) : RegistrationArea :=
  if inputs.wholePlmnServing && inputs.micoMode && access == .threeGpp then .allPlmn
  else .taiList (sameRatFamily (areaCandidates inputs access areas))

theorem mem_sameRatFamily {l : List TrackingArea} {t : TrackingArea}
    (h : t ∈ sameRatFamily l) : t ∈ l := by
  cases l with
  | nil => exact h
  | cons a rest =>
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp h).1

theorem sameRatFamily_uniform (l : List TrackingArea) :
    ∀ x ∈ sameRatFamily l, ∀ y ∈ sameRatFamily l, x.nbIot = y.nbIot := by
  cases l with
  | nil => simp [sameRatFamily]
  | cons a rest =>
    have key : ∀ z ∈ sameRatFamily (a :: rest), z.nbIot = a.nbIot := by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]
      · exact eq_of_beq (List.mem_filter.mp h).2
    intro x hx y hy
    rw [key x hx, key y hy]

/-- RM states for both accesses, represented as an access-indexed pair. -/
structure DualRmState where
  threeGpp : RmState
  nonThreeGpp : RmState
  deriving DecidableEq, Repr

/-- Read one access's registration state. -/
def DualRmState.get (s : DualRmState) : Access → RmState
  | .threeGpp => s.threeGpp
  | .nonThreeGpp => s.nonThreeGpp

/-- Update one access without changing the other. -/
def DualRmState.set (s : DualRmState) (a : Access) (v : RmState) : DualRmState :=
  match a with
  | .threeGpp => { s with threeGpp := v }
  | .nonThreeGpp => { s with nonThreeGpp := v }

/-- Apply an RM event to only the selected access. -/
@[req "REQ-23501-5.3.2.4-011" "REQ-23501-5.3.2.4-012"]
def dualRmStep (s : DualRmState) (a : Access) (e : RmEvent) : DualRmState :=
  s.set a (ueRmStep (s.get a) e)

/-- Connection state, including the RRC_INACTIVE substate. -/
inductive CmState where
  | idle
  | connected
  | connectedInactive
  deriving DecidableEq, Repr

/-- Events for NAS signalling connection establishment and release. -/
inductive CmEvent where
  | nasTransmit
  | anSignallingEstablished
  | n2Established
  | nasProcedureComplete
  | anSignallingReleased
  | anReleaseComplete
  | enterRrcInactive
  | resumeRrc
  | paging
  deriving DecidableEq, Repr

/-- UE-side CM transition. `paging` is Core Network paging: a UE in RRC_INACTIVE that
receives it enters CM-IDLE and starts the NAS signalling recovery. -/
@[req "REQ-23501-5.3.3.2.2-007" "REQ-23501-5.3.3.2.3-003"
  "REQ-23501-5.3.3.2.5-006" "REQ-23501-5.3.3.2.5-008"]
def ueCmStep : CmState → CmEvent → CmState
  | .idle, .anSignallingEstablished | .idle, .n2Established | .idle, .nasTransmit => .connected
  | .connected, .enterRrcInactive => .connectedInactive
  | .connectedInactive, .resumeRrc => .connected
  | .connected, .anSignallingReleased => .idle
  | .connectedInactive, .anSignallingReleased => .idle
  | .connectedInactive, .paging => .idle
  | s, _ => s

/-- AMF-side CM transition. The end of a NAS procedure does not by itself move the
AMF to CM-IDLE: the AMF may decide to release the connection, and enters CM-IDLE only
when the AN Release procedure completes. -/
@[req "REQ-23501-5.3.3.2.2-010" "REQ-23501-5.3.3.2.3-005"]
def amfCmStep : CmState → CmEvent → CmState
  | .idle, .n2Established | .idle, .anSignallingEstablished => .connected
  | .connected, .enterRrcInactive => .connectedInactive
  | .connectedInactive, .resumeRrc => .connected
  | .connected, .anReleaseComplete => .idle
  | .connectedInactive, .anReleaseComplete => .idle
  | s, _ => s

/-- CM state pair for independent 3GPP and non-3GPP accesses. -/
structure DualCmState where
  threeGpp : CmState
  nonThreeGpp : CmState
  deriving DecidableEq, Repr

/-- Read a per-access CM state. -/
def DualCmState.get (s : DualCmState) : Access → CmState
  | .threeGpp => s.threeGpp
  | .nonThreeGpp => s.nonThreeGpp

/-- Update a per-access CM state. -/
def DualCmState.set (s : DualCmState) (a : Access) (v : CmState) : DualCmState :=
  match a with
  | .threeGpp => { s with threeGpp := v }
  | .nonThreeGpp => { s with nonThreeGpp := v }

/-- Apply UE CM behavior on one access, with MICO suppressing idle paging response. -/
@[req "REQ-23501-5.3.3.2.2-002" "REQ-23501-5.3.3.2.2-003" "REQ-23501-5.3.3.2.2-007" "REQ-23501-5.3.3.2.2-011"]
def ueCmStepWithMico (mico : Bool) (s : CmState) (e : CmEvent) : CmState :=
  if mico && s == .idle && e == .paging then s else ueCmStep s e

/-- RRC inactive assistance information retained by the AMF for NG-RAN. -/
structure RrcInactiveAssistance where
  registrationArea : RegistrationArea
  parameters : List Nat
  deriving DecidableEq, Repr

/-- AMF CM record: its CM state remains connected while radio state is inactive. -/
structure AmfCmRecord where
  state : CmState
  assistance : Option RrcInactiveAssistance := none
  deriving DecidableEq, Repr

/-- Mark the radio side inactive while keeping the AMF CM state connected. -/
@[req "REQ-23501-5.3.3.2.5-001" "REQ-23501-5.3.3.2.5-004" "REQ-23501-5.3.3.2.5-005" "REQ-23501-5.3.3.2.5-006"]
def amfEnterRrcInactive (s : AmfCmRecord) (info : RrcInactiveAssistance) : AmfCmRecord :=
  if s.state == .connected then { s with state := .connectedInactive, assistance := some info } else s

/-- CM-IDLE can leave only on an explicit establishment event. -/
@[req "REQ-23501-5.3.3.2.2-007" "REQ-23501-5.3.3.2.2-010" "REQ-23501-5.3.3.3.2-002"]
theorem cm_idle_edges (e : CmEvent) :
    ueCmStep .idle e = .connected → e = .anSignallingEstablished ∨
      e = .n2Established ∨ e = .nasTransmit := by
  cases e <;> simp [ueCmStep]

/-- RRC_INACTIVE is reached from CM-CONNECTED, not from CM-IDLE. -/
@[req "REQ-23501-5.3.3.2.5-006"]
theorem inactive_only_from_connected (s : CmState)
    (hne : s ≠ .connectedInactive)
    (h : ueCmStep s .enterRrcInactive = .connectedInactive) : s = .connected := by
  cases s with
  | idle => simp [ueCmStep] at h
  | connected => rfl
  | connectedInactive => exact False.elim (hne rfl)

/-- The deregistered routing invariant is preserved through arbitrary event traces. -/
@[req "REQ-23501-5.3.2.2.2-006"]
theorem amfRmStep_foldl_deregistered_no_routing (events : List RmEvent)
    (s : AmfRmState) (h : deregisteredHasNoValidRouting s) :
    deregisteredHasNoValidRouting (events.foldl amfRmStep s) := by
  induction events generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih (amfRmStep s e) (amfRmStep_deregistered_no_routing s e h)

/-- Updating one access leaves the other field of the dual-access record unchanged. -/
@[req "REQ-23501-5.3.2.4-011" "REQ-23501-5.3.2.4-012"]
theorem dualRmStep_preserves_other (s : DualRmState) (a b : Access) (e : RmEvent)
    (h : a ≠ b) : (dualRmStep s a e).get b = s.get b := by
  cases a <;> cases b <;> simp [dualRmStep, DualRmState.get, DualRmState.set] at *

/-- A successful registration-area check guarantees every TAI matches the access. -/
@[req "REQ-23501-5.3.2.3-008"]
theorem checkTaiList_sound (a : Access) (areas : List TrackingArea)
    (h : checkTaiList a areas = []) : ∀ t ∈ areas, t.access = a := by
  have hall : areas.all (fun t => t.access == a) = true := by
    unfold checkTaiList at h
    cases hAccess : areas.all (fun t => t.access == a) <;>
      cases hRat : (areas.all (fun t => t.nbIot) || areas.all (fun t => !t.nbIot)) <;>
      simp [hAccess, hRat] at h ⊢
  intro t ht
  have ht' := (List.all_eq_true.mp hall) t ht
  exact eq_of_beq ht'

/-- A list whose TAIs all belong to the destination access and to one RAT family passes
the checker. -/
theorem checkTaiList_eq_nil (a : Access) (areas : List TrackingArea)
    (hA : ∀ t ∈ areas, t.access = a)
    (hR : ∀ x ∈ areas, ∀ y ∈ areas, x.nbIot = y.nbIot) : checkTaiList a areas = [] := by
  have h1 : areas.all (fun t => t.access == a) = true :=
    List.all_eq_true.mpr fun t ht => by simp [hA t ht]
  have h2 : (areas.all (fun t => t.nbIot) || areas.all (fun t => !t.nbIot)) = true := by
    cases areas with
    | nil => rfl
    | cons x rest =>
      cases hx : x.nbIot
      · have : (x :: rest).all (fun t => !t.nbIot) = true :=
          List.all_eq_true.mpr fun t ht => by
            simp [hR t ht x List.mem_cons_self, hx]
        simp [this]
      · have : (x :: rest).all (fun t => t.nbIot) = true :=
          List.all_eq_true.mpr fun t ht => by
            simp [hR t ht x List.mem_cons_self, hx]
        simp [this]
  unfold checkTaiList
  rw [h1, h2]
  rfl

/-- Every TAI list the AMF allocates satisfies the per-access and NB-IoT constraints. -/
@[req "REQ-23501-5.3.2.3-008" "REQ-23501-5.3.2.3-009"]
theorem allocateArea_checked (i : AreaAllocationInputs) (a : Access)
    (areas l : List TrackingArea) (h : allocateArea i a areas = .taiList l) :
    checkTaiList a l = [] := by
  unfold allocateArea at h
  split at h
  · cases h
  · cases h
    refine checkTaiList_eq_nil a _ (fun t ht => ?_) (sameRatFamily_uniform _)
    have hm := (List.mem_filter.mp (mem_sameRatFamily ht)).2
    simp only [Bool.and_eq_true] at hm
    exact eq_of_beq hm.1

end FiveGLean.TS23501
