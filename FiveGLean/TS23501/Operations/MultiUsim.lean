/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Media

/-!
# TS 23.501: Multi-USIM UEs and remote provisioning (clauses 5.38 and 5.39)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 5.38.1: features -/

@[req "REQ-23501-5.38.1-001" "REQ-23501-5.38.1-002" "REQ-23501-5.38.1-003"
  "REQ-23501-5.38.1-004"]
inductive MusimFeature where
  | connectionRelease
  | pagingCauseVoice
  | rejectPaging
  | pagingRestriction
  | pagingCollisionControl
  deriving DecidableEq, Repr

/-- What the AMF indicates: features the UE supports that the network supports
and allows, Paging Restriction only with release or reject, nothing at
emergency registration. -/
@[req "REQ-23501-5.38.1-005" "REQ-23501-5.38.1-006" "REQ-23501-5.38.1-007"
  "REQ-23501-5.38.1-009"]
def indicated (ue network : List MusimFeature) (emergency : Bool) : List MusimFeature :=
  if emergency then []
  else
    let common := ue.filter network.contains
    if common.contains .connectionRelease || common.contains .rejectPaging then common
    else common.filter (· != .pagingRestriction)

theorem restriction_needs_release_or_reject (u n e) (h : .pagingRestriction ∈ indicated u n e) :
    .connectionRelease ∈ indicated u n e ∨ .rejectPaging ∈ indicated u n e := by
  cases e
  · by_cases c : ((u.filter n.contains).contains .connectionRelease ||
        (u.filter n.contains).contains .rejectPaging) = true
    · have hi : indicated u n false = u.filter n.contains := by
        unfold indicated
        simp only [Bool.false_eq_true, ite_false, c, ite_true]
      rw [hi]
      simp only [Bool.or_eq_true, List.contains_iff_mem] at c
      exact c
    · have hi : indicated u n false =
          (u.filter n.contains).filter (· != .pagingRestriction) := by
        unfold indicated
        simp only [Bool.false_eq_true, ite_false, c]
      rw [hi, List.mem_filter] at h
      simp at h
  · simp [indicated] at h

@[req "REQ-23501-5.38.1-010"]
theorem none_at_emergency (u n) : indicated u n true = [] := rfl

/-- A UE back to one USIM indicates no features; each USIM has its own PEI. -/
@[req "REQ-23501-5.38.1-008" "REQ-23501-5.38.1-011"]
def ueFeatures (usimsActive : Nat) (supported : List MusimFeature) : List MusimFeature :=
  if usimsActive ≤ 1 then [] else supported

/-! ## Clause 5.38.2 to 5.38.5 -/

/-- Paging Restriction Information. -/
@[req "REQ-23501-5.38.5-004" "REQ-23501-5.38.5-005" "REQ-23501-5.38.5-006"
  "REQ-23501-5.38.5-007"]
inductive PagingRestriction where
  | all
  | allButVoice
  | allButSessions (ids : List Nat)
  | allButVoiceAndSessions (ids : List Nat)
  deriving DecidableEq, Repr

/-- Whether a page passes the restriction. -/
@[req "REQ-23501-5.38.5-008"]
def pagePasses : PagingRestriction → Bool → Option Nat → Bool
  | .all, _, _ => false
  | .allButVoice, voice, _ => voice
  | .allButSessions ids, _, s => s.any ids.contains
  | .allButVoiceAndSessions ids, voice, s => voice || s.any ids.contains

theorem voice_passes (ids s) : pagePasses (.allButVoiceAndSessions ids) true s = true := by
  simp [pagePasses]

/-- The UE requests release from 3GPP RRC_CONNECTED for another USIM, with a
restriction only together with the request, not at emergency registration. -/
structure ReleaseRequest where
  release : Bool
  restriction : Option PagingRestriction
  deriving DecidableEq, Repr

@[req "REQ-23501-5.38.2-001" "REQ-23501-5.38.2-002" "REQ-23501-5.38.2-003"]
def releaseRequest (supported emergency : Bool) (restriction : Option PagingRestriction) :
    Option ReleaseRequest :=
  if supported && !emergency then some ⟨true, restriction⟩ else none

theorem no_release_at_emergency (s r) : releaseRequest s true r = none := by
  simp [releaseRequest]

/-- A voice indication in the paging when the UE supports it, from the AMF or
from NG-RAN (only for voice related downlink data when inactive). -/
@[req "REQ-23501-5.38.3-001" "REQ-23501-5.38.3-002" "REQ-23501-5.38.3-003"
  "REQ-23501-5.38.3-004"]
def voiceIndication (ueSupports networkSupports voiceData : Bool) : Bool :=
  ueSupports && networkSupports && voiceData

/-- Reject Paging: a response that declines and asks to return to CM-IDLE,
possibly with a restriction in the Service Request. -/
@[req "REQ-23501-5.38.4-001" "REQ-23501-5.38.4-002"]
def rejectPaging (supported : Bool) (restriction : Option PagingRestriction) :
    Option (Option PagingRestriction) :=
  if supported then some restriction else none

/-- The UE sends restriction information in Service or Registration Requests once
the network supports it; the AMF decides by policy. -/
@[req "REQ-23501-5.38.5-001" "REQ-23501-5.38.5-002" "REQ-23501-5.38.5-003"]
def amfAcceptsRestriction (policy : Bool) (requested : PagingRestriction) :
    Option PagingRestriction :=
  if policy then some requested else none

/-- A new 5G-GUTI changes the paging occasions to avoid collisions, not for an
emergency registration. -/
@[req "REQ-23501-5.38.6-001"]
def reassignGuti (collision emergency : Bool) : Bool := collision && !emergency

/-! ## Clause 5.39: remote provisioning of NSSAA and secondary credentials -/

/-- The subscribed network may provision credentials; the SMF sends PVS
addresses per DNN and S-NSSAI in PCO when asked, or the PVS triggers the UE. -/
@[req "REQ-23501-5.39.1-001" "REQ-23501-5.39.1-002" "REQ-23501-5.39.1-003"
  "REQ-23501-5.39.2-004"]
def pvsForSession (configured : List (Nat × Nat)) (dnnSnssai : Nat) (requested : Bool) : List Nat :=
  if requested then (configured.filter (·.1 == dnnSnssai)).map (·.2) else []

theorem pvs_only_when_requested (c d) : pvsForSession c d false = [] := rfl

/-- Dedicated DNNs or slices may carry PVS data; without one the UE constructs an
FQDN; the data may be stored in the ME and is given in the session
response. -/
@[req "REQ-23501-5.39.2-001" "REQ-23501-5.39.2-002" "REQ-23501-5.39.2-003"
  "REQ-23501-5.39.2-005"]
def pvsOrConstructed (received : List Nat) (constructed : Nat) : List Nat :=
  if received.isEmpty then [constructed] else received

end FiveGLean.TS23501.Operations
