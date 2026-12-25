/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.3.2 to 5.3.4, 5.3.8, 5.3.10 and 5.3.18: stored lists and access control

Computable model of the forbidden tracking area lists, the forbidden PLMN list for S101 mode, the
equivalent PLMN list, the handling of a deleted GUTI, the access control evaluation and restricted
local operator services. Every `@[req]` declaration cites at most four requirements, all of which
it encodes.
-/

namespace FiveGLean.TS24301.Areas

open FiveGLean.Spec

/-- A tracking area identity. -/
structure Tai where
  plmn : Nat
  tac : Nat
  deriving DecidableEq, Repr

/-! ## Forbidden tracking areas -/

/-- The two lists of forbidden tracking areas the UE stores. -/
structure ForbiddenLists where
  roaming : List Tai
  regional : List Tai
  deriving DecidableEq, Repr

/-- The number of entries each list accommodates (40 or more). -/
def capacity : Nat := 40

/-- Insert an entry, the oldest entry leaving when the list is full. Lists are oldest first. -/
@[req "REQ-24301-5.3.2-007"]
def insert (l : List Tai) (t : Tai) : List Tai :=
  if t ∈ l then l else if l.length < capacity then l ++ [t] else l.drop 1 ++ [t]

/-- A list with fewer than 40 entries accepts a new one without dropping any. -/
@[req "REQ-24301-5.3.2-006"]
theorem accommodates_forty (l : List Tai) (t : Tai) (h : l.length < 40) :
    t ∈ insert l t ∧ ∀ x ∈ l, x ∈ insert l t := by
  unfold insert
  split
  · exact ⟨‹t ∈ l›, fun _ hx => hx⟩
  · rw [ite_eq_left (show l.length < capacity from h)]
    exact ⟨by simp, fun _ hx => List.mem_append_left _ hx⟩

/-- Why the lists are erased. -/
inductive Erase where
  | switchOff
  | uiccRemoved
  | periodic (hours : Nat)
  deriving DecidableEq, Repr

/-- The period of the periodic erasure lies between 12 and 24 hours. -/
def Erase.valid : Erase → Bool
  | .periodic h => 12 ≤ h && h ≤ 24
  | _ => true

/-- Erase both lists on switch off, UICC removal and periodically. -/
@[req "REQ-24301-5.3.2-002"]
def erase (l : ForbiddenLists) (e : Erase) : ForbiddenLists :=
  if e.valid then ⟨[], []⟩ else l

/-- Tracking areas of the lists that the network sends in a later procedure leave both lists,
except when the only PDN connection of the UE is for emergency bearer services. -/
@[req "REQ-24301-5.3.2-003"]
def removeReceived (l : ForbiddenLists) (onlyEmergencyPdn : Bool) (received : List Tai) :
    ForbiddenLists :=
  if onlyEmergencyPdn then l
  else { roaming := l.roaming.filter (· ∉ received)
         regional := l.regional.filter (· ∉ received) }

/-- The EMM causes that add the current area to a list. -/
def areaCause (c : Nat) : Bool := c = 12 || c = 13 || c = 15

/-- The list the cause feeds: cause 12 the regional one, causes 13 and 15 the roaming one. -/
def onCause (l : ForbiddenLists) (cause : Nat) (t : Tai) : ForbiddenLists :=
  if cause = 12 then { l with regional := insert l.regional t }
  else if cause = 13 || cause = 15 then { l with roaming := insert l.roaming t }
  else l

/-- In S1 mode, TAIs received in a forbidden tracking areas IE are added to the matching list for
the serving or equivalent PLMNs, and the others are ignored. -/
@[req "REQ-24301-5.3.2-005"]
def onReceivedTais (s1Mode : Bool) (l : ForbiddenLists) (plmns : List Nat)
    (roaming regional : List Tai) : ForbiddenLists :=
  if s1Mode then
    { roaming := (roaming.filter fun t => t.plmn ∈ plmns).foldl insert l.roaming
      regional := (regional.filter fun t => t.plmn ∈ plmns).foldl insert l.regional }
  else l

/-- What a received message says about forbidden tracking areas: a reject or a network detach
with its cause, or an accept carrying forbidden TAIs. -/
inductive ForbiddenInfo where
  | rejectCause (cause : Nat) (tai : Tai)
  | acceptTais (plmns : List Nat) (roaming regional : List Tai)
  deriving DecidableEq, Repr

/-- The UE keeps the two lists of forbidden tracking areas. In S1 mode it updates the suitable one
on a reject with cause #12, #13 or #15 and on an accept that carries forbidden TAIs. -/
@[req "REQ-24301-5.3.2-001", req "REQ-24301-5.3.2-004"]
def onMessage (s1Mode : Bool) (l : ForbiddenLists) : ForbiddenInfo → ForbiddenLists
  | .rejectCause c t => if s1Mode then onCause l c t else l
  | .acceptTais plmns roaming regional =>
      onReceivedTais s1Mode l plmns roaming regional

/-- A list never exceeds its capacity once it is within it. -/
theorem insert_length_le (l : List Tai) (t : Tai) (h : l.length ≤ capacity) :
    (insert l t).length ≤ capacity := by
  unfold insert
  split
  · exact h
  · split
    · simp; omega
    · simp [capacity] at *; omega

/-! ## Forbidden PLMNs for attach in S101 mode -/

/-- The causes that add the PLMN to the S101 list. -/
def s101Cause (c : Nat) : Bool := c ∈ [11, 12, 13, 14, 15, 35]

/-- A UE that supports S101 mode stores the list, empty until a PLMN is added. -/
@[req "REQ-24301-5.3.3-001"]
def s101List (supportsS101 : Bool) (stored : Option (List Nat)) : Option (List Nat) :=
  if supportsS101 then some (stored.getD []) else none

/-- In S101 mode, an ATTACH REJECT with one of the listed causes adds the PLMN of the handover
indication. The list holds at least one entry and drops its oldest one when full. -/
@[req "REQ-24301-5.3.3-003", req "REQ-24301-5.3.3-004", req "REQ-24301-5.3.3-005"]
def s101Add (inS101Mode : Bool) (size : Nat) (l : List Nat) (attachRejectCause plmn : Nat) :
    List Nat :=
  let n := max size 1
  if !inS101Mode || !s101Cause attachRejectCause || plmn ∈ l then l
  else if l.length < n then l ++ [plmn] else l.drop 1 ++ [plmn]

/-- The S101 list is erased at switch off and on USIM removal. -/
@[req "REQ-24301-5.3.3-002"]
def s101Erase (l : List Nat) (switchOff usimRemoved : Bool) : List Nat :=
  if switchOff || usimRemoved then [] else l

/-! ## Equivalent PLMNs -/

/-- What ends the life of, or rewrites, the stored equivalent PLMN list. -/
inductive PlmnEvent where
  | procedureEnd (received : List Nat)
  | switchOff
  | usimRemoved
  | deregisteredEmergencyOrRlos
  deriving DecidableEq, Repr

/-- The list is replaced at the end of each attach or TAU, kept at switch off, and deleted with
the USIM or on deregistration of an emergency or RLOS attach. -/
@[req "REQ-24301-5.3.4-001", req "REQ-24301-5.3.4-003", req "REQ-24301-5.3.4-004",
  req "REQ-24301-5.3.4-005"]
def onPlmnEvent (l : List Nat) : PlmnEvent → List Nat
  | .procedureEnd r => r
  | .switchOff => l
  | .usimRemoved | .deregisteredEmergencyOrRlos => []

/-- Equivalent PLMNs count as the same network for selection. -/
@[req "REQ-24301-5.3.4-002"]
def sameForSelection (equivalent : List Nat) (a b : Nat) : Bool :=
  a = b || (a ∈ equivalent && b ∈ equivalent)

/-! ## Deleted GUTI -/

/-- The stored registration items affected by the deletion of the GUTI. -/
structure Stored where
  notUpdated : Bool
  tai : Bool
  taiList : Bool
  ksi : Bool
  guti : Bool
  deregistered : Bool
  deriving DecidableEq, Repr

/-- In EMM-REGISTERED with the last registration in S1 mode: EU2, delete the items, deregister. -/
@[req "REQ-24301-5.3.8-001", req "REQ-24301-5.3.8-002", req "REQ-24301-5.3.8-003"]
def onGutiDeleted (registered lastS1 : Bool) (s : Stored) : Stored :=
  if registered && lastS1 then
    { notUpdated := true, tai := false, taiList := false, ksi := false, guti := false,
      deregistered := true }
  else s

/-! ## Access control -/

/-- The access control mechanisms the UE evaluates. -/
inductive Barring where
  | accessClass
  | csfbAndEab
  | acdc
  | accessBarring
  | disasterRoaming
  deriving DecidableEq, Repr

/-- The mechanisms evaluated from the broadcast information. -/
@[req "REQ-24301-5.3.10-002", req "REQ-24301-5.3.10-003", req "REQ-24301-5.3.10-006"]
def evaluated (mint : Bool) : List Barring :=
  [.accessClass, .csfbAndEab, .accessBarring] ++ (if mint then [.disasterRoaming] else [])

/-- With the two optional capabilities. -/
@[req "REQ-24301-5.3.10-001", req "REQ-24301-5.3.10-004", req "REQ-24301-5.3.10-005"]
def evaluatedWith (acdc mint : Bool) : List Barring :=
  evaluated mint ++ (if acdc then [.acdc] else [])

/-! ## Restricted local operator services -/

/-- Conditions for requesting access to RLOS: limited service state, support in the PLMN, not
NB-S1. Authentication is not a condition: authenticated UEs may request access too. -/
@[req "REQ-24301-5.3.18-001", req "REQ-24301-5.3.18-004", req "REQ-24301-5.3.18-005"]
def mayRequestRlos (_authenticated limited broadcastSupport nbS1 : Bool) : Bool :=
  limited && broadcastSupport && !nbS1

/-- A UE supporting RLOS selects the PLMN per TS 23.122, and detaches locally before an
emergency attach when attached for RLOS. -/
inductive RlosStep where
  | selectPerTs23122
  | localDetach
  | emergencyAttach
  deriving DecidableEq, Repr

/-- The steps of an emergency call from a UE supporting RLOS. -/
@[req "REQ-24301-5.3.18-006"]
def emergencyFromRlos (attachedForRlos : Bool) : List RlosStep :=
  if attachedForRlos then [.localDetach, .emergencyAttach]
  else [.selectPerTs23122, .emergencyAttach]

end FiveGLean.TS24301.Areas
