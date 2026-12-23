/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Common part of the EMM UE and MME machines (TS 24.301 clauses 5 and 6)

Abstract NAS messages and the set of EPS bearer contexts shared by the two sides.

Abstractions (see `docs/ts24301/AUDIT.md`): NAS security protection, identities and the contents
of the messages are not modelled, except the fields that drive the procedures. The ESM messages
travel as separate messages.
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Spec

/-! ## Messages -/

/-- Result of the check of an authentication challenge in the UE. -/
inductive AuthOutcome where
  | valid
  | macFailure
  | synchFailure
  deriving DecidableEq, Repr

/-- Detach types of a network initiated DETACH REQUEST. -/
inductive NetDetach where
  | reattachRequired
  | reattachNotRequired (cause : Option Nat)
  | imsiDetach
  deriving DecidableEq, Repr

/-- The detach leaves the EPS attach in place: "IMSI detach", or "re-attach not required" with
EMM cause #2 "IMSI unknown in HSS". -/
def NetDetach.keepsEps : NetDetach → Bool
  | .imsiDetach => true
  | .reattachNotRequired (some 2) => true
  | _ => false

/-- Network to UE messages. -/
inductive Dl where
  | authRequest (outcome : AuthOutcome)
  | authReject
  | securityModeCommand
  | attachAccept (ebi : Nat)
  | attachReject (cause : Nat)
  | tauAccept
  | tauReject (cause : Nat)
  | serviceAccept
  | serviceReject (cause : Nat)
  | detachRequest (kind : NetDetach)
  | detachAccept
  | activateDefault (ebi : Nat)
  | activateDedicated (ebi linked : Nat)
  | deactivate (ebi : Nat)
  deriving DecidableEq, Repr

/-- UE to network messages. -/
inductive Ul where
  /-- `info` stands for the information elements of the request. -/
  | attachRequest (info : Nat)
  | attachComplete (ebi : Nat)
  | tauRequest (info : Nat)
  | tauComplete
  | serviceRequest
  | detachRequest (switchOff : Bool)
  | detachAccept
  | authResponse
  | authFailure (cause : Nat)
  | securityModeComplete
  | activateAccept (ebi : Nat)
  | activateReject (ebi : Nat) (cause : Nat)
  | deactivateAccept (ebi : Nat)
  deriving DecidableEq, Repr

/-- EMM causes that end the registration (no automatic retry in this model). -/
def permanentCause (cause : Nat) : Bool := [3, 6, 7, 8, 11, 12, 13, 14, 15, 35].contains cause

/-- EMM causes after which the UE considers the USIM invalid for EPS services. -/
def usimInvalidCause (cause : Nat) : Bool := [3, 6, 7, 8].contains cause

/-- EMM causes for which the attempt counter is set to 5 at once. -/
def protocolCause (cause : Nat) : Bool := [95, 96, 97, 99, 111].contains cause

/-! ## EPS bearer contexts -/

/-- An active EPS bearer context. `linked` is `none` for the default bearer of a PDN connection
and the default bearer's identity for a dedicated one. -/
structure Bearer where
  ebi : Nat
  linked : Option Nat
  deriving DecidableEq, Repr

namespace Bearer

/-- Delete the context `ebi`; deleting a default bearer also deletes all the bearers of its PDN
connection. -/
@[req "REQ-24301-6.4.4.3-001" "REQ-24301-6.4.4.3-003" "REQ-24301-6.4.4.6-002"
  "REQ-24301-6.4.4.6-009"]
def remove (bs : List Bearer) (ebi : Nat) : List Bearer :=
  bs.filter fun b => b.ebi != ebi && b.linked != some ebi

/-- A default bearer context replaces any context with the same identity (and, if that was a
default one, the bearers of its PDN connection). -/
@[req "REQ-24301-6.4.1.5-001" "REQ-24301-6.4.1.5-002"]
def addDefault (bs : List Bearer) (ebi : Nat) : List Bearer := ⟨ebi, none⟩ :: remove bs ebi

/-- Is there an active default bearer `l`? -/
def hasDefault (bs : List Bearer) (l : Nat) : Bool := bs.any fun b => b.ebi == l && b.linked == none

/-- A dedicated bearer context needs the default bearer it is linked to; it replaces any context
with the same identity. -/
@[req "REQ-24301-6.4.2.5-001" "REQ-24301-6.4.2.5-002" "REQ-24301-6.4.2.5-003"]
def addDedicated (bs : List Bearer) (ebi l : Nat) : Option (List Bearer) :=
  if l != ebi && hasDefault bs l then some (⟨ebi, some l⟩ :: remove bs ebi) else none

/-- The bearer set is well formed: every dedicated bearer is linked to an active default bearer
(no bearer without a PDN connection), and the identities are distinct. -/
structure WF (bs : List Bearer) : Prop where
  linked : ∀ b ∈ bs, ∀ l, b.linked = some l → ∃ d ∈ bs, d.ebi = l ∧ d.linked = none
  nodup : (bs.map Bearer.ebi).Nodup

theorem wf_nil : WF [] := ⟨by simp, by simp⟩

theorem mem_remove {bs : List Bearer} {ebi : Nat} {b : Bearer} :
    b ∈ remove bs ebi ↔ b ∈ bs ∧ b.ebi ≠ ebi ∧ b.linked ≠ some ebi := by
  simp [remove]

theorem wf_remove {bs : List Bearer} (h : WF bs) (ebi : Nat) : WF (remove bs ebi) := by
  refine ⟨?_, ?_⟩
  · intro b hb l hl
    obtain ⟨hm, _, hlink⟩ := mem_remove.mp hb
    obtain ⟨d, hd, he, hn⟩ := h.linked b hm l hl
    refine ⟨d, mem_remove.mpr ⟨hd, ?_, by simp [hn]⟩, he, hn⟩
    intro hde
    apply hlink
    rw [hl, ← he, hde]
  · exact h.nodup.sublist (List.filter_sublist.map _)

theorem wf_cons {bs : List Bearer} (h : WF bs) (b : Bearer) (hfresh : ∀ d ∈ bs, d.ebi ≠ b.ebi)
    (hl : ∀ l, b.linked = some l → ∃ d ∈ bs, d.ebi = l ∧ d.linked = none) : WF (b :: bs) := by
  refine ⟨?_, ?_⟩
  · intro x hx l hxl
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨d, hd, he⟩ := hl l hxl
      exact ⟨d, List.mem_cons_of_mem _ hd, he⟩
    · obtain ⟨d, hd, he⟩ := h.linked x hx l hxl
      exact ⟨d, List.mem_cons_of_mem _ hd, he⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, h.nodup⟩
    intro hmem
    obtain ⟨d, hd, he⟩ := List.mem_map.mp hmem
    exact hfresh d hd he

theorem wf_addDefault {bs : List Bearer} (h : WF bs) (ebi : Nat) : WF (addDefault bs ebi) :=
  wf_cons (wf_remove h ebi) ⟨ebi, none⟩ (fun _ hd => (mem_remove.mp hd).2.1) (by simp)

theorem wf_addDedicated {bs bs' : List Bearer} (h : WF bs) {ebi l : Nat}
    (ha : addDedicated bs ebi l = some bs') : WF bs' := by
  unfold addDedicated at ha
  split at ha
  · next hc =>
    obtain ⟨hne, hdef⟩ := Bool.and_eq_true_iff.mp hc
    cases ha
    refine wf_cons (wf_remove h ebi) ⟨ebi, some l⟩ (fun _ hd => (mem_remove.mp hd).2.1) ?_
    intro l' hl'
    cases hl'
    obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hdef
    obtain ⟨hde, hdn⟩ := Bool.and_eq_true_iff.mp hdp
    rw [beq_iff_eq] at hde hdn
    refine ⟨d, mem_remove.mpr ⟨hd, ?_, by simp [hdn]⟩, hde, hdn⟩
    rw [hde]
    exact fun e => by simp [e] at hne
  · cases ha

/-- The contexts after adding a dedicated bearer are the new one and old ones. -/
theorem mem_addDedicated {bs bs' : List Bearer} {ebi l : Nat} (ha : addDedicated bs ebi l = some bs')
    {b : Bearer} (hb : b ∈ bs') : b = ⟨ebi, some l⟩ ∨ b ∈ bs := by
  unfold addDedicated at ha
  split at ha
  · cases ha
    rcases List.mem_cons.mp hb with h | h
    · exact .inl h
    · exact .inr (mem_remove.mp h).1
  · cases ha

theorem mem_addDefault {bs : List Bearer} {ebi : Nat} {b : Bearer} (hb : b ∈ addDefault bs ebi) :
    b = ⟨ebi, none⟩ ∨ b ∈ bs := by
  rcases List.mem_cons.mp hb with h | h
  · exact .inl h
  · exact .inr (mem_remove.mp h).1

end Bearer

end FiveGLean.TS24301.Machine
