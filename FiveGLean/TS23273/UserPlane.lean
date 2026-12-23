/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clause 6.18: the user plane connection between UE and LMF (LCS-UPP)

Establishment, triggered by the LMF or by the UE, modification and change of LMF, and
termination.

The main invariant is `Invariant`: at most one LCS-UPP connection per LMF, and only one
connection in total for a UE that does not support several. Every operation preserves it
(`connect_preserves`, `disconnect_preserves`, `relocate_preserves`).
-/

namespace FiveGLean.TS23273.UserPlane

open FiveGLean.Spec

/-- The LCS-UPP context of a UE: whether it supports several connections and the LMFs it has
a connection with. -/
structure UeContext where
  multiple : Bool
  lmfs : List String := []
  deriving DecidableEq, Repr

/-- At most one connection per LMF, and at most one connection for a UE without support of
several. -/
@[req "REQ-23273-6.18.0-004"]
def Invariant (c : UeContext) : Prop := c.lmfs.Nodup ∧ (c.multiple = false → c.lmfs.length ≤ 1)

/-- Why the AMF rejects a user plane request. -/
inductive Reject where
  | notSubscribed
  | otherLmfAndNoMultiple
  deriving DecidableEq, Repr

/-- A new connection with an LMF: an existing one is reused; a UE without multiple support
cannot have a second one; an unauthorised UE is rejected. -/
@[req "REQ-23273-6.18.0-001" "REQ-23273-6.18.2-001" "REQ-23273-6.18.2-002"]
def connect (authorised : Bool) (c : UeContext) (lmf : String) : Except Reject UeContext :=
  if !authorised then .error .notSubscribed
  else if c.lmfs.contains lmf then .ok c
  else if !c.multiple && !c.lmfs.isEmpty then .error .otherLmfAndNoMultiple
  else .ok { c with lmfs := lmf :: c.lmfs }

/-- Establishing a connection preserves the invariant. -/
theorem connect_preserves (a : Bool) (c d : UeContext) (l : String) (hi : Invariant c)
    (h : connect a c l = .ok d) : Invariant d := by
  unfold connect at h
  split at h
  · simp at h
  · split at h
    · cases h; exact hi
    · rename_i hnew
      split at h
      · simp at h
      · rename_i hok
        cases h
        refine ⟨List.nodup_cons.mpr ⟨by simpa using hnew, hi.1⟩, fun hm => ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hok
        have he := hok hm
        have : c.lmfs = [] := by
          cases hl : c.lmfs with
          | nil => rfl
          | cons x xs => rw [hl] at he; simp at he
        simp [this]

/-- A rejected request changes nothing and says why. -/
@[req "REQ-23273-6.18.2-002"]
theorem single_rejects_second (c : UeContext) (l m : String) (hc : c.multiple = false)
    (hm : c.lmfs = [m]) (hne : l ≠ m) : connect true c l = .error .otherLmfAndNoMultiple := by
  simp [connect, hc, hm, hne]

/-- A connection is terminated, by the LMF or because the AMF releases the context. -/
@[req "REQ-23273-6.18.0-003" "REQ-23273-6.18.3-002"]
def disconnect (c : UeContext) (lmf : String) : UeContext :=
  { c with lmfs := c.lmfs.filter (· != lmf) }

/-- Terminating preserves the invariant. -/
theorem disconnect_preserves (c : UeContext) (l : String) (hi : Invariant c) :
    Invariant (disconnect c l) := by
  refine ⟨hi.1.filter _, fun hm => ?_⟩
  exact Nat.le_trans (List.length_filter_le _ _) (hi.2 hm)

/-- The connection is maintained and reused by UE and LMF. -/
@[req "REQ-23273-6.18.0-002"]
def reusable (c : UeContext) (lmf : String) : Bool := c.lmfs.contains lmf

/-- A change of LMF, for instance on mobility: the source connection is released and the
target one established (a UE without multiple support stops using the old one first). -/
@[req "REQ-23273-6.18.3-001" "REQ-23273-6.18.3-004" "REQ-23273-6.18.3-005"]
def relocate (c : UeContext) (source target : String) : Except Reject UeContext :=
  connect true (disconnect c source) target

/-- Changing the LMF preserves the invariant. -/
theorem relocate_preserves (c d : UeContext) (s t : String) (hi : Invariant c)
    (h : relocate c s t = .ok d) : Invariant d :=
  connect_preserves true _ _ _ (disconnect_preserves c s hi) h

/-- A UE with one connection can always change to another LMF. -/
theorem relocate_single (c : UeContext) (s t : String) (hm : c.lmfs = [s]) :
    ∃ d, relocate c s t = .ok d ∧ t ∈ d.lmfs := by
  unfold relocate connect disconnect
  simp [hm]

/-! ## Triggering and control plane load (6.18.1) -/

/-- The LMF may start the establishment after a location request, when it has no connection
with the UE, and may look at the load of the AMF, from the NRF, to use the user plane. -/
@[req "REQ-23273-6.18.1-001" "REQ-23273-6.18.1-003" "REQ-23273-6.18.1-004"
  "REQ-23273-6.18.1-005"]
def lmfUsesUserPlane (ueSupports connected : Bool) (amfLoad threshold : Nat) : Bool :=
  ueSupports && (connected || decide (threshold ≤ amfLoad))

/-- A UE that does not support user plane positioning never uses it. -/
theorem no_up_without_support (c : Bool) (a t : Nat) : lmfUsesUserPlane false c a t = false :=
  rfl

/-- The AMF may subscribe, at the LMF, to the status of the connection of a UE that supports
it. -/
@[req "REQ-23273-6.18.1-002" "REQ-23273-6.18.1-006"]
def amfSubscribes (ueSupports alreadySubscribed wanted : Bool) : Bool :=
  ueSupports && !alreadySubscribed && wanted

/-- Supplementary services messages, event reports, periodic invokes and cancellations may
also use the established connection. -/
@[req "REQ-23273-6.18.1-007" "REQ-23273-6.18.2-004"]
def overUserPlane (connected : Bool) (message : String) : Option String :=
  if connected then some message else none

/-- Messages go over the user plane only when a connection exists. -/
theorem message_needs_connection (m : String) : overUserPlane false m = none := rfl

/-- The AMF puts the SUPI of the UE in the request that asks the LMF to set up the
connection. -/
@[req "REQ-23273-6.18.2-003"]
structure UpConfig where
  supi : String
  terminate : Bool := false
  targetLmf : Option String := none
  amfRelocated : Bool := false
  deriving DecidableEq, Repr

/-! ## Change and termination of the connection (6.18.3) -/

/-- The AMF should use the target LMF that the source LMF provides, else choose one. -/
@[req "REQ-23273-6.18.3-003"]
def targetLmf (fromSource : Option String) (chosenByAmf : String) : String :=
  fromSource.getD chosenByAmf

/-- A provided target is used. -/
@[req "REQ-23273-6.18.3-003"]
theorem source_target_used (t a : String) : targetLmf (some t) a = t := rfl

/-- The request to the source LMF carries the target LMF to move the context, or information
on an AMF relocation. -/
@[req "REQ-23273-6.18.3-006" "REQ-23273-6.18.3-007"]
def toSourceLmf (supi : String) (target : Option String) (amfMoved : Bool) : UpConfig :=
  { supi, targetLmf := target, amfRelocated := amfMoved }

/-- The source LMF should transfer the location contexts to the target LMF when there are
periodic or triggered report contexts over the user plane. -/
@[req "REQ-23273-6.18.3-008"]
def contextsToTransfer (target : Option String) (contexts : List Nat) :
    Option (String × List Nat) :=
  target.map (fun t => (t, contexts))

/-- The AMF forwards establishment messages only from the target LMF and rejects messages
from another one. -/
@[req "REQ-23273-6.18.3-009"]
def amfForwards (target sender : String) : Except String String :=
  if sender = target then .ok sender else .error "not the target LMF"

/-- Only the target LMF gets through. -/
theorem only_target_forwarded (t s r : String) (h : amfForwards t s = .ok r) : s = t := by
  unfold amfForwards at h
  split at h
  · assumption
  · simp at h

/-- The SMF should choose a UPF, central or local, that reaches the LMF, from the slice,
DNN and UE location. -/
@[req "REQ-23273-6.18.0-005"]
def choosePsa (reaches : String → Bool) (localFirst central : List String) : Option String :=
  (localFirst.find? reaches).orElse (fun _ => central.find? reaches)

/-- The chosen UPF reaches the LMF. -/
theorem psa_reaches (f : String → Bool) (l c : List String) (u : String)
    (h : choosePsa f l c = some u) : f u = true := by
  unfold choosePsa at h
  cases hl : l.find? f with
  | some x =>
    rw [hl] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    subst h
    exact List.find?_some hl
  | none =>
    rw [hl] at h
    simp only [Option.orElse_none] at h
    exact List.find?_some h

end FiveGLean.TS23273.UserPlane
