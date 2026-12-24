/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.CapabilityBands
import FiveGLean.TS38331.SmallProcedures

/-!
# TS 38.331 clause 5.6.1.3: UE capability information

The containers of `UECapabilityInformation`, filled by the procedure of clause
5.6.1.4, and its segmentation.
-/

namespace FiveGLean.TS38331.Capab

open FiveGLean.Spec FiveGLean.TS38331

inductive Rat where
  | nr
  | eutraNr
  | eutra
  | utraFdd
  deriving Repr, DecidableEq

structure Support where
  /-- (NG)EN-DC or NE-DC. -/
  mrdc : Bool := false
  eutra : Bool := false
  utraFdd : Bool := false
  deriving Repr, DecidableEq

inductive RatContainer where
  | nr (content : CapabilityBands.Container)
  | eutraNr (content : CapabilityBands.Container)
  /-- `UE-EUTRA-Capability` of TS 36.331 for the received
  `capabilityRequestFilter`. -/
  | eutra (filter : Option Nat)
  | utraFdd
  deriving Repr

/-- The `nr` and `eutra-nr` containers, with what clause 5.6.1.4 compiles; the
second only for a UE with multi-RAT dual connectivity. -/
@[req "REQ-38331-5.6.1.3-002" "REQ-38331-5.6.1.3-003" "REQ-38331-5.6.1.3-004"
  "REQ-38331-5.6.1.3-005"]
def nrContainers (asked : List Rat) (s : Support) (u : CapabilityBands.Ue)
    (e : CapabilityBands.Enquiry) : List RatContainer :=
  (if asked.contains .nr then [.nr (CapabilityBands.compileContainer .nr u e)] else [])
    ++ (if asked.contains .eutraNr && s.mrdc then
      [.eutraNr (CapabilityBands.compileContainer .eutraNr u e)] else [])

/-- The E-UTRA and UTRA-FDD containers, for a UE supporting them. -/
@[req "REQ-38331-5.6.1.3-006" "REQ-38331-5.6.1.3-007"]
def otherContainers (asked : List Rat) (s : Support) (eutraFilter : Option Nat) :
    List RatContainer :=
  (if asked.contains .eutra && s.eutra then [.eutra eutraFilter] else [])
    ++ (if asked.contains .utraFdd && s.utraFdd then [.utraFdd] else [])

def information (asked : List Rat) (s : Support) (u : CapabilityBands.Ue)
    (e : CapabilityBands.Enquiry) (eutraFilter : Option Nat) : List RatContainer :=
  nrContainers asked s u e ++ otherContainers asked s eutraFilter

theorem only_what_was_asked_for (s : Support) (u : CapabilityBands.Ue)
    (e : CapabilityBands.Enquiry) (f : Option Nat) : information [] s u e f = [] := rfl

inductive Transfer (α : Type) where
  /-- Submitted to lower layers as one message; the procedure ends. -/
  | single (message : List α)
  /-- The uplink segment transfer of clause 5.7.7; `none` when the message
  needs more segments than allowed. -/
  | segmented (segments : Option (List (SmallProc.Segment (List α))))
  deriving Repr, DecidableEq

/-- An encoded message above the largest PDCP SDU is segmented: at most 16
segments with `rrc-SegAllowed`, else at most `rrc-MaxCapaSegAllowed`. -/
@[req "REQ-38331-5.6.1.3-008" "REQ-38331-5.6.1.3-009" "REQ-38331-5.6.1.3-010"
  "REQ-38331-5.6.1.3-011"]
def transfer {α : Type} (segAllowed : Bool) (maxCapaSeg : Option Nat) (maxSdu : Nat)
    (h : 0 < maxSdu) (message : List α) : Transfer α :=
  if segAllowed && decide (maxSdu < message.length) then
    .segmented (SmallProc.transferUl maxSdu h (some 16) message)
  else if maxCapaSeg.isSome && decide (maxSdu < message.length) then
    .segmented (SmallProc.transferUl maxSdu h maxCapaSeg message)
  else .single message

/-- Without segmentation enabled, or when the message fits, it is submitted as
one. -/
@[req "REQ-38331-5.6.1.3-012"]
theorem otherwise_submitted {α : Type} (segAllowed : Bool) (maxCapaSeg : Option Nat) (maxSdu : Nat)
    (h : 0 < maxSdu) (message : List α)
    (hn : (segAllowed = false ∧ maxCapaSeg = none) ∨ message.length ≤ maxSdu) :
    transfer segAllowed maxCapaSeg maxSdu h message = .single message := by
  rcases hn with ⟨a, b⟩ | hn
  · simp [transfer, a, b]
  · simp [transfer, Nat.not_lt.mpr hn]

#guard transfer true (some 4) 2 (by decide) [1, 2] = .single [1, 2]
#guard transfer false (some 1) 1 (by decide) [1, 2] = .segmented none

end FiveGLean.TS38331.Capab
