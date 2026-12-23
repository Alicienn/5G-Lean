/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.CapabilityBands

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

/-- The number of uplink segments the UE may use: 16 with `rrc-SegAllowed`,
else what `rrc-MaxCapaSegAllowed` gives. -/
@[req "REQ-38331-5.6.1.3-008" "REQ-38331-5.6.1.3-010"]
def segmentLimit (segAllowed : Bool) (maxCapaSeg : Option Nat) : Option Nat :=
  if segAllowed then some 16 else maxCapaSeg

inductive Transfer where
  | single
  /-- Through the segment transfer of clause 5.7.7. -/
  | segmented (maxSegments : Nat)
  deriving Repr, DecidableEq

/-- A message above the largest PDCP SDU is segmented when segmentation is
enabled; otherwise it is submitted as one. -/
@[req "REQ-38331-5.6.1.3-009" "REQ-38331-5.6.1.3-011" "REQ-38331-5.6.1.3-012"]
def transfer (size maxSdu : Nat) (limit : Option Nat) : Transfer :=
  if maxSdu < size then
    match limit with
    | some n => .segmented n
    | none => .single
  else .single

theorem fitting_message_sent_whole (s m : Nat) (l : Option Nat) (h : s ≤ m) :
    transfer s m l = .single := by
  unfold transfer
  rw [ite_eq_right (by omega)]

#guard transfer 10 9 (segmentLimit true (some 4)) = .segmented 16
#guard transfer 10 9 (segmentLimit false (some 4)) = .segmented 4

end FiveGLean.TS38331.Capab
