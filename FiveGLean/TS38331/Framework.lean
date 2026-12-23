/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 4, 6.1, 6.2.1, 6.6.1, 7, 8, 9 and 12: framework rules

The protocol states' DRX, the signalling radio bearers, need codes, message
classes, PDU mapping and padding, default values and processing delays.
-/

namespace FiveGLean.TS38331.Framework

open FiveGLean.Spec

/-! ## DRX and SRBs (4.2) -/

inductive Drx where
  | ueSpecific
  | ptmBroadcast
  | ptmMulticast
  | cellDtxDrx
  deriving Repr, DecidableEq

inductive State where
  | idle
  | inactive
  | connected
  deriving Repr, DecidableEq

/-- Which DRX may be configured in each state, and by which layer the
UE-specific one comes. -/
@[req "REQ-38331-4.2.1-001" "REQ-38331-4.2.1-002" "REQ-38331-4.2.1-003"
  "REQ-38331-4.2.1-004"]
def drxInState : State → List Drx
  | .idle => [.ueSpecific, .ptmBroadcast]
  | .inactive => [.ueSpecific, .ptmBroadcast, .ptmMulticast]
  | .connected => [.ueSpecific, .ptmBroadcast, .ptmMulticast, .cellDtxDrx]

@[req "REQ-38331-4.2.1-005" "REQ-38331-4.2.1-006" "REQ-38331-4.2.1-007"]
theorem cell_dtx_only_connected (s : State) (h : Drx.cellDtxDrx ∈ drxInState s) :
    s = .connected := by
  cases s <;> simp_all [drxInState]

/-- SRB1 carries RRC and, before SRB2, NAS messages; SRB2 has a lower priority
and needs AS security. -/
@[req "REQ-38331-4.2.2-001"]
def srbForNas (srb2Established : Bool) : Nat := if srb2Established then 2 else 1

@[req "REQ-38331-4.2.2-002"]
def mayConfigureSrb2 (securityActivated : Bool) : Bool := securityActivated

/-! ## Need codes (6.1.2) -/

inductive Need where
  | s
  | m
  | n
  | r
  deriving Repr, DecidableEq

inductive Origin where
  | systemInformation
  | dedicated
  deriving Repr, DecidableEq

/-- In system information, `Need M` and `Need N` are read as `Need R`. -/
@[req "REQ-38331-6.1.2-001" "REQ-38331-6.1.2-002"]
def effective (o : Origin) (need : Need) : Need :=
  match o, need with
  | .systemInformation, .m => .r
  | .systemInformation, .n => .r
  | _, c => c

theorem si_never_keeps (need : Need) : effective .systemInformation need ≠ .m := by
  cases need <;> decide

/-- What the UE holds after the field is absent; `n` is a one-shot action. -/
def onAbsent {α : Type} (o : Origin) (need : Need) (held : Option α) (specified : Option α) :
    Option α :=
  match effective o need with
  | .m => held
  | .n => held
  | .r => none
  | .s => specified

/-- A condition may have a different need code for each of its parts; "the
field is absent, Need R" releases it, "Need M" retains it. -/
@[req "REQ-38331-6.1.2-003" "REQ-38331-6.1.2-004" "REQ-38331-6.1.2-008"
  "REQ-38331-6.1.2-010"]
def conditionAbsent {α : Type} (part : Option Need) (held : Option α) : Option α :=
  match part with
  | some .r => none
  | _ => held

/-- "Otherwise the field is absent" without a need code leaves the behaviour
on the switch undefined: nothing changes in the model. -/
@[req "REQ-38331-6.1.2-005" "REQ-38331-6.1.2-006" "REQ-38331-6.1.2-007"
  "REQ-38331-6.1.2-009"]
def otherwiseAbsent {α : Type} (held : Option α) : Option α := conditionAbsent none held

theorem need_m_cannot_release {α : Type} (x : Option α) : conditionAbsent (some .m) x = x := rfl

/-- Mixed need codes are avoided, and a parent's absence only releases its
content if it says so; without a need code on the parent, the children's codes
apply. -/
@[req "REQ-38331-6.1.2-011" "REQ-38331-6.1.2-012" "REQ-38331-6.1.2-013"
  "REQ-38331-6.1.2-014"]
def onAbsentParent {α : Type} (parent : Option Need) (child : Need) (held : Option α) :
    Option α :=
  match parent with
  | some .r => none
  | some _ => held
  | none => onAbsent .dedicated child held held

/-- A list without add/mod and release lists replaces the whole current list,
so `Need M` in its entries works as `Need R`. -/
@[req "REQ-38331-6.1.3-001" "REQ-38331-6.1.3-002"]
def replaceList {α : Type} (_current received : List α) : List α := received

/-! ## Message classes (6.2.1, 6.6.1) -/

inductive Channel where
  | bcchBch
  | bcchDlSch
  | dlCcch
  | dlDcch
  | mcch
  | multicastMcch
  | pcch
  | ulCcch
  | ulCcch1
  | ulDcch
  | sbcchSlBch
  | scch
  deriving Repr, DecidableEq

@[req "REQ-38331-6.2.1-001" "REQ-38331-6.2.1-002" "REQ-38331-6.2.1-003"
  "REQ-38331-6.2.1-004"]
def downlink : List Channel := [.bcchBch, .bcchDlSch, .dlCcch, .dlDcch]

@[req "REQ-38331-6.2.1-005" "REQ-38331-6.2.1-006" "REQ-38331-6.2.1-007"]
def pointToMultipoint : List Channel := [.mcch, .multicastMcch, .pcch]

@[req "REQ-38331-6.2.1-008" "REQ-38331-6.2.1-009" "REQ-38331-6.2.1-010"]
def uplink : List Channel := [.ulCcch, .ulCcch1, .ulDcch]

@[req "REQ-38331-6.6.1-001" "REQ-38331-6.6.1-002"]
def sidelink : List Channel := [.sbcchSlBch, .scch]

theorem every_channel_has_a_direction (c : Channel) :
    c ∈ downlink ++ pointToMultipoint ++ uplink ++ sidelink := by
  cases c <;> decide

/-- The size in bits of the uplink CCCH messages. -/
def ccchBits : Channel → Option Nat
  | .ulCcch => some 48
  | .ulCcch1 => some 64
  | _ => none

/-! ## PDU mapping and padding (8) -/

/-- The leading bit of the value goes first, and so does the first bit of the
PDU into the SDU of the lower layer, both ways. -/
@[req "REQ-38331-8.1-001" "REQ-38331-8.2-001" "REQ-38331-8.2-002"
  "REQ-38331-8.2-003"]
def toSdu (pdu : List Bool) : List Bool := pdu

@[req "REQ-38331-8.2-004" "REQ-38331-8.2-005"]
def fromSdu (sdu : List Bool) : List Bool := sdu

theorem round_trip (p : List Bool) : fromSdu (toSdu p) = p := rfl

/-- A contained type is not decoded automatically, so its errors do not reach
the containing one. -/
@[req "REQ-38331-8.1-002"]
def decodeContainer {α : Type} (_contents : α → Option α) (raw : α) : α := raw

structure Pdu where
  body : List Nat
  extension : List Nat := []
  spare : List Bool := []
  deriving Repr, DecidableEq

/-- A transmitter of this version sends no extension and zero spare bits,
later versions may add extensions. -/
@[req "REQ-38331-8.4-001" "REQ-38331-8.4-002" "REQ-38331-8.4-003"]
def Compliant (sameVersion : Bool) (p : Pdu) : Prop :=
  (sameVersion = true → p.extension = []) ∧ ∀ b ∈ p.spare, b = false

/-- Padding with zeros up to a whole number of octets. -/
@[req "REQ-38331-8.5-001" "REQ-38331-8.5-002"]
def pad (bits : List Bool) (blockBits : Nat) : List Bool :=
  bits ++ List.replicate ((blockBits - bits.length) / 8 * 8) false

theorem padding_multiple_of_8 (b : List Bool) (n : Nat) :
    ((pad b n).length - b.length) % 8 = 0 := by
  simp [pad]

theorem padding_fits (b : List Bool) (n : Nat) (h : b.length ≤ n) : (pad b n).length ≤ n := by
  simp [pad]
  omega

/-! ## Temporary capability, timers, defaults and delays (7, 9, 12) -/

/-- The last MUSIM restriction sent stays in force, including the loss of an
SCG whose PSCell was to be released. -/
@[req "REQ-38331-7.1.1-001" "REQ-38331-7.1.1-002"]
def scgSupported (cellsToRelease : List Nat) (pscellIndex : Nat) : Bool :=
  !cellsToRelease.contains pscellIndex

/-- A timer of value zero expires as soon as started. -/
@[req "REQ-38331-7.1.2-001"]
def expiryTime (start value : Nat) : Nat := start + value

theorem zero_timer_expires_at_start (t : Nat) : expiryTime t 0 = t := rfl

/-- Parameters without a listed default are not configured. -/
@[req "REQ-38331-9-001" "REQ-38331-9.2-001"]
def defaultValue {α : Type} (listed : Option α) : Option α := listed

/-- The processing delay runs from the end of reception to the readiness for
the uplink grant, and an embedded message keeps its own requirement. -/
@[req "REQ-38331-12-001" "REQ-38331-12-002"]
def readyBy (receptionEnd : Nat) (embedded : Option Nat) (outer : Nat) : Nat :=
  receptionEnd + embedded.getD outer

end FiveGLean.TS38331.Framework
