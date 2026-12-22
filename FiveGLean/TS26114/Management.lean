/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clause 15: management of network preferences

The rules of the MTSI network preference management object (OMA-DM).
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- The management object identifier. -/
@[req "REQ-26114-15.1-006"]
def mtsinpMoi : String := "urn:oma:mo:ext-3gpp-mtsinp:1.0"

/-- The MO is optional for the terminal; when used, SDP and QoS negotiations start from its
parameters. -/
@[req "REQ-26114-15.1-001" "REQ-26114-15.1-002" "REQ-26114-15.1-003"
  "REQ-26114-15.1-004"]
def negotiationStart {α : Type} (mo : Option α) (deflt : α) : α := mo.getD deflt

/-- The groups of parameters the MO carries. -/
@[req "REQ-26114-15.1-005" "REQ-26114-15.2-001" "REQ-26114-15.2-002"
  "REQ-26114-15.2-006"]
inductive MoGroup where
  | speech | video | text | ext
  deriving DecidableEq, Repr

/-- A list entry: generic, usable for any codec, or codec specific, possibly with the desired
modes. -/
structure CodecEntry where
  codec : Option String
  modes : List Nat := []
  deriving DecidableEq, Repr

/-- The entries that apply to a codec. -/
@[req "REQ-26114-15.2-003" "REQ-26114-15.2-004"]
def entriesFor (codec : String) (l : List CodecEntry) : List CodecEntry :=
  l.filter fun e => e.codec.all (· == codec)

/-- The preferred QoS parameters are those of TS 24.008, used in client initiated bearer
requests; other implementation specific objects may be referenced. -/
@[req "REQ-26114-15.2-005" "REQ-26114-15.2-009" "REQ-26114-15.2-012"
  "REQ-26114-15.2-010"]
def qosParameterSpec : String := "TS 24.008"

@[req "REQ-26114-15.2-013"]
def referencesImplementationMo (vendor : Option String) : Bool := vendor.isSome

/-- An image size of the MO stays within the maximum of the offered codec level. -/
@[req "REQ-26114-15.2-007" "REQ-26114-15.2-008" "REQ-26114-15.3-005"
  "REQ-26114-15.3-008"]
def imageSizeValid (width height maxWidth maxHeight : Nat) : Bool :=
  decide (width ≤ maxWidth) && decide (height ≤ maxHeight)

/-- The largest picture of H.264 Constrained Baseline level 1.3 in the tables of annex A. -/
@[req "REQ-26114-15.3-005"]
def baselineMaxImage : Nat × Nat := (352, 288)

/-- The text buffering period of clause 9.4, in ms. -/
@[req "REQ-26114-15.2-011"]
def textBufferingValid (period max : Nat) : Bool := decide (period ≤ max)

/-- Parameter sets apply to both payload types unless two sets are defined, one per type;
vendor extensions such as `max-red` go under the `Ext` node. -/
@[req "REQ-26114-15.3-001" "REQ-26114-15.3-002"]
def setFor {α : Type} (common : α) (perType : Option α) : α := perType.getD common

/-- `b=AS` uses the `AS` node when `AS`, `Source` and `PayloadSize` are all defined. -/
@[req "REQ-26114-15.3-003" "REQ-26114-15.3-006"]
def bandwidthAs (as computed : Option Nat) : Option Nat := as.or computed

/-- A lower priority value may be preferred by service policy when building the offer. -/
@[req "REQ-26114-15.3-004" "REQ-26114-15.3-007"]
def preferredSet (policyPrefersLow : Bool) (a b : Nat) : Nat :=
  if policyPrefersLow then max a b else min a b

end FiveGLean.TS26114
