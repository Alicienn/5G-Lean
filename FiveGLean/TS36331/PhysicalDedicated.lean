/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10.6: dedicated physical channel reconfiguration

Default antenna and CQI configurations on a change of field version, release of
`ri-ConfigIndex`, the MAC partial reset triggers and the NB-IoT carrier choice.
-/

namespace FiveGLean.TS36331.PhysicalDedicated

/-- A Release 10 field received after its Release 8 form restores the default of
the old form. -/
@[req "REQ-36331-5.3.10.6-002" "REQ-36331-5.3.10.6-003"]
def usesDefault (receivedR10 previousWasR8 : Bool) : Bool := receivedR10 && previousWasR8

/-- The transmission mode facts that matter for the rank indication. -/
structure Antenna where
  mode : Nat
  pmiRiReport : Bool
  /-- `antennaPortsCount` is `an1`. -/
  onePort : Bool
  deriving Repr, DecidableEq

/-- `ri-ConfigIndex` is released when no rank is reported. -/
@[req "REQ-36331-5.3.10.6-012" "REQ-36331-5.3.10.6-013"]
def releasesRiIndex (explicit : Option Antenna) (defaultValue : Bool) : Bool :=
  match explicit with
  | some a =>
    [1, 2, 5, 6, 7].contains a.mode || (a.mode == 8 && !a.pmiRiReport) ||
      (a.mode == 9 && (!a.pmiRiReport || a.onePort))
  | none => defaultValue

/-- Transmission modes with rank reporting keep it. -/
theorem tm3_keeps (p o d : Bool) : releasesRiIndex (some ⟨3, p, o⟩) d = false := rfl

/-- A `setup` or `release` of an optional mode. -/
inductive Change
  | setup
  | release
  deriving Repr, DecidableEq

/-- A change of the mode asks the MAC entity for a partial reset. -/
@[req "REQ-36331-5.3.10.6-014"]
def partialReset (configured : Bool) : Option Change → Bool
  | some .setup => !configured
  | some .release => configured
  | none => false

/-- `ce-Mode` changes reset only outside handover. -/
@[req "REQ-36331-5.3.10.6-015"]
def ceReset (handover configured : Bool) (c : Option Change) : Bool :=
  !handover && partialReset configured c

theorem no_reset_in_handover (b : Bool) (c : Option Change) : ceReset true b c = false := rfl

/-- The NB-IoT carrier in use. -/
inductive Carrier
  | dedicated (id : Nat)
  | systemInformation
  deriving Repr, DecidableEq

/-- A carrier received now, else the one received before, else the broadcast one
used in random access. -/
@[req "REQ-36331-5.3.10.6-005" "REQ-36331-5.3.10.6-006" "REQ-36331-5.3.10.6-008"]
def carrier (received previous : Option Nat) : Carrier :=
  match received <|> previous with
  | some c => .dedicated c
  | none => .systemInformation

/-- A received `carrierConfigDedicated` without `sr-SPS-BSR-Config` in the
scheduling request configuration clears pending BSR grants. -/
@[req "REQ-36331-5.3.10.6-007"]
def clearsBsrGrants (carrierReceived srSpsBsr : Bool) : Bool := carrierReceived && !srSpsBsr

end FiveGLean.TS36331.PhysicalDedicated
