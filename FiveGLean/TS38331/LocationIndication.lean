/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.6: location measurement indication

When upper layers ask to start or stop location related measurements or E-UTRA
subframe and slot timing detection, and the `LocationMeasurementIndication`
that tells the network. Stopping the positioning gaps is in
`FiveGLean.TS38331.PciRangeLists`.
-/

namespace FiveGLean.TS38331.LocationIndication

open FiveGLean.Spec

/-- What upper layers ask to start, with the information they give for it. -/
inductive Start where
  | eutraRstd (frequencies : List Nat)
  | nrPrs (frequencies : List Nat)
  | eutraFineTiming
  deriving Repr, DecidableEq

/-- What upper layers ask to stop. -/
inductive Stop where
  | measurements
  | fineTiming
  deriving Repr, DecidableEq

/-- What the procedure is initiated for. -/
inductive Purpose where
  | start (s : Start)
  | stop (s : Stop)
  deriving Repr, DecidableEq

/-- `measurementIndication`. -/
inductive Indication where
  | eutraRstd (frequencies : List Nat)
  | nrPrsMeasurement (frequencies : List Nat)
  | release
  | eutraFineTimingDetection
  deriving Repr, DecidableEq

/-- The contents of the message. -/
@[req "REQ-38331-5.5.6.3-002" "REQ-38331-5.5.6.3-003" "REQ-38331-5.5.6.3-005"]
def indication : Purpose → Indication
  | .start (.eutraRstd f) => .eutraRstd f
  | .start (.nrPrs f) => .nrPrsMeasurement f
  | .start .eutraFineTiming => .eutraFineTimingDetection
  | .stop _ => .release

/-- Stopping location measurements, or stopping timing detection, is indicated
with `release`. -/
@[req "REQ-38331-5.5.6.3-004" "REQ-38331-5.5.6.3-006"]
theorem stop_releases (s : Stop) : indication (.stop s) = .release := rfl

inductive Action where
  | activateGapByMacCe
  /-- Submit `LocationMeasurementIndication` to lower layers; the procedure
  ends. -/
  | send (indication : Indication)
  deriving Repr, DecidableEq

/-- The procedure: only after successful AS security activation. -/
@[req "REQ-38331-5.5.6.1-001" "REQ-38331-5.5.6.3-007"]
def initiate (securityActivated : Bool) (p : Purpose) : Option Action :=
  if securityActivated then some (.send (indication p)) else none

/-- The measurement gap situation when upper layers ask to start. -/
structure Gaps where
  /-- The UE needs measurement gaps for these operations. -/
  required : Bool := true
  /-- Gaps are configured and sufficient. -/
  sufficient : Bool := false
  /-- Preconfigured measurement gaps for positioning are configured. -/
  preconfiguredPositioning : Bool := false
  posMgRequest : Bool := false
  /-- At least one of those gaps is sufficient when activated. -/
  preconfiguredSufficient : Bool := false
  deriving Repr, DecidableEq

/-- Upper layers indicate to start: when gaps are needed and missing, activate a
preconfigured positioning gap, or else ask the network. -/
@[req "REQ-38331-5.5.6.2-002" "REQ-38331-5.5.6.2-003"]
def onStart (securityActivated : Bool) (g : Gaps) (s : Start) : Option Action :=
  if securityActivated && g.required && !g.sufficient then
    if g.preconfiguredPositioning && g.posMgRequest && g.preconfiguredSufficient then
      some .activateGapByMacCe
    else initiate securityActivated (.start s)
  else none

/-- Sufficient gaps are not asked for again. -/
theorem no_request_with_gaps (a : Bool) (g : Gaps) (s : Start) (h : g.sufficient = true) :
    onStart a g s = none := by
  simp [onStart, h]

#guard onStart true {} (.nrPrs [1]) = some (.send (.nrPrsMeasurement [1]))
private def preconfigured : Gaps :=
  ⟨true, false, true, true, true⟩

#guard onStart true preconfigured .eutraFineTiming = some .activateGapByMacCe
#guard initiate false (.stop .measurements) = none

end FiveGLean.TS38331.LocationIndication
