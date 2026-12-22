/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Trace, MDT and MRO procedures (TS 38.401 clauses 8.9.7, 8.13, 8.14)
-/

namespace FiveGLean.TS38401

/-- Trace activation and deactivation relayed by the gNB-CU-CP (8.9.7). -/
def traceActivation : Flow :=
  [ng .amf .cucp "TraceStart", (f1 .cucp .du "TraceStart").o, (e1 .cucp .cuup "TraceStart").o]

/-! ## Signalling based MDT (8.13.1) -/

/-- The nodes under a gNB-CU-CP that may be involved in an MDT measurement. -/
structure MdtNodes where
  du : Bool
  cuUp : Bool
  deriving DecidableEq, Repr

/-- The gNB-CU-CP decides which nodes are involved and sends each a TRACE START. -/
@[req "REQ-38401-8.13.1-001" "REQ-38401-8.13.1-002" "REQ-38401-8.13.1-003"]
def mdtActivation (n : MdtNodes) : Flow :=
  [ng .amf .cucp "TraceStart"] ++ (if n.cuUp then [e1 .cucp .cuup "TraceStart"] else []) ++
  (if n.du then [f1 .cucp .du "TraceStart"] else [])

/-! ## Management based MDT (8.13.2) -/

/-- The measurements of a management based configuration, split by whether they
need user consent. -/
structure MdtConfig (μ : Type) where
  consentRequired : List μ
  noConsentRequired : List μ

/-- The CU-CP may choose the DUs and CU-UPs for a measurement of several nodes. -/
@[req "REQ-38401-8.13.2.1-001"]
def mdtTargets (candidates : List Nat) (select : Nat → Bool) : List Nat := candidates.filter select

/-- A trace session covers the given cells. A configuration sent directly to a
gNB-CU-UP has no area other than PLMN identities. -/
@[req "REQ-38401-8.13.2.1-002"]
def startTraceSession (cells : List Nat) : List (Nat × Bool) := cells.map (·, true)

/-- The measurements configured for a selected UE, according to its consent. -/
@[req "REQ-38401-8.13.2.2-001" "REQ-38401-8.13.2.2-002"]
def measurementsFor {μ : Type} (c : MdtConfig μ) (consent : Bool) : List μ :=
  (if consent then c.consentRequired else []) ++ c.noConsentRequired

/-- Without consent no measurement that requires it is configured. -/
theorem measurementsFor_no_consent {μ : Type} (c : MdtConfig μ) :
    measurementsFor c false = c.noConsentRequired := rfl

@[req "REQ-38401-8.13.2.3-002" "REQ-38401-8.13.2.3-003"]
def duMeasurementsFor {μ : Type} := @measurementsFor μ

@[req "REQ-38401-8.13.2.4-002" "REQ-38401-8.13.2.4-003"]
def cuUpMeasurementsFor {μ : Type} := @measurementsFor μ

/-- TRACE START towards the involved nodes, CELL TRAFFIC TRACE towards the AMF,
and marking of polluted measurements. -/
@[req "REQ-38401-8.13.2.2-003" "REQ-38401-8.13.2.2-004" "REQ-38401-8.13.2.2-005"]
def cuCpManagementMdt (n : MdtNodes) : Flow :=
  [om .oam .cucp "Trace Session activation"] ++
  (if n.cuUp then [e1 .cucp .cuup "TraceStart"] else []) ++
  (if n.du then [f1 .cucp .du "TraceStart"] else []) ++ [(ng .cucp .amf "CellTrafficTrace").o]

/-- A measurement report sent to the TCE, with its pollution indications. -/
structure MdtReport (μ : Type) where
  measurement : μ
  pollution : Bool := false
  deviceIssue : Bool := false

@[req "REQ-38401-8.13.2.2-006" "REQ-38401-8.13.2.3-001" "REQ-38401-8.13.2.4-001"]
def markPolluted {μ : Type} (indicated : Bool) (r : MdtReport μ) : MdtReport μ :=
  { r with pollution := r.pollution || indicated }

@[req "REQ-38401-8.13.4-001"]
def markDeviceIssue {μ : Type} (issue : Bool) (r : MdtReport μ) : MdtReport μ :=
  { r with deviceIssue := r.deviceIssue || issue }

/-- DU and CU-UP cell traffic traces go through the gNB-CU-CP to the AMF. -/
@[req "REQ-38401-8.13.2.3-004" "REQ-38401-8.13.2.3-005"]
def duCellTrafficTrace : Flow :=
  [f1 .du .cucp "CellTrafficTrace", ng .cucp .amf "CellTrafficTrace"]

@[req "REQ-38401-8.13.2.4-004" "REQ-38401-8.13.2.4-005"]
def cuUpCellTrafficTrace : Flow :=
  [e1 .cuup .cucp "CellTrafficTrace", ng .cucp .amf "CellTrafficTrace"]

theorem cellTrafficTrace_to_amf_after_du {t : List Msg}
    (h : accepts duCellTrafficTrace t = true) :
    (mandatory duCellTrafficTrace).Sublist t := mandatory_sublist_of_accepts h

/-! ## User consent propagation (8.13.2.5, 8.13.2.6) -/

/-- User consent as stored in a UE context: the Management Based MDT PLMN list. -/
structure Consent where
  allowed : Bool
  plmns : List Nat
  deriving DecidableEq, Repr

/-- Consent received at context setup, handover or modification replaces the
stored one, and is forwarded as received to the next node. -/
@[req "REQ-38401-8.13.2.5-001" "REQ-38401-8.13.2.6-001" "REQ-38401-8.13.2.6-002"]
def updateConsent (stored received : Option Consent) : Option Consent := received.or stored

theorem updateConsent_keeps (s : Option Consent) : updateConsent s none = s := rfl

/-! ## Trace in MR-DC (8.13.2.7) -/

@[req "REQ-38401-8.13.2.7-001" "REQ-38401-8.13.2.7-002"]
def mrDcCellTrafficTrace : Flow :=
  [(e1 .cuup .cucp "CellTrafficTrace").o, (f1 .du .cucp "CellTrafficTrace").o,
   xn .cucp .mn "CellTrafficTrace", ng .mn .cn "CellTrafficTrace"]

/-! ## Mobility robustness optimisation (8.14) -/

@[req "REQ-38401-8.14.1.1-001"]
def rlfInformation : Flow :=
  [xn .peer .cu "FailureIndication", f1 .cu .du "AccessAndMobilityIndication"]

@[req "REQ-38401-8.14.1.2-001"]
def rachInformation : Flow :=
  [xn .peer .cu "AccessAndMobilityIndication", f1 .cu .du "AccessAndMobilityIndication"]

/-- The CU may ask for DL LBT failure information and the DU may report it. -/
@[req "REQ-38401-8.14.1.3-001" "REQ-38401-8.14.1.3-002"]
def dlLbtReport : Flow :=
  [f1 .cu .du "UEContextSetupRequest" |>.o, f1 .cu .du "UEContextModificationRequest" |>.o,
   f1 .cu .du "UEContextReleaseCommand" |>.o, f1 .du .cu "DUCUAccessAndMobilityIndication" |>.o]

end FiveGLean.TS38401
