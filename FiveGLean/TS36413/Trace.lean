/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Trace Activation and MDT (clauses 8.3.1.2, 8.4.2.2 and 8.10)

The `Trace Activation` IE is received in the INITIAL CONTEXT SETUP REQUEST, the HANDOVER
REQUEST and the TRACE START; its MDT part is interpreted the same way in all three.
-/

namespace FiveGLean.TS36413

/-- The `MDT Activation` IE. -/
inductive MdtActivation where
  | immediateMdtOnly
  | immediateMdtAndTrace
  | loggedMdtOnly
  | loggedMbsfnMdt
  deriving DecidableEq, Repr

/-- MDT-only activations: the trace itself is not started. -/
def MdtActivation.mdtOnly : MdtActivation → Bool
  | .immediateMdtAndTrace => false
  | _ => true

/-- The `MDT Configuration` IE (presence of its optional parts). -/
structure MdtConfig where
  activation : MdtActivation
  signallingBasedPlmnList : Option (List Nat) := none
  locationInformation : Bool := false
  mbsfnResultToLog : Bool := false
  mbsfnAreaId : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  nr : Option Nat := none
  deriving DecidableEq, Repr

/-- The `Trace Activation` IE. -/
structure TraceActivation where
  traceId : Nat
  interfacesToTrace : Nat
  traceDepth : Nat
  mdt : Option MdtConfig := none
  applicationLayerMeasurement : Bool := false
  deriving DecidableEq, Repr

/-- What the eNB initiates for a Trace Activation. -/
structure TraceSession where
  traceId : Nat
  /-- `none` when the IEs `Interfaces To Trace` and `Trace Depth` are ignored. -/
  trace : Option (Nat × Nat)
  mdt : Option MdtActivation
  qoeCollection : Bool
  /-- MDT PLMN list the eNB may use to propagate the configuration. -/
  propagatePlmns : Option (List Nat)
  /-- MDT options taken into account: location, MBSFN, Bluetooth and WLAN measurements. -/
  options : List Bool
  /-- NR MDT configuration forwarded to the SgNB when EN-DC is configured. -/
  forwardToSgnb : Option Nat
  deriving DecidableEq, Repr

/-- Initiates the trace and MDT sessions requested by a Trace Activation. -/
@[req "REQ-36413-8.3.1.2-033" "REQ-36413-8.3.1.2-034"
  "REQ-36413-8.10.1.2-001" "REQ-36413-8.10.1.2-002"]
def startTrace (enDc : Bool) (t : TraceActivation) : TraceSession :=
  { traceId := t.traceId,
    trace :=
      match t.mdt with
      | some m => if m.activation.mdtOnly then none else some (t.interfacesToTrace, t.traceDepth)
      | none => some (t.interfacesToTrace, t.traceDepth),
    mdt := t.mdt.map (·.activation),
    qoeCollection := t.applicationLayerMeasurement,
    propagatePlmns := t.mdt.bind (·.signallingBasedPlmnList),
    options := match t.mdt with
      | some m =>
        [m.locationInformation, m.mbsfnResultToLog, m.mbsfnResultToLog && m.mbsfnAreaId,
          m.bluetooth, m.wlan]
      | none => [],
    forwardToSgnb := if enDc then t.mdt.bind (·.nr) else none }

/-- For an MDT-only activation the Interfaces To Trace and Trace Depth IEs are ignored. -/
@[req "REQ-36413-8.4.2.2-011" "REQ-36413-8.4.2.2-012"
  "REQ-36413-8.10.1.2-003" "REQ-36413-8.10.1.2-005"]
theorem mdtOnly_ignores_trace (enDc : Bool) (t : TraceActivation) (m : MdtConfig)
    (h : t.mdt = some m) (ho : m.activation.mdtOnly = true) :
    (startTrace enDc t).trace = none ∧ (startTrace enDc t).mdt = some m.activation ∧
      (startTrace enDc t).propagatePlmns = m.signallingBasedPlmnList := by
  simp [startTrace, h, ho]

/-- Immediate MDT and Trace starts both sessions. -/
theorem mdtAndTrace_starts_both (enDc : Bool) (t : TraceActivation) (m : MdtConfig)
    (h : t.mdt = some m) (ha : m.activation = .immediateMdtAndTrace) :
    (startTrace enDc t).trace = some (t.interfacesToTrace, t.traceDepth) ∧
      (startTrace enDc t).mdt = some .immediateMdtAndTrace := by
  simp [startTrace, h, ha, MdtActivation.mdtOnly]

/-- MDT Location, MBSFN, Bluetooth and WLAN measurement configurations are taken into account. -/
@[req "REQ-36413-8.10.1.2-004" "REQ-36413-8.10.1.2-006"
  "REQ-36413-8.10.1.2-007" "REQ-36413-8.10.1.2-009"]
theorem mdt_options_taken (enDc : Bool) (t : TraceActivation) (m : MdtConfig)
    (h : t.mdt = some m) :
    (startTrace enDc t).options = [m.locationInformation, m.mbsfnResultToLog,
      m.mbsfnResultToLog && m.mbsfnAreaId, m.bluetooth, m.wlan] := by
  simp [startTrace, h]

/-- The application layer measurement configuration starts the QoE Measurement Collection, and
the NR MDT configuration reaches the SgNB when EN-DC is configured. -/
@[req "REQ-36413-8.10.1.2-008" "REQ-36413-8.10.1.2-010" "REQ-36413-8.10.1.2-011"]
theorem qoe_and_nr_mdt (t : TraceActivation) (m : MdtConfig) (h : t.mdt = some m) :
    (startTrace true t).qoeCollection = t.applicationLayerMeasurement ∧
      (startTrace true t).forwardToSgnb = m.nr := by
  simp [startTrace, h]

end FiveGLean.TS36413
