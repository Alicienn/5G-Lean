/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Pcrf
import FiveGLean.TS29212.SdPolicy
import FiveGLean.TS29212.Filters

/-!
# TS 29.212: list items of the decision inputs and of the AVP descriptions

The inputs of PCC and application detection decisions (clauses 4.4.1 and 4.6),
descriptions of the AVP tables (clauses 5.4.0 and 5.6.5) and annexes D.1 and
E.4.1.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-! ## Inputs of the decisions (clauses 4.4.1 and 4.6) -/

/-- Information from the BBERF over Gxx and the PCRF's own pre-configured
information are inputs of the decisions when a BBERF is present. -/
@[req "REQ-29212-4.4.1-018" "REQ-29212-4.4.1-019"]
theorem bberf_and_local_usable (tdf : Bool) :
    DecisionSource.bberf ∈ usableSources tdf true ∧
      DecisionSource.local_ ∈ usableSources tdf true := by
  cases tdf <;> simp [usableSources]

/-- The inputs of clause 4.6: TDF (Sd), BBERF (Gxx), AF (Rx) and pre-configured
information. -/
@[req "REQ-29212-4.6-632" "REQ-29212-4.6-633" "REQ-29212-4.6-634" "REQ-29212-4.6-635"]
theorem sd_inputs_usable :
    ∀ s ∈ [DecisionSource.tdf, .bberf, .af, .local_], s ∈ usableSources true true := by
  decide

/-! ## Charging correlation and AVP contents (clauses 5.4.0 and 5.6.5) -/

/-- Flows may only be used together with AF-Charging-Identifier. -/
@[req "REQ-29212-5.4.0-045"]
def flowsCorrelationOk (hasFlows hasAfChargingIdentifier : Bool) : Bool :=
  !hasFlows || hasAfChargingIdentifier

theorem flows_need_charging_id : flowsCorrelationOk true false = false := rfl

/-- Flow-Information with the optional instruction on signalling to the UE. -/
structure SignalledFlowInformation extends FlowInformation where
  /-- Whether the information is to be signalled to the UE, when instructed. -/
  signalToUe : Option Bool := none

/-- The instruction is optional: a Flow-Information AVP without it is valid as
before. -/
@[req "REQ-29212-5.6.5-186"]
def withoutInstruction (f : FlowInformation) : SignalledFlowInformation :=
  { toFlowInformation := f }

theorem withoutInstruction_none (f : FlowInformation) :
    (withoutInstruction f).signalToUe = none := rfl

/-- The TDF assigns an instance identifier and reports it when the service data
flow descriptions are deducible. -/
@[req "REQ-29212-5.6.5-187"]
theorem instanceId_when_deducible (a i : String) (stop : Bool) (f : List FlowInformation) :
    (detectionContent a stop true f i).instanceId = some i := by
  simp [detectionContent]

/-! ## Non-3GPP access (annex D.1) and fixed broadband (annex E.4.1) -/

/-- The entities of the Gx procedures of an EPC-based non-3GPP access. -/
inductive AccessNode where
  | pcrf | pcef | bberf
  deriving DecidableEq, Repr

/-- Gx applies between PCRF and PCEF as in the main body; a BBERF is added when
the access needs Gxx for dynamic QoS control. -/
@[req "REQ-29212-D.1-001" "REQ-29212-D.1-002"]
def nonThreeGppNodes (requiresGxx : Bool) : List AccessNode :=
  [.pcrf, .pcef] ++ (if requiresGxx then [.bberf] else [])

theorem pcef_always (g : Bool) : AccessNode.pcef ∈ nonThreeGppNodes g := by
  cases g <;> simp [nonThreeGppNodes]

/-- The ADC decisions of fixed broadband access are based on the information
that the BPCF gives over S9a. -/
@[req "REQ-29212-E.4.1-010"]
def adcDecisionFromBpcf {ι δ : Type} (fromBpcf : Option ι) (decide_ : ι → δ) : Option δ :=
  fromBpcf.map decide_

end FiveGLean.TS29212
