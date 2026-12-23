/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clauses 5.35 to 5.37

Per slice UP resource management, paging policy differentiation and traffic
parameter measurement.
-/

namespace FiveGLean.TS29244.Slicing

/-! ## Per slice UP resource management (5.35) -/

/-- What resource allocation is keyed on. -/
@[req "REQ-29244-5.35.1-001" "REQ-29244-5.35.1-002" "REQ-29244-5.35.1-003"]
structure Key where
  networkInstance : Nat
  snssai : Option Nat
  deriving DecidableEq, Repr

/-- The UP function: capability and operator policy. -/
structure Up where
  perSlice : Bool
  configured : Bool
  usageReporting : Bool
  deriving DecidableEq, Repr

/-- Indicated as supported only when capable and configured. -/
@[req "REQ-29244-5.35.1-004" "REQ-29244-5.35.1-005"]
def advertises (u : Up) : Bool := u.perSlice && u.configured

/-- Allocation uses the Network Instance and, when per slice, the S-NSSAI. -/
@[req "REQ-29244-5.35.1-006" "REQ-29244-5.35.1-007"
  "REQ-29244-5.35.1-011" "REQ-29244-5.35.1-012"]
def allocationKey (u : Up) (ni : Nat) (snssai : Option Nat) : Key :=
  ⟨ni, if advertises u then snssai else none⟩

theorem allocationKey_unsupported (u : Up) (n : Nat) (s : Option Nat) (h : advertises u = false) :
    (allocationKey u n s).snssai = none := by simp [allocationKey, h]

/-- Usage is reported per network instance, or per S-NSSAI when per slice. -/
@[req "REQ-29244-5.35.1-008" "REQ-29244-5.35.1-009" "REQ-29244-5.35.1-010"]
def usageKey (u : Up) (ni : Nat) (snssai : Option Nat) : Option Key :=
  if u.usageReporting then some (allocationKey u ni snssai) else none

/-! ## Paging policy differentiation (5.36) -/

/-- A PDR maps DSCP codes to one Paging Policy Indicator. -/
@[req "REQ-29244-5.36.1-001" "REQ-29244-5.36.1-002" "REQ-29244-5.36.1-003"]
structure PpiPdr where
  dscps : List Nat
  ppi : Nat
  deriving DecidableEq, Repr

/-- The PDR of the DSCP codes is associated with a QER carrying their PPI. -/
@[req "REQ-29244-5.36.1-004"]
def ppiQer (qerId : Nat) (p : PpiPdr) : Nat × Nat := (qerId, p.ppi)

/-- The DSCP of the DL PDU selects the PPI inserted. -/
def ppiOf (pdrs : List PpiPdr) (dscp : Nat) : Option Nat :=
  (pdrs.find? (·.dscps.contains dscp)).map (·.ppi)

/-- The DSCP to PPI Control Information of the enhanced feature. -/
structure PpiControl where
  mappings : List PpiPdr
  qfis : List Nat
  deriving DecidableEq, Repr

/-- Sent when both sides support EPPPI, with the mappings and optional QFIs. -/
@[req "REQ-29244-5.36.2-001" "REQ-29244-5.36.2-002" "REQ-29244-5.36.2-003"
  "REQ-29244-5.36.2-004"]
def ppiControl (smf upf : Bool) (c : PpiControl) : Option PpiControl :=
  if smf && upf then some c else none

/-- The PPI is inserted only on the requested QFIs, when some are given. -/
@[req "REQ-29244-5.36.2-005"]
def insertPpi (c : PpiControl) (qfi dscp : Nat) : Option Nat :=
  if c.qfis.isEmpty || c.qfis.contains qfi then ppiOf c.mappings dscp else none

theorem insertPpi_other_qfi (c : PpiControl) (q d : Nat) (h : c.qfis ≠ []) (hq : q ∉ c.qfis) :
    insertPpi c q d = none := by simp [insertPpi, h, hq]

/-! ## Traffic parameter measurement (5.37) -/

/-- The measurement is requested per QoS flow in a Session Reporting Rule. -/
@[req "REQ-29244-5.37.1-001" "REQ-29244-5.37.2-001" "REQ-29244-5.37.2-002"
  "REQ-29244-5.37.2-003"]
structure Control where
  qfis : List Nat
  period : Option Nat
  threshold : Option Nat
  parameters : List Nat
  deriving DecidableEq, Repr

/-- Valid with a QFI, a period or a threshold (not both) and an indication. -/
@[req "REQ-29244-5.37.2-004" "REQ-29244-5.37.2-005"]
def Control.valid (c : Control) : Bool :=
  !c.qfis.isEmpty && !c.parameters.isEmpty && (c.period.isSome != c.threshold.isSome)

/-- The SRRs with their controls. -/
abbrev Srrs := List (Nat × List Control)

/-- Removing an SRR or updating it without a former control stops the
measurement. -/
@[req "REQ-29244-5.37.2-006" "REQ-29244-5.37.2-007"]
def update (s : Srrs) (id : Nat) : Option (List Control) → Srrs
  | none => s.filter (·.1 != id)
  | some cs => (id, cs) :: s.filter (·.1 != id)

theorem update_remove (s : Srrs) (i : Nat) : ∀ x ∈ update s i none, x.1 ≠ i := by
  intro x hx
  simp [update] at hx
  exact hx.2

/-- The UPF measures the parameters asked for each flow. -/
@[req "REQ-29244-5.37.3-001"]
def measured (s : Srrs) : List (Nat × List Nat) :=
  s.flatMap fun x => x.2.flatMap fun c => c.qfis.map (·, c.parameters)

end FiveGLean.TS29244.Slicing
