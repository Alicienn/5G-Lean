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
def advertises (u : Up) : Bool := u.perSlice && u.configured

/-- Allocation uses the Network Instance and, when per slice, the S-NSSAI. -/
def allocationKey (u : Up) (ni : Nat) (snssai : Option Nat) : Key :=
  ⟨ni, if advertises u then snssai else none⟩

theorem allocationKey_unsupported (u : Up) (n : Nat) (s : Option Nat) (h : advertises u = false) :
    (allocationKey u n s).snssai = none := by simp [allocationKey, h]

/-- The resources that the UP function has allocated, each under its key. -/
abbrev Allocations := List (Key × Nat)

/-- Allocate a resource for a PDU session: the first free one of the pool of the Network
Instance and, if the UP function supports it, is configured to do so and the S-NSSAI is
available, of the S-NSSAI. -/
@[req "REQ-29244-5.35.1-006" "REQ-29244-5.35.1-007" "REQ-29244-5.35.1-011"]
def allocate (u : Up) (pool : Key → List Nat) (a : Allocations) (ni : Nat)
    (snssai : Option Nat) : Option (Nat × Allocations) :=
  let k := allocationKey u ni snssai
  ((pool k).find? fun r => !a.any (·.2 == r)).map fun r => (r, (k, r) :: a)

/-- The UE IP address usage that the UP function reports: the number of addresses in use under
each key it allocated under, that is per Network Instance, or per Network Instance and S-NSSAI. -/
@[req "REQ-29244-5.35.1-009" "REQ-29244-5.35.1-010" "REQ-29244-5.35.1-012"]
def usageReport (u : Up) (a : Allocations) : List (Key × Nat) :=
  if u.usageReporting then
    (a.map (·.1)).eraseDups.map fun k => (k, (a.filter (·.1 == k)).length)
  else []

/-! ## Paging policy differentiation (5.36) -/

/-- A PDR maps DSCP codes to one Paging Policy Indicator. -/
structure PpiPdr where
  dscps : List Nat
  ppi : Nat
  deriving DecidableEq, Repr

/-- The PDR of the DSCP codes is associated with a QER carrying their PPI. -/
def ppiQer (qerId : Nat) (p : PpiPdr) : Nat × Nat := (qerId, p.ppi)

/-- The DSCP of the DL PDU selects the PPI inserted. -/
def ppiOf (pdrs : List PpiPdr) (dscp : Nat) : Option Nat :=
  (pdrs.find? (·.dscps.contains dscp)).map (·.ppi)

/-- The DSCP to PPI Control Information of the enhanced feature. -/
structure PpiControl where
  mappings : List PpiPdr
  qfis : List Nat
  deriving DecidableEq, Repr

/-- What a PFCP Session Establishment or Modification Request carries for the paging policy. -/
structure PagingRequest where
  dscpToPpi : Option PpiControl
  deriving DecidableEq, Repr

/-- When both sides support EPPPI, the SMF may include the DSCP to PPI Control Information. -/
@[req "REQ-29244-5.36.2-002"]
def pagingRequest (smf upf : Bool) (wanted : Option PpiControl) : PagingRequest :=
  ⟨if smf && upf then wanted else none⟩

/-- The PPI is inserted in downlink packets only, matching the DSCP codes, and only on the
requested QFIs when some are given. -/
@[req "REQ-29244-5.36.2-005" "REQ-29244-5.36.2-004"]
def insertPpi (c : PpiControl) (downlink : Bool) (qfi dscp : Nat) : Option Nat :=
  if downlink && (c.qfis.isEmpty || c.qfis.contains qfi) then ppiOf c.mappings dscp else none

theorem insertPpi_other_qfi (c : PpiControl) (dl : Bool) (q d : Nat) (h : c.qfis ≠ [])
    (hq : q ∉ c.qfis) : insertPpi c dl q d = none := by simp [insertPpi, h, hq]

/-! ## Traffic parameter measurement (5.37) -/

/-- The measurement is requested per QoS flow in a Session Reporting Rule. -/
structure Control where
  qfis : List Nat
  period : Option Nat
  threshold : Option Nat
  parameters : List Nat
  deriving DecidableEq, Repr

/-- Valid with a QFI, a period or a threshold (not both) and an indication. -/
def Control.valid (c : Control) : Bool :=
  !c.qfis.isEmpty && !c.parameters.isEmpty && (c.period.isSome != c.threshold.isSome)

/-- What triggers the report: a Measurement Period, or a Traffic Parameter Threshold. -/
inductive Trigger where
  | periodic (period : Nat)
  | threshold (value : Nat)
  deriving DecidableEq, Repr

/-- The Traffic Parameter Measurement Control Information that the SMF provisions: one or more
QFIs, either a Measurement Period or a threshold, and the parameters to be measured. -/
@[req "REQ-29244-5.37.2-003" "REQ-29244-5.37.2-004" "REQ-29244-5.37.2-005"]
def Control.request (qfi : Nat) (moreQfis : List Nat) (trigger : Trigger) (parameter : Nat)
    (moreParameters : List Nat) : Control :=
  { qfis := qfi :: moreQfis
    period := match trigger with
      | .periodic p => some p
      | .threshold _ => none
    threshold := match trigger with
      | .threshold t => some t
      | .periodic _ => none
    parameters := parameter :: moreParameters }

theorem Control.request_valid (q p : Nat) (qs ps : List Nat) (t : Trigger) :
    (Control.request q qs t p ps).valid = true := by
  cases t <;> rfl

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
def measured (s : Srrs) : List (Nat × List Nat) :=
  s.flatMap fun x => x.2.flatMap fun c => c.qfis.map (·, c.parameters)

end FiveGLean.TS29244.Slicing
