/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clause 5.6: SDD_PolicyConfiguration

The life cycle of a policy configuration.
-/

namespace FiveGLean.TS29548.Procs.PolicyConfiguration

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs
open FiveGLean.TS29548.Procs
open FiveGLean.TS29122.Procs (Store)

/-- The policy configurations. -/
def policyConfigurations : Collection :=
  ⟨"sdd-pc", "configurations", "PolicyConfig", "PolicyConfigPatch"⟩

/-- Create a policy configuration: the `POST` to the collection. -/
@[req "REQ-29548-5.6.2.2.2-001"]
def policyCreateRequest : HttpReq := createRequest policyConfigurations

/-- The policy configuration is created and answered with `201 Created`, its representation and its URI. -/
@[req "REQ-29548-5.6.2.2.2-002"]
def policyCreate {α : Type} (s : Store α) (id : String) (a : α) : Store α × Answer α :=
  create policyConfigurations s id a

/-- A failed creation returns the error status and its details. -/
@[req "REQ-29548-5.6.2.2.2-003"]
def policyCreateFailure := failure

/-- Update a policy configuration: a `PUT` of the representation or a `PATCH` of the changes. -/
@[req "REQ-29548-5.6.2.3.2-001" "REQ-29548-5.6.2.3.2-002" "REQ-29548-5.6.2.3.2-003"]
def policyUpdateRequest (id : String) (patch : Bool) : HttpReq :=
  updateRequest policyConfigurations id patch

/-- The policy configuration is updated and answered with `200 OK` or `204 No Content`. -/
@[req "REQ-29548-5.6.2.3.2-004" "REQ-29548-5.6.2.3.2-005" "REQ-29548-5.6.2.3.2-006"]
def policyUpdate {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  update s id change withBody

/-- A failed update returns the error status and its details. -/
@[req "REQ-29548-5.6.2.3.2-007"]
def policyUpdateFailure := failure

/-- Delete a policy configuration: the `DELETE` of the individual resource. -/
@[req "REQ-29548-5.6.2.4.2-001"]
def policyDeleteRequest (id : String) : HttpReq := deleteRequest policyConfigurations id

/-- The policy configuration is removed and answered with `204 No Content`. -/
@[req "REQ-29548-5.6.2.4.2-002"]
def policyDelete {α : Type} (s : Store α) (id : String) : Store α × Reply := delete s id

/-- A failed deletion returns the error status and its details. -/
@[req "REQ-29548-5.6.2.4.2-003"]
def policyDeleteFailure := failure

end FiveGLean.TS29548.Procs.PolicyConfiguration
