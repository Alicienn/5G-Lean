/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Overview
import FiveGLean.TS29505.Retrieval
import FiveGLean.TS29504.Protocol

/-!
# TS 29.505: cross checks between the tables

The overview of clause 5.2.1 against the resource clauses, and the application errors of the
response tables against the table of TS 29.504.
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29501 (Method)

set_option maxRecDepth 20000 in
/-- Every row of the overview is an operation that a resource clause defines. -/
theorem overview_defined :
    ∀ row ∈ overview, (allOperations.any fun o => o.resource.uri == row.1 && o.method == row.2) := by
  decide

/-- The operations that the overview leaves out: the PATCH of the identity data (AMB-2950504). -/
theorem operations_missing_from_overview :
    (allOperations.filter fun o => !overview.contains (o.resource.uri, o.method)).map
        (fun o => (o.resource.uri, o.method)) =
      [("/subscription-data/{ueId}/identity-data", .patch)] := by
  decide

/-- The application errors of the response tables that TS 29.504 does not list, or lists with
another status: `SUBSCRIPTION_NOT_FOUND` is a common error of TS 29.500, and `SNNSAI_NOT_ALLOWED`
is a misspelling (AMB-2950505). -/
theorem causes_outside_29504 :
    allCauses.filter (fun c => FiveGLean.TS29504.applicationErrors.lookup c.2 != some c.1) =
      [(403, "SNNSAI_NOT_ALLOWED"), (404, "SUBSCRIPTION_NOT_FOUND")] := by
  decide

/-- The parameters that go with a data set are query parameters of the two retrievals that take
`dataset-names`. -/
@[req "REQ-29505-5.2.47.3.1-018" "REQ-29505-5.2.47.3.1-019" "REQ-29505-5.2.47.3.1-020"
  "REQ-29505-5.2.47.3.1-021"]
theorem paramNeeds_are_parameters :
    ∀ p ∈ paramNeeds, (provisionedDataGet.query.any fun q => q.name == p.1) ∧
      (ueSubscriptionDataGet.query.any fun q => q.name == p.1) := by
  decide

end FiveGLean.TS29505
