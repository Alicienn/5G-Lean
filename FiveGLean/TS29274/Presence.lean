/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Table

/-!
# Presence requirements and grouped IEs (clauses 6.1 and 6.2)
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec

/-- Response content after a rejection: only the Cause, plus the few IEs that
clause 6.1.1 lets a rejection carry. -/
@[req "REQ-29274-6.1.1-018" "REQ-29274-6.1.1-019" "REQ-29274-6.1.1-002" "REQ-29274-6.1.1-001"]
def allowedInRejection (ieType : Nat) : Bool :=
  [2, 3, 78, 86, 181, 180, 93].contains ieType

/-- Failure Indication messages have only rejection cause values. -/
@[req "REQ-29274-6.1.1-025"]
def failureIndicationCauseOk (cause : Nat) : Bool := decide (64 ≤ cause)

/-- Grouped IEs of one type and purpose share their instance value, and grouped
IEs for different purposes differ. -/
@[req "REQ-29274-6.1.2-003" "REQ-29274-6.1.2-004"]
def instancesOk (items : List (Nat × Nat × Nat)) : Bool :=
  items.all (fun a => items.all (fun b =>
    a.1 != b.1 || (decide (a.2.2 = b.2.2) == decide (a.2.1 = b.2.1))))

/-- Messages of the S3, S10, S16 and N26 interfaces are sent per UE, those of
S2a, S2b, S4, S11, S5 and S8 per PDN connection. -/
@[req "REQ-29274-6.2-001" "REQ-29274-6.2-002"]
def perUe (interface : String) : Bool := ["S3", "S10", "S16", "N26"].contains interface

end FiveGLean.TS29274
