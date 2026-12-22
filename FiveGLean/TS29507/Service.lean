/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Types

/-!
# TS 29.507 clauses 4.1 and 4.2.1: the service and its network functions
-/

namespace FiveGLean.TS29507

open FiveGLean.Spec

/-- The sources on which a PCF policy decision may be based. -/
inductive PolicySource where
  | afNef | udr | amf | nwdaf | chf | oam | pcfForPduSession | tsctsf | preconfigured
  deriving DecidableEq, Repr

/-- All sources of clause 4.1.3.1. -/
@[req "REQ-29507-4.1.3.1-001" "REQ-29507-4.1.3.1-002" "REQ-29507-4.1.3.1-003"
  "REQ-29507-4.1.3.1-004"]
def PolicySource.external : List PolicySource := [.afNef, .udr, .amf, .nwdaf]

@[req "REQ-29507-4.1.3.1-005" "REQ-29507-4.1.3.1-006" "REQ-29507-4.1.3.1-007"
  "REQ-29507-4.1.3.1-008"]
def PolicySource.management : List PolicySource := [.nwdaf, .chf, .oam, .pcfForPduSession]

@[req "REQ-29507-4.1.3.1-009" "REQ-29507-4.1.3.1-010"]
def PolicySource.local_ : List PolicySource := [.tsctsf, .preconfigured]

/-- Every source belongs to one of the three groups. -/
theorem PolicySource.covered (s : PolicySource) :
    s ∈ external ++ management ++ local_ := by cases s <;> decide

/-- The four service operations (table 4.2.1-1). -/
inductive ServiceOperation where
  | create | update | updateNotify | delete
  deriving DecidableEq, Repr

/-- Whether the PCF (rather than the NF service consumer) initiates the operation. -/
def ServiceOperation.fromPcf : ServiceOperation → Bool
  | .updateNotify => true
  | _ => false

end FiveGLean.TS29507
