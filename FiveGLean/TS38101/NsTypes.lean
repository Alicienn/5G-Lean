/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Types of the network signalling value table (clause 6.2.3.1)
-/

namespace FiveGLean.TS38101

/-- One network signalling (NS) value: the label, the clauses defining the
additional emission requirements it signals, the (bands, channel bandwidths in
MHz) it applies to and the tables or clauses defining its A-MPR. -/
structure NsRow where
  label : String
  requirementClauses : List String
  bands : List (List Nat × List Nat)
  amprReferences : List String
  deriving DecidableEq, Repr, Inhabited

end FiveGLean.TS38101
