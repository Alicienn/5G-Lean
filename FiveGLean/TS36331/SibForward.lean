/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.2.2.9 and 5.2.2.15: what SIB2 and SIB8 pass on

The indications of SIB2 to upper layers and the CDMA2000 parameters of SIB8. The
release of the PUR configuration is in `SibActions.lean`.
-/

namespace FiveGLean.TS36331.SibForward

/-- A field forwarded to upper layers, or reported absent. -/
inductive Upper
  | attachWithoutPdn (present : Bool)
  | cpCiotEps (present : Bool)
  | upCiotEps (present : Bool)
  deriving Repr, DecidableEq

/-- The three indications of SIB2, each one given either way. -/
@[req "REQ-36331-5.2.2.9-009" "REQ-36331-5.2.2.9-010" "REQ-36331-5.2.2.9-011"
  "REQ-36331-5.2.2.9-012"]
def sib2Upper (attach cp up : Bool) : List Upper :=
  [.attachWithoutPdn attach, .cpCiotEps cp, .upCiotEps up]

@[req "REQ-36331-5.2.2.9-013" "REQ-36331-5.2.2.9-014"]
theorem upCiot_always_indicated (a c u : Bool) : Upper.upCiotEps u ∈ sib2Upper a c u := by
  simp [sib2Upper]

/-- What SIB8 contains. -/
structure Sib8 where
  parameters1xrtt : Bool := false
  systemTimeInfo : Bool := false
  searchWindowSize : Bool := false
  csfbRegistrationParam : Bool := false
  longCodeState : Bool := false
  dualRxSupport : Bool := false
  dualRxTxSupport : Bool := false
  deriving Repr, DecidableEq

/-- A message to the CDMA2000 upper layers. -/
inductive Cdma
  | systemTimeInfo
  | searchWindowSize
  | csfbRegistrationParam
  | csfbRegistrationNotAllowed
  | longCodeState
  | dualRxSupport (value : Bool)
  | dualRxTxSupport (value : Bool)
  deriving Repr, DecidableEq

/-- The dual receiver flags, false when absent. -/
@[req "REQ-36331-5.2.2.15-011" "REQ-36331-5.2.2.15-012" "REQ-36331-5.2.2.15-014"
  "REQ-36331-5.2.2.15-015"]
def dualRxForward (s : Sib8) : List Cdma :=
  [.dualRxSupport s.dualRxSupport, .dualRxTxSupport s.dualRxTxSupport]

/-- The 1xRTT part, when `parameters1XRTT` is included: registration allowed only
with its parameters. -/
@[req "REQ-36331-5.2.2.15-007" "REQ-36331-5.2.2.15-008" "REQ-36331-5.2.2.15-009"]
def oneXrtt (s : Sib8) : List Cdma :=
  if !s.parameters1xrtt then []
  else
    [if s.csfbRegistrationParam then .csfbRegistrationParam
      else .csfbRegistrationNotAllowed] ++
    (if s.longCodeState then [.longCodeState] else []) ++ dualRxForward s

/-- Absent dual receiver fields are forwarded as false. -/
theorem dual_default (s : Sib8) (p : s.parameters1xrtt = true) (h : s.dualRxSupport = false)
    (h' : s.dualRxTxSupport = false) :
    .dualRxSupport false ∈ oneXrtt s ∧ .dualRxTxSupport false ∈ oneXrtt s := by
  simp [oneXrtt, dualRxForward, p, h, h']

/-- Time information always goes up; the search window only in idle. -/
@[req "REQ-36331-5.2.2.15-003" "REQ-36331-5.2.2.15-004"]
def timing (idle : Bool) (s : Sib8) : List Cdma :=
  (if s.systemTimeInfo then [.systemTimeInfo] else []) ++
  (if idle && s.searchWindowSize then [.searchWindowSize] else [])

end FiveGLean.TS36331.SibForward
