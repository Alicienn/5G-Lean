/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.2.2.9 and 5.2.2.15: what SIB2 and SIB8 pass on

The indications of SIB2 to upper layers, the PUR configuration it releases and
the CDMA2000 parameters of SIB8.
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

/-- How a suspended or idle UE is connected, and which PUR flags SIB2 has. -/
structure Pur where
  on5gc : Bool
  suspended : Bool
  upPur5gc : Bool
  upPurEpc : Bool
  cpPur5gc : Bool
  cpPurEpc : Bool
  deriving Repr, DecidableEq

/-- Whether the cell supports PUR for this UE. -/
def Pur.supported (p : Pur) : Bool :=
  match p.suspended, p.on5gc with
  | true, true => p.upPur5gc
  | true, false => p.upPurEpc
  | false, true => p.cpPur5gc
  | false, false => p.cpPurEpc

/-- Without support a stored `pur-Config` is released and discarded. -/
@[req "REQ-36331-5.2.2.9-023" "REQ-36331-5.2.2.9-024"]
def keepPur (p : Pur) (config : Option Nat) : Option Nat :=
  if p.supported then config else none

/-- What SIB8 contains. -/
structure Sib8 where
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

/-- The 1xRTT part: registration allowed only with its parameters, and the
dual receiver flags default to false. -/
@[req "REQ-36331-5.2.2.15-007" "REQ-36331-5.2.2.15-008" "REQ-36331-5.2.2.15-009"
  "REQ-36331-5.2.2.15-011"]
def oneXrtt (s : Sib8) : List Cdma :=
  [if s.csfbRegistrationParam then .csfbRegistrationParam else .csfbRegistrationNotAllowed] ++
  (if s.longCodeState then [.longCodeState] else []) ++
  [.dualRxSupport s.dualRxSupport, .dualRxTxSupport s.dualRxTxSupport]

/-- Absent dual receiver fields are forwarded as false. -/
@[req "REQ-36331-5.2.2.15-012" "REQ-36331-5.2.2.15-014" "REQ-36331-5.2.2.15-015"]
theorem dual_default (s : Sib8) (h : s.dualRxSupport = false) (h' : s.dualRxTxSupport = false) :
    .dualRxSupport false ∈ oneXrtt s ∧ .dualRxTxSupport false ∈ oneXrtt s := by
  simp [oneXrtt, h, h']

/-- Time information always goes up; the search window only in idle. -/
@[req "REQ-36331-5.2.2.15-003" "REQ-36331-5.2.2.15-004"]
def timing (idle : Bool) (s : Sib8) : List Cdma :=
  (if s.systemTimeInfo then [.systemTimeInfo] else []) ++
  (if idle && s.searchWindowSize then [.searchWindowSize] else [])

end FiveGLean.TS36331.SibForward
