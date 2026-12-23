/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.7.3 and 5.3.7.4: cell selection and the request

The actions on selecting a cell after T310 or a handover failure and the
fields of `RRCConnectionReestablishmentRequest`.
-/

namespace FiveGLean.TS36331.ReestablishmentRequest

inductive Step
  | unifiedAccessAlleviation
  | suspendRbs
  | resetMac
  | releaseScells
  | releaseScellGroups
  | physicalDefault
  | mrDcRelease
  | releaseRnSubframe
  | releaseLwa
  | releaseLwip
  | removeConditional
  | timeAlignment
  | reportTimingAdvance
  | leaveOtherRat
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

/-! `condReconf` says that `attemptCondReconf` is configured, `applying` that
the selected cell is a candidate whose stored reconfiguration is applied. -/

@[req "REQ-36331-5.3.7.3-003" "REQ-36331-5.3.7.3-008" "REQ-36331-5.3.7.3-009"
  "REQ-36331-5.3.7.3-010"]
def suitable (t309 condReconf applying scells : Bool) : List Step :=
  when_ t309 [.unifiedAccessAlleviation] ++
  when_ (!applying && condReconf) ([.suspendRbs, .resetMac] ++ when_ scells [.releaseScells])

@[req "REQ-36331-5.3.7.3-011" "REQ-36331-5.3.7.3-012" "REQ-36331-5.3.7.3-021"
  "REQ-36331-5.3.7.3-026"]
def releases (condReconf applying groups mrDc rn : Bool) : List Step :=
  when_ (!applying && condReconf) (when_ groups [.releaseScellGroups] ++ [.physicalDefault] ++
    when_ mrDc [.mrDcRelease] ++ when_ rn [.releaseRnSubframe])

@[req "REQ-36331-5.3.7.3-027" "REQ-36331-5.3.7.3-028" "REQ-36331-5.3.7.3-033"]
def offload (condReconf applying lwa lwip : Bool) : List Step :=
  when_ (!applying) (when_ (condReconf && lwa) [.releaseLwa] ++
    when_ (condReconf && lwip) [.releaseLwip] ++ [.removeConditional])

@[req "REQ-36331-5.3.7.3-038" "REQ-36331-5.3.7.3-039"]
def access (applying supportsTaReport taReportInSib2 : Bool) : List Step :=
  when_ (!applying)
    (.timeAlignment :: when_ (supportsTaReport && taReportInSib2) [.reportTimingAdvance])

/-! ## The request -/

/-- The report records which cell was selected. -/
@[req "REQ-36331-5.3.7.4-001" "REQ-36331-5.3.7.4-002"]
def reconnectCell (fromRlfOrHandoverFailure : Bool) (selected : Nat) : Option Nat :=
  if fromRlfOrHandoverFailure then some selected else none

inductive MacInput
  | varShortMac
  | sourceRrcIntKey
  | countBearerDirectionOnes
  deriving Repr, DecidableEq

/-- The `ue-Identity` of an NB-IoT UE without AS security: the truncated
5G-S-TMSI or the S-TMSI, with the NAS integrity values of upper layers. -/
@[req "REQ-36331-5.3.7.4-010" "REQ-36331-5.3.7.4-011" "REQ-36331-5.3.7.4-012"
  "REQ-36331-5.3.7.4-013"]
def nbIdentity (nbIot asSecurity fiveGc : Bool) (truncated5gsTmsi sTmsi ulNasMac ulNasCount : Nat) :
    Option (Nat × Nat × Nat) :=
  if nbIot && !asSecurity then
    some (if fiveGc then truncated5gsTmsi else sTmsi, ulNasMac, ulNasCount)
  else none

@[req "REQ-36331-5.3.7.4-017"]
def cqi (nbIot supported reportingInSib2 : Bool) (value : Nat) : Option Nat :=
  if nbIot && supported && reportingInSib2 then some value else none

end FiveGLean.TS36331.ReestablishmentRequest
