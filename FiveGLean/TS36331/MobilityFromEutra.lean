/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.4.3.3: reception of `MobilityFromEUTRACommand`

Stopped timers, the handover to another radio access technology, the cell
change order to GERAN and the enhanced CS fallback to CDMA2000.
-/

namespace FiveGLean.TS36331.MobilityFromEutra

inductive Rat
  | utra
  | geran
  | eutra
  | nr
  | cdma1xrtt
  | cdmaHrpd
  deriving Repr, DecidableEq

inductive Step
  | stopT310
  | stopT312
  | stopT316
  | clearRlfReport
  | stopT309
  | unifiedAccessAlleviation
  | mobilityInitiated (rat : Rat)
  | forwardNasSecurity
  | accessTarget
  | useSystemInformation
  | forwardToCdma (rat : Rat)
  | startT304
  | applyNetworkControlOrder
  | acquireNetworkControlOrder
  | establishConnection
  | forwardRedirectCarrier
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

@[req "REQ-36331-5.4.3.3-004" "REQ-36331-5.4.3.3-006" "REQ-36331-5.4.3.3-007"
  "REQ-36331-5.4.3.3-008"]
def preamble (t312 t316 t309 : Bool) : List Step :=
  when_ t312 [.stopT312] ++ when_ t316 [.stopT316, .clearRlfReport] ++
  when_ t309 [.stopT309, .unifiedAccessAlleviation]

/-- The handover purpose, by target technology. -/
@[req "REQ-36331-5.4.3.3-010" "REQ-36331-5.4.3.3-012" "REQ-36331-5.4.3.3-013"
  "REQ-36331-5.4.3.3-014"]
def handover (rat : Rat) (systemInfo : Bool) : List Step :=
  match rat with
  | .utra => [.mobilityInitiated rat, .forwardNasSecurity, .accessTarget]
  | .geran =>
    [.mobilityInitiated rat, .forwardNasSecurity, .accessTarget] ++
      when_ systemInfo [.useSystemInformation]
  | .eutra => [.mobilityInitiated rat, .forwardNasSecurity, .accessTarget]
  | .nr => [.mobilityInitiated rat, .accessTarget]
  | .cdma1xrtt => [.forwardToCdma rat]
  | .cdmaHrpd => [.forwardToCdma rat]

@[req "REQ-36331-5.4.3.3-015" "REQ-36331-5.4.3.3-016" "REQ-36331-5.4.3.3-017"]
theorem handover_accesses (s : Bool) :
    .accessTarget ∈ handover .eutra s ∧ .accessTarget ∈ handover .nr s ∧
      .mobilityInitiated .nr ∈ handover .nr s := by
  cases s <;> decide

@[req "REQ-36331-5.4.3.3-018"]
theorem handover_cdma_forwards (s : Bool) :
    handover .cdma1xrtt s = [.forwardToCdma .cdma1xrtt] ∧
      handover .cdmaHrpd s = [.forwardToCdma .cdmaHrpd] := ⟨rfl, rfl⟩

@[req "REQ-36331-5.4.3.3-019" "REQ-36331-5.4.3.3-020" "REQ-36331-5.4.3.3-021"
  "REQ-36331-5.4.3.3-022"]
def cellChangeOrder (geran controlOrderIncluded systemInfo : Bool) : List Step :=
  .startT304 ::
    (when_ geran
      ((if controlOrderIncluded then [.applyNetworkControlOrder]
        else [.acquireNetworkControlOrder, .applyNetworkControlOrder]) ++
       when_ systemInfo [.useSystemInformation])) ++ [.establishConnection]

@[req "REQ-36331-5.4.3.3-023"]
theorem order_ends_connected (a b c : Bool) :
    (cellChangeOrder a b c).getLast? = some .establishConnection := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Enhanced CS fallback to 1xRTT, HRPD handover or redirection. -/
@[req "REQ-36331-5.4.3.3-024" "REQ-36331-5.4.3.3-025" "REQ-36331-5.4.3.3-026"]
def csfb (msg1xrtt hrpdHandover hrpdRedirect : Bool) : List Step :=
  when_ msg1xrtt [.forwardToCdma .cdma1xrtt] ++ when_ hrpdHandover [.forwardToCdma .cdmaHrpd] ++
  when_ hrpdRedirect [.forwardRedirectCarrier]

end FiveGLean.TS36331.MobilityFromEutra
