/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 6: RRC connection mobility control

The RRC connection re-establishment delay (6.1), the random access behaviour of the UE (6.2) and
the delay of RRC connection release with redirection (6.3). Times are in ms. Values that depend
on the network (system information acquisition, random access occasion, UL grant) are
parameters.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-! ## RRC connection re-establishment -/

/-- Time to search one frequency for the target PCell: 100 ms if it is known (measured in the
last 5 s), 800 ms otherwise. -/
def reestSearchMs (known : Bool) : Nat := if known then 100 else 800

/-- `T_UE-re-establish_delay = 50 ms + N_freq * T_search + T_SI + T_PRACH`, up to the PRACH.
`nFreq` frequencies are monitored; it is 1 for a known target. There is no requirement if the
target cell does not hold the UE context (`none`). -/
@[req "REQ-36133-6.1.2.1-001"]
def reestUeDelayMs (hasContext known : Bool) (nFreq siMs prachMs : Nat) : Option Nat :=
  if hasContext then
    some (50 + (if known then 1 else nFreq) * reestSearchMs known + siMs + prachMs)
  else none

/-- `T_re-establish_delay = T_UL_grant + T_UE_re-establish_delay`, until the
`RRCConnectionReestablishmentRequest` can be sent. -/
@[req "REQ-36133-6.1.2-001" "REQ-36133-6.1.2-002"]
def reestDelayMs (ulGrantMs : Nat) (hasContext known : Bool) (nFreq siMs prachMs : Nat) :
    Option Nat :=
  (reestUeDelayMs hasContext known nFreq siMs prachMs).map (ulGrantMs + ·)

/-- For a known target the number of monitored frequencies does not matter. -/
theorem reestUeDelayMs_known (n m si prach : Nat) :
    reestUeDelayMs true true n si prach = reestUeDelayMs true true m si prach := by
  simp [reestUeDelayMs]

/-! ## Random access behaviour -/

/-- What the UE observes during a random access procedure. -/
inductive RaEvent
  /-- A random access response carries the preamble identifier the UE sent. -/
  | rarMatch
  /-- All responses carry other preamble identifiers. -/
  | rarNoMatch
  /-- No response within the response window. -/
  | rarTimeout
  /-- NACK on msg3. -/
  | msg3Nack
  /-- Contention resolution succeeded. -/
  | contentionOk
  /-- A contention resolution message does not match the UE. -/
  | contentionMismatch
  /-- The contention resolution timer expired. -/
  | contentionTimeout

/-- What the UE does. -/
inductive RaAction
  | stopMonitoringSendMsg3
  | stopMonitoring
  | backoffReselectPreamble
  | retransmitPreamble
  | retransmitMsg3
  | sendAck
  /-- No action is specified for this event. -/
  | nothing
  deriving DecidableEq

/-- Contention-based random access. -/
@[req "REQ-36133-6.2.2.1.1-001" "REQ-36133-6.2.2.1.1-002" "REQ-36133-6.2.2.1.2-001"
  "REQ-36133-6.2.2.1.3-001"]
def cbraAction : RaEvent → RaAction
  | .rarMatch => .stopMonitoringSendMsg3
  | .rarNoMatch | .rarTimeout => .backoffReselectPreamble
  | .msg3Nack => .retransmitMsg3
  | .contentionOk => .sendAck
  | .contentionMismatch | .contentionTimeout => .backoffReselectPreamble

/-- Contention resolution: an ACK on success, a new preamble after the backoff if the identity
does not match or the timer expires. -/
@[req "REQ-36133-6.2.2.1.5-001" "REQ-36133-6.2.2.1.5-002" "REQ-36133-6.2.2.1.6-001"]
theorem cbraAction_contention :
    cbraAction .contentionOk = .sendAck ∧
      cbraAction .contentionMismatch = .backoffReselectPreamble ∧
      cbraAction .contentionTimeout = .backoffReselectPreamble := by
  decide

/-- Non-contention-based random access. `blockedScell` is an SCell without PUSCH to which SRS
carrier based switching is performed: there the preamble is only re-sent after a new PDCCH
order (`pdcchOrder`). -/
@[req "REQ-36133-6.2.2.2.1-001" "REQ-36133-6.2.2.2.1-002" "REQ-36133-6.2.2.2.2-001"]
def cfraAction (blockedScell pdcchOrder : Bool) : RaEvent → RaAction
  | .rarMatch => .stopMonitoring
  | .rarNoMatch | .rarTimeout =>
    if blockedScell && !pdcchOrder then .nothing else .retransmitPreamble
  | _ => .nothing

/-- On the PCell and PSCell an unanswered preamble is re-sent without reselection. -/
theorem cfraAction_unanswered (order : Bool) :
    cfraAction false order .rarTimeout = .retransmitPreamble ∧
      cfraAction false order .rarNoMatch = .retransmitPreamble := by
  cases order <;> decide

/-! ## Release with redirection -/

/-- Bound of the RRC procedure delay of `RRCConnectionRelease`. -/
@[req "REQ-36133-6.3.2.1-006" "REQ-36133-6.3.2.2-004" "REQ-36133-6.3.2.3-006"
  "REQ-36133-6.3.2.4-005"]
def releaseRrcDelayMs : Nat := 110

/-- Redirection to a UTRA FDD cell: RRC delay, 500 ms identification, system information and
random access. -/
@[req "REQ-36133-6.3.2.1-001" "REQ-36133-6.3.2.1-002" "REQ-36133-6.3.2.1-007"]
def redirectUtraFddMs (siMs raMs : Nat) : Nat := releaseRrcDelayMs + 500 + siMs + raMs

/-- Redirection to a GERAN cell: 1 s to identify the BSIC. -/
@[req "REQ-36133-6.3.2.2-001" "REQ-36133-6.3.2.2-002" "REQ-36133-6.3.2.2-005"]
def redirectGeranMs (siMs raMs : Nat) : Nat := releaseRrcDelayMs + 1000 + siMs + raMs

/-- Redirection to UTRA TDD: 500 ms per frequency of `RedirectedCarrierInfo`, up to 4. -/
@[req "REQ-36133-6.3.2.3-001" "REQ-36133-6.3.2.3-002" "REQ-36133-6.3.2.3-007"]
def redirectUtraTddMs (nRedirect siMs raMs : Nat) : Nat :=
  releaseRrcDelayMs + 500 * min nRedirect 4 + siMs + raMs

/-- `Trs` for redirection to NR: from the redirection command, else from `measObjectNR`, else
20 ms if the SSB period is at most 20 ms; otherwise there is no requirement. -/
def redirectTrsMs (commandSmtcMs measObjectSmtcMs : Option Nat) (ssbMs : Nat) : Option Nat :=
  match commandSmtcMs, measObjectSmtcMs with
  | some t, _ => some t
  | none, some t => some t
  | none, none => if ssbMs ≤ 20 then some 20 else none

/-- Kind of target UE for redirection to NR. -/
inductive NrRedirectUe
  | normal
  /-- RedCap UE with one receive branch (FR1 only). -/
  | redCap1Rx
  /-- RedCap UE with two receive branches. -/
  | redCap2Rx

/-- `T_identify-NR` (tables 6.3.2.4-1, 6.3.2.6-1 and 6.3.2.6-2). A RedCap UE with one receive
branch has no FR2 entry. -/
def redirectIdentifyNrMs (ue : NrRedirectUe) (fr2 : Bool) (trsMs : Nat) : Option Nat :=
  match ue, fr2 with
  | .redCap1Rx, false => some (max 680 (12 * trsMs))
  | .redCap1Rx, true => none
  | _, false => some (max 680 (11 * trsMs))
  | _, true => some (max 880 (88 * trsMs))

/-- Redirection to NR: RRC delay, identification, system information and a random access of at
most the SSB to PRACH occasion association period plus 10 ms. -/
@[req "REQ-36133-6.3.2.4-001" "REQ-36133-6.3.2.4-002" "REQ-36133-6.3.2.6-001"
  "REQ-36133-6.3.2.6-002"]
def redirectNrMs (ue : NrRedirectUe) (fr2 : Bool) (trsMs siMs roMs : Nat) : Option Nat :=
  (redirectIdentifyNrMs ue fr2 trsMs).map fun t =>
    releaseRrcDelayMs + t + siMs + (roMs + 10)

/-- A RedCap UE with two receive branches has the same requirement as an ordinary UE. -/
@[req "REQ-36133-6.3.2.6-007"]
theorem redirectNrMs_redCap2Rx (fr2 : Bool) (trs si ro : Nat) :
    redirectNrMs .redCap2Rx fr2 trs si ro = redirectNrMs .normal fr2 trs si ro := by
  cases fr2 <;> rfl

/-- `L1,max`: SMTC occasions that may be lost to DL CCA failures during identification. -/
def redirectL1Max (trsMs : Nat) : Nat := if trsMs ≤ 40 then 8 else 4

/-- Redirection to an NR cell under CCA: identification over `L1 + 11` SMTC periods; if more
than `L1,max` occasions are lost the UE goes to cell selection (`none`). `l2` is the number of
PRACH association periods lost to UL CCA failures. -/
@[req "REQ-36133-6.3.2.5-001" "REQ-36133-6.3.2.5-002" "REQ-36133-6.3.2.5-005"]
def redirectNrCcaMs (rrcMs trsMs l1 siMs roMs l2 : Nat) : Option Nat :=
  if redirectL1Max trsMs < l1 then none
  else some (rrcMs + max 680 ((l1 + 11) * trsMs) + siMs + ((1 + l2) * roMs + 10))

/-- A CCA identification is possible only within the loss budget. -/
theorem redirectNrCcaMs_isSome_iff (rrc trs l1 si ro l2 : Nat) :
    (redirectNrCcaMs rrc trs l1 si ro l2).isSome ↔ l1 ≤ redirectL1Max trs := by
  unfold redirectNrCcaMs
  split <;> simp <;> omega

end FiveGLean.TS36133
