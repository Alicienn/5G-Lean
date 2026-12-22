/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.UE

/-!
# Scenarios of the E-UTRA UE RRC state machine

Executed traces (N4): attach to an LTE cell, add an NR secondary cell group
(EN-DC, option 3x), then lose the NR leg, recover the LTE leg through the NR
one, or fail a handover.
-/

namespace FiveGLean.TS36331.Tests

open FiveGLean.Core FiveGLean.TS36331

def cfg : Config := { tc := { t300 := 7, t301 := 7, t310 := 5, n310 := 0, t311 := 0, n311 := 0 } }

def m := (machine cfg).toMachine ExpiryOrder.canonical

/-- The state and outputs after a list of inputs from power-on. -/
def run (is : List (TInput Input)) := m.run m.init is

def dl (x : DlMsg) : TInput Input := .input (.dl x true)
def low (x : LowerInd) : TInput Input := .input (.lower x)

/-- Connection establishment followed by security activation and the first
reconfiguration (SRB2 and one DRB). -/
def attached : List (TInput Input) :=
  [.input (.upper .establish), dl .connectionSetup, dl .securityModeCommand,
   dl (.reconfiguration { srb2Add := true, drbToAdd := [0] })]

/-- EN-DC: NR SCG with a split bearer, T316 configured. -/
def endc : List (TInput Input) :=
  attached ++ [dl (.reconfiguration
    { nrConfig := some .setup, nrScg := some { withSync := true }, skCounter := some 0,
      nrRadioBearerConfig1 := some { drbToAdd := [1] }, t316 := some 9 }),
    low .nrPscellChangeDone]

example : (run attached).1.st.rrc = .connected ∧ (run attached).1.st.security = true ∧
    (run attached).1.st.cfg.endc.scg = false := by decide

example : (run endc).1.st.cfg.endc.scg = true ∧ (run endc).1.st.cfg.nr.drbs = [1] ∧
    Output.ul (.reconfigurationComplete true) ∈ (run endc).2 := by decide

/-- A failure of the NR leg is reported through LTE; the LTE connection stays. -/
example : (run (endc ++ [low .nrScgFailure])).1.st.rrc = .connected ∧
    (run (endc ++ [low .nrScgFailure])).1.st.cfg.endc.scgSuspended = true ∧
    Output.ul .scgFailureInformationNr ∈ (run (endc ++ [low .nrScgFailure])).2 := by decide

/-- A failure of the LTE leg is reported through NR (fast MCG link recovery). -/
example : (run (endc ++ [low .rlcMaxRetx])).1.st.mcgSuspended = true ∧
    Output.ul .mcgFailureInformation ∈ (run (endc ++ [low .rlcMaxRetx])).2 := by decide

/-- Losing both legs leads to re-establishment, which releases the NR SCG. -/
example : (run (endc ++ [low .rlcMaxRetx, low .nrScgFailure])).1.st.proc =
      .reestSelecting .otherFailure ∧
    (run (endc ++ [low .rlcMaxRetx, low .nrScgFailure])).1.st.cfg.endc = {} := by decide

/-- Without EN-DC the same RLC failure goes to re-establishment. -/
example : (run (attached ++ [low .rlcMaxRetx, low .eutraCellSelected, dl .reestablishment])).1.st.proc
      = .none ∧
    Output.ul .reestablishmentComplete ∈
      (run (attached ++ [low .rlcMaxRetx, low .eutraCellSelected, dl .reestablishment])).2 := by
  decide

/-- `nr-Config` release removes the NR secondary cell group. -/
example : (run (endc ++ [dl (.reconfiguration { nrConfig := some .release })])).1.st.cfg.endc =
    {} := by decide

/-- A release returns to `RRC_IDLE` with nothing configured. -/
example : (run (endc ++ [dl (.release .other false none)])).1.st = {} := by decide

/-! ## Mobility between LTE and NR -/

def toNr : DlMsg := .mobilityFromEutra { target := .nr }

/-- Handover to NR: the UE leaves E-UTRA once NR reports success. -/
example : (run (attached ++ [dl toNr, low .mobilitySuccess])).1.st = {} := by decide

/-- A failed handover to NR leads to re-establishment in LTE. -/
example : (run (attached ++ [dl toNr, low .mobilityFailure])).1.st.proc =
    .reestSelecting .handoverFailure := by decide

/-- Handover from NR to E-UTRA: connected with security, T304 running until the
random access succeeds. -/
def fromNr : TInput Input := .input (.handoverToEutra .fromOtherRat { srb2Add := true } 2 true)

example : (run [fromNr, low .randomAccessSuccess]).1.st.rrc = .connected ∧
    (run [fromNr, low .randomAccessSuccess]).1.st.security = true ∧
    (run [fromNr, low .randomAccessSuccess]).1.st.incoming = false := by decide

/-! ## Suspend and resume -/

/-- Attached, suspended to `RRC_INACTIVE`, then resuming. -/
def resuming : List (TInput Input) :=
  attached ++ [dl (.release .other true none), .input (.upper .resume)]

example : (run (resuming ++ [dl (.connectionResume false)])).1.st.rrc = .connected ∧
    (run (resuming ++ [dl (.connectionResume false)])).1.st.cfg.eutra.suspended = false ∧
    (run (resuming ++ [dl (.connectionResume false)])).1.st.cfg.eutra.drbs = [0] := by decide

/-- A reject keeps the UE in `RRC_INACTIVE` with its context. -/
example : (run (resuming ++ [dl (.connectionReject 0)])).1.st.rrc = .inactive ∧
    (run (resuming ++ [dl (.connectionReject 0)])).1.st.cfg.eutra.drbs = [0] := by decide

/-- A setup in answer to a resume request starts over. -/
example : (run (resuming ++ [dl .connectionSetup])).1.st.security = false ∧
    Output.upper .resumeFallback ∈ (run (resuming ++ [dl .connectionSetup])).2 := by decide

end FiveGLean.TS36331.Tests
