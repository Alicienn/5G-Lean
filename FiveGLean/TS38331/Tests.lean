/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.UE

/-!
# Executable runs of the UE RRC state machine

Scenarios of clause 5.3 replayed on `ueM` (one tick = 1 ms), with the
`UE-TimersAndConstants` below. Each `#guard` checks the outputs, the RRC state
or the timers after a run.
-/

namespace FiveGLean.TS38331.Tests

open FiveGLean.Core FiveGLean.TS38331

/-- T300 = T301 = T319 = 1000 ms (index 5), T310 = 1000 ms (index 5),
N310 = 2 (index 1), T311 = 3000 ms (index 1), N311 = 1 (index 0). -/
def cfg₀ : Config := ⟨⟨5, 5, 5, 1, 1, 0, 5⟩, fun _ => true⟩

def m := ueM cfg₀ .canonical

def run (is : List (TInput Input)) := m.run m.init is

def inp (i : Input) : TInput Input := .input i
/-- A message sent without AS protection (before AS security activation). -/
def dl (msg : DlMsg) : TInput Input := .input (.dl ⟨msg, false⟩ true)
/-- A message sent with AS protection (after AS security activation). -/
def dls (msg : DlMsg) : TInput Input := .input (.dl ⟨msg, true⟩ true)
def ticks (n : Nat) : List (TInput Input) := List.replicate n .tick

/-- Establishment request for access category 3 (`mo-Signalling` cause 3),
allowed by the barring check. -/
def establish : TInput Input := inp (.upper (.establish 3 3 true))
/-- SRB2 and DRB 1 (index 0). -/
def rbFull : RadioBearerConfig := { srb2Add := true, drbToAdd := [0] }

def connectedRun : List (TInput Input) :=
  [establish, dl (.rrcSetup {}), dl .securityModeCommand, dls (.rrcReconfiguration rbFull none)]

-- Nominal establishment, security activation and bearer setup.
#guard (run connectedRun).2 ==
  [.ul (.rrcSetupRequest 3), .ul .rrcSetupComplete, .upper .connected,
   .ul .securityModeComplete, .ul .rrcReconfigurationComplete]
#guard (run connectedRun).1.st.rrc == .connected
#guard (run connectedRun).1.st.security
#guard (run connectedRun).1.st.bearers == { srb1 := true, srb2 := true, drbs := [0] }
-- T300 was started and is stopped by RRCSetup.
#guard (run [establish]).1.timers.remaining .t300 == some 1000
#guard (run [establish, dl (.rrcSetup {})]).1.timers.remaining .t300 == none

-- T300 expires after exactly 1000 ms: establishment failure, still RRC_IDLE.
#guard (run (establish :: ticks 999)).2 == [.ul (.rrcSetupRequest 3)]
#guard (run (establish :: ticks 1000)).2 ==
  [.ul (.rrcSetupRequest 3), .upper .establishmentFailure]
#guard (run (establish :: ticks 1000)).1.st == {}

-- RRCReject with waitTime 2 s (index 1): T302 runs, new attempts of category 3
-- are barred, category 2 (emergency) is not, and barring is alleviated at expiry.
def rejected : List (TInput Input) := [establish, dl (.rrcReject (some 1))]
#guard (run rejected).1.timers.remaining .t302 == some 2000
#guard (run (rejected ++ [establish])).2.getLast? == some (.upper .accessBarred)
#guard (run (rejected ++ [inp (.upper (.establish 2 0 true))])).2.getLast? ==
  some (.ul (.rrcSetupRequest 0))
#guard (run (rejected ++ ticks 2000)).2.getLast? == some (.upper .barringAlleviated)

-- Failed integrity check of SecurityModeCommand: SecurityModeFailure, no security.
#guard (run [establish, dl (.rrcSetup {}), .input (.dl ⟨.securityModeCommand, false⟩ false)]).2.getLast?
  == some (.ul .securityModeFailure)
#guard !(run [establish, dl (.rrcSetup {}), .input (.dl ⟨.securityModeCommand, false⟩ false)]).1.st.security

-- Reconfiguration with sync before security: unable to comply, RRC_IDLE.
#guard (run [establish, dl (.rrcSetup {}), dl (.rrcReconfiguration {} (some 0))]).1.st == {}

-- Release with suspendConfig (T380 = 5 min, index 0): RRC_INACTIVE with the
-- context stored; resume restores the bearers.
def suspendCfg : SuspendConfig := ⟨some 0, 3⟩
def inactiveRun := connectedRun ++ [dls (.rrcRelease (some suspendCfg) none)]
#guard (run inactiveRun).1.st.rrc == .inactive
#guard (run inactiveRun).1.st.inactive.isSome
#guard (run inactiveRun).1.timers.remaining .t380 == some 300000
def resumedRun := inactiveRun ++ [inp (.upper (.resume 3 4 true)), dls (.rrcResume {})]
#guard (run resumedRun).1.st.rrc == .connected
#guard (run resumedRun).1.st.bearers == { srb1 := true, srb2 := true, drbs := [0] }
#guard (run resumedRun).2.drop 6 ==
  [.ul (.rrcResumeRequest 4), .upper .resumed, .ul .rrcResumeComplete]

-- T380 expiry triggers a resume with cause rna-Update; T319 expiry then sends
-- the UE to RRC_IDLE with release cause 'RRC Resume failure'.
#guard (run (inactiveRun ++ ticks 300000)).2.getLast? ==
  some (.ul (.rrcResumeRequest resumeCauseRnaUpdate))
#guard (run (inactiveRun ++ ticks 301000)).2.getLast? ==
  some (.upper (.released .rrcResumeFailure))
#guard (run (inactiveRun ++ ticks 301000)).1.st == {}

-- Resume answered by RRCSetup: fallback, then connected without security.
#guard (run (inactiveRun ++ [inp (.upper (.resume 3 4 true)), dl (.rrcSetup {})])).2.drop 7 ==
  [.upper .fallback, .ul .rrcSetupComplete, .upper .connected]
#guard !(run (inactiveRun ++ [inp (.upper (.resume 3 4 true)), dl (.rrcSetup {})])).1.st.security

-- Radio link failure: N310 = 2 out-of-sync indications start T310 (1000 ms); at
-- its expiry the UE re-establishes (security and SRB2/DRB present).
def oos : TInput Input := inp (.lower .outOfSync)
#guard (run (connectedRun ++ [oos])).1.timers.remaining .t310 == none
#guard (run (connectedRun ++ [oos, oos])).1.timers.remaining .t310 == some 1000
#guard (run (connectedRun ++ [oos, oos, inp (.lower .inSync)])).1.timers.remaining .t310 == none
def rlfRun := connectedRun ++ [oos, oos] ++ ticks 1000
#guard (run rlfRun).1.st.proc == .reestSelecting .otherFailure
#guard (run rlfRun).1.timers.remaining .t311 == some 3000
#guard (run rlfRun).1.st.bearers.suspended
-- Suitable cell found: RRCReestablishmentRequest, then RRCReestablishment.
def reestRun := rlfRun ++ [inp (.lower (.cellSelected true)), dl (.rrcReestablishment 2)]
#guard (run reestRun).2.drop 5 ==
  [.ul (.rrcReestablishmentRequest .otherFailure), .ul .rrcReestablishmentComplete]
#guard (run reestRun).1.st.proc == .none
-- The first reconfiguration after re-establishment resumes SRB2 and the DRBs.
#guard !(run (reestRun ++ [dls (.rrcReconfiguration {} none)])).1.st.bearers.suspended
-- No suitable cell within T311: RRC_IDLE with 'RRC connection failure'.
#guard (run (rlfRun ++ ticks 3000)).2.getLast? ==
  some (.upper (.released .rrcConnectionFailure))
-- Radio link failure before security activation: RRC_IDLE with cause 'other'.
#guard (run ([establish, dl (.rrcSetup {}), oos, oos] ++ ticks 1000)).2.getLast? ==
  some (.upper (.released .other))

-- Handover: reconfiguration with sync starts T304 (ms50, index 0); random
-- access success stops it; otherwise its expiry triggers re-establishment with
-- cause handoverFailure.
def hoRun := connectedRun ++ [dls (.rrcReconfiguration {} (some 0))]
#guard (run hoRun).1.timers.remaining .t304 == some 50
#guard (run (hoRun ++ [inp (.lower .randomAccessSuccess)] ++ ticks 50)).1.st.proc == .none
#guard (run (hoRun ++ ticks 50)).1.st.proc == .reestSelecting .handoverFailure

-- Release without suspendConfig with waitTime 16 s (index 15).
#guard (run (connectedRun ++ [dls (.rrcRelease none (some 15))])).1.timers.remaining .t302
  == some 16000
#guard (run (connectedRun ++ [dls (.rrcRelease none (some 15))])).1.st == {}

-- Replay of an observed trace and localisation of a divergence.
def observed : List (TInput Input × List Output) :=
  [(establish, [.ul (.rrcSetupRequest 3)]),
   (dl (.rrcSetup {}), [.ul .rrcSetupComplete, .upper .connected])]
#guard (m.replay m.init observed).isSome
#guard m.firstDivergence m.init [(establish, [.ul (.rrcSetupRequest 3)]), (dl (.rrcSetup {}), [])]
  == some 1

-- RNA update barred by the barring draw: pendingRNA-Update is set and nothing
-- is sent; when T302 later expires, the RNA update is resumed.
def cfgBarred : Config := ⟨cfg₀.tc, fun now => now ≥ 301000⟩
def mB := ueM cfgBarred .canonical
def runB (is : List (TInput Input)) := mB.run mB.init is
#guard (runB (inactiveRun ++ ticks 300000)).1.st.pendingRnaUpdate
#guard (runB (inactiveRun ++ ticks 300000)).1.st.proc == .none
-- With T302 running (waitTime 1 s, index 0) when the release arrives, T302
-- expiry alleviates barring and triggers the pending RNA update.
def inactiveWait := connectedRun ++ [dls (.rrcRelease (some ⟨some 0, 3⟩) (some 0))]
#guard (runB inactiveWait).1.timers.remaining .t302 == some 1000
#guard (runB inactiveWait).2.getLast? == some (.upper .suspended)

-- An RNA update rejected with waitTime: no barring indication to upper layers
-- (not their request), pendingRNA-Update set.
def rnaRejected := inactiveRun ++ ticks 300000 ++ [dl (.rrcReject (some 0))]
#guard (run rnaRejected).1.st.pendingRnaUpdate
#guard (run rnaRejected).2.drop 7 == []
#guard (run (rnaRejected ++ ticks 1000)).2.drop 7 ==
  [.upper .barringAlleviated, .ul (.rrcResumeRequest resumeCauseRnaUpdate)]

-- Release with suspendConfig in response to a resume request: back to
-- RRC_INACTIVE with the stored bearers.
def resumeReleased := inactiveRun ++ [inp (.upper (.resume 3 4 true)),
  dls (.rrcRelease (some ⟨none, 5⟩) none)]
#guard (run resumeReleased).1.st.rrc == .inactive
#guard ((run resumeReleased).1.st.inactive.map (·.bearers.drbs)) == some [0]

-- Unable to comply with a reconfiguration (SRB2 and a DRB set up): re-establishment
-- with cause reconfigurationFailure.
#guard (run (connectedRun ++ [.input (.dl ⟨.rrcReconfiguration {} none, true⟩ false)])).1.st.proc ==
  .reestSelecting .reconfigurationFailure
-- Unable to comply before AS security: RRC_IDLE with cause 'other'.
#guard (run [establish, dl (.rrcSetup {}), .input (.dl ⟨.rrcReconfiguration {} none, false⟩ false)]).2.getLast?
  == some (.upper (.released .other))

-- AS protection (clause 5.3.1.2): a protected reconfiguration that the UE cannot
-- decipher (no AS security) is discarded, so no SRB2 or DRB is set up.
#guard (run [establish, dl (.rrcSetup {}), dls (.rrcReconfiguration rbFull none)]).1.st.bearers ==
  { srb1 := true }
#guard (run [establish, dl (.rrcSetup {}), dls (.rrcReconfiguration rbFull none)]).2.length == 3
-- An unprotected reconfiguration after AS security activation fails the
-- integrity check: re-establishment.
#guard (run (connectedRun ++ [dl (.rrcReconfiguration {} none)])).1.st.proc ==
  .reestSelecting .otherFailure
-- An unprotected release after AS security activation is not acted upon.
#guard (run (connectedRun ++ [dl (.rrcRelease none none)])).1.st.rrc == .connected
-- A protected release before AS security activation is discarded; an
-- unprotected one releases the connection.
#guard (run [establish, dl (.rrcSetup {}), dls (.rrcRelease none none)]).1.st.rrc == .connected
#guard (run [establish, dl (.rrcSetup {}), dl (.rrcRelease none none)]).1.st == {}

-- RRCResume failing the integrity check (clause 5.3.13.5): RRC_IDLE with cause
-- 'RRC Resume failure'.
#guard (run (inactiveRun ++ [inp (.upper (.resume 3 4 true)), .input (.dl ⟨.rrcResume {}, true⟩ false)])).2.getLast?
  == some (.upper (.released .rrcResumeFailure))
-- Integrity failure with AS security but without SRB2 and a DRB (clause
-- 5.3.7.1): RRC_IDLE with cause 'RRC connection failure', no re-establishment.
#guard (run [establish, dl (.rrcSetup {}), dl .securityModeCommand, inp (.lower .integrityFailure)]).2.getLast?
  == some (.upper (.released .rrcConnectionFailure))

-- Release with suspendConfig while T310 runs: T310 is stopped, so it cannot
-- declare a radio link failure after the resume (AMB-3833101).
def staleRun := connectedRun ++ [oos, oos, dls (.rrcRelease (some suspendCfg) none),
  inp (.upper (.resume 3 4 true)), dls (.rrcResume {})] ++ ticks 1000
#guard (run (connectedRun ++ [oos, oos, dls (.rrcRelease (some suspendCfg) none)])).1.timers.remaining
  .t310 == none
#guard (run staleRun).1.st.proc == .none
#guard (run staleRun).1.st.rrc == .connected

-- T304 expiry: the UE reverts to the radio bearers of the source cell.
def hoFail := connectedRun ++ [dls (.rrcReconfiguration { drbToAdd := [1] } (some 0))]
#guard (run hoFail).1.st.bearers.drbs == [0, 1]
#guard (run (hoFail ++ ticks 50)).1.st.bearers.drbs == [0]
-- Without SRB2 and a DRB in the source cell, handover failure leads to
-- RRC_IDLE, not to re-establishment.
#guard (run ([establish, dl (.rrcSetup {}), dl .securityModeCommand,
    dls (.rrcReconfiguration {} (some 0))] ++ ticks 50)).1.st == {}

-- Cell reselection while T300 runs, or while T302 runs in RRC_IDLE: RRC_IDLE.
#guard (run [establish, inp (.lower .cellReselected)]).2.getLast? ==
  some (.upper (.released .rrcConnectionFailure))
#guard (run (rejected ++ [inp (.lower .cellReselected)])).1.timers.remaining .t302 == none

-- Paging: a matching I-RNTI resumes with cause mt-Access, a matching upper
-- layer identity releases an inactive UE.
#guard (run (inactiveRun ++ [inp (.lower (.paging true false))])).2.getLast? ==
  some (.ul (.rrcResumeRequest resumeCauseMtAccess))
#guard (run (inactiveRun ++ [inp (.lower (.paging false true))])).2.drop 6 ==
  [.upper .paged, .upper (.released .other)]
#guard (run [inp (.lower (.paging false true))]).2 == [.upper .paged]

-- T312 (ms50, index 1) starts only while T310 runs; its expiry is a radio link
-- failure and stops T310.
def t312Run := connectedRun ++ [oos, oos, inp (.lower (.t312Report 1))]
#guard (run (connectedRun ++ [inp (.lower (.t312Report 1))])).1.timers.remaining .t312 == none
#guard (run t312Run).1.timers.remaining .t312 == some 50
#guard (run (t312Run ++ ticks 50)).1.st.proc == .reestSelecting .otherFailure
#guard (run (t312Run ++ ticks 50)).1.timers.remaining .t310 == none

-- Fast MCG link recovery: T316 (ms50, index 0) and MCGFailureInformation; at
-- its expiry the UE re-establishes.
def mcgRun := connectedRun ++ [inp (.lower (.mcgRecovery (some 0))),
  inp (.lower .randomAccessProblem)]
#guard (run mcgRun).2.getLast? == some (.ul .mcgFailureInformation)
#guard (run mcgRun).1.st.proc == .none
#guard (run mcgRun).1.timers.remaining .t316 == some 50
#guard (run (mcgRun ++ ticks 50)).1.st.proc == .reestSelecting .otherFailure

-- Small data transmission: T319a (ms100, index 0) guards the resume; its expiry
-- and an RLC failure make the resume fail.
def sdtRun := inactiveRun ++ [inp (.upper (.resumeSdt 3 4 true 0))]
#guard (run sdtRun).1.timers.remaining .t319a == some 100
#guard (run (sdtRun ++ ticks 100)).2.getLast? == some (.upper (.released .rrcResumeFailure))
#guard (run (sdtRun ++ [inp (.lower .rlcMaxRetx)])).2.getLast? ==
  some (.upper (.released .rrcResumeFailure))

-- Release requested by upper layers.
#guard (run (connectedRun ++ [inp (.upper .release)])).1.st == {}

end FiveGLean.TS38331.Tests
