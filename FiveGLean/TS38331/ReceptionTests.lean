/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Dedicated

/-!
# Executable runs of the UE with its dedicated configuration

A connection is set up, a reconfiguration configures a logical channel, a
radio bearer and a measurement, then the radio link fails or the connection is
released: the checks read the dedicated configuration after each step.
-/

namespace FiveGLean.TS38331.ReceptionTests

open FiveGLean.Core FiveGLean.TS38331 FiveGLean.TS38331.Dedicated

def cfg₀ : Config := ⟨⟨5, 5, 5, 1, 1, 0, 5⟩, fun _ => true⟩

/-- The context of clause 5.3.5.3 for a UE in NR connected to 5GC. -/
def rc (s : State) : Reception.Ctx :=
  { cellGroup := ⟨s.ue.security, false, true, false, false, false, false, false, false⟩
    rbc := ⟨s.ue.security, false, false, false, false, false, .master, [], []⟩
    mrdc := ⟨.nr, false, false, true, false, false, false, false, false, false, [], false, false⟩ }

def env (s : State) : Env :=
  { reception := rc s, cell := { base := { reception := rc s } }, answer := { ncc := 1 },
    resume := { reception := rc s } }

def m := (machine cfg₀ env).toMachine .canonical

def run (is : List (TInput In)) := (m.run m.init is).1.st

def inp (i : Input) : TInput In := .input (.other i)

/-- Establishment, `RRCSetup`, security activation. -/
def connected : List (TInput In) :=
  [inp (.upper (.establish 3 3 true)), inp (.dl ⟨.rrcSetup {}, false⟩ true),
    inp (.dl ⟨.securityModeCommand, false⟩ true)]

/-- A reconfiguration with a logical channel for DRB 1, the DRB itself, one
measurement object, one reporting configuration and one measurement identity. -/
def reconfiguration : Reception.Message :=
  { masterCellGroup := some { rlcAddMod := [{ lcid := 4, served := .drb 0 }] }
    radioBearerConfig := some
      { srbAddMod := [{ id := 2 }]
        drbAddMod := [{ id := 0, pdcp := some {}, sdap := some { pduSession := 1 } }] }
    measConfig := some
      { objectAddMod := [{ id := 1, rat := .nr false }]
        reportAddMod := [{ id := 2, type := .periodical }]
        measIdAddMod := [⟨3, 1, 2⟩] } }

def configured : List (TInput In) :=
  connected ++ [.input (.reconfiguration reconfiguration true true)]

#guard (run configured).ue.bearers == { srb1 := true, srb2 := true, drbs := [0] }
#guard (run configured).cfg.mcg.bearers.map (·.lcid) == [4]
#guard (run configured).cfg.bearers.drbs.map (·.id) == [0]
#guard (run configured).cfg.meas.measIds == [⟨3, 1, 2⟩]

-- A reconfiguration that the UE cannot comply with changes nothing and starts
-- re-establishment.
def rejected : List (TInput In) :=
  configured ++ [.input (.reconfiguration { nas := [7] } true false)]

#guard (run rejected).cfg.meas.measIds == [⟨3, 1, 2⟩]
#guard (run rejected).ue.proc == .reestSelecting .reconfigurationFailure

-- The initiation released the MCG SCells and reset the MAC; a selected cell then
-- answers, and SRB1 is re-established by the UE machine.
def recovered : List (TInput In) :=
  rejected ++ [inp (.lower (.cellSelected true)),
    inp (.dl ⟨.rrcReestablishment 1, false⟩ true)]

#guard (run rejected).cfg.suspended.drbs == [0]
#guard (run recovered).ue.proc == .none
#guard (run recovered).cfg.suspended.drbs == [0]
#guard (run recovered).cfg.meas.measIds == [⟨3, 1, 2⟩]

-- A radio link failure of the MCG stores its cause and starts
-- re-establishment.
def failed : List (TInput In) := configured ++ [inp (.lower .rlcMaxRetx)]

#guard (run failed).cfg.rlfReport.rlfCause == some .rlcMaxNumRetx
#guard (run failed).ue.proc == .reestSelecting .otherFailure

-- Release: RRC_IDLE and no radio configuration left; the measurement identity,
-- which is not conditional, stays (clause 5.3.11).
def released : List (TInput In) := configured ++ [inp (.dl ⟨.rrcRelease none none, true⟩ true)]

#guard (run released).ue.rrc == .idle
#guard (run released).cfg.mcg.bearers == []
#guard (run released).cfg.meas.measIds == [⟨3, 1, 2⟩]

-- Suspension suspends the bearers; the resume keeps the stored context and the
-- answer resumes them.
def suspended : List (TInput In) :=
  configured ++ [inp (.dl ⟨.rrcRelease (some { t380 := none, nextHopChainingCount := 0 }) none, true⟩ true)]

def resumed : List (TInput In) :=
  suspended ++ [inp (.upper (.resume 3 3 true)),
    .input (.resume {} true true)]

#guard (run suspended).ue.rrc == .inactive
#guard (run suspended).cfg.suspended.drbs == [0]
#guard (run resumed).ue.rrc == .connected
#guard (run resumed).cfg.suspended.drbs == []
#guard (run resumed).cfg.mcg.bearers.map (·.lcid) == [4]

end FiveGLean.TS38331.ReceptionTests
