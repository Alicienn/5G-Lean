/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.System

/-!
# Executable runs of the UE and the gNB connected over the radio interface

Scenarios of clause 5.3 replayed on `system`: the nominal connection setup
with early bearer establishment (REQ-38331-5.3.1.1-002), a failed security
activation, a lost `SecurityModeCommand`, and suspension followed by resumption.
-/

namespace FiveGLean.TS38331.SystemTests

open FiveGLean.Core FiveGLean.TS38331

/-- The configuration of `FiveGLean.TS38331.Tests`. -/
def cfg₀ : Config := ⟨⟨5, 5, 5, 1, 1, 0, 5⟩, fun _ => true⟩

def sys := system .lossy cfg₀ .canonical

def run (is : List (NetInput UEEnv GEnv)) := (sys.run sys.init is).1

def ue (is : List (NetInput UEEnv GEnv)) : UE := (run is).a.1.st
def gnb (is : List (NetInput UEEnv GEnv)) : GNB := (run is).b

/-- SRB2 and DRB 1 (index 0). -/
def rbFull : RadioBearerConfig := { srb2Add := true, drbToAdd := [0] }

/-- Establishment: request, `RRCSetup`, `RRCSetupComplete`. -/
def setup : List (NetInput UEEnv GEnv) :=
  [.envA (.upper (.establish 3 3 true)), .deliverAB, .deliverBA, .deliverAB]

#guard (gnb setup).phase == .connected
#guard (ue setup).rrc == .connected

/-- Security activation and bearer establishment sent together, before the
confirmation of the security activation (REQ-38331-5.3.1.1-002). -/
def secured : List (NetInput UEEnv GEnv) :=
  setup ++ [.envB .ueContextReady, .envB (.reconfigure rbFull none), .deliverBA, .deliverBA,
    .deliverAB, .deliverAB]

#guard decide (Aligned (run secured))
#guard (ue secured).bearers == { srb1 := true, srb2 := true, drbs := [0] }
#guard (gnb secured).view == { srb1 := true, srb2 := true, drbs := [0] }

-- A further reconfiguration adding DRB 2 and releasing nothing.
#guard decide (Aligned (run (secured ++ [.envB (.reconfigure { drbToAdd := [1] } none),
  .deliverBA, .deliverAB])))
#guard (ue (secured ++ [.envB (.reconfigure { drbToAdd := [1] } none), .deliverBA,
  .deliverAB])).bearers.drbs == [0, 1]
-- Releasing every DRB without releasing the connection is refused by the gNB.
#guard (run (secured ++ [.envB (.reconfigure { drbToRelease := [0] } none)])).ba == []

-- The integrity check of SecurityModeCommand fails: the UE answers with
-- SecurityModeFailure, discards the protected reconfiguration it cannot
-- decipher, and the gNB releases the connection.
def smcFails : List (NetInput UEEnv GEnv) :=
  setup ++ [.envB .ueContextReady, .envB (.reconfigure rbFull none), .envA (.check false),
    .deliverBA, .deliverBA]
#guard !(ue smcFails).security
#guard (ue smcFails).bearers == { srb1 := true }
#guard (ue (smcFails ++ [.envA (.check true), .deliverAB, .deliverBA])) == {}
#guard (gnb (smcFails ++ [.deliverAB])) == {}

-- SecurityModeCommand lost on a lossy link: the reconfiguration is discarded.
def smcLost : List (NetInput UEEnv GEnv) :=
  setup ++ [.envB .ueContextReady, .envB (.reconfigure rbFull none), .loseBA, .deliverBA]
#guard (ue smcLost).bearers == { srb1 := true }
#guard !(ue smcLost).security

-- Suspension and resumption: both sides agree again on the stored bearers.
def resumed : List (NetInput UEEnv GEnv) :=
  secured ++ [.envB (.release (some ⟨none, 2⟩)), .deliverBA, .envA (.upper (.resume 3 4 true)),
    .deliverAB, .deliverBA, .deliverAB]
#guard (ue (secured ++ [.envB (.release (some ⟨none, 2⟩)), .deliverBA])).rrc == .inactive
#guard (gnb (secured ++ [.envB (.release (some ⟨none, 2⟩))])).phase == .inactive
#guard decide (Aligned (run resumed))
#guard (ue resumed).bearers.drbs == [0]

-- A suspension is refused while a reconfiguration is in progress, so that the
-- stored context is the configuration of the UE; after the reconfiguration
-- completes, suspension and resumption keep both sides aligned.
def twoDrbs := secured ++ [.envB (.reconfigure { drbToAdd := [1] } none), .deliverBA, .deliverAB]
def raced := twoDrbs ++ [.envB (.reconfigure { drbToRelease := [1] } none),
  .envB (.release (some ⟨none, 2⟩))]
#guard (run raced).ba.length == 1
#guard decide (Aligned (run (raced ++ [.deliverBA, .deliverAB, .envB (.release (some ⟨none, 2⟩)),
  .deliverBA, .envA (.upper (.resume 3 4 true)), .deliverAB, .deliverBA, .deliverAB])))
#guard (gnb (raced ++ [.deliverBA, .deliverAB, .envB (.release (some ⟨none, 2⟩)),
  .deliverBA, .envA (.upper (.resume 3 4 true)), .deliverAB, .deliverBA, .deliverAB])).view.drbs == [0]

-- A lost RRCReconfigurationComplete leaves the reconfiguration pending: the gNB
-- sends no further reconfiguration until it releases the connection.
def completeLost := secured ++ [.envB (.reconfigure { drbToAdd := [1] } none), .deliverBA, .loseAB]
#guard (gnb completeLost).pending == some { drbToAdd := [1] }
#guard (run (completeLost ++ [.envB (.reconfigure { drbToAdd := [2] } none)])).ba == []
#guard (ue (completeLost ++ [.envB (.release none), .deliverBA])) == {}

-- SecurityModeCommand lost: the gNB releases the connection without protection
-- (REQ-38331-5.3.1.1-003).
#guard (ue (smcLost ++ [.envB (.release none), .deliverBA])) == {}

-- Release in answer to a resume request, protected with the restored keys.
#guard (ue (secured ++ [.envB (.release (some ⟨none, 2⟩)), .deliverBA,
  .envA (.upper (.resume 3 4 true)), .deliverAB, .loseBA, .envB (.release none), .deliverBA])) == {}

end FiveGLean.TS38331.SystemTests
