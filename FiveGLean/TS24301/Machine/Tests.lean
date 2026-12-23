/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Machine.System

/-!
# Scenarios of the connected UE and MME machines

Executable runs of `system`: the attach, the loss of a message and its retransmission, and the
divergence after a lost ATTACH COMPLETE with its recovery at the next tracking area update.
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Core

/-- The system with default timers and the canonical order of simultaneous expiries. -/
def testSystem : Machine Sys SysInput (Empty ⊕ Empty) :=
  system ueDefaults ExpiryOrder.canonical mmeDefaults ExpiryOrder.canonical

def runSys (is : List SysInput) : Sys := (testSystem.run testSystem.init is).1

def ueCmd (c : UeCmd) : SysInput := .envA (.input c)

def mmeCmd (c : MmeCmd) : SysInput := .envB (.input c)

def mmeTicks (n : Nat) : List SysInput := List.replicate n (.envB .tick)

/-- Attach up to the ATTACH ACCEPT received by the UE; the ATTACH COMPLETE is still in the
channel. -/
def acceptedByUe : List SysInput :=
  [ueCmd .attach, .deliverAB 0, .deliverBA 0, .deliverAB 1, .deliverBA 1, .deliverAB 2,
    mmeCmd (.acceptAttach 5), .deliverBA 2]

/-- The complete attach. -/
def attached : List SysInput := acceptedByUe ++ [.deliverAB 3]

#guard (runSys attached).a.st.emm == .registered
#guard (runSys attached).b.st.emm == .registered
#guard (runSys attached).a.st.bearers == [⟨5, none⟩]
#guard (runSys attached).b.st.bearers == [⟨5, none⟩]

/- The first AUTHENTICATION REQUEST is lost: T3460 sends it again and the attach goes on. -/
#guard (runSys ([ueCmd .attach, .deliverAB 0] ++ mmeTicks 6)).sentBA ==
  [.authRequest .valid, .authRequest .valid]
#guard (runSys ([ueCmd .attach, .deliverAB 0] ++ mmeTicks 6 ++ [.deliverBA 1, .deliverAB 1])).b.st.emm
  == .securing

/- A duplicated ATTACH ACCEPT does not add a second bearer. -/
#guard (runSys (attached ++ [.deliverBA 2, .deliverBA 2])).a.st.bearers == [⟨5, none⟩]

/-- ATTACH COMPLETE is lost and the MME gives up after the fifth expiry of T3450: it is
deregistered while the UE believes it is registered. -/
def diverged : List SysInput := acceptedByUe ++ mmeTicks 30

#guard (runSys diverged).a.st.emm == .registered
#guard (runSys diverged).b.st.emm == .deregistered
#guard (runSys diverged).b.st.bearers == []

/-- At its next tracking area update the UE is rejected with cause #10 and attaches again. -/
def recovered : List SysInput :=
  diverged ++ [ueCmd .newTrackingArea]

/- The TRACKING AREA UPDATE REQUEST is the fifth message of the UE, the reject with cause #10 the
eighth of the MME (accept and four retransmissions included). -/
#guard (runSys recovered).sentAB.length == 5
#guard (runSys (recovered ++ [.deliverAB 4])).sentBA.getLast? == some (.tauReject 10)
#guard (runSys (recovered ++ [.deliverAB 4, .deliverBA 7])).a.st.emm == .attaching
#guard (runSys (recovered ++ [.deliverAB 4, .deliverBA 7])).a.st.bearers == []

/- ATTACH REJECT with cause #7 "EPS services not allowed" ends the attach and the UE does not
try again with this USIM. -/
#guard (runSys [ueCmd .attach, .deliverAB 0, .deliverBA 0, .deliverAB 1, .deliverBA 1,
  .deliverAB 2, mmeCmd (.rejectAttach 7), .deliverBA 2, ueCmd .attach]).a.st.emm == .deregistered

end FiveGLean.TS24301.Machine
