/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Gnb
import FiveGLean.TS38413.Iface.Amf

/-!
# The NG-RAN node and the AMF as machines, and their composition (TS 38.413 clauses 8.5 to 8.8)

`gnb cfg : Machine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut)` and
`amf cfg : Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut)`, connected with
`Machine.connect` (peer `a` is the NG-RAN node, peer `b` the AMF).
-/

namespace FiveGLean.TS38413.Iface

open FiveGLean.Core

/-- The NG-RAN node machine. -/
def gnb (cfg : GnbCfg) : Machine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) := Gnb.machine cfg

/-- The AMF machine. -/
def amf (cfg : AmfCfg) : Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut) := Amf.machine cfg

/-- The two nodes over a link. -/
def link (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) :=
  Machine.connect kind (gnb cg) (amf ca)

/-- Inputs of a net. -/
abbrev NetIn := NetInput GnbEnv AmfEnv

/-- Deliver messages in both directions `n` times (enough to settle a procedure). -/
def settle (n : Nat) : List NetIn :=
  (List.range n).flatMap fun _ => [NetInput.deliverAB, NetInput.deliverBA]

/-- Run a schedule on reliable links; the final net state. -/
def runNet (cg : GnbCfg) (ca : AmfCfg) (is : List NetIn) :=
  ((link .reliable cg ca).run (link .reliable cg ca).init is).1

/-- Same, with the environment outputs. -/
def runNetOut (cg : GnbCfg) (ca : AmfCfg) (is : List NetIn) :=
  (link .reliable cg ca).run (link .reliable cg ca).init is

end FiveGLean.TS38413.Iface
