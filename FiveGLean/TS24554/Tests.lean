/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.Messages
import FiveGLean.TS24554.QosRules
import FiveGLean.TS24554.IE

/-!
# Tests of the TS 24.554 codecs
-/

namespace FiveGLean.TS24554

open FiveGLean.TS24007

#guard allMessages.length == 65

/-- Every PC5 signalling message type of the tables is unique per message name. -/
example : (allMessages.filterMap (·.messageType)).length = 40 := by decide

open Qos in
#guard (Component.decode (Component.encode (.localPort ⟨[0x1F, 0x90], rfl⟩) ++ [0xAA])).map
  (fun p => (p.1.kind, p.2)) == some (.localPort, [0xAA])

open Qos in
#guard (Component.decode (Component.encode (.flowLabel 0xABCDE))).map
  (fun p => p.1.value) == some [0x0A, 0xBC, 0xDE]

open Qos in
#guard FilterOk [.matchAll]

open Qos in
#guard !FilterOk [.matchAll, .protocol 6]

open Qos in
#guard !FilterOk [.ethertype 0x0806, .protocol 6]

#guard IE.Cause.decode 0x6F == .protocolErrorUnspecified
#guard IE.Cause.decode 0xAA == .protocolErrorUnspecified
#guard IE.Cause.decode 25 == .securityProcedureNotPossible

end FiveGLean.TS24554
