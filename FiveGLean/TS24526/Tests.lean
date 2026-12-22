/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Proofs
import FiveGLean.TS24526.Policy
import FiveGLean.TS24526.Eps

/-!
# TS 24.526: executable examples

A small URSP: an IMS rule (connection capability IMS), a rule for one FQDN that prefers a
slice, and the default rule.
-/

namespace FiveGLean.TS24526.Tests

open FiveGLean.Core FiveGLean.TS24526
open FiveGLean.TS24501.IE

def dnnIms : Bytes := [3, 105, 109, 115]
def dnnNet : Bytes := [8, 105, 110, 116, 101, 114, 110, 101, 116]

def rsd (p : UInt8) (comps : List RsdComp) : Rsd := ⟨p, comps, none⟩

def imsRule : Rule := ⟨1, [.connCaps [1]], none, [rsd 1 [.dnn dnnIms, .pduType .ipv4v6]], some true⟩

def videoRule : Rule :=
  ⟨2, [.fqdn [118, 105, 100]], none,
    [rsd 1 [.snssai (.sst 2), .dnn dnnNet], rsd 2 [.nonSeamlessOffload]], none⟩

def defaultRule : Rule := ⟨255, [.matchAll], none, [rsd 1 [.dnn dnnNet]], none⟩

def ursp : List Rule := [defaultRule, videoRule, imsRule]

#guard validUrsp ursp
#guard !validUrsp (ursp ++ [defaultRule])

/- Encoding and decoding. -/
#guard (decodeUrsp (encodeUrsp ursp)).toOption == some ursp
/- The default rule on the wire: length, precedence 255, match-all descriptor, then one
route selection descriptor with the DNN. -/
#guard encodeUrsp [defaultRule] =
  [0, 22, 255, 0, 1, 1, 0, 16, 0, 14, 1, 0, 11, 4, 9] ++ dnnNet

def env (app : AppInfo) (nas : Nas := fun _ => none) (x : Ctx := {}) : Env :=
  { ctx := x, app := app, re := fun _ _ => false, sessions := [], nas := nas, localRoute := none }

/- IMS traffic gets a new session on the IMS DNN. -/
#guard (env { connCaps := [1] }).select (stagesUe ursp) =
  some (.new ⟨none, none, some dnnIms, some .ipv4v6, none, false, none, none⟩)

/- Video traffic: the slice is not allowed, so the offload descriptor is used when it can. -/
#guard (env { fqdns := [[118, 105, 100]] } (x := { nsoAvailable := true })).select
  (stagesUe ursp) = some .offload

/- Video traffic with the slice allowed asks for the slice. -/
#guard (env { fqdns := [[118, 105, 100]] } (x := { allowed := [.sst 2] })).select
  (stagesUe ursp) =
  some (.new ⟨none, some (.sst 2), some dnnNet, none, none, false, none, none⟩)

/- Other traffic uses the default rule, and fails if the network refuses it. -/
#guard (env {}).select (stagesUe ursp) =
  some (.new ⟨none, none, some dnnNet, none, none, false, none, none⟩)
#guard (env {} (nas := fun _ => some .other)).select (stagesUe ursp) = none

/- Reception order does not matter. -/
#guard (env { connCaps := [1] }).select (stagesUe ursp.reverse) =
  (env { connCaps := [1] }).select (stagesUe ursp)

#guard enforcementReport true imsRule = some [1]

/- Under the literal reading of "component type" (AMB-2460), an IPv4 and an IPv6 destination
in one descriptor never match traffic that has one destination. -/
#guard !tdMatches (fun _ _ => false) { ipv4Dst := some [10, 0, 0, 1] }
  [.ipv4 [10, 0, 0, 1] [255, 255, 255, 255], .ipv6 (List.replicate 16 0) 64]

end FiveGLean.TS24526.Tests
