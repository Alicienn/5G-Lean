/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.EndToEnd
import FiveGLean.TS23558.Architecture

/-!
# TS 23.558: an executed scenario

An EAS registers at an EES, the EES at the ECS; the EEC of a UE is provisioned, discovers the
EAS, and the application context is later relocated to a second EAS.
-/

namespace FiveGLean.TS23558.Tests

open FiveGLean.TS23558

def here : Location := { cell := "c1" }

def area : ServiceArea := { topo := some { cells := ["c1"] } }

def eas1 : EasProfile := { key := { easId := "game", endpoint := "s1" }, area }

def easRegs : EasRegistry :=
  (registerEas [] { profile := eas1, authorized := true } (some 100)).map (·.1) |>.getD []

def eesProfile : EesProfile := { eesId := "ees1", endpoint := "e1", easIds := ["game"], area }

def eesRegs : EesRegistry :=
  (registerEes [] { profile := eesProfile, authorized := true } (some 100)).map (·.1) |>.getD []

def ecs : EcsConfig := { validCredential := (· == "token") }

def ac : AcProfile := { acId := "ac1", easIds := ["game"] }

def request : ProvisioningRequest :=
  provisioningRequest "eec1" "token" (some "ue1") none (some here) [ac] [] none

def provisioned (now : Nat) : ProvisioningResponse :=
  provision ecs (fun _ => none) (fun _ => none) (EesRegistry.alive now eesRegs) none request

/-- The registered EES is returned while its registration lives, not after it expired. -/
def eesIds : ProvisioningResponse → List String
  | .success l _ _ _ => l.map (·.eesId)
  | .reject _ => []

#guard eesIds (provisioned 10) == ["ees1"]
#guard eesIds (provisioned 200) == []

def policy : DiscoveryPolicy := { validCredential := (· == "token") }

def discovered (l : Location) : DiscoveryResponse :=
  discover policy 10 { eass := easRegs }
    (discoveryRequest "eec1" "token" { easIds := ["game"] } false (some l) none none)

def easEndpoints : DiscoveryResponse → List String
  | .success l _ _ _ => l.map (·.key.endpoint)
  | .reject _ => []

#guard easEndpoints (discovered here) == ["s1"]
#guard easEndpoints (discovered { cell := "far" }) == []

def acr : AcrId := { acId := "ac1", ue := "ue1", sEas := "s1", tEas := "t1" }

#guard (Acr.run { holders := ["s1"] } [.initiate acr, .transfer acr, .succeed acr]).holders
  == ["t1"]
#guard (Acr.run { holders := ["s1"] } [.initiate acr, .initiate acr]).ongoing == [acr]
#guard (Acr.run { holders := ["s1"] } [.initiate acr, .transfer acr, .fail acr]).holders.contains
  "s1"

def ueContext : EecContext :=
  { contextId := "ctx1", eecId := "eec1", ueId := "ue1", sourceEes := "e1" }

def start : Relocation :=
  { acr := { holders := ["s1"] }, contextId := "ctx1",
    contexts :=
      { source := { endpoint := "e1", contexts := [("ctx1", ueContext)] },
        target := { endpoint := "e2" } } }

def moved : List Msg :=
  [.detect .eec .leftServiceArea acr none, .launch acr true, .transfer acr,
    .pushEecContext acr true "ctx2", .status acr true false]

def failed : List Msg :=
  [.detect .eec .leftServiceArea acr none, .launch acr true, .transfer acr,
    .pushEecContext acr true "ctx2", .status acr false true]

#guard (start.run moved).acr.holders == ["t1"]
#guard (start.run moved).acr.ongoing == []
#guard (start.run moved).contexts.source.endpoint == "e2"
#guard ((start.run moved).contexts.source.live "ctx1").map (·.sourceEes) == some "e2"
#guard (start.run failed).acr.holders == ["s1"]
#guard (start.run failed).contexts.source.endpoint == "e1"
#guard ((start.run failed).contexts.target.live "ctx1").isNone
#guard ((start.run failed).contexts.source.live "ctx1").isSome
#guard (start.run [.launch acr true, .transfer acr, .status acr true false]).acr.holders ==
  ["s1"]

end FiveGLean.TS23558.Tests
