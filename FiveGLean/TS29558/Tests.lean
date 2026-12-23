/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Apis.Registration
import FiveGLean.TS29558.Apis.LocationIdentity
import FiveGLean.TS29558.Constraints
import FiveGLean.TS29558.Procedures.Clients
import FiveGLean.TS29558.Procedures.Location
import FiveGLean.TS29558.Procedures.Ecs
import FiveGLean.TS29558.Security

/-! # TS 29.558: executable checks of the API definitions and of the procedures -/

namespace FiveGLean.TS29558.Tests

open FiveGLean.TS29558 FiveGLean.TS29558.Procs
open FiveGLean.TS29549 (Ctx)

-- An EAS registration without a feature to negotiate is accepted without `suppFeat`.
#guard Apis.c8_1_5_2_2_type.accepts
  { attrs := [("easProf", "p")] }
#guard !Apis.c8_1_5_2_2_type.accepts {}

-- Creation answers `201` with the `Location` of the new resource.
#guard (createEasRegistration [] "r1" { value := { ident := "eas" } }).2 ==
  created "eees-easregistration/v1/registrations/r1"

-- A `PUT` that changes the `easId` is refused and leaves the registration as it was.
#guard (updateEas {} [("r1", { value := { ident := "eas" } })] "r1"
    (replaceRegistration { ident := "other" } none) false) ==
  ([("r1", { value := { ident := "eas" } })], refused)

-- Registrations expire.
#guard (expireEasRegistrations 10 [("r1", { value := { ident := "a" }, expiry := some 10 }),
    ("r2", { value := { ident := "b" }, expiry := some 11 })]).map (·.1) == ["r2"]

private def sub : Location.LocSub :=
  { easId := "eas", ueIds := ["ue1", "ue2"], notificationDestination := "cb",
    revocationFeature := true, revocationNotifUri := some "rev" }

private def consent (u : String) : Bool := u == "ue1"

-- Only the consenting UE enters the subscription.
#guard ((Location.subscribeConsented consent {} {} "s" sub).1.subs.get "s").map (·.ueIds) ==
  some ["ue1"]
#guard (Location.subscribeConsented consent {} {} "s" sub).1.udm == [("s", "ue1")]

-- After revoking the last UE, the subscription has none and the consumer deletes it.
#guard ((Location.revoke (Location.subscribeConsented consent {} {} "s" sub).1 "s" ["ue1"]).1.subs.get
    "s").map (·.ueIds) == some []
#guard (Location.consumerAfterRevocation "s" sub ["ue1", "ue2"]).isSome

-- A consumer that is not registered cannot subscribe to AC information.
#guard (Clients.acSubscribe {} [] [] "s" { easId := "e", notificationDestination := "d" }).2 ==
  Clients.registrationRequired

-- A second common EAS binding for a group is refused.
#guard (Ecs.storeBinding {} [("b", { group := "g", easId := "e", endpoint := "x" })] "b2"
    { group := "g", easId := "e2", endpoint := "y" }).2.1 == forbidden "EXISTING_COMMON_EAS"

-- An OAuth 2.0 token is accepted only for the entity and the API it was issued for.
#guard Security.tokenAccepted "ees1" "eees-tie" "write"
  { entity := "ees1", apiName := "eees-tie", scope := ["write"] }
#guard !Security.tokenAccepted "ees2" "eees-tie" "write"
  { entity := "ees1", apiName := "eees-tie", scope := ["write"] }

#guard Security.resourceUri "https://ees.example" "eees-tie" "v1" ["instances", "42"] ==
  "https://ees.example/eees-tie/v1/instances/42"

end FiveGLean.TS29558.Tests
