/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.AccessControl
import FiveGLean.TS38331.IdleMeas
import FiveGLean.TS38331.RadioBearer
import FiveGLean.TS38331.Reception
import FiveGLean.TS38331.RelayConfig

/-!
# TS 38.331 clause 5.3.3.4: procedures run on reception of `RRCSetup`

The reception of `RRCSetup` calls procedures of other clauses. This module runs
the models of those procedures: barring alleviation (5.3.14.4), the radio
bearer configuration (5.3.5.6), the end of T331 (5.7.8.3), the L2 U2N Remote
UE configuration (5.3.5.16) and the sidelink dedicated configuration
(5.3.5.14).
-/

namespace FiveGLean.TS38331.SetupSteps

open FiveGLean.Spec

/-- On `RRCSetup`, T390 stops for every Access Category and the barring is
alleviated as 5.3.14.4 says, while T302 may still run. -/
@[req "REQ-38331-5.3.3.4-024"]
def setupStopsT390 (st : Uac.State) (told : Nat → Bool) (multicast : Bool) :
    Uac.State × List Uac.Follow :=
  let stopped : Uac.State := { st with t390 := [] }
  (stopped, ((st.t390.map (·.1)).filter (Uac.alleviatedByT390 stopped)).flatMap
    fun c => Uac.onAlleviation c (told c) multicast)

/-- On `RRCSetup`, a running T302 stops and the barring of every category
without a running T390 is alleviated. -/
@[req "REQ-38331-5.3.3.4-025" "REQ-38331-5.3.3.4-026"]
def setupStopsT302 (st : Uac.State) (categories : List Nat) (told : Nat → Bool)
    (multicast : Bool) : Uac.State × List Uac.Follow :=
  if st.t302 then
    let stopped : Uac.State := { st with t302 := false }
    (stopped, (Uac.alleviatedByT302 stopped categories).flatMap
      fun c => Uac.onAlleviation c (told c) multicast)
  else (st, [])

/-- The radio bearer configuration of 5.3.5.6 applied to the `radioBearerConfig`
of `RRCSetup`, on a UE that has no radio bearer besides SRB0. -/
@[req "REQ-38331-5.3.3.4-019"]
def setupBearers (c : Rbc.Ctx) (radioBearerConfig : Rbc.Config) : Rbc.Step :=
  Rbc.apply c [] radioBearerConfig {}

/-- A setup that answers a resume or setup request stops a running T331, which
releases `VarMeasIdleConfig` (5.7.8.3). The result is whether T331 still runs,
and the configuration left. -/
@[req "REQ-38331-5.3.3.4-029"]
def setupStopsT331 {α : Type} (answersResumeOrSetup t331 : Bool) (config : Option α) :
    Bool × Option α :=
  if answersResumeOrSetup && t331 then (false, IdleMeas.configAfterT331 true config)
  else (t331, config)

/-- A received `sl-L2RemoteUE-Config` is applied as in 5.3.5.16. -/
@[req "REQ-38331-5.3.3.4-034"]
def setupRemoteUe (srapEstablished slRlc1 : Bool) (received : Option RelayConfig.RemoteConfig) :
    List RelayConfig.Action :=
  match received with
  | some c => RelayConfig.remoteConfig srapEstablished slRlc1 (some c)
  | none => []

/-- A received `sl-ConfigDedicatedNR` is applied as in 5.3.5.14. -/
@[req "REQ-38331-5.3.3.4-035"]
def setupSidelink (received : Option Reception.SidelinkIe) (d : Reception.Config) :
    Reception.Step :=
  match received with
  | some ie => Reception.sidelinkProcedure ie d
  | none => (d, [])

#guard (setupStopsT390 { t390 := [(2, 4000), (3, 4000)], t302 := true } (fun _ => true)
  false).2 = [.informUpperLayers 2, .rnaUpdate]
#guard (setupStopsT302 { t302 := true } [3] (fun _ => true) false).2 = [.informUpperLayers 3]
#guard setupStopsT331 true true (some 1) = (false, none)
#guard setupRemoteUe false false none = []

end FiveGLean.TS38331.SetupSteps
