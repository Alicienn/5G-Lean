/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.AccessControl
import FiveGLean.TS38331.KeyUpdate
import FiveGLean.TS38331.IdleMeas
import FiveGLean.TS38331.RadioBearer
import FiveGLean.TS38331.Reception
import FiveGLean.TS38331.RelayConfig
import FiveGLean.TS38331.UE

/-!
# TS 38.331 clause 5.3.3.4: procedures run on reception of `RRCSetup`

The reception of `RRCSetup` calls procedures of other clauses. This module runs
the models of those procedures: barring alleviation (5.3.14.4), the radio
bearer configuration (5.3.5.6), the end of T331 (5.7.8.3), the L2 U2N Remote
UE configuration (5.3.5.16) and the sidelink dedicated configuration
(5.3.5.14).
-/

namespace FiveGLean.TS38331.SetupSteps

open FiveGLean.Core FiveGLean.Spec

/-- On `RRCSetup`, T390 stops for every Access Category and the barring is
alleviated as 5.3.14.4 says, while T302 may still run. -/
@[req "REQ-38331-5.3.3.4-024"]
def setupStopsT390 (st : Uac.State) (told : Nat → Bool) (multicast : Bool) :
    Uac.State × List Uac.Follow :=
  let stopped : Uac.State := { st with t390 := [] }
  (stopped, ((st.t390.map (·.1)).filter (Uac.alleviatedByT390 stopped)).flatMap
    fun c => Uac.onAlleviation c (told c) multicast)

/-- On `RRCResume`, a running T390 stops for every Access Category and the
actions of 5.3.14.4 run, as on `RRCSetup`. -/
@[req "REQ-38331-5.3.13.4-051"]
def resumeStopsT390 (st : Uac.State) (told : Nat → Bool) (multicast : Bool) :
    Uac.State × List Uac.Follow :=
  setupStopsT390 st told multicast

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

/-! ## A cell change while a request is pending (5.3.3.6) -/

/-- How the serving cell changes. -/
inductive CellChange where
  | cellReselection
  | cellSelection
  /-- A relay selection or reselection. -/
  | relayChange
  deriving Repr, DecidableEq

/-- Whether the change ends the establishment: a cell reselection while T300 or
T302 runs, and for a L2 U2N Remote UE or L2 Intermediate U2N Relay UE also a
cell selection or relay (re)selection while one of them runs. -/
def endsEstablishment (remoteOrIntermediate : Bool) (change : CellChange) (t300 t302 : Bool) :
    Bool :=
  (change == .cellReselection || remoteOrIntermediate) && (t300 || t302)

/-- A cell change while T390, T300 or T302 runs: the UE goes to `RRC_IDLE` with
the actions of 5.3.11 and release cause 'RRC connection failure', and otherwise
stops a running T390 for all access categories and performs 5.3.14.4. -/
@[req "REQ-38331-5.3.3.6-002" "REQ-38331-5.3.3.6-003" "REQ-38331-5.3.3.6-004"]
def cellChangeInEstablishment (ctx : TCtx T) (s : UE) (remoteOrIntermediate : Bool)
    (change : CellChange) (st : Uac.State) (told : Nat → Bool) (multicast : Bool) :
    Reaction × Uac.State × List Uac.Follow :=
  if endsEstablishment remoteOrIntermediate change (ctx.timers.isRunning .t300)
      (ctx.timers.isRunning .t302) then
    (goIdle ctx .rrcConnectionFailure none, st, [])
  else ((s, [], []), setupStopsT390 st told multicast)

#guard endsEstablishment false .cellSelection true false = false
#guard endsEstablishment true .relayChange false true = true

/-! ## The lower layers on a verified `SecurityModeCommand` (5.3.4.3) -/

inductive SecurityStep where
  /-- SRB integrity protection with this algorithm and key, on every message
  received or sent from here on. -/
  | applyIntegrity (algorithm : Nat) (key : KeyUpdate.AsKey)
  | submitSecurityModeComplete
  deriving Repr, DecidableEq

/-- Integrity protection with the indicated algorithm and `KRRCint` is applied
before `SecurityModeComplete` is submitted, so that message is protected too. -/
@[req "REQ-38331-5.3.4.3-007"]
def securityModeSteps (integrityProtAlgorithm : Nat) : List SecurityStep :=
  [.applyIntegrity integrityProtAlgorithm .rrcInt, .submitSecurityModeComplete]

#guard (setupStopsT390 { t390 := [(2, 4000), (3, 4000)], t302 := true } (fun _ => true)
  false).2 = [.informUpperLayers 2, .rnaUpdate]
#guard (setupStopsT302 { t302 := true } [3] (fun _ => true) false).2 = [.informUpperLayers 3]
#guard setupStopsT331 true true (some 1) = (false, none)
#guard setupRemoteUe false false none = []

end FiveGLean.TS38331.SetupSteps
