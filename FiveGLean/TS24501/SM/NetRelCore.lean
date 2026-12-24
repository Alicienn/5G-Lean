/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelCore
import FiveGLean.TS24501.SM.ModRelBackoff
import FiveGLean.TS24501.SM.ModRelSmf
import FiveGLean.TS24501.SM.GenPti

/-!
# TS 24.501 clause 6.3.3: network-requested PDU session release, shared vocabulary

The procedure lets the SMF release a PDU session, or the user-plane resources of one access of
an MA PDU session. The SMF is the initiator (a `TimedMachine` over `SmfTimer`, timer T3592),
the UE side is a handler (`NetRelUe`), in the conventions of the modification and release
modules `ModRel*` of clauses 6.4.2 and 6.4.3.

Module map:
* `NetRelCore` (this file): causes, the content of the PDU SESSION RELEASE COMMAND, the
  Alternative S-NSSAI and Service-level-AA container IEs;
* `NetRelRequest`: clause 6.3.3.2, the SMF builds the command (`RelFacts`, `buildCmd`);
* `NetRelSmf`: clauses 6.3.3.2 (T3592), 6.3.3.3 (SMF part), 6.3.3.4 and 6.3.3.5, the SMF machine;
* `NetRelBackoff`: clause 6.3.3.3, the back-off timers T3396, T3584, T3585 and the back-off
  timer of cause #29 after a PDU SESSION RELEASE COMMAND;
* `NetRelUe`: clauses 6.3.3.3 and 6.3.3.6, the UE handler of the command;
* `NetRelProofs`, `NetRelTests`.
-/

namespace FiveGLean.TS24501.SM.NetRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

-- The 5GSM cause values of clause 6.3.3 (table 9.11.4.2.1). The values that
-- `ModRel.Cause` already names (#26, #29, #36, #39, #43, #46, #67, #69) are reused.
namespace Cause
def operatorBarring : Nat := 8
def networkFailure : Nat := 38
def ptiMismatch : Nat := 47
/-- The causes that the 5GSM cause IE of the command "typically" indicates (clause 6.3.3.2). -/
def typical : List Nat :=
  [operatorBarring, ModRel.Cause.insufficientResources, ModRel.Cause.authFailed,
   ModRel.Cause.regularDeactivation, networkFailure, ModRel.Cause.reactivationRequested,
   ModRel.Cause.outOfLadnArea, ModRel.Cause.insufficientResourcesSliceDnn,
   ModRel.Cause.insufficientResourcesSlice]
/-- The causes for which the SMF may or should include a Back-off timer value IE and for which
the UE reacts to it: #26, #67, #69 (congestion), #29 (authorization failure). -/
def withBackoff : List Nat :=
  [ModRel.Cause.insufficientResources, ModRel.Cause.insufficientResourcesSliceDnn,
   ModRel.Cause.insufficientResourcesSlice, ModRel.Cause.authFailed]
end Cause

/-- "No procedure transaction identity assigned". -/
def noPti : Pti := 0

/-- The Alternative S-NSSAI IE of the command. `alternative` is the replacing S-NSSAI when the
SMF provides it (the SMF determined that the PDU session needs to be re-established on the
replaced S-NSSAI); without it the IE only signals that the S-NSSAI has to be replaced. -/
structure AltSnssai where
  alternative : Option Nat := none
  deriving DecidableEq, Repr

/-- The service-level-AA response of the Service-level-AA container IE of the command: the SLAR
field "Service level authentication and authorization was not successful or service level
authorization is revoked" (UUAA-SM failed or revoked), or the C2AR field "C2 authorization was
not successful or C2 authorization is revoked". The response can carry both. -/
structure Slaa where
  slarFailed : Bool := false
  c2arFailed : Bool := false
  deriving DecidableEq, Repr

/-- The content of a PDU SESSION RELEASE COMMAND (clause 8.3.14) that clause 6.3.3 decides. -/
structure Cmd where
  psi : Nat
  /-- The PTI: that of the PDU SESSION RELEASE REQUEST when the procedure is triggered by the
  UE-requested release procedure, `noPti` otherwise. -/
  pti : Pti
  cause : Nat
  /-- The Access type IE: the access whose user-plane resources are released (MA PDU session). -/
  accessType : Option Access := none
  /-- The Back-off timer value IE. -/
  backoff : Option BoVal := none
  /-- The 5GSM congestion re-attempt indicator IE: the ABO bit (all PLMNs or all equivalent
  SNPNs) of the indicator, when the IE is included. -/
  congestionAbo : Option Bool := none
  altSnssai : Option AltSnssai := none
  slaa : Option Slaa := none
  deriving DecidableEq, Repr

/-- The release concerns one access of an MA PDU session only when the Access type IE is
present; without it, the whole PDU session is released. -/
def Cmd.singleAccess (c : Cmd) : Option Access := c.accessType

/-- The PDU session is an MA PDU session with user-plane resources on an access different from
the one of the Access type IE (clauses 6.3.3.5 c) and 6.3.3.3). -/
def otherAccessUp (ma : Bool) (up : List Access) (acc : Option Access) : Bool :=
  ma && (match acc with
    | some a => up.any fun a' => a' != a
    | none => false)

end FiveGLean.TS24501.SM.NetRel
