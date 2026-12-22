/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Emergency

/-!
# TS 23.401 clauses 4.3.15 and 4.3.16: SIPTO and Local IP Access

Selected IP Traffic Offload above RAN and at the local network, and Local IP Access.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## SIPTO (clause 4.3.15) -/

/-- The VPLMN provides SIPTO only with an explicit permission allowing its addresses; the MME
may also be configured per APN. -/
@[req "REQ-23401-4.3.15-001" "REQ-23401-4.3.15-002" "REQ-23401-4.3.15-003"]
def siptoProvided (permission : Option Bool) (vplmnAddressAllowed configured : Bool) : Bool :=
  configured && vplmnAddressAllowed && (permission.getD false)

theorem no_sipto_without_permission (v c : Bool) : siptoProvided none v c = false := by
  simp [siptoProvided]

/-- After mobility the MME may redirect a connection to a better gateway; when all must move it
may detach with reattach required. -/
@[req "REQ-23401-4.3.15-004" "REQ-23401-4.3.15-005"]
def redirectionProcedure (moveAll moveSome : Bool) : String :=
  if moveAll then "explicit detach with reattach required"
  else if moveSome then "reactivation requested" else "none"

/-- The L-GW refuses UE requested bearer resource modification. -/
@[req "REQ-23401-4.3.15-006" "REQ-23401-4.3.16-001"]
def lgwModificationAccepted : Bool := false

/-- A withdrawn SIPTO permission releases the local network connection with "reactivation
requested". -/
@[req "REQ-23401-4.3.15-007"]
def onPermissionChange (permitted established : Bool) : Option String :=
  if !permitted && established then some "reactivation requested" else none

/-- For a further SIPTO connection the MME should check the Serving GW and may relocate it
where mobility free relocation is supported. -/
@[req "REQ-23401-4.3.15-008" "REQ-23401-4.3.15-009"]
def relocateSgwForSipto (optimal relocationSupported : Bool) : Bool :=
  !optimal && relocationSupported

/-- With a stand-alone GW the Serving GW location follows policy and profile: at attach a local
or macro one may be chosen, and a later request needing a local one relocates. -/
@[req "REQ-23401-4.3.15-010" "REQ-23401-4.3.15-011" "REQ-23401-4.3.15-012" "REQ-23401-4.3.15-013"]
def siptoSgwChoice (preferLocal localConnectionRequested : Bool) : String :=
  if localConnectionRequested then "local S-GW" else if preferLocal then "local S-GW"
  else "macro S-GW"

/-- A SIPTO at the local network session survives mobility only with the same Local Home
Network ID; otherwise the MME releases and re-establishes it. -/
@[req "REQ-23401-4.3.15-014" "REQ-23401-4.3.15-015" "REQ-23401-4.3.15-016" "REQ-23401-4.3.15-018"]
def onSiptoMobility (oldLhn newLhn : Option Nat) : Option String :=
  if oldLhn = newLhn then none else some "reactivation requested"

theorem same_lhn_keeps_session (l : Option Nat) : onSiptoMobility l l = none := by
  simp [onSiptoMobility]

/-- The L-GW tells SIPTO@LN from LIPA connections; at handover the source node asks it to
re-establish, and on timer expiry it releases with "reactivation requested". -/
inductive LgwConnection where
  | sipto | lipa
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.15-017" "REQ-23401-4.3.15-019" "REQ-23401-4.3.15-020"]
def onLgwTimer (c : LgwConnection) (expired : Bool) : Option String :=
  match c, expired with
  | .sipto, true => some "reactivation requested"
  | _, _ => none

/-! ## Local IP Access (clause 4.3.16) -/

/-- Roaming LIPA needs the HSS permission; without information for the APN there is none. -/
@[req "REQ-23401-4.3.16-002" "REQ-23401-4.3.16-003"]
def lipaProvided (info : Option Bool) (roaming roamingAllowed : Bool) : Bool :=
  info.getD false && (!roaming || roamingAllowed)

/-- The MME releases a LIPA connection no longer authorised in the cell, and one the UE moves
away from. -/
@[req "REQ-23401-4.3.16-004" "REQ-23401-4.3.16-005"]
def releaseLipaNow (authorised movedAway : Bool) : Bool := !authorised || movedAway

/-- Before handover the H(e)NB has the L-GW release the connection by PDN GW (or GGSN) initiated
deactivation, and proceeds only when the bearer context is clear. -/
@[req "REQ-23401-4.3.16-006" "REQ-23401-4.3.16-007" "REQ-23401-4.3.16-008"]
def mayPrepareHandover (contextClear : Bool) : Bool := contextClear

/-- A handover with a remaining LIPA context is refused: S1 and inter RAT by the source MME, X2
by a Path Switch Request Failure. -/
@[req "REQ-23401-4.3.16-009" "REQ-23401-4.3.16-010"]
def rejectLipaHandover (x2 lipaContext : Bool) : Option String :=
  if lipaContext then
    some (if x2 then "Path Switch Request Failure" else "Handover Preparation Failure")
  else none

/-- In idle mode mobility the LIPA connection is deactivated when the UE has left the HeNB. -/
@[req "REQ-23401-4.3.16-011"]
def onIdleMobility (leftHenb : Bool) : Bool := leftHenb

end FiveGLean.TS23401
