/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelCore
import FiveGLean.TS24501.IE.SmE

/-!
# TS 24.501 clause 6.3.3.2: initiation of the network-requested PDU session release procedure

The SMF creates a PDU SESSION RELEASE COMMAND. `RelFacts` are the facts that the clause
conditions on (the reason for the release, the SSC mode, the trigger, the UAS facts, the
Back-off policy of the SMF); `buildCmd` is the command as a function of the facts. The choices
that the clause leaves to the SMF are fields of the facts or the `Policy` argument.
-/

namespace FiveGLean.TS24501.SM.NetRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec
open FiveGLean.TS24501.IE.Sm (SscMode)

/-- What the SMF does with the S-NSSAI of the PDU session (SSC mode 1 or 2 only). -/
inductive SliceAction where
  | keep
  /-- The S-NSSAI or the mapped S-NSSAI needs to be replaced. -/
  | replace
  /-- A replaced S-NSSAI is available and the SMF determined that the PDU session needs to be
  re-established on it. -/
  | replaceReestablish (alternative : Nat)
  deriving DecidableEq, Repr

/-- The SMF decision after the UE moved between NB-N1 and WB-N1 or NB-S1/WB-S1 tracking areas,
or the PDU session is not only for control plane CIoT optimization any more (clause 6.3.3.2,
items a) to d)); the cause is up to the implementation (NOTE 2): #39 or another cause. -/
inductive NbChoice where
  | reactivate
  | other (cause : Nat)
  deriving DecidableEq, Repr

/-- The facts that determine the command. -/
structure RelFacts where
  psi : Nat
  ssc : SscMode := .mode1
  /-- The cause that indicates the reason for the release (one of `Cause.typical`, or any
  cause) when none of the mandated cases below applies. -/
  reason : Nat := ModRel.Cause.regularDeactivation
  /-- The SMF requests the relocation of the SSC mode 2 PDU session anchor with different PDU
  sessions (TS 23.502). -/
  ssc2Relocation : Bool := false
  slice : SliceAction := .keep
  /-- The procedure is triggered by a UE-requested release: the PTI of the PDU SESSION RELEASE
  REQUEST. -/
  uePti : Option Pti := none
  /-- The SMF received "UE out of the LADN service area" from the AMF and decides to release. -/
  ladnOut : Bool := false
  nbMove : Option NbChoice := none
  /-- Service-level-AA re-authentication for UAS failed (UUAA-SM unsuccessful or UUAA
  revocation). -/
  uuaaFailed : Bool := false
  /-- The PDU session was established for C2 communication and C2 authorization is revoked. -/
  c2Revoked : Bool := false
  /-- The access whose user-plane resources are released (MA PDU session). -/
  accessType : Option Access := none
  /-- There are multicast MBS sessions associated with the PDU session. -/
  hasMbs : Bool := false
  /-- The Back-off timer value the SMF would like to include. -/
  backoff : Option BoVal := none
  /-- The ABO bit the SMF would like in the 5GSM congestion re-attempt indicator IE. -/
  congestionAbo : Option Bool := none
  /-- The UE is configured for high priority access in the selected PLMN or SNPN. -/
  highPriority : Bool := false
  /-- The request type of the establishment was "initial emergency request" or "existing
  emergency PDU session". -/
  emergencyReq : Bool := false
  /-- The SMF allows the AMF to skip sending the N1 SM container to the UE. -/
  skipAllowed : Bool := false
  deriving Repr

/-- The causes that the clause mandates for these facts: #39 for the relocation of an SSC mode 2
anchor and for the replacement of the S-NSSAI (SSC mode 1 or 2), #46 for the LADN, the SMF's
choice for the NB-N1/WB-N1 movement, #29 for the UAS failures. -/
@[req "REQ-24501-6.3.3.2-003" "REQ-24501-6.3.3.2-004" "REQ-24501-6.3.3.2-005"
  "REQ-24501-6.3.3.2-009" "REQ-24501-6.3.3.2-010" "REQ-24501-6.3.3.2-011"
  "REQ-24501-6.3.3.2-012" "REQ-24501-6.3.3.2-021" "REQ-24501-6.3.3.2-023"
  "REQ-24501-6.3.3.2-024" "REQ-24501-6.3.3.2-026"]
def mandated (f : RelFacts) : List Nat :=
  (if f.ssc == .mode2 && f.ssc2Relocation then [ModRel.Cause.reactivationRequested] else []) ++
  (if (f.ssc == .mode1 || f.ssc == .mode2) && f.slice != .keep
   then [ModRel.Cause.reactivationRequested] else []) ++
  (if f.ladnOut then [ModRel.Cause.outOfLadnArea] else []) ++
  (match f.nbMove with
   | some .reactivate => [ModRel.Cause.reactivationRequested]
   | some (.other c) => [c]
   | none => []) ++
  (if f.uuaaFailed || f.c2Revoked then [ModRel.Cause.authFailed] else [])

/-- The choice among several mandated causes is implementation dependent (`Policy`); with none
mandated the cause is the reason for the release. -/
@[req "REQ-24501-6.3.3.2-002"]
def relCause (pol : Policy) (f : RelFacts) : Nat :=
  match mandated f with
  | [] => f.reason
  | l => (pol.pick l).getD f.reason

/-- The Back-off timer value IE: for #26, #67 and #69 the SMF may include it, but never for a UE
configured for high priority access or an emergency PDU session; for #29 the SMF should include
it; for other causes the clause defines no use of it, so it is not included. -/
@[req "REQ-24501-6.3.3.2-014" "REQ-24501-6.3.3.2-015" "REQ-24501-6.3.3.2-016"
  "REQ-24501-6.3.3.2-017" "REQ-24501-6.3.3.2-018" "REQ-24501-6.3.3.2-019"
  "REQ-24501-6.3.3.2-020"]
def backoffIE (cause : Nat) (wanted : Option BoVal) (high emergency : Bool) : Option BoVal :=
  if cause == ModRel.Cause.authFailed then wanted
  else if (cause == ModRel.Cause.insufficientResources ||
      cause == ModRel.Cause.insufficientResourcesSliceDnn ||
      cause == ModRel.Cause.insufficientResourcesSlice) && backoffMayBeIncluded cause high emergency
  then wanted
  else none

/-- The Alternative S-NSSAI IE: with SSC mode 1 or 2 when the S-NSSAI is replaced, and then
together with #39. -/
@[req "REQ-24501-6.3.3.2-004" "REQ-24501-6.3.3.2-005"]
def altSnssaiIE (f : RelFacts) : Option AltSnssai :=
  if f.ssc == .mode1 || f.ssc == .mode2 then
    match f.slice with
    | .keep => none
    | .replace => some {}
    | .replaceReestablish a => some { alternative := some a }
  else none

/-- The Service-level-AA container IE. -/
@[req "REQ-24501-6.3.3.2-021" "REQ-24501-6.3.3.2-022" "REQ-24501-6.3.3.2-024"
  "REQ-24501-6.3.3.2-025"]
def slaaIE (f : RelFacts) : Option Slaa :=
  if f.uuaaFailed then some .slarFailed else if f.c2Revoked then some .c2arFailed else none

/-- PDU SESSION RELEASE COMMAND of the SMF (clauses 6.3.3.2): the PTI is that of the UE's
request when triggered by the UE-requested release procedure (and then no Access type IE),
"No procedure transaction identity assigned" otherwise. -/
@[req "REQ-24501-6.3.3.2-001" "REQ-24501-6.3.3.2-006" "REQ-24501-6.3.3.2-007"]
def buildCmd (pol : Policy) (f : RelFacts) : Cmd :=
  let c := relCause pol f
  let bo := backoffIE c f.backoff f.highPriority f.emergencyReq
  { psi := f.psi
    pti := f.uePti.getD noPti
    cause := c
    accessType := if f.uePti.isSome then none else f.accessType
    backoff := bo
    congestionAbo := if bo.isSome && (c == ModRel.Cause.insufficientResourcesSliceDnn ||
      c == ModRel.Cause.insufficientResourcesSlice) then f.congestionAbo else none
    altSnssai := altSnssaiIE f
    slaa := slaaIE f }

/-- The SMF considers the UE as removed from the multicast MBS sessions associated with the PDU
session when the command has no Access type IE or the Access type IE is "3GPP access". -/
@[req "REQ-24501-6.3.3.2-008"]
def mbsRemoved (hasMbs : Bool) (c : Cmd) : Bool :=
  hasMbs && (match c.accessType with
    | none => true
    | some a => a == .threeGpp)

/-- The N1 SM delivery skip allowed indication towards the AMF: sent if the SMF allows the AMF
to skip, and the cause is not #39 or the Access type IE is not included. -/
@[req "REQ-24501-6.3.3.2-027" "REQ-24501-6.3.3.2-029"]
def skipIndication (allowed : Bool) (c : Cmd) : Bool :=
  allowed && (c.cause != ModRel.Cause.reactivationRequested || c.accessType.isNone)

end FiveGLean.TS24501.SM.NetRel
