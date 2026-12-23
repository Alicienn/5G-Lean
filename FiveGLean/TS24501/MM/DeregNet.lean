/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegReject
import FiveGLean.TS24501.MM.Timers

/-!
# TS 24.501 clause 5.5.2.3: network-initiated de-registration

The AMF sends a DEREGISTRATION REQUEST (clause 5.5.2.3.1) with the De-registration
type IE (access type and "re-registration required or not"), optionally a 5GMM
cause, and starts T3522; the UE answers with a DEREGISTRATION ACCEPT
(clause 5.5.2.3.2); the AMF stops T3522 and enters 5GMM-DEREGISTERED for the
access type(s) of the request (clause 5.5.2.3.3). The abnormal cases are in
clauses 5.5.2.3.4 (UE) and 5.5.2.3.5 (network).

This module has two halves.

* The network side: `plan` (which cause and IEs the AMF puts in the request, for each
  trigger of clause 5.5.2.3.1) and the AMF machine `amf` (a `TimedMachine` with
  T3522, at most four retransmissions, and the collision cases of 5.5.2.3.5).
* The UE side: `ueHandle`, the handling of a received DEREGISTRATION REQUEST. It
  returns the new 5GMM context and the list of `DeregAction`s: the
  DEREGISTRATION ACCEPT, the local release of PDU sessions, the timers to stop,
  and, for the 5GMM cause handling, everything that `UeMm` does not hold. The
  per-cause handling reuses the helpers, facts, configuration and actions of the
  REGISTRATION REJECT handling (`Reg.Reject`, clause 5.5.1.2.5) wherever
  clause 5.5.2.3.2 says the same thing.

The choices that the specification leaves to the UE ("may", "should") are
`DConfig` fields. The access that the message was received over is
`DConfig.access`; the access type(s) the request is for is `DFacts.target`.
-/

namespace FiveGLean.TS24501.MM.Dereg.Net

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject

/-! ## The request -/

/-- The access type(s) of a DEREGISTRATION REQUEST (clause 5.5.2.3.1: 3GPP access
only, non-3GPP access only, or both when the UE is registered in the same PLMN for
both accesses). -/
inductive Target where
  | threeGpp
  | nonThreeGpp
  | both
  deriving DecidableEq, Repr

/-- The accesses of a target. -/
def Target.accs : Target → List Access
  | .threeGpp => [.threeGpp]
  | .nonThreeGpp => [.nonThreeGpp]
  | .both => [.threeGpp, .nonThreeGpp]

/-- The target covers the access. -/
def Target.has (t : Target) (a : Access) : Bool :=
  match t, a with
  | .both, _ => true
  | .threeGpp, .threeGpp => true
  | .nonThreeGpp, .nonThreeGpp => true
  | _, _ => false

/-- The target of the other accesses, after removing `a`: what remains of `t`. -/
def Target.minus (t : Target) (a : Access) : Option Target :=
  match t, a with
  | .both, .threeGpp => some .nonThreeGpp
  | .both, .nonThreeGpp => some .threeGpp
  | .threeGpp, .threeGpp => none
  | .nonThreeGpp, .nonThreeGpp => none
  | t, _ => some t

/-- The part of a DEREGISTRATION REQUEST that the AMF machine needs: the access
type, the De-registration type ("re-registration required") and the 5GMM cause. -/
structure Request where
  target : Target
  reReg : Bool
  cause : Option Nat := none
  deriving DecidableEq, Repr

/-! ## Network side: the content of the request (clause 5.5.2.3.1) -/

/-- The Forbidden TAI IE(s) that carry the TAIs of a satellite trigger (clause 5.5.2.3.1
a, b or c): the roaming IE, the regional IE or both. -/
inductive SatIe where
  | roaming
  | regional
  | both
  deriving DecidableEq, Repr

/-- What triggers a network-initiated de-registration, with the facts the
specification distinguishes. -/
inductive Trigger where
  /-- Network slice-specific authentication and authorization failure or
  revocation (clause 4.6.2.4); mapped S-NSSAIs required (clause 4.6.1). -/
  | nsaa (mappedRequired : Bool)
  /-- Mobility management based network slice admission control (clause
  4.6.2.5); the AMF may include back-off timer values. -/
  | mbsac (backoff : Bool)
  /-- CAG restrictions; `nonCagCause` is the cause the operator policy selects
  for a UE that does not support CAG (clause 5.5.2.3.5 g). -/
  | cag (supportsCag : Bool) (listAvailable : Bool) (nonCagCause : Nat)
  /-- The UE is in a location where the PLMN is not allowed to operate. -/
  | notAllowedAtLocation
  /-- The access technology utilization control information changes. -/
  | accessTechControl
  /-- UAS services not allowed. -/
  | uas
  /-- A disaster condition no longer applies (MINT UE): the PLMN of the AMF is a
  forbidden PLMN of the UE, or an allowable PLMN; the AMF may include a disaster
  return wait range. -/
  | disaster (forbiddenPlmn : Bool) (returnWait : Bool)
  /-- All TAIs received from the satellite NG-RAN are forbidden; `ie` says in which
  Forbidden TAI IE(s) the TAIs go (at least one) and `cause` is the 5GMM cause
  chosen (the clause does not fix it). -/
  | satelliteTais (ie : SatIe) (cause : Nat)
  /-- The UE operating as an IAB-node is not authorized for IAB-node operation
  (cause #36 only; the De-registration type is not fixed by the clause). -/
  | iab
  /-- The UE operating as MBSR is no longer allowed to operate as MBSR;
  `allowedAsUe` tells whether it is allowed to operate as a UE. -/
  | mbsrNotAllowed (allowedAsUe : Bool)
  /-- A UE not allowed for MBSR operation becomes allowed. -/
  | mbsrAllowed
  /-- Any other trigger. -/
  | other (cause : Option Nat) (reReg : Bool)
  deriving DecidableEq, Repr

/-- What the AMF knows when it initiates the procedure. -/
structure NetFacts where
  trigger : Trigger
  target : Target := .threeGpp
  /-- The UE is registered in the same PLMN for both accesses. -/
  samePlmnBothAccesses : Bool := true
  /-- The UE supports extended rejected NSSAI. -/
  extendedRejectedNssai : Bool := false
  /-- The UE supports the extended CAG information list. -/
  extendedCag : Bool := false
  /-- NOTE 2 allows either CAG IE for a UE supporting the extended list: the AMF
  chooses the Extended CAG information list IE (`true`) or the CAG information list IE. -/
  preferExtendedCag : Bool := true
  deriving Repr

/-- The content of the DEREGISTRATION REQUEST the AMF builds. -/
structure Plan where
  req : Request
  nssaiIe : Option NssaiIe := none
  /-- Mapped S-NSSAI(s) are provided for the rejected NSSAI. -/
  mappedSnssai : Bool := false
  /-- A back-off timer value may be included in the Extended rejected NSSAI IE. -/
  backoffAllowed : Bool := false
  cagIe : Option CagIe := none
  /-- The Access technology utilization control IE is included, marking the access
  technology of the NG-RAN cell the message is sent on as restricted. -/
  atucMarksCurrent : Bool := false
  /-- The message is sent over 3GPP access only. -/
  threeGppOnly : Bool := false
  forbiddenRoaming : Bool := false
  forbiddenRegional : Bool := false
  /-- A disaster return wait range may be included. -/
  disasterReturnWaitMay : Bool := false
  deriving DecidableEq, Repr

/-- The cause the AMF sends for a UE that does not support CAG: never #76. -/
def nonCagCause (c : Nat) : Nat := if c == 76 then 7 else c

/-- The DEREGISTRATION REQUEST for a trigger. `none` when the clause does not
define a request for the combination (target "both" without registration in the
same PLMN for both accesses; MBSAC for a UE without extended rejected NSSAI). -/
@[req "REQ-24501-5.5.2.3.1-001" "REQ-24501-5.5.2.3.1-003" "REQ-24501-5.5.2.3.1-004"
  "REQ-24501-5.5.2.3.1-005" "REQ-24501-5.5.2.3.1-006" "REQ-24501-5.5.2.3.1-007"
  "REQ-24501-5.5.2.3.1-008" "REQ-24501-5.5.2.3.1-009" "REQ-24501-5.5.2.3.1-010"
  "REQ-24501-5.5.2.3.1-011" "REQ-24501-5.5.2.3.1-012" "REQ-24501-5.5.2.3.1-013"
  "REQ-24501-5.5.2.3.1-014" "REQ-24501-5.5.2.3.1-015" "REQ-24501-5.5.2.3.1-016"
  "REQ-24501-5.5.2.3.1-017" "REQ-24501-5.5.2.3.1-018" "REQ-24501-5.5.2.3.1-019"
  "REQ-24501-5.5.2.3.1-020" "REQ-24501-5.5.2.3.1-021" "REQ-24501-5.5.2.3.1-022"
  "REQ-24501-5.5.2.3.1-023" "REQ-24501-5.5.2.3.1-024" "REQ-24501-5.5.2.3.1-025"
  "REQ-24501-5.5.2.3.5-013"]
def plan (i : NetFacts) : Option Plan :=
  if i.target == .both && !i.samePlmnBothAccesses then none else
  let mk := fun (c : Option Nat) (r : Bool) => ({ target := i.target, reReg := r, cause := c } : Request)
  match i.trigger with
  | .nsaa m =>
    some { req := mk (some 62) false, nssaiIe := some (nssaiIe i.extendedRejectedNssai),
           mappedSnssai := i.extendedRejectedNssai && m }
  | .mbsac b =>
    if i.extendedRejectedNssai then
      some { req := mk (some 62) false, nssaiIe := some .extendedRejectedNssai, backoffAllowed := b }
    else none
  | .cag s l c =>
    if s then some { req := mk (some 76) false, cagIe := cagIeFor l i.extendedCag i.preferExtendedCag }
    else some { req := mk (some (nonCagCause c)) false }
  | .notAllowedAtLocation => some { req := mk (some 78) false }
  | .accessTechControl =>
    some { req := { target := .threeGpp, reReg := false, cause := some 15 }, atucMarksCurrent := true, threeGppOnly := true }
  | .uas => some { req := mk (some 79) false }
  | .disaster fp w =>
    some { req := mk (some (if fp then 11 else 13)) false, disasterReturnWaitMay := w }
  | .satelliteTais ie c =>
    some { req := mk (some c) false, forbiddenRoaming := ie != .regional, forbiddenRegional := ie != .roaming }
  | .iab => some { req := mk (some 36) false }
  | .mbsrNotAllowed a => some { req := mk none a }
  | .mbsrAllowed => some { req := mk none true }
  | .other c r => some { req := mk c r }

/-! ## Network side: the AMF machine (clauses 5.5.2.3.1, 5.5.2.3.3, 5.5.2.3.5) -/

/-- The AMF state of the procedure: the request in progress with its number of
retransmissions, and the 5GMM state per access. -/
structure AmfDereg where
  pending : Option (Request × Nat)
  tg : AmfState
  ntg : AmfState
  deriving DecidableEq, Repr

/-- The kind of REGISTRATION REQUEST received during the procedure (5GS
registration type IE). -/
inductive RegKind where
  | initialOrEmergency
  | mobilityOrPeriodic
  deriving DecidableEq, Repr

/-- Inputs of the AMF. -/
inductive AmfIn where
  /-- The network decides to de-register the UE. -/
  | start (r : Request)
  /-- A DEREGISTRATION ACCEPT. -/
  | accept
  | lowerLayerFailure
  /-- A DEREGISTRATION REQUEST from the UE during the procedure, for the access
  type(s) `access`; `reinitiate`: the network needs to re-initiate the procedure
  for the access type that the UE did not indicate. -/
  | ueDeregistration (switchOff : Bool) (access : Target) (reinitiate : Bool)
  /-- A REGISTRATION REQUEST received over `access`. -/
  | registration (k : RegKind) (access : Access)
  /-- A SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST received over `access`. -/
  | serviceRequest (access : Access)
  deriving DecidableEq, Repr

/-- Outputs of the AMF. -/
inductive AmfOut where
  /-- A DEREGISTRATION REQUEST to the UE. -/
  | sendRequest (r : Request)
  /-- The AMF triggers the SMF to release locally the PDU sessions over the
  access(es). -/
  | releasePduSessions (t : Target)
  /-- The SMF considers the UE as removed from the multicast MBS sessions that
  the released PDU sessions are associated with. -/
  | removeFromMulticastMbs (t : Target)
  /-- The procedure completed: 5GMM-DEREGISTERED for the access(es). -/
  | completed (t : Target)
  /-- The procedure was aborted: 5GMM-DEREGISTERED for the access(es). -/
  | aborted (t : Target)
  | sendAccept
  | bothCompleted
  | ueInitiatedCompleted
  | abortedProceedRegistration
  | ignoreRegistration
  | progressBoth
  | progressDeregistration
  deriving DecidableEq, Repr

namespace AmfDereg

/-- Set the 5GMM state for the accesses of a target. -/
def enter (s : AmfDereg) (t : Target) (v : AmfState) : AmfDereg :=
  match t with
  | .threeGpp => { s with tg := v }
  | .nonThreeGpp => { s with ntg := v }
  | .both => { s with tg := v, ntg := v }

end AmfDereg

/-- A DEREGISTRATION REQUEST without 5GMM cause #11, #12, #13, #15, #62, #74, #75
or #78: a mobility or periodic REGISTRATION REQUEST during the procedure is
ignored (otherwise the procedure is aborted). -/
@[req "REQ-24501-5.5.2.3.5-010" "REQ-24501-5.5.2.3.5-011"]
def ignoresMobilityRegistration (r : Request) : Bool :=
  match r.cause with
  | some c => !(c == 11 || c == 12 || c == 13 || c == 15 || c == 62 || c == 74 || c == 75 || c == 78)
  | none => true

/-- Start: send the request, start T3522, enter 5GMM-DEREGISTERED-INITIATED for
the access(es) and release the PDU sessions. -/
@[req "REQ-24501-5.5.2.3.1-002" "REQ-24501-5.5.2.3.1-026" "REQ-24501-5.5.2.3.1-027"]
def amfStart (t3522 : Nat) (s : AmfDereg) (r : Request) :
    AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | some _ => (s, [], [])
  | none =>
    (({ s with pending := some (r, 0) }).enter r.target .deregisteredInitiated,
      [.start .t3522 t3522], [.releasePduSessions r.target, .removeFromMulticastMbs r.target, .sendRequest r])

/-- The T3522 expiry: retransmit and restart T3522; on the fifth expiry abort and
enter 5GMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.2.3.5-001" "REQ-24501-5.5.2.3.5-002" "REQ-24501-5.5.2.3.5-003"]
def amfExpiry (t3522 : Nat) (s : AmfDereg) : AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | some (r, n) =>
    if n < 4 then ({ s with pending := some (r, n + 1) }, [.start .t3522 t3522], [.sendRequest r])
    else (({ s with pending := none }).enter r.target .deregistered, [], [.aborted r.target])
  | none => (s, [], [])

/-- A DEREGISTRATION ACCEPT: stop T3522 and enter 5GMM-DEREGISTERED for the
access(es) of the request. -/
@[req "REQ-24501-5.5.2.3.3-001" "REQ-24501-5.5.2.3.3-002" "REQ-24501-5.5.2.3.3-003"
  "REQ-24501-5.5.2.3.3-004"]
def amfAccept (s : AmfDereg) : AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | some (r, _) =>
    (({ s with pending := none }).enter r.target .deregistered, [.stop .t3522], [.completed r.target])
  | none => (s, [], [])

/-- Lower layer failure: abort and enter 5GMM-DEREGISTERED for the access(es). -/
@[req "REQ-24501-5.5.2.3.5-004"]
def amfLowerFailure (s : AmfDereg) : AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | some (r, _) =>
    (({ s with pending := none }).enter r.target .deregistered, [.stop .t3522], [.aborted r.target])
  | none => (s, [], [])

/-- Collision with a DEREGISTRATION REQUEST from the UE. With "switch off": if the
UE's access type covers the one of the network, both procedures are completed;
if the network's request is for both accesses and the UE's for one, the UE
initiated procedure is completed and the network re-initiates, if required, for
the other access; if the network's request is for another access only, the UE
initiated de-registration is completed and the procedure goes on. Without
"switch off" the network sends a DEREGISTRATION ACCEPT. -/
@[req "REQ-24501-5.5.2.3.5-005" "REQ-24501-5.5.2.3.5-006" "REQ-24501-5.5.2.3.5-007"
  "REQ-24501-5.5.2.3.5-008"]
def amfUeDereg (t3522 : Nat) (s : AmfDereg) (switchOff : Bool) (acc : Target) (reinit : Bool) :
    AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [], [])
  | some (r, _) =>
    if !switchOff then (s, [], [.sendAccept])
    else if r.target.accs.all (fun a => acc.has a) then
      (({ s with pending := none }).enter r.target .deregistered, [.stop .t3522], [.bothCompleted])
    else
      let rest : Target := (acc.accs.foldl (fun t a => (t.minus a).getD t) r.target)
      let overlap := r.target.accs.any (fun a => acc.has a)
      if !overlap then (s, [], [.ueInitiatedCompleted])
      else
        let s1 := (s.enter acc .deregistered)
        if reinit then
          let r' : Request := { r with target := rest }
          ({ s1 with pending := some (r', 0) }, [.start .t3522 t3522], [.ueInitiatedCompleted, .sendRequest r'])
        else ({ s1 with pending := none }, [.stop .t3522], [.ueInitiatedCompleted])

/-- Collision with a REGISTRATION REQUEST: for initial or emergency registration
the procedure is aborted (and the registration is progressed after the PDU
sessions were deleted); for mobility or periodic registration the request is
ignored or the procedure aborted depending on the 5GMM cause. If the request
is not for the access the REGISTRATION REQUEST arrived over, both procedures are
progressed. -/
@[req "REQ-24501-5.5.2.3.5-009" "REQ-24501-5.5.2.3.5-010" "REQ-24501-5.5.2.3.5-011"]
def amfRegistration (s : AmfDereg) (k : RegKind) (a : Access) :
    AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [], [])
  | some (r, _) =>
    if !r.target.has a then (s, [], [.progressBoth])
    else
      let abort : AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
        (({ s with pending := none }).enter r.target .deregistered, [.stop .t3522], [.aborted r.target, .abortedProceedRegistration])
      match k with
      | .initialOrEmergency => abort
      | .mobilityOrPeriodic =>
        if ignoresMobilityRegistration r then (s, [], [.ignoreRegistration, .progressDeregistration]) else abort

/-- Collision with a SERVICE REQUEST: the de-registration procedure is progressed
(both procedures if the request is not for the access of the service request). -/
@[req "REQ-24501-5.5.2.3.5-012"]
def amfService (s : AmfDereg) (a : Access) : AmfDereg × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [], [])
  | some (r, _) => (s, [], [if r.target.has a then .progressDeregistration else .progressBoth])

/-- The AMF handler. -/
def amfHandle (t3522 : Nat) (_ : TCtx AmfTimer) (s : AmfDereg) :
    TEvent AmfIn AmfTimer → AmfDereg × List (TimerCmd AmfTimer) × List AmfOut
  | .input (.start r) => amfStart t3522 s r
  | .input .accept => amfAccept s
  | .input .lowerLayerFailure => amfLowerFailure s
  | .input (.ueDeregistration so a re) => amfUeDereg t3522 s so a re
  | .input (.registration k a) => amfRegistration s k a
  | .input (.serviceRequest a) => amfService s a
  | .expiry .t3522 => amfExpiry t3522 s
  | .expiry _ => (s, [], [])

/-- The AMF machine for the de-registration procedure. -/
def amf (t3522 : Nat) (tg ntg : AmfState := .registered) :
    TimedMachine AmfDereg AmfIn AmfOut AmfTimer :=
  { init := ⟨none, tg, ntg⟩, handle := amfHandle t3522 }

/-! ## UE side: facts, configuration, actions -/

/-- The message and the UE context that the handling of a DEREGISTRATION REQUEST
depends on, besides the facts of `RejectFacts` (integrity check, IEs, network
context), which are reused. -/
structure DFacts extends RejectFacts where
  /-- The De-registration type IE indicates "re-registration required". -/
  reReg : Bool := false
  target : Target := .threeGpp
  /-- The 5GMM cause IE, if present. -/
  cause : Option Nat := none
  /-- The Disaster return wait range IE. -/
  disasterReturnWait : Option Bytes := none
  /-- The PLMN of the AMF is an allowable PLMN of the UE. -/
  amfPlmnAllowable : Bool := false
  /-- The UE is registered over 3GPP access, resp. non-3GPP access. -/
  registered3gpp : Bool := true
  registeredNon3gpp : Bool := false
  /-- The message is for the 5G-RG itself (not an AUN3 device behind it). -/
  forRg : Bool := false
  /-- Tsor-cm timer(s) were running and have stopped. -/
  tsorCmStopped : Bool := false
  /-- PDU sessions exist over the access, and the multicast and MA PDU session
  situation (clause 5.5.2.3.2 items on local release). -/
  pduOn3gpp : Bool := false
  pduOnNon3gpp : Bool := false
  pduMulticast : Bool := false
  maMulticast : Bool := false
  maBoth : Bool := false
  ma3gppOnly : Bool := false
  maNon3gppOnly : Bool := false
  maPdnAndNon3gpp : Bool := false

/-- The UE's configuration and choices. -/
structure DConfig extends Config where
  supportsMint : Bool := false
  supportsUas : Bool := false
  supportsS1 : Bool := true
  /-- A UE not supporting S1 mode may enter PLMN-SEARCH in the abnormal case b
  of clause 5.5.2.3.4 (otherwise ATTEMPTING-REGISTRATION). -/
  abnormalPlmnSearch : Bool := false
  /-- In single-registration mode the abnormal case b takes the first bullet
  (select E-UTRAN) or the second (PLMN-SEARCH). -/
  singleRegSelectEutra : Bool := true
  /-- The UE disables the N1 mode capability when selecting E-UTRAN. -/
  singleRegDisableN1 : Bool := false
  /-- The UE "should" re-establish the PDU sessions (and MA PDU sessions). -/
  reestablishSessions : Bool := true

/-- The timers the UE stops. -/
inductive StopTimer where
  | t3346
  | t3396
  | t3584
  | t3585
  /-- 5GSM back-off timers not related to congestion control. -/
  | backoff5gsm
  /-- ESM back-off timers not related to congestion control (single-registration
  mode). -/
  | backoffEsm
  deriving DecidableEq, Repr

/-- Outputs of the UE: those of the REGISTRATION REJECT handling (`UeAction`) and
the ones specific to the de-registration. -/
inductive DeregAction where
  | ue (a : UeAction)
  | sendAccept
  | localReleasePdu (a : Access)
  | leaveMulticast
  | maReleaseUserPlane (a : Access)
  | maReleaseSession (a : Access)
  | stopTimer (t : StopTimer)
  | deleteAun3Contexts
  | deleteRejectedNssai
  | storeDisasterReturnWait (range : Bytes)
  /-- After the completion and the release of the NAS signalling connection:
  attempt to obtain service on a higher priority PLMN on 3GPP access. -/
  | afterReleaseHigherPriorityPlmn
  /-- After the completion and the release of the NAS signalling connection:
  initial registration over the accesses. -/
  | afterReleaseInitialRegistration (accs : List Access)
  | reestablishPdu (a : Access)
  | reestablishMa (a : Access)
  | startT3502
  /-- The EMM parameters as for a DETACH REQUEST with the EMM cause of the same
  value and detach type "re-attach not required" (TS 24.301). -/
  | emmDetach (cause : Nat)
  /-- Abnormal case b: EPS update status EU2, EMM-DEREGISTERED, delete 4G-GUTI,
  last visited registered TAI, TAI list and eKSI. -/
  | emmAbnormal
  /-- Enter 5GMM-DEREGISTERED and attempt to select E-UTRAN. -/
  | selectEutra
  deriving DecidableEq, Repr

/-- Result of a cause handler: `none` for an abnormal case. -/
abbrev DRes := Option (UeMm × List DeregAction)

/-! ## UE side: helpers -/

/-- Lift actions of the REGISTRATION REJECT handling. -/
def lift (l : List UeAction) : List DeregAction := l.map DeregAction.ue

/-- De-registration for 3GPP access only or both, in single-registration mode:
the EMM parameters are handled. -/
def single (cfg : DConfig) (f : DFacts) : Bool := cfg.singleRegistration && f.target != .nonThreeGpp

/-- The EMM handling "as for a DETACH REQUEST with the same EMM cause". -/
def emmD (cfg : DConfig) (f : DFacts) (c : Nat) : List DeregAction :=
  if single cfg f then [.emmDetach c] else []

/-- EU2 or EU3 handling (#22, #27, #62, #76, #79). -/
def emmE (cfg : DConfig) (f : DFacts) (a : EmmAction) : List DeregAction :=
  if single cfg f then [.ue (.emm a)] else []

/-- Apply `upd` and enter `s` on the accesses of the request (and on both accesses
if `other`: the UE also supports the registration procedure over the other
access); a substate that does not apply to non-3GPP access is replaced. -/
def onT (f : DFacts) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) (other : Bool) : UeMm :=
  (if other then [Access.threeGpp, .nonThreeGpp] else f.target.accs).foldl
    (fun v a => v.modAcc a fun d => { upd d with state := adapt a s }) u

/-- The REGISTRATION REJECT facts that the shared helpers use. The DEREGISTRATION
REQUEST text has no integrity-check condition, so it is taken as checked. -/
def rf (f : DFacts) : RejectFacts := { f.toRejectFacts with integrityChecked := true }

/-- The handling "in addition for the other access". -/
def oth (cfg : DConfig) (f : DFacts) (sameNet : Bool) : Bool :=
  otherToo cfg.toConfig (rf f) sameNet

/-- The selection after a cause: PLMN selection or network selection (non-3GPP) per
access of the request. -/
def selection (f : DFacts) (u : UeMm) : List UeAction :=
  f.target.accs.map fun a =>
    if a == .threeGpp then (if snpnMode u then UeAction.snpnSelection else UeAction.plmnSelection)
    else UeAction.networkSelectionNon3gpp

/-- The Disaster return wait range is stored for a UE supporting MINT. -/
def disasterWait (cfg : DConfig) (f : DFacts) : List DeregAction :=
  match f.disasterReturnWait with
  | some r => if cfg.supportsMint then [.storeDisasterReturnWait r] else []
  | none => []

/-! ## UE side: the 5GMM causes (clause 5.5.2.3.2) -/

/-- Causes #3, #6 and #7: 5U3, delete the 5G-GUTI, last visited registered TAI,
TAI list and ngKSI; the USIM (PLMN) or the selected entry of the list of
subscriber data (SNPN) is considered invalid; NO-SUPI (not when registered for
onboarding services, which resets the counter, stores the SNPN in the
permanently forbidden list for onboarding and searches an SNPN). #3 and #6 also
delete the equivalent PLMNs or SNPNs and treat non-EPS services. -/
@[req "REQ-24501-5.5.2.3.2-057" "REQ-24501-5.5.2.3.2-058" "REQ-24501-5.5.2.3.2-059"
  "REQ-24501-5.5.2.3.2-060" "REQ-24501-5.5.2.3.2-061" "REQ-24501-5.5.2.3.2-062"
  "REQ-24501-5.5.2.3.2-063" "REQ-24501-5.5.2.3.2-064" "REQ-24501-5.5.2.3.2-065"
  "REQ-24501-5.5.2.3.2-066" "REQ-24501-5.5.2.3.2-067" "REQ-24501-5.5.2.3.2-068"
  "REQ-24501-5.5.2.3.2-069" "REQ-24501-5.5.2.3.2-070" "REQ-24501-5.5.2.3.2-071"
  "REQ-24501-5.5.2.3.2-072" "REQ-24501-5.5.2.3.2-073" "REQ-24501-5.5.2.3.2-074"
  "REQ-24501-5.5.2.3.2-075"]
def cause367 (cfg : DConfig) (f : DFacts) (u : UeMm) (c : Nat) : DRes :=
  let illegal := c != 7
  let ob := onboarding u
  let u1 := onT f u (fun d => delAllIds (set5U3 d)) (if ob then .deregistered .plmnSearch else .deregistered .noSupi) (oth cfg f false)
  let u2 : UeMm :=
    if ob then { u1 with registrationAttempts := 0, forbiddenOnboarding := u.servingNet :: u1.forbiddenOnboarding }
    else
      match u.net with
      | .plmn => { u1 with usimValid3gpp := false, usimValidNon3gpp := false }
      | .snpn _ false => { u1 with entryValid3gpp := false, entryValidNon3gpp := false, usimValid3gpp := if f.authInCurrentSnpn then false else u1.usimValid3gpp, usimValidNon3gpp := if f.authInCurrentSnpn then false else u1.usimValidNon3gpp }
      | .snpn _ true => { u1 with entryValid3gpp := false, usimValid3gpp := if f.authInCurrentSnpn then false else u1.usimValid3gpp, usimValidNon3gpp := if f.authInCurrentSnpn then false else u1.usimValidNon3gpp }
  let u3 : UeMm := if illegal && !ob then { u2 with ePlmns := [], eSnpns := [] } else u2
  let u4 : UeMm := if single cfg f && illegal && !ob then { u3 with usimValidNonEps := false } else u3
  some (u4, lift ((if cfg.t3245Configured && !ob then [UeAction.startT3245] else [])
      ++ (if ob then [UeAction.snpnSelectionOrOnboarding] else [])) ++ emmD cfg f c)

/-- Cause #11 (PLMN not allowed). Abnormal in an SNPN. Otherwise 5U3, delete
identities and the equivalent PLMNs, reset the counter, PLMN-SEARCH (3GPP) or
LIMITED-SERVICE (non-3GPP), store the PLMN in the forbidden PLMN list, T3245 if
configured, selection; a MINT UE stores the Disaster return wait range. -/
@[req "REQ-24501-5.5.2.3.2-076" "REQ-24501-5.5.2.3.2-077" "REQ-24501-5.5.2.3.2-078"
  "REQ-24501-5.5.2.3.2-079" "REQ-24501-5.5.2.3.2-080" "REQ-24501-5.5.2.3.2-081"
  "REQ-24501-5.5.2.3.2-082" "REQ-24501-5.5.2.3.2-083"]
def cause11 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if f.cellSnpn && snpnMode u then none
  else
    let u1 := onT f u (fun d => delAllIds (set5U3 d)) (.deregistered .plmnSearch) (oth cfg f true)
    let u2 := resetAttempts { u1 with ePlmns := [] }
    some (u2, lift ([UeAction.storeForbidden .forbiddenPlmn u.servingNet {}] ++ (if cfg.t3245Configured then [UeAction.startT3245] else []) ++ selection f u)
      ++ emmD cfg f 11 ++ disasterWait cfg f)

/-- Cause #12 (Tracking area not allowed): 5U3, delete the last visited
registered TAI and TAI list (and the 5G-GUTI and ngKSI unless registered to the
same PLMN over both accesses), reset the counter, LIMITED-SERVICE, store the
current TAI in the list of "5GS forbidden tracking areas for regional provision
of service" (not when the IE with forbidden TAIs is included, except in SNPN
access operation mode). -/
@[req "REQ-24501-5.5.2.3.2-084" "REQ-24501-5.5.2.3.2-085" "REQ-24501-5.5.2.3.2-086"
  "REQ-24501-5.5.2.3.2-087" "REQ-24501-5.5.2.3.2-088" "REQ-24501-5.5.2.3.2-089"
  "REQ-24501-5.5.2.3.2-090"]
def cause12 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
  let u1 := resetAttempts (onT f u upd (.deregistered .limitedService) false)
  let st := if snpnMode u || f.forbiddenRegional.isNone then storeTai cfg.toConfig (rf f) u .tai5gsRegional else []
  some (u1, lift st ++ emmD cfg f 12)

/-- Cause #13 (Roaming not allowed in this tracking area): as #12 for the list of
"5GS forbidden tracking areas for roaming", also deleting the equivalent PLMNs or
SNPNs; then PLMN-SEARCH for 3GPP access and LIMITED-SERVICE for non-3GPP access (`adapt`) and a selection; a
MINT UE stores the Disaster return wait range if the PLMN of the AMF is an
allowable PLMN. -/
@[req "REQ-24501-5.5.2.3.2-091" "REQ-24501-5.5.2.3.2-092" "REQ-24501-5.5.2.3.2-093"
  "REQ-24501-5.5.2.3.2-094" "REQ-24501-5.5.2.3.2-095" "REQ-24501-5.5.2.3.2-096"
  "REQ-24501-5.5.2.3.2-097" "REQ-24501-5.5.2.3.2-098" "REQ-24501-5.5.2.3.2-099"
  "REQ-24501-5.5.2.3.2-100"]
def cause13 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
  let u1 := onT f u upd (.deregistered .plmnSearch) false
  let u2 := resetAttempts (if f.samePlmnBothAccesses then u1 else { u1 with ePlmns := [], eSnpns := [] })
  let st := if snpnMode u || f.forbiddenRoaming.isNone then storeTai cfg.toConfig (rf f) u .tai5gsRoaming else []
  some (u2, lift (st ++ selection f u) ++ emmD cfg f 13 ++ (if f.amfPlmnAllowable then disasterWait cfg f else []))

/-- Cause #15 (No suitable cells in tracking area). Abnormal when received over
non-3GPP access for non-3GPP access only. As #12 with the roaming list; the
current TAI is stored in a PLMN (not when the forbidden TAI IE or the Access
technology utilization control IE is included), always in an SNPN; the access
technology restriction is stored with the PLMN; then the UE searches for a
suitable cell in another tracking area. -/
@[req "REQ-24501-5.5.2.3.2-101" "REQ-24501-5.5.2.3.2-102" "REQ-24501-5.5.2.3.2-103"
  "REQ-24501-5.5.2.3.2-104" "REQ-24501-5.5.2.3.2-105" "REQ-24501-5.5.2.3.2-106"
  "REQ-24501-5.5.2.3.2-107" "REQ-24501-5.5.2.3.2-108" "REQ-24501-5.5.2.3.2-109"
  "REQ-24501-5.5.2.3.2-110"]
def cause15 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if cfg.access == .nonThreeGpp && f.target == .nonThreeGpp then none
  else
    let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let u1 := resetAttempts (onT f u upd (.deregistered .limitedService) false)
    let cond := f.forbiddenRoaming.isNone && f.accessTechControl.isNone
    let st := if snpnMode u || cond then storeTai cfg.toConfig (rf f) u .tai5gsRoaming else []
    let atc : List UeAction :=
      match f.accessTechControl with
      | some b => [UeAction.storeForbidden .plmnAccessTechRestrictions u.servingNet { accessTechControl := some b }]
      | none => []
    some (u1, lift (st ++ atc ++ [UeAction.searchSuitableCell]) ++ emmD cfg f 15)

/-- Cause #22 (Congestion): with a T3346 value that is neither zero nor
deactivated: stop T3346 if running, 5U2, reset the counter,
ATTEMPTING-REGISTRATION, start T3346 with the value of the IE; otherwise abnormal. -/
@[req "REQ-24501-5.5.2.3.2-111" "REQ-24501-5.5.2.3.2-112" "REQ-24501-5.5.2.3.2-113"
  "REQ-24501-5.5.2.3.2-114"]
def cause22 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  match f.t3346 with
  | some (.ticks n) =>
    if n == 0 then none
    else
      let u1 := resetAttempts (onT f u set5U2 (.deregistered .attemptingRegistration) false)
      some (u1, lift [UeAction.stopT3346, .startT3346 (some n)] ++ emmE cfg f .eu2Deregistered)
  | _ => none

/-- Cause #27 (N1 mode not allowed): 5U3, delete identities, reset the counter,
LIMITED-SERVICE, disable the N1 mode capability for both accesses; in
single-registration mode EU3. -/
@[req "REQ-24501-5.5.2.3.2-115" "REQ-24501-5.5.2.3.2-116" "REQ-24501-5.5.2.3.2-117"
  "REQ-24501-5.5.2.3.2-118" "REQ-24501-5.5.2.3.2-119"]
def cause27 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  let u1 := resetAttempts (onT f u (fun d => delAllIds (set5U3 d)) (.deregistered .limitedService) false)
  some (u1, lift [UeAction.disableN1 .threeGpp, .disableN1 .nonThreeGpp] ++ emmE cfg f .eu3Deregistered)

/-- Cause #36 (IAB-node operation not authorized): only over 3GPP access by an
IAB-node, otherwise abnormal. 5U3, delete identities. PLMN: delete the equivalent
PLMNs, reset the counter, forbidden PLMN list, T3245, PLMN-SEARCH, PLMN selection,
EMM. SNPN: reset the counter, temporarily forbidden lists, PLMN-SEARCH and an
SNPN selection. -/
@[req "REQ-24501-5.5.2.3.2-120" "REQ-24501-5.5.2.3.2-121" "REQ-24501-5.5.2.3.2-122"
  "REQ-24501-5.5.2.3.2-123" "REQ-24501-5.5.2.3.2-124" "REQ-24501-5.5.2.3.2-125"
  "REQ-24501-5.5.2.3.2-126" "REQ-24501-5.5.2.3.2-127"]
def cause36 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if cfg.access == .nonThreeGpp || !cfg.iabNode then none
  else
    let u1 := onT f u (fun d => delAllIds (set5U3 d)) (.deregistered .plmnSearch) false
    if snpnMode u then
      some (resetAttempts u1,
        lift (snpnForbid cfg.toConfig (rf f) u false [.threeGpp] ++ [UeAction.snpnSelection]))
    else
      some (resetAttempts { u1 with ePlmns := [] },
        lift ([UeAction.storeForbidden .forbiddenPlmn u.servingNet {}] ++ (if cfg.t3245Configured then [UeAction.startT3245] else [])
          ++ [UeAction.plmnSelection]) ++ emmD cfg f 36)

/-- The forbidden TAI storing of the NSSAI decision for a registered UE: the TAIs
of the current registration area (the TAI list of the access) are stored, not
only the current TAI. -/
def forbidArea (area : List Bytes) : UeAction → List UeAction
  | .storeForbidden .tai5gsRoaming t s =>
    if area.isEmpty then [.storeForbidden .tai5gsRoaming t s]
    else area.map fun x => .storeForbidden .tai5gsRoaming x s
  | a => [a]

/-- Cause #62 (No network slices available): 5U2, NORMAL-SERVICE or PLMN-SEARCH,
reset the counter, then the NSSAI decision of clause 5.5.1.2.5 (`nssaiDecision`),
storing the TAIs of the current registration area; the rejected NSSAI itself is
stored by `nssaiActions`. -/
@[req "REQ-24501-5.5.2.3.2-128" "REQ-24501-5.5.2.3.2-129" "REQ-24501-5.5.2.3.2-139"
  "REQ-24501-5.5.2.3.2-140" "REQ-24501-5.5.2.3.2-141" "REQ-24501-5.5.2.3.2-142"
  "REQ-24501-5.5.2.3.2-143" "REQ-24501-5.5.2.3.2-144" "REQ-24501-5.5.2.3.2-145"
  "REQ-24501-5.5.2.3.2-146" "REQ-24501-5.5.2.3.2-147" "REQ-24501-5.5.2.3.2-148"]
def cause62 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  let s : UeState := if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .normalService
  let u1 := resetAttempts (onT f u set5U2 s false)
  let n := (rf f).nssai
  let rfN : RejectFacts := { rf f with nssai := { n with allRejectedSomeRegArea := n.allRejectedSomeRegArea && !n.hasAllowedOrConfigured } }
  let d := nssaiDecision cfg.toConfig rfN u1
  some (d.1, lift (d.2.flatMap (forbidArea (u.acc cfg.access).taiList)) ++ emmE cfg f .eu2Deregistered)

/-- Cause #72 (Non-3GPP access to 5GCN not allowed): applies when received over
non-3GPP access while registered over non-3GPP access, or received over 3GPP
access for non-3GPP access when registered in the same PLMN for both accesses;
the other cases (3GPP access only, ...) are abnormal. 5U3, delete identities for
non-3GPP access, reset the counter, 5GMM-DEREGISTERED for non-3GPP access, disable
N1 mode for non-3GPP access; optionally PLMN-SEARCH when not registered over
3GPP access. -/
@[req "REQ-24501-5.5.2.3.2-149" "REQ-24501-5.5.2.3.2-150" "REQ-24501-5.5.2.3.2-151"
  "REQ-24501-5.5.2.3.2-152" "REQ-24501-5.5.2.3.2-153"]
def cause72 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  let applies := (cfg.access == .nonThreeGpp && f.registeredNon3gpp)
    || (cfg.access == .threeGpp && f.target == .nonThreeGpp && f.samePlmnBothAccesses)
  if cfg.access == .threeGpp && f.target == .threeGpp then none
  else if !applies then some (u, [])
  else
    let upd := fun d => delGutiKsi (delTai (set5U3 d))
    let u1 := resetAttempts (u.modAcc .nonThreeGpp fun d => { upd d with state := .deregistered .normalService })
    let opt := cfg.plmnSearchOnCause72 && !f.registered3gpp
    let u2 := if opt then u1.modAcc .threeGpp fun d => { d with state := .deregistered .plmnSearch } else u1
    some (u2, lift ([UeAction.disableN1 .nonThreeGpp] ++ (if opt then [UeAction.plmnSelection] else [])))

/-- The state and selection after #74 and #75: PLMN-SEARCH and an SNPN selection (or
the onboarding variant), without a distinction of the access. -/
def snpnTailD (_cfg : DConfig) (u : UeMm) : UeState × UeAction :=
  if onboarding u then (.deregistered .plmnSearch, .snpnSelectionOrOnboarding)
  else (.deregistered .plmnSearch, .snpnSelection)

/-- Cause #74 (Temporarily not authorized for this SNPN): only from an SNPN cell in
SNPN access operation mode, otherwise abnormal. 5U3, delete identities and the
equivalent SNPNs, reset the counter, store the SNPN in the temporarily forbidden
lists for the access, PLMN-SEARCH and SNPN selection (onboarding variants). The
text has no handling "in addition" for the other access. -/
@[req "REQ-24501-5.5.2.3.2-154" "REQ-24501-5.5.2.3.2-155" "REQ-24501-5.5.2.3.2-156"
  "REQ-24501-5.5.2.3.2-157" "REQ-24501-5.5.2.3.2-158" "REQ-24501-5.5.2.3.2-159"]
def cause74 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if !(f.cellSnpn && snpnMode u) then none
  else
    let t := snpnTailD cfg u
    let u1 := onT f u (fun d => delAllIds (set5U3 d)) t.1 false
    some (resetAttempts { u1 with eSnpns := [] },
      lift (snpnForbid cfg.toConfig (rf f) u false [cfg.access] true ++ [t.2]))

/-- Cause #75 (Permanently not authorized for this SNPN): as #74 with the
permanently forbidden lists, only from an SNPN cell with a globally-unique SNPN
identity. -/
@[req "REQ-24501-5.5.2.3.2-160" "REQ-24501-5.5.2.3.2-161" "REQ-24501-5.5.2.3.2-162"
  "REQ-24501-5.5.2.3.2-163" "REQ-24501-5.5.2.3.2-164" "REQ-24501-5.5.2.3.2-165"]
def cause75 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if !(f.cellSnpn && snpnMode u && f.snpnGloballyUnique) then none
  else
    let t := snpnTailD cfg u
    let u1 := onT f u (fun d => delAllIds (set5U3 d)) t.1 false
    some (resetAttempts { u1 with eSnpns := [] },
      lift (snpnForbid cfg.toConfig (rf f) u true [cfg.access] true ++ [t.2]))

/-- Cause #76 (Not authorized for this CAG or authorized for CAG cells only):
abnormal over non-3GPP access or from an SNPN cell in SNPN access operation mode.
Otherwise 5U3, reset the counter, update of the CAG information list
(`cagUpdate`); for a message received via 3GPP access in single-registration
mode, EU3. -/
@[req "REQ-24501-5.5.2.3.2-166" "REQ-24501-5.5.2.3.2-167" "REQ-24501-5.5.2.3.2-168"
  "REQ-24501-5.5.2.3.2-169" "REQ-24501-5.5.2.3.2-170" "REQ-24501-5.5.2.3.2-171"
  "REQ-24501-5.5.2.3.2-172" "REQ-24501-5.5.2.3.2-173" "REQ-24501-5.5.2.3.2-174"
  "REQ-24501-5.5.2.3.2-175" "REQ-24501-5.5.2.3.2-176" "REQ-24501-5.5.2.3.2-177"
  "REQ-24501-5.5.2.3.2-178" "REQ-24501-5.5.2.3.2-179" "REQ-24501-5.5.2.3.2-180"
  "REQ-24501-5.5.2.3.2-181" "REQ-24501-5.5.2.3.2-182"]
def cause76 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if cfg.access == .nonThreeGpp || (f.cellSnpn && snpnMode u) then none
  else
    let t := cagUpdate cfg.toConfig (rf f)
    some (resetAttempts (onT f u set5U3 t.1 false),
      lift t.2 ++ (if cfg.singleRegistration then [.ue (.emm .eu3Deregistered)] else []))

/-- Cause #77 (Wireline access area not allowed): only for the 5G-RG or the W-AGF
acting on behalf of an FN-CRG over wireline access; otherwise abnormal. -/
@[req "REQ-24501-5.5.2.3.2-183"]
def cause77 (_cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if f.wireline == .rgCrg || f.wireline == .wagfCrg then
    some (resetAttempts (onT f u (fun d => delAllIds (set5U3 d)) (.deregistered .normalService) false), lift [UeAction.clause5_3_23])
  else none

/-- Cause #78 (PLMN not allowed to operate at the present UE location): abnormal
from a cell not deployed with specific satellite features. Otherwise 5U3, delete
the last visited registered TAI and TAI list (and the equivalent PLMNs, 5G-GUTI
and ngKSI unless registered to the same PLMN over both accesses), reset the
counter, store the PLMN (satellite) or the PLMN/access technology combination
(NG-RAN) with the location, start a timer instance, PLMN-SEARCH and selection. -/
@[req "REQ-24501-5.5.2.3.2-184" "REQ-24501-5.5.2.3.2-185" "REQ-24501-5.5.2.3.2-186"
  "REQ-24501-5.5.2.3.2-187" "REQ-24501-5.5.2.3.2-188" "REQ-24501-5.5.2.3.2-189"
  "REQ-24501-5.5.2.3.2-190" "REQ-24501-5.5.2.3.2-191"]
def cause78 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if !f.satelliteFeaturesCell then none
  else
    let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let u1 := onT f u upd (.deregistered .plmnSearch) false
    let u2 := resetAttempts (if f.samePlmnBothAccesses then u1 else { u1 with ePlmns := [] })
    let l := if f.satelliteAccess then ForbiddenList.plmnNotAllowedAtLocation else .lspPlmnNotAllowedAtLocation
    some (u2, lift [UeAction.storeForbidden l u.servingNet { location := f.location, withAccessTech := !f.satelliteAccess }, .startLocationTimer, .plmnSelection]
      ++ emmD cfg f 78)

/-- Cause #79 (UAS services not allowed): abnormal for a UE that does not support
UAS services. Otherwise 5U2, NORMAL-SERVICE or PLMN-SEARCH, reset the counter, no
CAA-level UAV ID in the next registration to the PLMN; EU2 in single mode. -/
@[req "REQ-24501-5.5.2.3.2-192" "REQ-24501-5.5.2.3.2-193" "REQ-24501-5.5.2.3.2-194"
  "REQ-24501-5.5.2.3.2-195" "REQ-24501-5.5.2.3.2-196"]
def cause79 (cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if !cfg.supportsUas then none
  else
    let s : UeState := if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .normalService
    some (resetAttempts (onT f u set5U2 s false), lift [UeAction.suppressUavId] ++ emmE cfg f .eu2Deregistered)

/-- Cause #93 (Onboarding services terminated): abnormal when the UE is not
registered for onboarding services in SNPN and the cause is received from an SNPN
cell in SNPN access operation mode. Otherwise PLMN-SEARCH and a PLMN selection (not
SNPN access operation mode) or SNPN selection. -/
@[req "REQ-24501-5.5.2.3.2-197" "REQ-24501-5.5.2.3.2-198"]
def cause93 (_cfg : DConfig) (f : DFacts) (u : UeMm) : DRes :=
  if !onboarding u && f.cellSnpn && snpnMode u then none
  else
    some (onT f u (fun d => d) (.deregistered .plmnSearch) false,
      lift [if snpnMode u then UeAction.snpnSelection else UeAction.plmnSelection])

/-- The causes #3, #6, #7, #11, #12, #13, #15, #22, #27, #36, #62, #72, #74 to #79
and #93 are treated by clause 5.5.2.3.2; every other cause is an abnormal case. -/
@[req "REQ-24501-5.5.2.3.2-056"]
def causeHandler (cfg : DConfig) (f : DFacts) (u : UeMm) (c : Nat) : DRes :=
  match c with
  | 3 => cause367 cfg f u 3
  | 6 => cause367 cfg f u 6
  | 7 => cause367 cfg f u 7
  | 11 => cause11 cfg f u
  | 12 => cause12 cfg f u
  | 13 => cause13 cfg f u
  | 15 => cause15 cfg f u
  | 22 => cause22 cfg f u
  | 27 => cause27 cfg f u
  | 36 => cause36 cfg f u
  | 62 => cause62 cfg f u
  | 72 => cause72 cfg f u
  | 74 => cause74 cfg f u
  | 75 => cause75 cfg f u
  | 76 => cause76 cfg f u
  | 77 => cause77 cfg f u
  | 78 => cause78 cfg f u
  | 79 => cause79 cfg f u
  | 93 => cause93 cfg f u
  | _ => none

/-- The causes that clause 5.5.2.3.2 lists. -/
def explicitCauses : List Nat := [3, 6, 7, 11, 12, 13, 15, 22, 27, 36, 62, 72, 74, 75, 76, 77, 78, 79, 93]

/-! ## UE side: abnormal cases (clause 5.5.2.3.4) -/

/-- Abnormal case b: no 5GMM cause IE, a cause that clause 5.5.2.3.2 does not
treat, or a treated cause that is considered abnormal, with "re-registration not
required". The UE deletes the TAI list, last visited registered TAI and the
equivalent PLMNs or SNPNs, sets 5U2 and starts T3502 (and deletes 5G-GUTI and
ngKSI unless registered to the same PLMN over both accesses); then
ATTEMPTING-REGISTRATION, or PLMN-SEARCH for a UE not supporting S1 mode that
chooses so; in single-registration mode it selects E-UTRAN or enters
PLMN-SEARCH, and for a message received via 3GPP access handles the EMM
parameters (EU2, EMM-DEREGISTERED). -/
@[req "REQ-24501-5.5.2.3.4-002" "REQ-24501-5.5.2.3.4-003" "REQ-24501-5.5.2.3.4-004"
  "REQ-24501-5.5.2.3.4-005" "REQ-24501-5.5.2.3.4-006" "REQ-24501-5.5.2.3.4-007"
  "REQ-24501-5.5.2.3.4-008" "REQ-24501-5.5.2.3.4-009"]
def abnormalB (cfg : DConfig) (f : DFacts) (u : UeMm) : UeMm × List DeregAction :=
  let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U2 d) else delGutiKsi (delTai (set5U2 d))
  let sm := single cfg f
  let s : UeState :=
    if sm then (if cfg.singleRegSelectEutra then .deregistered .normalService else .deregistered .plmnSearch)
    else if !cfg.supportsS1 && cfg.abnormalPlmnSearch then .deregistered .plmnSearch
    else .deregistered .attemptingRegistration
  let u1 := onT f u upd s false
  let u2 : UeMm := { u1 with ePlmns := [], eSnpns := [] }
  (u2, [.startT3502]
    ++ (if sm && cfg.singleRegSelectEutra then [.selectEutra] ++ (if cfg.singleRegDisableN1 then [.ue (.disableN1 cfg.access)] else []) else [])
    ++ (if cfg.singleRegistration && cfg.access == .threeGpp then [.emmAbnormal] else []))

/-! ## UE side: the handling of the DEREGISTRATION REQUEST -/

/-- The local release of the PDU sessions and MA PDU sessions over an access, and the
leaving of multicast MBS sessions. -/
@[req "REQ-24501-5.5.2.3.2-001" "REQ-24501-5.5.2.3.2-002" "REQ-24501-5.5.2.3.2-003"
  "REQ-24501-5.5.2.3.2-004" "REQ-24501-5.5.2.3.2-005" "REQ-24501-5.5.2.3.2-012"
  "REQ-24501-5.5.2.3.2-013" "REQ-24501-5.5.2.3.2-014" "REQ-24501-5.5.2.3.2-015"
  "REQ-24501-5.5.2.3.2-022" "REQ-24501-5.5.2.3.2-028"
  "REQ-24501-5.5.2.3.2-029" "REQ-24501-5.5.2.3.2-030" "REQ-24501-5.5.2.3.2-031"
  "REQ-24501-5.5.2.3.2-032" "REQ-24501-5.5.2.3.2-034" "REQ-24501-5.5.2.3.2-035"
  "REQ-24501-5.5.2.3.2-036" "REQ-24501-5.5.2.3.2-037"
  "REQ-24501-5.5.2.3.2-040"]
def releaseFor (f : DFacts) (a : Access) : List DeregAction :=
  (if (if a == .threeGpp then f.pduOn3gpp else f.pduOnNon3gpp) then [DeregAction.localReleasePdu a] else [])
  ++ (if f.maBoth then [.maReleaseUserPlane a] else [])
  ++ (match a with
      | .threeGpp => if f.ma3gppOnly then [DeregAction.maReleaseSession a] else []
      | .nonThreeGpp =>
        (if f.maPdnAndNon3gpp then [DeregAction.maReleaseUserPlane a] else [])
        ++ (if f.maNon3gppOnly then [DeregAction.maReleaseSession a] else []))

/-- A request for both accesses (the UE is registered in the same PLMN over
both): the PDU sessions and the MA PDU sessions over both accesses are released
locally, whole, not only their user plane resources. -/
@[req "REQ-24501-5.5.2.3.2-021" "REQ-24501-5.5.2.3.2-039"]
def releaseBoth (f : DFacts) : List DeregAction :=
  [Access.threeGpp, .nonThreeGpp].flatMap fun a =>
    (if (if a == .threeGpp then f.pduOn3gpp else f.pduOnNon3gpp) then [DeregAction.localReleasePdu a] else [])
    ++ (if f.maBoth || (if a == .threeGpp then f.ma3gppOnly else f.maNon3gppOnly || f.maPdnAndNon3gpp)
        then [.maReleaseSession a] else [])

/-- The local release over the accesses of the request, then leaving the multicast
MBS sessions the sessions are associated with. -/
def release (f : DFacts) : List DeregAction :=
  (if f.target == .both then releaseBoth f else f.target.accs.flatMap (releaseFor f)) ++ (if f.target != .nonThreeGpp && (f.pduMulticast || f.maMulticast) then [.leaveMulticast] else [])

/-- With "re-registration required" the UE stops the timers T3346, T3396, T3584,
T3585 and, for 3GPP access only (the non-3GPP and both-access paragraphs list only the
four timers), the 5GSM back-off timers not related to congestion control and, in
single-registration mode, the ESM back-off timers. -/
@[req "REQ-24501-5.5.2.3.2-006" "REQ-24501-5.5.2.3.2-007" "REQ-24501-5.5.2.3.2-016"
  "REQ-24501-5.5.2.3.2-023"]
def stops (cfg : DConfig) (f : DFacts) : List DeregAction :=
  if f.reReg then
    [.stopTimer .t3346, .stopTimer .t3396, .stopTimer .t3584, .stopTimer .t3585]
    ++ (if f.target == .threeGpp then [.stopTimer .backoff5gsm] else [])
    ++ (if cfg.singleRegistration && f.target == .threeGpp then [.stopTimer .backoffEsm] else [])
  else []

/-- The MA PDU sessions that the UE re-establishes over an access: 3GPP access, user
plane resources on both accesses or 3GPP access only; non-3GPP access, both accesses,
non-3GPP access only, or a PDN connection as a user-plane resource; both accesses
requested, any MA PDU session. -/
def maAgain (f : DFacts) (a : Access) : Bool :=
  if f.target == .both then f.maBoth || f.ma3gppOnly || f.maNon3gppOnly || f.maPdnAndNon3gpp
  else match a with
    | .threeGpp => f.maBoth || f.ma3gppOnly
    | .nonThreeGpp => f.maBoth || f.maNon3gppOnly || f.maPdnAndNon3gpp

/-- After the completion of the procedure and the release of the NAS signalling
connection ("re-registration required"): for 3GPP access (or both) attempt to
obtain service on a higher priority PLMN if Tsor-cm timers were running and have
stopped, otherwise initial registration; over non-3GPP access initial
registration. The UE "should" re-establish the PDU sessions and MA PDU sessions
(`DConfig.reestablishSessions`). -/
@[req "REQ-24501-5.5.2.3.2-009" "REQ-24501-5.5.2.3.2-010" "REQ-24501-5.5.2.3.2-011"
  "REQ-24501-5.5.2.3.2-018" "REQ-24501-5.5.2.3.2-019" "REQ-24501-5.5.2.3.2-020"
  "REQ-24501-5.5.2.3.2-025" "REQ-24501-5.5.2.3.2-026" "REQ-24501-5.5.2.3.2-027"]
def afterReReg (cfg : DConfig) (f : DFacts) : List DeregAction :=
  let first : List DeregAction :=
    if f.target != .nonThreeGpp && f.tsorCmStopped then [.afterReleaseHigherPriorityPlmn]
    else [.afterReleaseInitialRegistration f.target.accs]
  let again : List DeregAction :=
    if cfg.reestablishSessions then
      f.target.accs.flatMap fun a =>
        (if (if a == .threeGpp then f.pduOn3gpp else f.pduOnNon3gpp) then [DeregAction.reestablishPdu a] else [])
        ++ (if maAgain f a then [.reestablishMa a] else [])
    else []
  first ++ again

/-- The storing of the rejected NSSAI of the request: by rejection cause, with the
T3526 timers of the "maximum number of UEs reached" cause (the rules of
clause 5.5.1.2.5, `storeRejectedNssaiActions`). -/
@[req "REQ-24501-5.5.2.3.2-042" "REQ-24501-5.5.2.3.2-043" "REQ-24501-5.5.2.3.2-044"
  "REQ-24501-5.5.2.3.2-045" "REQ-24501-5.5.2.3.2-046" "REQ-24501-5.5.2.3.2-047"
  "REQ-24501-5.5.2.3.2-048" "REQ-24501-5.5.2.3.2-049" "REQ-24501-5.5.2.3.2-050"
  "REQ-24501-5.5.2.3.2-130" "REQ-24501-5.5.2.3.2-131" "REQ-24501-5.5.2.3.2-132"
  "REQ-24501-5.5.2.3.2-133" "REQ-24501-5.5.2.3.2-134" "REQ-24501-5.5.2.3.2-135"
  "REQ-24501-5.5.2.3.2-136" "REQ-24501-5.5.2.3.2-137" "REQ-24501-5.5.2.3.2-138"]
def nssaiActions (cfg : DConfig) (f : DFacts) : List DeregAction :=
  lift (storeRejectedNssaiActions cfg.toConfig f.rejectedNssai)

/-- Whatever the 5GMM cause, a request received via satellite NG-RAN with
forbidden TAI IEs: the TAIs of the serving or an equivalent PLMN are stored. -/
@[req "REQ-24501-5.5.2.3.2-052" "REQ-24501-5.5.2.3.2-053"]
def satTais (f : DFacts) : List DeregAction := lift (satelliteForbidden (rf f))

/-- The 5GMM context after the common part: 5GMM-DEREGISTERED for the access(es) of the
request (the substate is not specified; NORMAL-SERVICE is taken). -/
@[req "REQ-24501-5.5.2.3.2-008" "REQ-24501-5.5.2.3.2-017" "REQ-24501-5.5.2.3.2-024"
  "REQ-24501-5.5.2.3.2-033" "REQ-24501-5.5.2.3.2-038" "REQ-24501-5.5.2.3.2-041"]
def enterDeregistered (f : DFacts) (u : UeMm) : UeMm :=
  onT f u (fun d => d) (.deregistered .normalService) false

/-- The UE handling of a DEREGISTRATION REQUEST. The UE always sends the
DEREGISTRATION ACCEPT (also in the abnormal cases, clause 5.5.2.3.4 a and b) and
deletes the rejected NSSAI then (after storing the one of the request); the 5G-RG deletes the contexts of the AUN3
devices. With "re-registration required" the 5GMM cause IE is ignored and the
UE re-registers after the release of the NAS signalling connection; otherwise
the 5GMM cause decides (`causeHandler`, or the abnormal case `abnormalB`). -/
@[req "REQ-24501-5.5.2.3.2-051" "REQ-24501-5.5.2.3.2-054" "REQ-24501-5.5.2.3.2-055"
  "REQ-24501-5.5.2.3.4-001"]
def ueHandle (cfg : DConfig) (f : DFacts) (u : UeMm) : UeMm × List DeregAction :=
  let pre : List DeregAction :=
    release f ++ stops cfg f ++ nssaiActions cfg f ++ [.sendAccept, .deleteRejectedNssai]
    ++ (if f.forRg then [.deleteAun3Contexts] else [])
  let common := satTais f
  let u0 := enterDeregistered f u
  if f.reReg then (u0, pre ++ common ++ afterReReg cfg f)
  else
    match f.cause with
    | some c =>
      match causeHandler cfg f u0 c with
      | some r => (r.1, pre ++ common ++ r.2)
      | none => let r := abnormalB cfg f u0; (r.1, pre ++ common ++ r.2)
    | none => let r := abnormalB cfg f u0; (r.1, pre ++ common ++ r.2)

end FiveGLean.TS24501.MM.Dereg.Net
