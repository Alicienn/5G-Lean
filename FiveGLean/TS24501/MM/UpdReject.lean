/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdCore
import FiveGLean.TS24501.MM.RegReject
import FiveGLean.TS24501.MM.RegRequest

/-!
# TS 24.501 clauses 5.5.1.3.5, 5.5.1.3.6, 5.5.1.3.6A and 5.5.1.3.6B: mobility and periodic registration update not accepted by the network

Clause 5.5.1.3.5 repeats clause 5.5.1.2.5 (`RegReject`) with differences. This module
reuses the types of `RegReject` (`RejectFacts`, `UeAction`, `ForbiddenList`, `Scope`,
the net-side `NetInput` and `NetPlan`, the helper functions) and wraps its per-cause
functions where the text says the same thing (#3, #6, #7, #11, #12, #36, #73, #74, #75,
#77, #81, #82). It writes new functions where the text differs:

* the UE is registered, so the states are 5GMM-REGISTERED substates for #13, #15, #22,
  #27, #31, #62, #76, #79 and #80, and the identities are kept for #13, #15, #22, #27,
  #31, #62, #76 and #80;
* the EMM parameters are handled as for a rejected normal tracking area updating
  (`Emm.tauRejected`), or as EU2 or EU3 with the tracking area updating attempt counter
  reset (`Emm.eps`);
* #9 and #10 exist only here (the UE re-registers with an initial registration);
* emergency PDU sessions and emergency services fallback change #9, #10, #15 and #22;
* the Disaster return wait range IE of #11 and #13;
* the registration attempt counter is set to 5 for #95, #96, #97, #99 and #111 whatever
  the request ("should", `Config.base.counterToFive`; clause 5.5.1.3.7 case d has no
  emergency exception).

`hook` returns `Reg.RejectOutcome`: `handled` when the cause handling ends the procedure,
`abnormal toMax` for an abnormal case (clause 5.5.1.3.7 case d), `discarded` when the
message is ignored. The actions for the other layers are in `hookActions`.

The second part gives the UE actions of clauses 5.5.1.3.6 (update for initiating an
emergency PDU session not accepted), 5.5.1.3.6A (emergency services fallback) and
5.5.1.3.6B (pending emergency services fallback).
-/

namespace FiveGLean.TS24501.MM.Upd.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (RejectOutcome)
open FiveGLean.TS24501.MM.Reg.Request (Choice)
open FiveGLean.TS24501.MM.Reg.Reject
  (RejectFacts UeAction EmmAction ForbiddenList Scope CounterKind NetPlan NssaiCause
   onAccess otherOf snpnMode onboarding set5U3 set5U2 delTai delGutiKsi delAllIds resetAttempts
   storeTai counterMaxFor satelliteForbidden discards clause5_3_20_2Applies semanticCause
   nssaiDecision storeRejectedNssaiActions cagUpdate onAccessRaw)
open FiveGLean.TS24501.MM.Reg.Reject renaming Config → RejConfig, NetInput → RejNetInput, plan → rejPlan

/-! ## Network side (clause 5.5.1.3.5, first part) -/

/-- What the AMF knows when a mobility or periodic registration update cannot be
accepted: the conditions of `RegReject.NetInput`, and the cases that only exist for
the update. -/
structure NetCtx where
  base : RejNetInput := {}
  /-- After an inter-system change from S1 mode to N1 mode, the AMF is informed that
  the integrity verification of the TRACKING AREA UPDATE REQUEST has failed in the
  MME. -/
  s1ToN1IntegrityFailure : Bool := false
  /-- The AMF can retrieve the 5G NAS security context indicated by the ngKSI and
  5G-GUTI. -/
  contextRetrievable : Bool := false
  /-- The AMF needs to reject the update. -/
  needsReject : Bool := false
  /-- Reading of items a) and c) of the S1 to N1 case: item c) does not depend on item a),
  so a rejection the AMF needs wins over a retrievable context (the literal reading, the
  default). With `false` a retrievable context is handled first. -/
  rejectOverridesContext : Bool := true
  /-- No emergency PDU session has been established for the UE (condition c) of #62). -/
  noEmergencyPduSession : Bool := true
  /-- The access technology of the NG-RAN cell on which the REGISTRATION REQUEST was
  received (for the Access technology utilization control IE of #15). -/
  cellAccessTech : Bytes := []
  /-- The AMF initiates the identification procedure (it "may") when it cannot
  retrieve the context. -/
  useIdentification : Bool := true
  /-- A UE supporting MINT is rejected because the disaster condition is no longer
  applicable in its location. -/
  mintDisasterEnded : Bool := false
  /-- The PLMN is a forbidden PLMN of the UE. -/
  plmnForbiddenForUe : Bool := false
  /-- The AMF includes a disaster return wait range (it "may"). -/
  includeDisasterReturnWait : Bool := false

/-- The type of access technology utilization control. -/
inductive AtcType where
  | currentPlmn
  deriving DecidableEq, Repr

/-- The content of the Access technology utilization control IE that the AMF builds. -/
structure AtcIe where
  type : AtcType := .currentPlmn
  /-- The access technology of the cell on which the request was received, indicated as
  restricted. -/
  restrictedTech : Bytes := []
  deriving DecidableEq, Repr

/-- What the AMF does with an update. -/
inductive NetDecision where
  /-- Proceed as specified in clause 5.5.1.3.4. -/
  | proceedAsAccept
  /-- Send an IDENTITY REQUEST with the type of identity SUCI before the actions of
  clause 4.4.4.3. -/
  | identification
  /-- Send a REGISTRATION REJECT as planned, with a Disaster return wait range IE if
  the flag is set. -/
  | reject (p : NetPlan) (disasterReturnWait : Bool) (atc : Option AtcIe := none)
  /-- The network operates as described in bullet i) of clause 5.5.1.3.8 (CAG
  restriction for a UE that does not support CAG). -/
  | asClause5_5_1_3_8_i
  deriving DecidableEq, Repr

/-- The decision of the AMF. After an S1 to N1 change with an integrity failure at the
MME it proceeds when it retrieves the context, rejects with #9 when it needs to reject
and otherwise may identify the UE. A MINT UE whose disaster condition ended gets #11
(forbidden PLMN) or #13. Every other rejection is that of an initial registration
(`RegReject.plan`), with the same priority between the causes (none is given). -/
@[req "REQ-24501-5.5.1.3.5-001" "REQ-24501-5.5.1.3.5-002" "REQ-24501-5.5.1.3.5-003"
  "REQ-24501-5.5.1.3.5-004" "REQ-24501-5.5.1.3.5-005" "REQ-24501-5.5.1.3.5-006"
  "REQ-24501-5.5.1.3.5-007" "REQ-24501-5.5.1.3.5-009" "REQ-24501-5.5.1.3.5-010"
  "REQ-24501-5.5.1.3.5-011" "REQ-24501-5.5.1.3.5-012" "REQ-24501-5.5.1.3.5-013"
  "REQ-24501-5.5.1.3.5-014" "REQ-24501-5.5.1.3.5-015" "REQ-24501-5.5.1.3.5-016"
  "REQ-24501-5.5.1.3.5-017" "REQ-24501-5.5.1.3.5-018" "REQ-24501-5.5.1.3.5-019"
  "REQ-24501-5.5.1.3.5-020" "REQ-24501-5.5.1.3.5-021" "REQ-24501-5.5.1.3.5-022"
  "REQ-24501-5.5.1.3.5-023" "REQ-24501-5.5.1.3.5-024" "REQ-24501-5.5.1.3.5-025"
  "REQ-24501-5.5.1.3.5-026" "REQ-24501-5.5.1.3.5-027" "REQ-24501-5.5.1.3.5-028"
  "REQ-24501-5.5.1.3.5-038" "REQ-24501-5.5.1.3.5-039"]
def decide (i : NetCtx) : Option NetDecision :=
  if i.s1ToN1IntegrityFailure then
    if i.needsReject && i.rejectOverridesContext then some (.reject { cause := 9 } false)
    else if i.contextRetrievable then some .proceedAsAccept
    else if i.needsReject then some (.reject { cause := 9 } false)
    else if i.useIdentification then some .identification
    else none
  else if i.mintDisasterEnded then
    some (.reject { cause := if i.plmnForbiddenForUe then 11 else 13 } i.includeDisasterReturnWait)
  else
    match rejPlan { i.base with noNetworkSlices := i.base.noNetworkSlices && i.noEmergencyPduSession } with
    | none => none
    | some p =>
      if p.asClause5_5_1_2_8_j then some .asClause5_5_1_3_8_i
      else some (.reject p false (if p.accessTechControlIe then some { restrictedTech := i.cellAccessTech } else none))

/-! ## UE side: facts, configuration and actions -/

/-- The identity chosen in a shared network, and the TAI constructed from it and the
TAC of the broadcast system information. -/
structure Shared where
  /-- The PLMN or SNPN identity the UE chose among those broadcast. -/
  net : Bytes
  /-- The TAI constructed from the chosen identity (for an SNPN, from its PLMN identity
  part) and the TAC. -/
  tai : Bytes
  deriving DecidableEq, Repr

/-- The message and the context of the update that the UE handles. -/
structure Facts where
  /-- The facts of `RegReject`. -/
  base : RejectFacts := {}
  /-- The cell is in a shared network. -/
  shared : Option Shared := none
  /-- The update was initiated to enable the service request procedure for emergency
  services fallback. -/
  esFallback : Bool := false
  /-- The update was initiated for an emergency PDU session. -/
  emergencyPdu : Bool := false
  /-- The access category of the update (4, 5 or 9 for the MO IMS calls and
  signalling that are notified on #22). -/
  accessCategory : Nat := 0
  /-- The UE operating in single-registration mode has changed to S1 mode. -/
  changedToS1 : Bool := false
  /-- The Disaster return wait range IE of the message. -/
  disasterReturnWait : Option Bytes := none
  /-- The TAIs of the current registration area. -/
  registrationAreaTais : List Bytes := []

/-- The UE's configuration: that of `RegReject`, and the support of MINT. -/
structure Config where
  base : RejConfig := {}
  supportsMint : Bool := false

/-- The update-specific part of the EMM handling of TS 24.301. -/
inductive Emm where
  /-- Handle the EMM parameters EMM state, EPS update status, 4G-GUTI, last visited
  registered TAI, TAI list, eKSI and tracking area updating attempt counter as when the
  normal tracking area updating is rejected with the EMM cause with the same value. -/
  | tauRejected (cause : Nat)
  /-- Handle the EMM state only (#10). -/
  | emmStateOnly (cause : Nat)
  /-- Set the EPS update status to EU2 or EU3 (deleting the 4G-GUTI, last visited
  registered TAI, TAI list and eKSI if `deleteIds`), reset the tracking area updating
  attempt counter and enter EMM-REGISTERED or EMM-DEREGISTERED. -/
  | eps (eu3 : Bool) (deleteIds : Bool) (registered : Bool)
  deriving DecidableEq, Repr

/-- The actions for the other layers: those of `RegReject` and the ones that exist for
the update. -/
inductive Action where
  | base (a : UeAction)
  | emm (a : Emm)
  /-- Attempt to select an E-UTRA cell connected to EPC or 5GCN (clause 5.5.1.3.5 #9,
  #10 and #15). -/
  | selectEutraForEsFallback
  /-- Automatically initiate the initial registration procedure. -/
  | initiateInitialRegistration
  /-- Notify the upper layers that the request was not accepted due to network
  congestion (#22, access categories 4, 5 and 9). -/
  | notifyCongestion
  /-- Delete the stored disaster return wait range and store this one. -/
  | storeDisasterReturnWait (range : Bytes)
  deriving DecidableEq

/-- The result of the cause handling. -/
abbrev Res := UeMm × RejectOutcome × List Action

def liftEmm : EmmAction → Emm
  | .attachRejectedSameCause c => .tauRejected c
  | .eu3Deregistered => .eps true true false
  | .eu2Deregistered => .eps false false true

/-- The actions of `RegReject` as update actions (the EMM actions as for a rejected
tracking area updating). -/
def lift (l : List UeAction) : List Action :=
  l.map fun
    | .emm a => .emm (liftEmm a)
    | a => .base a

/-- A result of `RegReject` for the update. -/
def wrap (r : FiveGLean.TS24501.MM.Reg.Reject.Res) : Res := (r.1, r.2.1, lift r.2.2)

/-- The EMM handling, in single-registration mode over 3GPP access. -/
def emmU (cfg : Config) (a : Emm) : List Action :=
  if cfg.base.singleRegistration && cfg.base.access == .threeGpp then [.emm a] else []

def abn (u : UeMm) (toFive : Bool := false) : Res := (u, .abnormal toFive, [])

/-- Apply `upd` and enter `s` on the access of the message, without any replacement of
the state (the update is for a registered UE: a REGISTERED substate stays as the text
says). -/
def onAcc (cfg : Config) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) : UeMm :=
  u.modAcc cfg.base.access fun d => { upd d with state := s }

/-- Remove the TAI from the stored TAI list, if present. -/
def removeTai (t : Bytes) (d : AccessData) : AccessData := { d with taiList := d.taiList.filter (· != t) }

/-- The Disaster return wait range IE: for a UE that supports MINT, the stored range is
replaced. -/
@[req "REQ-24501-5.5.1.3.5-089" "REQ-24501-5.5.1.3.5-110"]
def disasterStore (cfg : Config) (f : Facts) : List Action :=
  match f.disasterReturnWait with
  | some r => if cfg.supportsMint then [.storeDisasterReturnWait r] else []
  | none => []

/-- The actions for an emergency services fallback: select an E-UTRA cell, and, if the
UE operating in single-registration mode has changed to S1 mode, disable the N1 mode
capability for 3GPP access. Nothing otherwise. -/
def esFallbackActions (cfg : Config) (f : Facts) : List Action :=
  if f.esFallback then
    .selectEutraForEsFallback :: (if f.changedToS1 && cfg.base.singleRegistration then [.base (.disableN1 .threeGpp)] else [])
  else []

/-- The rejected request was neither for initiating an emergency PDU session nor for
emergency services fallback: the UE initiates an initial registration. -/
def reRegister (f : Facts) : List Action :=
  if !f.emergencyPdu && !f.esFallback then [.initiateInitialRegistration] else []

/-! ## Shared network (clause 5.5.1.3.5, before the cause values) -/

/-- In a shared network the UE uses the chosen identity for the forbidden PLMN or SNPN
lists and the TAI constructed from it for the forbidden tracking area lists; the
handlers below see that identity as the serving network and that TAI as the current
TAI. -/
@[req "REQ-24501-5.5.1.3.5-031" "REQ-24501-5.5.1.3.5-032" "REQ-24501-5.5.1.3.5-033"
  "REQ-24501-5.5.1.3.5-034" "REQ-24501-5.5.1.3.5-035" "REQ-24501-5.5.1.3.5-036"
  "REQ-24501-5.5.1.3.5-037"]
def adjust (f : Facts) (u : UeMm) : UeMm × Facts :=
  match f.shared with
  | some s => ({ u with servingNet := s.net }, { f with base := { f.base with currentTai := s.tai } })
  | none => (u, f)

/-! ## Causes #3, #6 and #7 -/

/-- Causes #3 (Illegal UE), #6 (Illegal ME) and #7 (5GS services not allowed): as in
clause 5.5.1.2.5; the EMM parameters are handled as for a rejected tracking area
updating. -/
@[req "REQ-24501-5.5.1.3.5-041" "REQ-24501-5.5.1.3.5-042" "REQ-24501-5.5.1.3.5-043"
  "REQ-24501-5.5.1.3.5-044" "REQ-24501-5.5.1.3.5-045" "REQ-24501-5.5.1.3.5-046"
  "REQ-24501-5.5.1.3.5-047" "REQ-24501-5.5.1.3.5-048" "REQ-24501-5.5.1.3.5-049"
  "REQ-24501-5.5.1.3.5-050" "REQ-24501-5.5.1.3.5-051" "REQ-24501-5.5.1.3.5-052"
  "REQ-24501-5.5.1.3.5-053" "REQ-24501-5.5.1.3.5-054" "REQ-24501-5.5.1.3.5-055"
  "REQ-24501-5.5.1.3.5-056" "REQ-24501-5.5.1.3.5-057" "REQ-24501-5.5.1.3.5-058"
  "REQ-24501-5.5.1.3.5-059" "REQ-24501-5.5.1.3.5-060" "REQ-24501-5.5.1.3.5-061"
  "REQ-24501-5.5.1.3.5-062" "REQ-24501-5.5.1.3.5-063" "REQ-24501-5.5.1.3.5-064"
  "REQ-24501-5.5.1.3.5-065" "REQ-24501-5.5.1.3.5-066" "REQ-24501-5.5.1.3.5-067"
  "REQ-24501-5.5.1.3.5-068" "REQ-24501-5.5.1.3.5-069"]
def cause367 (cfg : Config) (f : Facts) (u : UeMm) (illegal : Bool) (emmCause : Nat) : Res :=
  wrap (Reg.Reject.cause367 cfg.base f.base u illegal emmCause)

/-! ## Causes #9 and #10 -/

/-- Cause #9 (UE identity cannot be derived by the network): 5U2, delete the 5G-GUTI,
last visited registered TAI, TAI list and ngKSI, enter 5GMM-DEREGISTERED; then the UE
selects an E-UTRA cell for an emergency services fallback, or initiates the initial
registration if the request was neither for an emergency PDU session nor for an
emergency services fallback. The text names no substate and no counter reset: the model
enters `NORMAL-SERVICE` and leaves the counter. -/
@[req "REQ-24501-5.5.1.3.5-070" "REQ-24501-5.5.1.3.5-071" "REQ-24501-5.5.1.3.5-072"
  "REQ-24501-5.5.1.3.5-073" "REQ-24501-5.5.1.3.5-074" "REQ-24501-5.5.1.3.5-075"]
def cause9 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  (onAcc cfg u (fun d => delAllIds (set5U2 d)) (.deregistered .normalService), .handled,
    esFallbackActions cfg f ++ reRegister f ++ emmU cfg (.tauRejected 9))

/-- The mapped and the partial native security contexts are deleted. -/
def dropMappedAndPartial (s : Store) : Store :=
  { current := s.current.filter fun c => !c.isMapped && !c.isPartial
    nonCurrent := s.nonCurrent.filter fun c => !c.isMapped && !c.isPartial }

/-- Cause #10 (implicitly de-registered): enter 5GMM-DEREGISTERED.NORMAL-SERVICE and
delete any mapped or partial native 5G NAS security context; then as #9. -/
@[req "REQ-24501-5.5.1.3.5-076" "REQ-24501-5.5.1.3.5-077" "REQ-24501-5.5.1.3.5-078"
  "REQ-24501-5.5.1.3.5-079" "REQ-24501-5.5.1.3.5-080" "REQ-24501-5.5.1.3.5-081"]
def cause10 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  (onAcc cfg u (fun d => { d with store := dropMappedAndPartial d.store }) (.deregistered .normalService), .handled,
    esFallbackActions cfg f ++ reRegister f ++ emmU cfg (.emmStateOnly 10))

/-! ## Causes #11, #12 and #13 -/

/-- Cause #11 (PLMN not allowed): as in clause 5.5.1.2.5, and a Disaster return wait
range is stored by a UE that supports MINT. -/
@[req "REQ-24501-5.5.1.3.5-082" "REQ-24501-5.5.1.3.5-083" "REQ-24501-5.5.1.3.5-084"
  "REQ-24501-5.5.1.3.5-085" "REQ-24501-5.5.1.3.5-086" "REQ-24501-5.5.1.3.5-087"
  "REQ-24501-5.5.1.3.5-088" "REQ-24501-5.5.1.3.5-089"]
def cause11 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let r := wrap (Reg.Reject.cause11 cfg.base f.base u)
  if r.2.1 == .handled then (r.1, r.2.1, r.2.2 ++ disasterStore cfg f) else r

/-- Cause #12 (Tracking area not allowed): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-090" "REQ-24501-5.5.1.3.5-091" "REQ-24501-5.5.1.3.5-092"
  "REQ-24501-5.5.1.3.5-093" "REQ-24501-5.5.1.3.5-094" "REQ-24501-5.5.1.3.5-095"
  "REQ-24501-5.5.1.3.5-096" "REQ-24501-5.5.1.3.5-097" "REQ-24501-5.5.1.3.5-098"]
def cause12 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause12 cfg.base f.base u)

/-- Cause #13 (Roaming not allowed in this tracking area): 5U3 (the identities are
kept), delete the lists of equivalent PLMNs or SNPNs unless registered to the same PLMN
over both accesses, reset the counter, enter 5GMM-REGISTERED.PLMN-SEARCH (3GPP) or
5GMM-REGISTERED.LIMITED-SERVICE (non-3GPP). With S1 mode and dual registration the PLMN
is chosen as in clause 4.8.3 and nothing else is stored; otherwise the current TAI is
stored in the list of "5GS forbidden tracking areas for roaming" (when the forbidden
TAI IE is absent, or in an SNPN) and, outside an SNPN, removed from the TAI list, and a PLMN or SNPN
(3GPP) or network (non-3GPP) selection follows. -/
@[req "REQ-24501-5.5.1.3.5-099" "REQ-24501-5.5.1.3.5-100" "REQ-24501-5.5.1.3.5-101"
  "REQ-24501-5.5.1.3.5-102" "REQ-24501-5.5.1.3.5-103" "REQ-24501-5.5.1.3.5-104"
  "REQ-24501-5.5.1.3.5-105" "REQ-24501-5.5.1.3.5-106" "REQ-24501-5.5.1.3.5-107"
  "REQ-24501-5.5.1.3.5-108" "REQ-24501-5.5.1.3.5-109" "REQ-24501-5.5.1.3.5-110"]
def cause13 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  let s : UeState := if c.access == .threeGpp then .registered .plmnSearch else .registered .limitedService
  let stored := !b.dualRegistrationS1 && (snpnMode u || b.forbiddenRoaming.isNone)
  let upd := fun (d : AccessData) => if stored && !snpnMode u then removeTai b.currentTai (set5U3 d) else set5U3 d
  let u1 := onAcc cfg u upd s
  let u2 := resetAttempts (if b.samePlmnBothAccesses then u1 else { u1 with ePlmns := [], eSnpns := [] })
  let st : List UeAction := if stored then storeTai c b u .tai5gsRoaming else []
  let sel : List UeAction :=
    if c.access == .nonThreeGpp then [.networkSelectionNon3gpp]
    else if b.dualRegistrationS1 then [.plmnChosenPer4_8_3]
    else if snpnMode u then [.snpnSelection] else [.plmnSelection]
  (u2, .handled, lift (st ++ sel) ++ emmU cfg (.tauRejected 13) ++ disasterStore cfg f)

/-! ## Cause #15 -/

/-- Cause #15 (No suitable cells in tracking area): 5U3 (the identities are kept), reset
the counter, enter 5GMM-REGISTERED.LIMITED-SERVICE. The current TAI is stored in the
list of "5GS forbidden tracking areas for roaming" and removed from the TAI list under
the conditions of clause 5.5.1.2.5; the satellite NG-RAN capability is disabled (integrity
checked, if configured) and the access technology restriction stored (integrity
checked). For an emergency services fallback the UE selects an E-UTRA cell, otherwise it
searches for a suitable cell in another tracking area. Abnormal over non-3GPP access. -/
@[req "REQ-24501-5.5.1.3.5-111" "REQ-24501-5.5.1.3.5-112" "REQ-24501-5.5.1.3.5-113"
  "REQ-24501-5.5.1.3.5-114" "REQ-24501-5.5.1.3.5-115" "REQ-24501-5.5.1.3.5-116"
  "REQ-24501-5.5.1.3.5-117" "REQ-24501-5.5.1.3.5-118" "REQ-24501-5.5.1.3.5-119"
  "REQ-24501-5.5.1.3.5-120" "REQ-24501-5.5.1.3.5-121" "REQ-24501-5.5.1.3.5-122"
  "REQ-24501-5.5.1.3.5-123" "REQ-24501-5.5.1.3.5-124" "REQ-24501-5.5.1.3.5-125"
  "REQ-24501-5.5.1.3.5-126" "REQ-24501-5.5.1.3.5-127" "REQ-24501-5.5.1.3.5-128"]
def cause15 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  if c.access == .nonThreeGpp then abn u
  else
    let cond := b.forbiddenRoaming.isNone && (!b.extendedCauseSatelliteNotAllowed || !b.integrityChecked)
      && (b.accessTechControl.isNone || !b.integrityChecked)
    let stored := snpnMode u || cond
    let upd := fun (d : AccessData) => if stored then removeTai b.currentTai (set5U3 d) else set5U3 d
    let u1 := resetAttempts (onAcc cfg u upd (.registered .limitedService))
    let st : List UeAction := if stored then storeTai c b u .tai5gsRoaming else []
    let sat : List UeAction :=
      if b.extendedCauseSatelliteNotAllowed && b.integrityChecked && c.satelliteDisablingAllowed15 then [.disableSatelliteNgRan] else []
    let atc : List UeAction :=
      match b.accessTechControl with
      | some x => if b.integrityChecked then [.storeForbidden .plmnAccessTechRestrictions u.servingNet { accessTechControl := some x }] else []
      | none => []
    let tail : List Action := if f.esFallback then esFallbackActions cfg f else [.base .searchSuitableCell]
    (u1, .handled, lift (st ++ sat ++ atc) ++ tail ++ emmU cfg (.tauRejected 15))

/-! ## Cause #22 -/

/-- Cause #22 (Congestion). With a T3346 value that is neither zero nor deactivated: the
procedure is aborted; unless the request was for an emergency PDU session, 5U2, reset
the counter and enter 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE (a UE registered
for onboarding services may enter PLMN-SEARCH instead and select an SNPN); T3346 is
stopped and started with the IE value (integrity protected) or a random value; the UE
stays in the cell. For an update for the access categories 4, 5 or 9 the upper layers
are notified. Otherwise an abnormal case. For an emergency PDU session the state is not
changed (the text only says "abort"). -/
@[req "REQ-24501-5.5.1.3.5-129" "REQ-24501-5.5.1.3.5-130" "REQ-24501-5.5.1.3.5-131"
  "REQ-24501-5.5.1.3.5-132" "REQ-24501-5.5.1.3.5-133" "REQ-24501-5.5.1.3.5-134"
  "REQ-24501-5.5.1.3.5-135" "REQ-24501-5.5.1.3.5-136" "REQ-24501-5.5.1.3.5-137"]
def cause22 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  match b.t3346 with
  | some (.ticks n) =>
    if n == 0 then abn u
    else
      let ob := onboarding u && c.plmnSearchOnCause22Onboarding
      let u1 := if f.emergencyPdu then u else resetAttempts (onAcc cfg u set5U2 (.registered .attemptingRegistrationUpdate))
      let u2 := if ob then onAcc cfg u1 id (.deregistered .plmnSearch) else u1
      let notify : List Action :=
        if f.accessCategory == 4 || f.accessCategory == 5 || f.accessCategory == 9 then [.notifyCongestion] else []
      (u2, .handled,
        [.base .stopT3346, .base (.startT3346 (if b.integrityChecked then some n else none)), .base .stayInCellReselection]
        ++ emmU cfg (.tauRejected 22) ++ notify ++ (if ob then [.base .snpnSelectionOrOnboarding] else []))
  | _ => abn u

/-! ## Causes #27, #31 and #36 -/

/-- Cause #27 (N1 mode not allowed): 5U3 (the identities are kept), reset the counter,
enter 5GMM-REGISTERED.LIMITED-SERVICE, set the N1 mode attempt counters to the maximum
for an integrity checked message, disable the N1 mode capability for the access of the
message (and for the other access if integrity checked), and in single-registration mode
set EU3, reset the tracking area updating attempt counter and enter EMM-REGISTERED. -/
@[req "REQ-24501-5.5.1.3.5-138" "REQ-24501-5.5.1.3.5-139" "REQ-24501-5.5.1.3.5-140"
  "REQ-24501-5.5.1.3.5-141" "REQ-24501-5.5.1.3.5-142" "REQ-24501-5.5.1.3.5-143"
  "REQ-24501-5.5.1.3.5-144" "REQ-24501-5.5.1.3.5-145" "REQ-24501-5.5.1.3.5-146"]
def cause27 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  let k := if snpnMode u then CounterKind.snpnSpecific else .plmnN1Mode
  (resetAttempts (onAcc cfg u set5U3 (.registered .limitedService)), .handled,
    lift ((if b.integrityChecked then [UeAction.setCounterMax k [.threeGpp, .nonThreeGpp]] else [])
      ++ [.disableN1 c.access] ++ (if b.integrityChecked then [.disableN1 (otherOf c.access)] else []))
    ++ emmU cfg (.eps true false true))

/-- Cause #31 (Redirection to EPC required): abnormal if the UE did not indicate support
for CIoT optimizations or for S1 mode, over non-3GPP access, or in an SNPN. Otherwise
5U3 (the identities are kept), reset the counter, enter 5GMM-REGISTERED.LIMITED-SERVICE,
enable E-UTRA and disable the N1 mode capability for 3GPP access. -/
@[req "REQ-24501-5.5.1.3.5-147" "REQ-24501-5.5.1.3.5-148" "REQ-24501-5.5.1.3.5-149"
  "REQ-24501-5.5.1.3.5-150"]
def cause31 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  if !(c.indicatedCiot && c.indicatedS1) || c.access == .nonThreeGpp || (f.base.cellSnpn && snpnMode u) then abn u
  else
    (resetAttempts (onAcc cfg u set5U3 (.registered .limitedService)), .handled,
      [.base .enableEutra, .base (.disableN1 .threeGpp)] ++ emmU cfg (.tauRejected 31))

/-- Cause #36 (IAB-node operation not authorized): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-151" "REQ-24501-5.5.1.3.5-152" "REQ-24501-5.5.1.3.5-153"
  "REQ-24501-5.5.1.3.5-154" "REQ-24501-5.5.1.3.5-155" "REQ-24501-5.5.1.3.5-156"
  "REQ-24501-5.5.1.3.5-157" "REQ-24501-5.5.1.3.5-158" "REQ-24501-5.5.1.3.5-159"
  "REQ-24501-5.5.1.3.5-160" "REQ-24501-5.5.1.3.5-161"]
def cause36 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause36 cfg.base f.base u)

/-! ## Cause #62 -/

/-- The forbidden TAI storing of the NSSAI decision for #62: when the reject comes from one
of the TAIs of the current registration area, the TAIs of the registration area are stored
(not only the current TAI); the memorizing for the S-NSSAI is stated only for the case
without an allowed or configured NSSAI. -/
def forbidRegArea (f : Facts) : UeAction → List UeAction
  | .storeForbidden .tai5gsRoaming t s =>
    if t == f.base.currentTai then
      let s' := { s with memorizeNssaiRegArea := s.memorizeNssaiRegArea && !f.base.nssai.hasAllowedOrConfigured }
      if f.registrationAreaTais.contains t then f.registrationAreaTais.map fun x => UeAction.storeForbidden .tai5gsRoaming x s'
      else [.storeForbidden .tai5gsRoaming t s']
    else [.storeForbidden .tai5gsRoaming t s]
  | a => [a]

/-- Cause #62 (No network slices available): abort, 5U2, reset the counter and enter
5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE; the rejected NSSAI is stored and the
decision on the remaining S-NSSAIs is that of clause 5.5.1.2.5, except that the state
entered when all S-NSSAIs are rejected is 5GMM-REGISTERED.LIMITED-SERVICE. In
single-registration mode: EU2, reset the tracking area updating attempt counter and
enter EMM-REGISTERED. -/
@[req "REQ-24501-5.5.1.3.5-162" "REQ-24501-5.5.1.3.5-163" "REQ-24501-5.5.1.3.5-164"
  "REQ-24501-5.5.1.3.5-165" "REQ-24501-5.5.1.3.5-166" "REQ-24501-5.5.1.3.5-167"
  "REQ-24501-5.5.1.3.5-168" "REQ-24501-5.5.1.3.5-169" "REQ-24501-5.5.1.3.5-170"
  "REQ-24501-5.5.1.3.5-171" "REQ-24501-5.5.1.3.5-173"
  "REQ-24501-5.5.1.3.5-174" "REQ-24501-5.5.1.3.5-175" "REQ-24501-5.5.1.3.5-176"
  "REQ-24501-5.5.1.3.5-177" "REQ-24501-5.5.1.3.5-178" "REQ-24501-5.5.1.3.5-179"
  "REQ-24501-5.5.1.3.5-180" "REQ-24501-5.5.1.3.5-181" "REQ-24501-5.5.1.3.5-182"
  "REQ-24501-5.5.1.3.5-183" "REQ-24501-5.5.1.3.5-184" "REQ-24501-5.5.1.3.5-185"
  "REQ-24501-5.5.1.3.5-186" "REQ-24501-5.5.1.3.5-187" "REQ-24501-5.5.1.3.5-188"
  "REQ-24501-5.5.1.3.5-189" "REQ-24501-5.5.1.3.5-190" "REQ-24501-5.5.1.3.5-191"
  "REQ-24501-5.5.1.3.5-192" "REQ-24501-5.5.1.3.5-193"]
def cause62 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  let u1 := resetAttempts (onAcc cfg u set5U2 (.registered .attemptingRegistrationUpdate))
  let d := nssaiDecision c b u1
  let d1 := d.1.modAcc c.access fun a => if a.state == .deregistered .limitedService then { a with state := .registered .limitedService } else a
  (d1, .handled, lift (storeRejectedNssaiActions c b.rejectedNssai ++ d.2.flatMap (forbidRegArea f)) ++ emmU cfg (.eps false false true))

/-- Expiry of the timer T3526 associated with an S-NSSAI rejected for the maximum number
of UEs reached (#62): the S-NSSAI is removed from that rejected NSSAI. Not wired into
`UpdCore`, which ignores the expiry events; the 5GMM layer calls it. -/
@[req "REQ-24501-5.5.1.3.5-172"]
def onT3526Expiry (snssai : Bytes) : List Action := lift (Reg.Reject.onT3526Expiry snssai)

/-! ## Causes #72 to #77 -/

/-- Cause #72 (Non-3GPP access to 5GCN not allowed): over non-3GPP access, 5U3, delete
the last visited registered TAI and TAI list (and the 5G-GUTI and ngKSI unless
registered to the same PLMN over both accesses), reset the counter, enter
5GMM-DEREGISTERED, set the N1 mode attempt counters for non-3GPP access to the maximum
for an integrity checked message, disable N1 mode for non-3GPP access and optionally
enter PLMN-SEARCH. Over 3GPP access an abnormal case. -/
@[req "REQ-24501-5.5.1.3.5-194" "REQ-24501-5.5.1.3.5-195" "REQ-24501-5.5.1.3.5-196"
  "REQ-24501-5.5.1.3.5-197" "REQ-24501-5.5.1.3.5-198" "REQ-24501-5.5.1.3.5-199"
  "REQ-24501-5.5.1.3.5-200" "REQ-24501-5.5.1.3.5-201" "REQ-24501-5.5.1.3.5-202"]
def cause72 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  if c.access == .threeGpp then abn u
  else
    let upd := fun (d : AccessData) => if b.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let s : UeState := if c.plmnSearchOnCause72 then .deregistered .plmnSearch else .deregistered .normalService
    let k := if snpnMode u then CounterKind.snpnSpecific else .plmnN1Mode
    (resetAttempts (onAccessRaw c u upd s), .handled,
      lift ((if b.integrityChecked then [UeAction.setCounterMax k [.nonThreeGpp]] else [])
        ++ [.disableN1 .nonThreeGpp] ++ (if c.plmnSearchOnCause72 then [.plmnSelection] else [])))

/-- Cause #73 (Serving network not authorized): as in clause 5.5.1.2.5; in
single-registration mode EU3 with the identities deleted and EMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.1.3.5-203" "REQ-24501-5.5.1.3.5-204" "REQ-24501-5.5.1.3.5-205"
  "REQ-24501-5.5.1.3.5-206" "REQ-24501-5.5.1.3.5-207" "REQ-24501-5.5.1.3.5-208"]
def cause73 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause73 cfg.base f.base u)

/-- Cause #74 (Temporarily not authorized for this SNPN): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-209" "REQ-24501-5.5.1.3.5-210" "REQ-24501-5.5.1.3.5-211"
  "REQ-24501-5.5.1.3.5-212" "REQ-24501-5.5.1.3.5-213" "REQ-24501-5.5.1.3.5-214"
  "REQ-24501-5.5.1.3.5-215" "REQ-24501-5.5.1.3.5-216"]
def cause74 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause74 cfg.base f.base u)

/-- Cause #75 (Permanently not authorized for this SNPN): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-217" "REQ-24501-5.5.1.3.5-218" "REQ-24501-5.5.1.3.5-219"
  "REQ-24501-5.5.1.3.5-220" "REQ-24501-5.5.1.3.5-221" "REQ-24501-5.5.1.3.5-222"
  "REQ-24501-5.5.1.3.5-223" "REQ-24501-5.5.1.3.5-224"]
def cause75 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause75 cfg.base f.base u)

/-- Cause #76 (Not authorized for this CAG or authorized for CAG cells only): abnormal
over non-3GPP access or from an SNPN cell in SNPN access operation mode. Otherwise 5U3
(the identities are kept), reset the counter and update the CAG information list as in
clause 5.5.1.2.5, entering 5GMM-REGISTERED.LIMITED-SERVICE or 5GMM-REGISTERED.PLMN-SEARCH;
in single-registration mode EU3, reset the tracking area updating attempt counter and
enter EMM-REGISTERED. -/
@[req "REQ-24501-5.5.1.3.5-225" "REQ-24501-5.5.1.3.5-226" "REQ-24501-5.5.1.3.5-227"
  "REQ-24501-5.5.1.3.5-228" "REQ-24501-5.5.1.3.5-229" "REQ-24501-5.5.1.3.5-230"
  "REQ-24501-5.5.1.3.5-231" "REQ-24501-5.5.1.3.5-232" "REQ-24501-5.5.1.3.5-233"
  "REQ-24501-5.5.1.3.5-234" "REQ-24501-5.5.1.3.5-235" "REQ-24501-5.5.1.3.5-236"
  "REQ-24501-5.5.1.3.5-237" "REQ-24501-5.5.1.3.5-238" "REQ-24501-5.5.1.3.5-239"
  "REQ-24501-5.5.1.3.5-240" "REQ-24501-5.5.1.3.5-241"]
def cause76 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  if c.access == .nonThreeGpp || (f.base.cellSnpn && snpnMode u) then abn u
  else
    let t := cagUpdate c f.base
    let st : UeState :=
      match t.1 with
      | .deregistered .plmnSearch => .registered .plmnSearch
      | _ => .registered .limitedService
    (resetAttempts (onAcc cfg u set5U3 st), .handled, lift t.2 ++ emmU cfg (.eps true false true))

/-- Cause #77 (Wireline access area not allowed): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-242"]
def cause77 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause77 cfg.base f.base u)

/-! ## Causes #78 to #82 -/

/-- Cause #78 (PLMN not allowed to operate at the present UE location): abnormal from a
cell not deployed with specific satellite features. Otherwise 5U3, delete the last
visited registered TAI and TAI list (and the list of equivalent PLMNs, 5G-GUTI and
ngKSI unless registered to the same PLMN over both accesses), reset the counter, store
the PLMN or the PLMN/access technology combination with the location, start a timer
instance and enter PLMN-SEARCH with a PLMN selection. -/
@[req "REQ-24501-5.5.1.3.5-243" "REQ-24501-5.5.1.3.5-244" "REQ-24501-5.5.1.3.5-245"
  "REQ-24501-5.5.1.3.5-246" "REQ-24501-5.5.1.3.5-247" "REQ-24501-5.5.1.3.5-248"
  "REQ-24501-5.5.1.3.5-249" "REQ-24501-5.5.1.3.5-250"]
def cause78 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  if !b.satelliteFeaturesCell then abn u
  else
    let upd := fun (d : AccessData) => if b.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let u1 := onAccess c u upd (.deregistered .plmnSearch) false
    let u2 := resetAttempts (if b.samePlmnBothAccesses then u1 else { u1 with ePlmns := [] })
    let l := if b.satelliteAccess then ForbiddenList.plmnNotAllowedAtLocation else .lspPlmnNotAllowedAtLocation
    (u2, .handled,
      lift [.storeForbidden l u.servingNet { location := b.location, withAccessTech := !b.satelliteAccess }, .startLocationTimer, .plmnSelection]
      ++ emmU cfg (.tauRejected 78))

/-- Cause #79 (UAS services not allowed): abnormal when the UE did not include the
CAA-level UAV ID. Otherwise abort, 5U2, enter 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE,
reset the counter and do not include the UAV ID in the next registration to the PLMN;
in single-registration mode EU2. -/
@[req "REQ-24501-5.5.1.3.5-251" "REQ-24501-5.5.1.3.5-252" "REQ-24501-5.5.1.3.5-253"
  "REQ-24501-5.5.1.3.5-254"]
def cause79 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  if !f.base.uavIdIncluded then abn u
  else
    (resetAttempts (onAcc cfg u set5U2 (.registered .attemptingRegistrationUpdate)), .handled,
      [.base .suppressUavId] ++ emmU cfg (.eps false false true))

/-- The CAA-level UAV ID may be included in the Service-level-AA container IE again: not
after #79 (`suppressed`) unless a CONFIGURATION UPDATE COMMAND enables the UAS services. -/
def uavIdMayBeIncluded (suppressed : Bool) (configUpdateEnablesUas : Bool) : Bool :=
  !suppressed || configUpdateEnablesUas

/-- Cause #80 (Disaster roaming for the determined PLMN with disaster condition not
allowed): abnormal over non-3GPP access, in SNPN access operation mode, or when the UE
did not request disaster roaming. Otherwise abort, 5U2 (the identities are kept), enter
5GMM-REGISTERED.PLMN-SEARCH, reset the counter, bar disaster roaming for 12 to 24 hours
(determined PLMN) and 3 to 10 minutes (this PLMN), select a PLMN, set the disaster
PLMN-specific attempt counter to the maximum for an integrity checked message, put the
current TAI back in the forbidden lists it had been removed from; in single-registration
mode EU2. -/
@[req "REQ-24501-5.5.1.3.5-255" "REQ-24501-5.5.1.3.5-256" "REQ-24501-5.5.1.3.5-257"
  "REQ-24501-5.5.1.3.5-258" "REQ-24501-5.5.1.3.5-259" "REQ-24501-5.5.1.3.5-260"
  "REQ-24501-5.5.1.3.5-261" "REQ-24501-5.5.1.3.5-262"]
def cause80 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  let c := cfg.base
  let b := f.base
  if c.access == .nonThreeGpp || snpnMode u || !b.disasterRoamingRequest then abn u
  else
    (resetAttempts (onAcc cfg u set5U2 (.registered .plmnSearch)), .handled,
      lift ([.barDisasterRoaming true 43200 86400, .barDisasterRoaming false 180 600, .plmnSelection]
        ++ counterMaxFor c b .disasterPlmnSpecific [.threeGpp]
        ++ (if b.taiRemovedFromRoaming || b.taiRemovedFromRegional then [.restoreTaiAfterDisaster b.taiRemovedFromRoaming b.taiRemovedFromRegional] else []))
      ++ emmU cfg (.eps false false true))

/-- Cause #81 (Selected N3IWF is not compatible with the allowed NSSAI): as in clause
5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-263" "REQ-24501-5.5.1.3.5-264" "REQ-24501-5.5.1.3.5-265"
  "REQ-24501-5.5.1.3.5-266"]
def cause81 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause81 cfg.base f.base u)

/-- Cause #82 (Selected TNGF is not compatible with the allowed NSSAI): as in clause
5.5.1.2.5. -/
@[req "REQ-24501-5.5.1.3.5-267" "REQ-24501-5.5.1.3.5-268" "REQ-24501-5.5.1.3.5-269"
  "REQ-24501-5.5.1.3.5-270"]
def cause82 (cfg : Config) (f : Facts) (u : UeMm) : Res :=
  wrap (Reg.Reject.cause82 cfg.base f.base u)

/-! ## Dispatch -/

/-- Whatever the cause, a reject via satellite NG-RAN with forbidden TAI IEs: the UE stores
the TAIs of the serving or an equivalent PLMN that are not stored yet (the roaming IE only
when the Access technology utilization control IE is absent). Those of `RegReject`. -/
@[req "REQ-24501-5.5.1.3.5-029" "REQ-24501-5.5.1.3.5-030"]
def storeSatelliteTais (f : Facts) : List Action := lift (satelliteForbidden f.base)

/-- The cause handler once the shared network adjustment is done. -/
def dispatch (cfg : Config) (u : UeMm) (c : Nat) (f : Facts) : Res :=
  match c with
  | 3 => cause367 cfg f u true 3
  | 6 => cause367 cfg f u true 6
  | 7 => cause367 cfg f u false 7
  | 9 => cause9 cfg f u
  | 10 => cause10 cfg f u
  | 11 => cause11 cfg f u
  | 12 => cause12 cfg f u
  | 13 => cause13 cfg f u
  | 15 => cause15 cfg f u
  | 22 => cause22 cfg f u
  | 27 => cause27 cfg f u
  | 31 => cause31 cfg f u
  | 36 => cause36 cfg f u
  | 62 => cause62 cfg f u
  | 72 => cause72 cfg f u
  | 73 => cause73 cfg f u
  | 74 => cause74 cfg f u
  | 75 => cause75 cfg f u
  | 76 => cause76 cfg f u
  | 77 => cause77 cfg f u
  | 78 => cause78 cfg f u
  | 79 => cause79 cfg f u
  | 80 => cause80 cfg f u
  | 81 => cause81 cfg f u
  | 82 => cause82 cfg f u
  | _ => abn u (semanticCause c && cfg.base.counterToFive)

/-- The UE's handling of a REGISTRATION REJECT with 5GMM cause `c` for a mobility or
periodic registration update (clause 5.5.1.3.5). A reject with #76, #78, #81 or #82
that is not integrity protected is discarded; #62 without integrity protection is left
to clause 5.3.20.2. Every cause not listed is an abnormal case (clause 5.5.1.3.7 case
d), with the registration attempt counter set to 5 for #95, #96, #97, #99 and #111 if
configured ("should"). The forbidden TAI IEs of a satellite reject are stored whatever
the cause, but not from a discarded message. -/
@[req "REQ-24501-5.5.1.3.5-008" "REQ-24501-5.5.1.3.5-040"]
def handle (cfg : Config) (u : UeMm) (c : Nat) (f : Facts) : Res :=
  if discards f.base c then (u, .discarded, [.base .discardMessage])
  else if clause5_3_20_2Applies f.base c then (u, .handled, storeSatelliteTais f ++ [.base (.clause5_3_20_2 c)])
  else
    let a := adjust f u
    let r := dispatch cfg a.1 c a.2
    ({ r.1 with servingNet := u.servingNet }, r.2.1, storeSatelliteTais f ++ r.2.2)

/-- The causes this module treats explicitly. -/
def explicitCauses : List Nat :=
  [3, 6, 7, 9, 10, 11, 12, 13, 15, 22, 27, 31, 36, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82]

/-- The reject handler as `Upd.Hooks.reject`, given the decoder of the raw IEs and update
context into `Facts`. -/
def hook (cfg : Config) (dec : Bytes → Facts) : UeMm → Nat → Bytes → UeMm × RejectOutcome :=
  fun u c ies => let r := handle cfg u c (dec ies); (r.1, r.2.1)

/-- The actions of the same handler, for the 5GMM layer. -/
def hookActions (cfg : Config) (dec : Bytes → Facts) : UeMm → Nat → Bytes → List Action :=
  fun u c ies => (handle cfg u c (dec ies)).2.2

/-- The hooks of `Upd.Config`: the request and accept hooks are given by the modules of
clauses 5.5.1.3.2 and 5.5.1.3.4. -/
def hooks (cfg : Config) (dec : Bytes → Facts)
    (request : UeMm → Req → Bytes × UeMm × List (TimerCmd UeTimer))
    (accept : UeMm → FiveGLean.TS24501.MM.Reg.AcceptView → Bytes → UeMm)
    (identity : Bytes → Bytes := id) : Hooks :=
  { request := request, accept := accept, reject := hook cfg dec, identity := identity }

/-! ## Update for an emergency PDU session, emergency services fallback or in a shared network (clauses 5.5.1.3.6, 5.5.1.3.6A, 5.5.1.3.6B) -/

/-- The abnormal cases of clause 5.5.1.3.7 that clauses 5.5.1.3.6 and 5.5.1.3.6A name. -/
inductive AbnCase where
  | b
  | c
  | d
  | e
  | g
  deriving DecidableEq, Repr

/-- The actions of the UE when an update for an emergency PDU session, or for an
emergency services fallback, is not accepted. The actions defined in other clauses are
named after the clause; the modules of those clauses perform them. -/
inductive EmAct where
  | actionsOf5_5_1_3_5
  | actionsOf5_5_1_3_7
  | actionsOfAuthenticationReject
  /-- Inform the upper layers of the failure of the procedure (`false`) or of the
  failure to access the network (`true`). -/
  | informUpperLayers (failureToAccessNetwork : Bool)
  /-- Perform de-registration locally, if not de-registered already. -/
  | deregisterLocally
  | initiateEmergencyRegistration
  /-- Abort the update, stop T3510 and release the NAS signalling connection locally
  (clause 5.5.1.3.6B). -/
  | abortUpdate
  | stopT3510
  | releaseNasConnectionLocally
  deriving DecidableEq, Repr

/-- The update is for initiating an emergency PDU session: the UE's situation. -/
structure PduCtx where
  /-- The UE is in the same selected PLMN where the last update was attempted. -/
  sameSelectedPlmn : Bool
  /-- The UE's choice between informing the upper layers and de-registering locally
  and attempting an initial registration for emergency services. -/
  choice : Choice
  deriving DecidableEq, Repr

/-- When the UE is in the same selected PLMN where the last update was attempted: either
inform the upper layers of the failure (alternative a), or de-register locally and
attempt an initial registration for emergency services (alternative b). -/
@[req "REQ-24501-5.5.1.3.6-003" "REQ-24501-5.5.1.3.6-004" "REQ-24501-5.5.1.3.6-007"
  "REQ-24501-5.5.1.3.6-008"]
def afterFailure (p : PduCtx) : List EmAct :=
  if p.sameSelectedPlmn then
    match p.choice with
    | .informUpperLayers => [.informUpperLayers false]
    | .tryAgain => [.deregisterLocally, .initiateEmergencyRegistration]
  else []

/-- The update for initiating an emergency PDU session cannot be accepted (clause
5.5.1.3.5) or fails due to the AUTHENTICATION REJECT message (the clauses of that
case); then the choice of the UE. -/
@[req "REQ-24501-5.5.1.3.6-001" "REQ-24501-5.5.1.3.6-002" "REQ-24501-5.5.1.3.6-003"
  "REQ-24501-5.5.1.3.6-004"]
def notAcceptedPdu (p : PduCtx) (authenticationReject : Bool) : List EmAct :=
  (if authenticationReject then [.actionsOfAuthenticationReject] else [.actionsOf5_5_1_3_5]) ++ afterFailure p

/-- The update for initiating an emergency PDU session fails due to an abnormal case of
clause 5.5.1.3.7: case b informs the upper layers of the failure to access the network;
cases c, d, e and g perform the actions and then the choice of the UE. -/
@[req "REQ-24501-5.5.1.3.6-005" "REQ-24501-5.5.1.3.6-006" "REQ-24501-5.5.1.3.6-007"
  "REQ-24501-5.5.1.3.6-008"]
def abnormalPdu (p : PduCtx) : AbnCase → List EmAct
  | .b => [.actionsOf5_5_1_3_7, .informUpperLayers true]
  | _ => .actionsOf5_5_1_3_7 :: afterFailure p

/-- Why an update for an emergency services fallback fails. -/
inductive EsFailure where
  | abnormal (a : AbnCase)
  | notAccepted
  | authenticationReject
  deriving DecidableEq, Repr

/-- The situation of an update triggered by a request for an emergency services
fallback. -/
structure EsCtx where
  /-- The UE attempts to select an E-UTRA cell connected to EPC or 5GCN as described in
  clause 5.5.1.3.5. -/
  attemptsSelectEutra : Bool
  /-- The UE is camped on an NR or E-UTRA cell connected to 5GCN in the same PLMN where
  the last update was attempted. -/
  campedSamePlmn : Bool
  deriving DecidableEq, Repr

/-- The update triggered by a request for an emergency services fallback fails: the
abnormal cases, the rejection and the AUTHENTICATION REJECT message are handled by the
clauses that describe them; abnormal case b informs the upper layers of the failure to
access the network; the other abnormal cases, a rejection and an AUTHENTICATION REJECT
inform the upper layers of the failure when the UE does not attempt to select an E-UTRA
cell and is camped on an NR or E-UTRA cell connected to 5GCN in the same PLMN. -/
@[req "REQ-24501-5.5.1.3.6A-001" "REQ-24501-5.5.1.3.6A-002" "REQ-24501-5.5.1.3.6A-003"
  "REQ-24501-5.5.1.3.6A-004" "REQ-24501-5.5.1.3.6A-005"]
def esFallbackFails (c : EsCtx) : EsFailure → List EmAct
  | .abnormal .b => [.actionsOf5_5_1_3_7, .informUpperLayers true]
  | f =>
    (match f with
     | .notAccepted => [.actionsOf5_5_1_3_5]
     | .authenticationReject => [.actionsOfAuthenticationReject]
     | .abnormal _ => [.actionsOf5_5_1_3_7])
    ++ (if !c.attemptsSelectEutra && c.campedSamePlmn then [.informUpperLayers false] else [])

/-- An update that was initiated neither for an emergency services fallback nor for an
emergency PDU session, with a request for an emergency services fallback pending, is
not completed: the UE may abort it, stop T3510, release the NAS signalling connection
locally and behave as for an update for an emergency services fallback that is not
accepted. `mayAbort` is the UE's choice. -/
@[req "REQ-24501-5.5.1.3.6B-001"]
def abortForPendingEsFallback (mayAbort neitherEsNorPdu esFallbackPending notCompleted : Bool) (c : EsCtx) : List EmAct :=
  if mayAbort && neitherEsNorPdu && esFallbackPending && notCompleted then
    [.abortUpdate, .stopT3510, .releaseNasConnectionLocally] ++ esFallbackFails c .notAccepted
  else []

end FiveGLean.TS24501.MM.Upd.Reject
