/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Context

/-!
# TS 24.501 clause 5.1.3: 5GMM states, substates and the 5GS update status

The 5GMM sublayer of the UE and of the network is described by state machines,
one per access type (3GPP access, non-3GPP access). This module defines the
states and substates of clause 5.1.3.2 and the 5GS update status of clause
5.1.3.2.2, and the part of the UE's 5GMM context that the procedures of clause
5 read and update (`UeMm`). The procedures themselves are in the other modules
of `FiveGLean.TS24501.MM`.

Identities (5G-GUTI, TAI, PLMN identity, SUCI) are kept as octet strings here:
the 5GMM procedures only store, compare and delete them. Their structure and
codecs are in `FiveGLean.TS23003` and in the IE modules of clause 9.11.
-/

namespace FiveGLean.TS24501.MM

open FiveGLean.Core FiveGLean.TS24501.Security

/-- The access type a 5GMM state machine runs for (clause 5.1.3.1). -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-! ## UE states (clause 5.1.3.2.1) -/

/-- Substates of 5GMM-DEREGISTERED (clause 5.1.3.2.1.3). -/
inductive DeregSub where
  | normalService
  | limitedService
  | attemptingRegistration
  | plmnSearch
  | noSupi
  | noCellAvailable
  | eCallInactive
  | initialRegistrationNeeded
  deriving DecidableEq, Repr

/-- Substates of 5GMM-REGISTERED (clause 5.1.3.2.1.4). -/
inductive RegSub where
  | normalService
  | nonAllowedService
  | attemptingRegistrationUpdate
  | limitedService
  | plmnSearch
  | noCellAvailable
  | updateNeeded
  deriving DecidableEq, Repr

/-- The 5GMM main states of the UE (clause 5.1.3.2.1.2), with the substate of
5GMM-DEREGISTERED and 5GMM-REGISTERED. -/
inductive UeState where
  | null
  | deregistered (sub : DeregSub)
  | registeredInitiated
  | registered (sub : RegSub)
  | deregisteredInitiated
  | serviceRequestInitiated
  deriving DecidableEq, Repr

/-- Substates that are not applicable to non-3GPP access (clauses
5.1.3.2.1.3.1, 5.1.3.2.1.4.1, 5.1.3.2.1.3.7, 5.1.3.2.1.4.6). -/
def UeState.applicableTo : UeState → Access → Bool
  | .deregistered .plmnSearch, .nonThreeGpp => false
  | .deregistered .noCellAvailable, .nonThreeGpp => false
  | .deregistered .eCallInactive, .nonThreeGpp => false
  | .registered .plmnSearch, .nonThreeGpp => false
  | .registered .nonAllowedService, .nonThreeGpp => false
  | .registered .noCellAvailable, .nonThreeGpp => false
  | _, _ => true

/-- In 5GMM-NULL no 5GS mobility management function is performed; in
5GMM-DEREGISTERED the UE establishes a 5GMM context by the initial registration
procedure; in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE only the
registration procedure for mobility and periodic registration update and the
de-registration procedure are initiated; in 5GMM-DEREGISTERED.eCALL-INACTIVE no
signalling is initiated except for an eCall over IMS or a test or terminal
reconfiguration call; in 5GMM-REGISTERED.NO-CELL-AVAILABLE no 5GMM procedure is
initiated except cell and PLMN reselection, unless MICO mode is active (the UE
can then deactivate MICO mode and signal). -/
inductive UeProc where
  | initialRegistration
  | mobilityRegistration
  | periodicRegistration
  | serviceRequest
  | deregistration
  /-- Signalling for an eCall over IMS or a test or terminal reconfiguration
  call (eCall only mode). -/
  | eCallOrTest
  deriving DecidableEq, Repr

/-- Which UE-initiated procedures a state allows (clauses 5.1.3.2.1.2.1,
5.1.3.2.1.2.2, 5.1.3.2.1.2.4, 5.1.3.2.1.3.8, 5.1.3.2.1.4.4, 5.1.3.2.1.4.7). The
procedures that only start in other states, or depend on conditions of the
procedure clauses, are allowed here and constrained there. -/
@[req "REQ-24501-5.1.3.2.1.2.1-001" "REQ-24501-5.1.3.2.1.2.2-001"
  "REQ-24501-5.1.3.2.1.2.4-002" "REQ-24501-5.1.3.2.1.2.4-003"
  "REQ-24501-5.1.3.2.1.3.8-001" "REQ-24501-5.1.3.2.1.4.4-001"
  "REQ-24501-5.1.3.2.1.4.7-001"]
def UeState.mayInitiate (s : UeState) (a : Access) (micoActive : Bool := false) : UeProc → Bool
  | p =>
    match s, p with
    | .null, _ => false
    | .deregistered .eCallInactive, .eCallOrTest => true
    | .deregistered .eCallInactive, _ => false
    | .deregistered _, .initialRegistration => true
    | .deregistered _, _ => false
    | .registered .attemptingRegistrationUpdate, .mobilityRegistration => true
    | .registered .attemptingRegistrationUpdate, .periodicRegistration => a == .threeGpp
    | .registered .attemptingRegistrationUpdate, .deregistration => true
    | .registered .attemptingRegistrationUpdate, _ => false
    | .registered .noCellAvailable, .periodicRegistration => micoActive && a == .threeGpp
    | .registered .noCellAvailable, _ => micoActive
    | .registered _, .periodicRegistration => a == .threeGpp
    | .registered _, .mobilityRegistration => true
    | .registered _, .serviceRequest => true
    | .registered _, .deregistration => true
    | _, _ => false

/-- No data is sent or received in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE
(clause 5.1.3.2.1.4.4). -/
@[req "REQ-24501-5.1.3.2.1.4.4-002" "REQ-24501-5.2.3.2.3-001" "REQ-24501-5.2.3.2.3-026"]
def UeState.dataAllowed : UeState → Bool
  | .registered .attemptingRegistrationUpdate => false
  | _ => true

/-! ## 5GS update status (clause 5.1.3.2.2) -/

/-- The 5GS update status. -/
inductive UpdateStatus where
  /-- 5U1 UPDATED: the last registration attempt was successful. -/
  | updated
  /-- 5U2 NOT UPDATED: the last attempt failed procedurally. -/
  | notUpdated
  /-- 5U3 ROAMING NOT ALLOWED: the answer from the AMF was negative. -/
  | roamingNotAllowed
  deriving DecidableEq, Repr

/-! ## Network states (clause 5.1.3.2.3) -/

/-- The 5GMM main states of the network (clause 5.1.3.2.3). -/
inductive AmfState where
  | deregistered
  | commonProcedureInitiated
  | registered
  | deregisteredInitiated
  deriving DecidableEq, Repr

/-! ## The UE's 5GMM context -/

/-- The kind of network the UE is registered with: a PLMN, or an SNPN, with or
without onboarding services, and whether the UE supports access to an SNPN
using credentials from a credentials holder or equivalent SNPNs. -/
inductive NetKind where
  | plmn
  | snpn (onboarding : Bool) (credentialsHolderOrEquivalent : Bool)
  deriving DecidableEq, Repr

/-- The "considered invalid" event counters of the UE (clause 5.3.20; TS 24.008
for the GPRS and non-GPRS counters), and their implementation specific maximum
value. -/
structure Counters where
  gprs : Nat := 0
  nonGprs : Nat := 0
  nonThreeGpp : Nat := 0
  snpnThreeGpp : Nat := 0
  snpnNonThreeGpp : Nat := 0
  snpnSpecific : Nat := 0
  deriving DecidableEq, Repr

/-- Per-access registration data of the UE: what is deleted "for 3GPP access
only" or "for non-3GPP access only". -/
structure AccessData where
  state : UeState
  updateStatus : UpdateStatus
  guti : Option Bytes
  taiList : List Bytes
  lastVisitedTai : Option Bytes
  store : Store
  deriving DecidableEq, Repr

/-- The part of the UE's 5GMM context that the procedures read and update. -/
structure UeMm where
  /-- 3GPP access. -/
  tg : AccessData
  /-- Non-3GPP access. -/
  ntg : AccessData
  net : NetKind
  ePlmns : List Bytes
  eSnpns : List Bytes
  /-- The USIM is present and considered valid, for 5GS services over 3GPP
  access, over non-3GPP access, and for non-EPS services. -/
  usimValid3gpp : Bool
  usimValidNon3gpp : Bool
  usimValidNonEps : Bool
  /-- The selected entry of the "list of subscriber data" (SNPN) is valid, for
  3GPP and for non-3GPP access. -/
  entryValid3gpp : Bool
  entryValidNon3gpp : Bool
  counters : Counters
  /-- The implementation specific maximum value of the counters. -/
  counterMax : Nat
  registrationAttempts : Nat
  serviceRequestAttempts : Nat
  suci : Option Bytes
  /-- SNPN identities in "permanently forbidden SNPNs for onboarding services
  in SNPN". -/
  forbiddenOnboarding : List Bytes
  /-- The current PLMN or SNPN identity. -/
  servingNet : Bytes
  deriving DecidableEq, Repr

namespace UeMm

/-- The data of an access. -/
def acc (u : UeMm) : Access → AccessData
  | .threeGpp => u.tg
  | .nonThreeGpp => u.ntg

/-- Replace the data of an access. -/
def setAcc (u : UeMm) (a : Access) (d : AccessData) : UeMm :=
  match a with
  | .threeGpp => { u with tg := d }
  | .nonThreeGpp => { u with ntg := d }

/-- Update the data of an access. -/
def modAcc (u : UeMm) (a : Access) (f : AccessData → AccessData) : UeMm :=
  u.setAcc a (f (u.acc a))

theorem acc_setAcc (u : UeMm) (a : Access) (d : AccessData) : (u.setAcc a d).acc a = d := by
  cases a <;> rfl

theorem acc_setAcc_other (u : UeMm) {a b : Access} (h : a ≠ b) (d : AccessData) :
    (u.setAcc a d).acc b = u.acc b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

end UeMm

end FiveGLean.TS24501.MM
