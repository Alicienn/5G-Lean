/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryAnnounce

/-!
# TS 24.554 clauses 6.2.16 and 6.2.17: provisioned radio resources and the 5G PKMF address

Selection of radio parameters by a UE not served by NG-RAN, and the request for the 5G PKMF
address over PC3a.
-/

namespace FiveGLean.TS24554.Discovery

/-! ## Provisioned radio resources -/

structure RadioSituation where
  /-- The geographical area the UE determined, with provisioned parameters. -/
  area : Option Nat
  provisioned : List Nat
  operatorManaged : Bool
  noInterference : Bool := false
  /-- PLMNs or SNPNs reported on the provisioned carrier. -/
  reported : List Nat := []
  registeredOrEquivalent : List Nat := []
  authorised : List Nat := []
  emergencySession : Bool := false
  idle : Bool := true
  deriving Repr, DecidableEq

inductive RadioDecision where
  | start
  | selectPlmn
  /-- De-register first, or do not start: left to the implementation. -/
  | deregisterAndSelectOrStop
  | stop
  deriving Repr, DecidableEq

/-- Parameters are those of the UE's geographical area; none means no discovery. -/
@[req "REQ-24554-6.2.16-001" "REQ-24554-6.2.16-002" "REQ-24554-6.2.16-003"]
def parametersSelected (s : RadioSituation) : Bool := s.area.any s.provisioned.contains

/-- Non-operator managed parameters are used directly; operator managed ones only without
interference, or after selecting a PLMN offering them. -/
@[req "REQ-24554-6.2.16-004" "REQ-24554-6.2.16-005" "REQ-24554-6.2.16-006"
  "REQ-24554-6.2.16-007"]
def decide6216 (s : RadioSituation) : RadioDecision :=
  if !parametersSelected s then .stop
  else if !s.operatorManaged || s.noInterference then .start
  else if !s.reported.isEmpty && s.reported.all (fun p => !s.registeredOrEquivalent.contains p)
      && s.reported.any s.authorised.contains && !s.emergencySession then
    if s.idle then .selectPlmn else .deregisterAndSelectOrStop
  else .stop

@[req "REQ-24554-6.2.16-008"]
theorem no_area_no_discovery (s : RadioSituation) (h : s.area = none) :
    decide6216 s = .stop := by simp [decide6216, parametersSelected, h]

/-- After a successful registration discovery proceeds; leaving the area stops it and new
parameters are selected. -/
@[req "REQ-24554-6.2.16-009" "REQ-24554-6.2.16-010"]
def onAreaChange (s : RadioSituation) (newArea : Option Nat) : RadioDecision :=
  decide6216 { s with area := newArea }

/-! ## 5G PKMF address request -/

structure PkmfRequest where
  transaction : Nat
  deriving Repr, DecidableEq

inductive PkmfResponse where
  | accept (transaction : Nat) (address : Nat)
  | reject (transaction cause : Nat)
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.17.1-001" "REQ-24554-6.2.17.1-002"]
def mayRequestPkmf (relayAuthorised : Bool) : Bool := relayAuthorised

@[req "REQ-24554-6.2.17.2-001" "REQ-24554-6.2.17.2-002"]
def requestPkmf (next : Nat) : Nat × PkmfRequest := (next + 1, ⟨next⟩)

theorem requestPkmf_new (n : Nat) : (requestPkmf n).2.transaction ≠ (requestPkmf n).1 := by
  simp [requestPkmf]

/-- The DDNMF returns the address of the 5G PKMF of the UE's HPLMN or subscribed SNPN. -/
@[req "REQ-24554-6.2.17.3-001" "REQ-24554-6.2.17.3-002" "REQ-24554-6.2.17.3-003"
  "REQ-24554-6.2.17.3-004"]
def handlePkmf (authorised : Bool) (homeAddress : Nat) (r : PkmfRequest) : PkmfResponse :=
  if authorised then .accept r.transaction homeAddress
  else .reject r.transaction causeUeAuthorization

@[req "REQ-24554-6.2.17.3-005"]
theorem handlePkmf_address (a : Nat) (r : PkmfRequest) :
    handlePkmf true a r = .accept r.transaction a := rfl

@[req "REQ-24554-6.2.17.5-002"]
theorem unauthorised_pkmf_rejected (a : Nat) (r : PkmfRequest) :
    handlePkmf false a r = .reject r.transaction causeUeAuthorization := rfl

/-- The UE stores the address of a matching response; a rejection stores nothing. -/
@[req "REQ-24554-6.2.17.4-001" "REQ-24554-6.2.17.5-001"]
def onPkmfResponse (pending : Nat) (stored : Option Nat) : PkmfResponse → Option Nat
  | .accept t a => if t = pending then some a else stored
  | .reject _ _ => stored

@[req "REQ-24554-6.2.17.6.1-001" "REQ-24554-6.2.17.6.1-002" "REQ-24554-6.2.17.6.1-003"
  "REQ-24554-6.2.17.6.1-004"]
def pkmfRecovery (authorisedInNewPlmn : Bool) : Abnormal → Option Recovery
  | .plmnChange => if authorisedInNewPlmn then some (recover .plmnChange) else none
  | x => some (recover x)

/-- The DDNMF aborts the procedure on a lower layer indication of an unacknowledged
message. -/
@[req "REQ-24554-6.2.17.6.2-001"]
def abortsPkmfOnUnacknowledged (acknowledged : Bool) : Bool := !acknowledged

end FiveGLean.TS24554.Discovery
