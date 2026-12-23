/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexEps

/-!
# TS 24.229 annex O: access to the IM CN subsystem over cdma2000 eHRPD

The IP-CAN bearer context, P-CSCF discovery and restoration, media contexts and SDP, and the
P-CSCF procedures. What annex O shares with annexes B and L is reused.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Bearer and discovery (annex O.2.2.1) -/

@[req "REQ-24229-O.2.2.1-004"]
def hrpdBearerReady (registered active : Bool) : Bool := epsBearerReady registered active

@[req "REQ-24229-O.2.2.1-006"]
def hrpdPcscfList (list : List String) : Option String := preferredPcscf list

@[req "REQ-24229-O.2.2.1-008" "REQ-24229-O.2.2.1-009"]
def hrpdDhcp (server : Option String) : String × Nat :=
  match server with
  | none => ("255.255.255.255", 67)
  | some s => (s, 67)

def hrpdDhcpAck (clientAddress : String) : String := clientAddress

@[req "REQ-24229-O.2.2.1-012" "REQ-24229-O.2.2.1-013"]
def hrpdDhcpv6 (server : Option String) : String × Nat :=
  match server with
  | none => ("FF02::1:2", 547)
  | some s => (s, 547)

#guard hrpdDhcpv6 none = ("FF02::1:2", 547)

def hrpdSelects (provided : List String) : Option String := provided.head?

/-- A signalling only bearer stays so, and later modifications neither ask for nor use
P-CSCF addresses. -/
@[req "REQ-24229-O.2.2.1A-002"]
def hrpdModifyOptions : ModifyOptions := modifyOptions

/-- When the signalling bearer is lost, the resources of the sessions are released. -/
def hrpdReleaseAfterLoss (notDedicated onlySipBearers : Bool) : EpsRelease :=
  releaseAfterLoss notDedicated onlySipBearers

/-- Restoration: a new P-CSCF from the VSNCP list, or after silent keep-alives, then a new
initial registration. -/
@[req "REQ-24229-O.2.2.1C-001" "REQ-24229-O.2.2.1C-002" "REQ-24229-O.2.2.1C-003"]
def hrpdRestoration (current : String) (list : List String) (keepaliveFailed : Bool) :
    Option String :=
  if keepaliveFailed then list.find? (· != current)
  else if list.contains current then none else list.head?

theorem hrpd_listed_stays (c : String) (l : List String) (h : l.contains c = true) :
    hrpdRestoration c l false = none := by
  unfold hrpdRestoration
  simp only [h, Bool.false_eq_true, ite_false, ite_true]

/-- Session, mobility and cell selection procedures are those of the access. -/
def hrpdProcedures : List String := ["3GPP2 X.P0057", "3GPP2 C.S0014-C"]

/-! ## Media contexts and SDP (annexes O.2.2.5 and O.2A) -/

@[req "REQ-24229-O.2.2.5.1B-001"]
def hrpdCorrelated (templateFlows : List Nat) (sessions : List (Nat × List Nat)) : Option Nat :=
  correlatedSession templateFlows sessions

@[req "REQ-24229-O.2.2.5.2-001" "REQ-24229-O.2.2.5.2-002"
  "REQ-24229-O.2.2.5.2-003" "REQ-24229-O.2.2.5.2-004"]
def hrpdOnFurtherProvisional (fitsExisting newFlows : Bool) : ContextAction :=
  onFurtherProvisional fitsExisting newFlows

@[req "REQ-24229-O.2.2.5.2-008" "REQ-24229-O.2.2.5.2-009"]
def hrpdKeptResources (dialog : Nat) (resources : List (Nat × Nat)) : List (Nat × Nat) :=
  keptResources dialog resources

@[req "REQ-24229-O.2.2.5.2-005" "REQ-24229-O.2.2.5.2-006" "REQ-24229-O.2.2.5.2-007"]
theorem hrpd_new_flows : hrpdOnFurtherProvisional false true = .establish := rfl

@[req "REQ-24229-O.2.2.6.2-001"]
def hrpdMayInvite (uri : String) : Bool :=
  uri != "urn:service:sos.ecall.manual" && uri != "urn:service:sos.ecall.automatic"

@[req "REQ-24229-O.2A.1-001" "REQ-24229-O.2A.1-002"]
def hrpdDialogsToReoffer (changed : Bool) (dialogs : List Nat) : List Nat :=
  dialogsToReoffer changed dialogs

def hrpdAnswersWithoutReserving (meetsRemote preconditions networkInitiated : Bool) : Bool :=
  answersWithoutReserving meetsRemote preconditions networkInitiated

/-! ## Access information and P-CSCF (annexes O.3) -/

def hrpdIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

def hrpdResourceShare (pcc supports : Bool) : Option String := epsResourceShareRegister pcc supports

@[req "REQ-24229-O.3.2.7-001"]
def hrpdPriorityShare (pcc supports policy : Bool) : Option String :=
  if pcc then priorityShareCapability supports policy else none

/-- With the bearer up, at least one P-CSCF address is taken from those provided. -/
@[req "REQ-24229-O.2.2.1-020"]
theorem hrpd_acquires (a : String) (rest : List String) :
    hrpdSelects (a :: rest) = some a := rfl

/-- A keep-alive failure leads to acquiring a different P-CSCF address. -/
@[req "REQ-24229-B.2.2.1C-005" "REQ-24229-L.2.2.1C-005" "REQ-24229-U.2.2.1C-005"
  "REQ-24229-R.2.2.1C-003"]
def restorationAfterKeepAliveFailure (current : String) (list : List String) : Option String :=
  hrpdRestoration current list true

/-- Release of the resources when a lost dedicated SIP signalling bearer cannot be
re-established. -/
@[req "REQ-24229-O.2.2.1B-001"]
def hrpdReleaseDedicated (dedicated onlySipBearers : Bool) : EpsRelease :=
  releaseAfterLoss dedicated onlySipBearers

/-- A network initiated bearer modification leads to a new SDP offer on the dialogs. -/
@[req "REQ-24229-L.2A.1-002" "REQ-24229-U.2A.1-002"]
def modifiedBearerDialogsToReoffer (changed : Bool) (dialogs : List Nat) : List Nat :=
  dialogsToReoffer changed dialogs

/-- Priority sharing procedures apply over EPS when supported, with PCC and by policy. -/
@[req "REQ-24229-L.3.2.7.1-001"]
def epsPriorityShare (pcc supports policy : Bool) : Option String :=
  hrpdPriorityShare pcc supports policy

end FiveGLean.TS24229
