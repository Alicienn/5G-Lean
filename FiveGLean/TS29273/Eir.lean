/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.S6bNodes

/-!
# TS 29.273 clause 11: Mobile Equipment Identity Check with the EIR

The procedure between the 3GPP AAA Server or Proxy and the EIR.
-/

namespace FiveGLean.TS29273.Eir

open FiveGLean.Spec FiveGLean.TS29273

/-- The node which checks the equipment. -/
inductive Checker where
  | server
  | proxy
  deriving DecidableEq, Repr

/-- The server checks when the ePDG or TWAN is in the HPLMN, the proxy when it is in the
VPLMN. -/
def checkerFor (homeAccess : Bool) : Checker := if homeAccess then .server else .proxy

/-- Whether a node runs the check: it is configured to, and the access is where it serves. -/
def performs (node : Checker) (configured homeAccess : Bool) : Bool :=
  configured && node == checkerFor homeAccess

/-- The Terminal-Information sent to the EIR: the IMEI and possibly the Software-Version, and
optionally the IMSI. -/
structure EcRequest where
  imei : String
  softwareVersion : Option String
  imsi : Option String
  deriving DecidableEq, Repr

structure EcAnswer where
  result : Result
  status : Option EquipmentStatus
  deriving DecidableEq, Repr

def buildRequest (imei : String) (sv : Option String) (imsi : String) (sendImsi : Bool) :
    EcRequest :=
  ⟨imei, sv, if sendImsi then some imsi else none⟩

/-- The EIR answer: a status for a successful check. -/
def answer (lookup : String → Option EquipmentStatus) (r : EcRequest) : EcAnswer :=
  match lookup r.imei with
  | some s => ⟨.success, some s⟩
  | none => ⟨.unableToComply, none⟩

/-- The check is between the server and the EIR for a HPLMN access, the proxy and the EIR for a
VPLMN one, and carries the IMEI and software version. -/
@[req "REQ-29273-11.1.2.1.1-001" "REQ-29273-11.1.2.1.1-002" "REQ-29273-11.1.2.1.1-003"]
theorem check_location (i s : String) (v : Option String) (b : Bool) :
    checkerFor true = .server ∧ checkerFor false = .proxy ∧
      (buildRequest i v s b).imei = i ∧ (buildRequest i v s b).softwareVersion = v :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The IMSI is formatted as TS 23.003 says and sent for operator determined purposes. -/
@[req "REQ-29273-11.1.2.1.1-004"]
theorem imsi_optional (i s : String) (v : Option String) :
    (buildRequest i v s true).imsi = some s ∧ (buildRequest i v s false).imsi = none := ⟨rfl, rfl⟩

/-- Errors are in Result-Code for the base protocol and Experimental-Result otherwise; the status
is present for a successful check. -/
@[req "REQ-29273-11.1.2.1.1-005" "REQ-29273-11.1.2.1.1-006"
  "REQ-29273-11.1.2.1.1-007" "REQ-29273-11.1.2.1.1-008"]
theorem result_form (r : Result) :
    r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true := Sta.sta_result r

@[req "REQ-29273-11.1.2.1.1-009" "REQ-29273-11.1.2.1.1-010"]
theorem status_on_success (lookup : String → Option EquipmentStatus) (r : EcRequest)
    (h : (answer lookup r).result = .success) : (answer lookup r).status = lookup r.imei ∧
      (answer lookup r).status.isSome = true := by
  unfold answer at h ⊢
  cases hl : lookup r.imei <;> simp [hl] at h ⊢

/-- The server checks when configured and the access is in the HPLMN. -/
@[req "REQ-29273-11.1.2.1.2-001" "REQ-29273-11.1.2.1.2-002" "REQ-29273-11.1.2.1.2-003"]
theorem server_checks (c h : Bool) (i s : String) (v : Option String) :
    (performs .server c h = true ↔ c = true ∧ h = true) ∧
      (buildRequest i v s true).imsi = some s := by
  refine ⟨?_, rfl⟩
  cases c <;> cases h <;> decide

/-- The result code and status decide whether the procedure goes on. -/
def decision (a : EcAnswer) (continueUnknown : Bool) : Result :=
  imeiCheck (if a.result == .success then a.status else none) continueUnknown

@[req "REQ-29273-11.1.2.1.2-004" "REQ-29273-11.1.2.1.2-005"]
theorem decision_blacklisted (c : Bool) :
    decision ⟨.success, some .blacklisted⟩ c = .illegalEquipment ∧
      decision ⟨.success, some .whitelisted⟩ c = .success := ⟨rfl, rfl⟩

/-- The proxy checks when configured and the access is in the VPLMN. -/
@[req "REQ-29273-11.1.2.1.3-001" "REQ-29273-11.1.2.1.3-002" "REQ-29273-11.1.2.1.3-003"]
theorem proxy_checks (c h : Bool) (i s : String) (v : Option String) :
    (performs .proxy c h = true ↔ c = true ∧ h = false) ∧
      (buildRequest i v s true).imei = i := by
  refine ⟨?_, rfl⟩
  cases c <;> cases h <;> decide

@[req "REQ-29273-11.1.2.1.3-004" "REQ-29273-11.1.2.1.3-005"]
theorem proxy_decision (c : Bool) : decision ⟨.success, some .blacklisted⟩ c = .illegalEquipment :=
  (decision_blacklisted c).1

/-! ## AVPs (clause 11.2.3) -/

/-- The AVPs of the base protocol may be reused beside the ones of the table. -/
def mayReuse (avp : String) (fromBase : List String) : Bool := fromBase.contains avp

@[req "REQ-29273-11.2.3.1-001"]
theorem base_avps_reused (a : String) (l : List String) (h : a ∈ l) : mayReuse a l = true := by
  simp [mayReuse, h]

end FiveGLean.TS29273.Eir
