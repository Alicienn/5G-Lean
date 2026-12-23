/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Vcsg

/-!
# TS 29.272 clause 6: ME Identity Check on S13 and S13'

The EIR identifies the equipment by the first 14 digits of the IMEI and answers with its status.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-- Equipment-Status values (TS 22.016): permitted, prohibited, tracking. -/
inductive EquipmentStatus where | permitted | prohibited | tracking
  deriving DecidableEq, Repr

/-- Value on the wire. -/
@[req "REQ-29272-7.3.51-001"]
def EquipmentStatus.value : EquipmentStatus → Nat
  | .permitted => 0 | .prohibited => 1 | .tracking => 2

/-- The procedure checks the identity status of the mobile equipment (stolen, faulty), between
MME or SGSN and EIR. -/
@[req "REQ-29272-6.2.1.1-001"]
def checkPurpose : List String := ["stolen", "faulty"]

/-- The request carries the IMEI in Terminal-Information, with only IMEI and Software-Version,
and optionally the IMSI. -/
@[req "REQ-29272-6.2.1.1-002" "REQ-29272-6.2.1.1-003" "REQ-29272-6.2.1.1-004"
  "REQ-29272-6.2.1.2-002"]
structure Ecr where
  imei : String
  softwareVersion : Option String := none
  imsi : Option String := none
  deriving Repr

/-- The MME or SGSN uses the procedure when configured to check the IMEI, and may add the IMSI
for operator purposes. -/
@[req "REQ-29272-6.2.1.2-001" "REQ-29272-6.2.1.2-003"]
def buildEcr (configured : Bool) (imei : String) (svn : Option String) (imsi : Option String) :
    Option Ecr := if configured then some ⟨imei, svn, imsi⟩ else none

theorem buildEcr_unconfigured (i : String) (s m : Option String) : buildEcr false i s m = none := rfl

/-- The answer: result (Experimental-Result for S13/S13' errors) and, on success, the status. -/
@[req "REQ-29272-6.2.1.1-005" "REQ-29272-6.2.1.1-006" "REQ-29272-6.2.1.1-007"
  "REQ-29272-6.2.1.1-008"]
def ecaResultAvps (c : ResultCode) : ResultAvps := c.avps

/-- The status is present exactly when the check succeeded. -/
@[req "REQ-29272-6.2.1.1-009" "REQ-29272-6.2.1.1-010"]
structure Eca where
  result : ResultCode
  status : Option EquipmentStatus
  deriving DecidableEq, Repr

/-- The first 14 digits of an IMEI (a 15th is ignored). -/
def imeiKey (imei : String) : String := (imei.take 14).toString

/-- The EIR processing: the equipment is looked up by the first 14 digits (with the software
version if the operator wants); unknown equipment gives
DIAMETER_ERROR_EQUIPMENT_UNKNOWN. -/
@[req "REQ-29272-6.2.1.3-001" "REQ-29272-6.2.1.3-002" "REQ-29272-6.2.1.3-003"
  "REQ-29272-6.2.1.3-004"]
def eirCheck (lists : String → Option String → Option EquipmentStatus) (useSvn : Bool) (q : Ecr) :
    Eca :=
  match lists (imeiKey q.imei) (if useSvn then q.softwareVersion else none) with
  | some st => ⟨.success, some st⟩
  | none => ⟨.equipmentUnknown, none⟩

/-- The status is present exactly when the result is success. -/
theorem eirCheck_status_iff (l : String → Option String → Option EquipmentStatus) (u : Bool)
    (q : Ecr) : (eirCheck l u q).status.isSome ↔ (eirCheck l u q).result = .success := by
  unfold eirCheck
  split <;> simp

/-- Two IMEIs that agree on their first 14 digits get the same answer: the 15th digit is
ignored. -/
theorem eirCheck_ignores_15th (l u) (a b : Ecr) (h : imeiKey a.imei = imeiKey b.imei)
    (hs : a.softwareVersion = b.softwareVersion) : eirCheck l u a = eirCheck l u b := by
  unfold eirCheck; rw [h, hs]

/-- The node checks the result and the status. -/
@[req "REQ-29272-6.2.1.2-004"]
def accepted (a : Eca) : Bool := a.result == .success && a.status != some .prohibited

/-- IMEI is 14 digits (TAC and SNR), possibly with a 15th; the software version has 2
digits. -/
@[req "REQ-29272-7.3.4-001" "REQ-29272-7.3.4-002" "REQ-29272-7.3.4-003"]
def imeiWellFormed (imei : String) : Bool :=
  (imei.length == 14 || imei.length == 15) && imei.all Char.isDigit

/-- Software-Version is the two digit SVN. -/
@[req "REQ-29272-7.3.5-001"]
def svnWellFormed (svn : String) : Bool := svn.length == 2 && svn.all Char.isDigit

end FiveGLean.TS29272
