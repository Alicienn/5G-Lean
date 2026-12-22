/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Bearer

/-!
# TS 23.401 clauses 4.7.4, 4.7.5, 4.7.7 and 4.7.8: congestion, policy and CIoT rate control

ECN handling, PCC interworking of the P-GW, Serving PLMN Rate Control, APN Rate
Control (with exception reports) and QoS profile retrieval for NB-IoT.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Explicit congestion notification (clause 4.7.4) -/

/-- Default ECN grace period in milliseconds. -/
def ecnGraceMs : Nat := 500

/-- After marking congestion, packets within the delay budget should not be dropped
before the grace period elapses, and the QCI characteristics should still be met. -/
@[req "REQ-23401-4.7.4-001" "REQ-23401-4.7.4-002"]
def mayDropAfterEcn (graceMs sinceIndicationMs : Nat) (withinDelayBudget : Bool) : Bool :=
  !withinDelayBudget || graceMs ≤ sinceIndicationMs

theorem no_drop_in_default_grace (t : Nat) (h : t < ecnGraceMs) :
    mayDropAfterEcn ecnGraceMs t true = false := by
  simp [mayDropAfterEcn]; omega

/-- The MBR of a GBR bearer may exceed its GBR: only `gbr ≤ mbr` is required. -/
@[req "REQ-23401-4.7.4-003"]
def gbrMbrOk (gbr mbr : Nat) : Bool := gbr ≤ mbr

#guard gbrMbrOk 64 128

/-- A node that cannot sustain the GBR of an active bearer deactivates it. -/
@[req "REQ-23401-4.7.4-004"]
def deactivateUnsustained (capacity : Nat) (q : BearerQos) : Bool :=
  match q.gbr with
  | some g => capacity < g
  | none => false

/-! ## PCC interworking (clause 4.7.5) -/

/-- PCC control mode of the EPS. -/
inductive PccMode where
  | dynamic | static
  deriving DecidableEq, Repr

/-- An EPS with a PCEF only must support static policy and charging control. -/
@[req "REQ-23401-4.7.5-001"]
def pccModes (pcrfDeployed : Bool) : List PccMode :=
  if pcrfDeployed then [.dynamic, .static] else [.static]

theorem static_always_supported (b : Bool) : PccMode.static ∈ pccModes b := by
  cases b <;> simp [pccModes]

/-- A service data flow with its QCI and service level ARP (which may differ from the
subscribed bearer level ARP). -/
structure Sdf where
  id : Nat
  qci : Nat
  arp : Arp
  deriving DecidableEq, Repr

/-- The P-GW takes the service level ARP from the PCC rule, not from subscription data. -/
@[req "REQ-23401-4.7.5-002"]
def sdfArp (pccRule : Sdf) (_subscribed : Arp) : Arp := pccRule.arp

/-- IP-CAN session events reported by the P-GW to the PCRF. -/
inductive PcrfEvent where
  | ueIpAssigned (ip : Nat)
  deriving DecidableEq, Repr

/-- When the UE IP address is configured after the attach (for example by DHCP), the
P-GW notifies the PCRF. -/
@[req "REQ-23401-4.7.5-003"]
def onAddressAssigned (pcrfDeployed : Bool) (lateIp : Option Nat) : List PcrfEvent :=
  match pcrfDeployed, lateIp with
  | true, some ip => [.ueIpAssigned ip]
  | _, _ => []

/-- The P-GW starts a bearer update when the PCRF answer changes a bearer. -/
@[req "REQ-23401-4.7.5-004"]
def needsBearerUpdate (current answer : BearerQos) : Bool := current ≠ answer

/-- SDFs may share an EPS bearer only with identical QCI and ARP. -/
@[req "REQ-23401-4.7.5-005"]
def sdfSameBearer (a b : Sdf) : Bool := a.qci == b.qci && a.arp == b.arp

theorem sdfSameBearer_iff (a b : Sdf) :
    sdfSameBearer a b = true ↔ a.qci = b.qci ∧ a.arp = b.arp := by
  simp [sdfSameBearer]

/-! ## Serving PLMN Rate Control (clauses 4.7.7.1 and 4.7.7.2) -/

/-- Minimum value of the Serving PLMN Rate Control limit (NAS Data PDUs per deci hour). -/
def servingPlmnMin : Nat := 10

/-- A configured Serving PLMN rate is rejected below the minimum of 10. -/
@[req "REQ-23401-4.7.7.2-004"]
def servingPlmnRate (x : Nat) : Option Nat := if servingPlmnMin ≤ x then some x else none

theorem servingPlmnRate_min (x y : Nat) (h : servingPlmnRate x = some y) : 10 ≤ y := by
  unfold servingPlmnRate servingPlmnMin at h
  split at h <;> simp_all

/-- Where a PDN connection goes. -/
inductive PdnPath where
  | sgi | s11uControlPlaneOnly | scef
  deriving DecidableEq, Repr

/-- Recipient of the MME indication of Serving PLMN Rate Control. -/
inductive RateRecipient where
  | pgw | scef
  deriving DecidableEq, Repr

/-- The MME informs the UE and either the P-GW (S11-U, control plane only) or the
SCEF of the rate it intends to enforce. -/
@[req "REQ-23401-4.7.7.2-001" "REQ-23401-4.7.7.2-002" "REQ-23401-4.7.7.2-003"]
def indicateRate : PdnPath → Option RateRecipient
  | .sgi => none
  | .s11uControlPlaneOnly => some .pgw
  | .scef => some .scef

theorem indicateRate_pgw_only_s11u (p : PdnPath) (h : indicateRate p = some .pgw) :
    p = .s11uControlPlaneOnly := by cases p <;> simp_all [indicateRate]

/-- Per PDN connection rate limits; `none` means no limit was indicated there. -/
abbrev RateTable := Nat → Option Nat

/-- A node limits the PDUs generated on a connection to the rate indicated for that
connection: `n` offered PDUs yield at most the indicated number. -/
@[req "REQ-23401-4.7.7.2-005" "REQ-23401-4.7.7.2-006"]
def ueAllowedUl (rates : RateTable) (conn offered : Nat) : Nat :=
  match rates conn with
  | some r => shape r offered
  | none => offered

/-- The P-GW or SCEF limits downlink Data PDUs of the connection that got the rate. -/
@[req "REQ-23401-4.7.7.2-007" "REQ-23401-4.7.7.2-008"]
def gwAllowedDl (rates : RateTable) (conn offered : Nat) : Nat := ueAllowedUl rates conn offered

theorem gwAllowedDl_other (rates : RateTable) (conn n : Nat) (h : rates conn = none) :
    gwAllowedDl rates conn n = n := by simp [gwAllowedDl, ueAllowedUl, h]

/-- The MME may enforce the limit by discarding or by delaying the excess packets. -/
@[req "REQ-23401-4.7.7.2-009"]
def mmeEnforce (delay : Bool) (limit offered : Nat) : Nat × Nat :=
  (shape limit offered, if delay then offered - shape limit offered else 0)

/-! ## APN Rate Control (clause 4.7.7.3) -/

/-- APN Rate Control parameters, per time unit. -/
structure ApnRateParams where
  maxPackets : Nat
  exceptionExtra : Nat
  deriving DecidableEq, Repr

/-- A UE supporting APN Rate Control also supports the additional exception reports
and indicates so at PDN connection establishment. -/
structure UeRateSupport where
  apnRateControl : Bool
  exceptionReports : Bool
  deriving DecidableEq, Repr

/-- Indication sent by a UE at PDN connection establishment. -/
@[req "REQ-23401-4.7.7.3-001"]
def ueSupportIndication (apnRateControl : Bool) : UeRateSupport :=
  ⟨apnRateControl, apnRateControl⟩

theorem support_implies_exceptions (b : Bool) :
    (ueSupportIndication b).exceptionReports = (ueSupportIndication b).apnRateControl := rfl

/-- Status stored for an APN: what is left and when the validity period ends. -/
structure ApnRateStatus where
  packetsLeft : Nat
  exceptionsLeft : Nat
  validUntil : Nat
  deriving DecidableEq, Repr

/-- UE uplink decision: normal packets consume the budget; once exhausted only exception
reports may use the additional allowance. -/
@[req "REQ-23401-4.7.7.3-002" "REQ-23401-4.7.7.3-003"]
def ueSend (s : ApnRateStatus) (exceptionReport : Bool) : Option ApnRateStatus :=
  if 0 < s.packetsLeft then some { s with packetsLeft := s.packetsLeft - 1 }
  else if exceptionReport && 0 < s.exceptionsLeft then
    some { s with exceptionsLeft := s.exceptionsLeft - 1 }
  else none

theorem ueSend_normal_blocked (s : ApnRateStatus) (h : s.packetsLeft = 0) :
    ueSend s false = none := by simp [ueSend, h]

/-- The instruction stays valid until a new one arrives from the P-GW or SCEF. -/
@[req "REQ-23401-4.7.7.3-004"]
def ueUpdateRate (old : ApnRateParams) (new : Option ApnRateParams) : ApnRateParams :=
  new.getD old

/-- On release of the last connection of an APN the MME may keep the status. -/
@[req "REQ-23401-4.7.7.3-005"]
def mmeStoreOnRelease (store : Bool) (lastOfApn : Bool) (s : ApnRateStatus) :
    Option ApnRateStatus :=
  if store && lastOfApn then some s else none

/-- At a new first connection, the P-GW/SCEF applies a stored status that has not expired
instead of the configured parameters. -/
@[req "REQ-23401-4.7.7.3-006"]
def initialStatus (now period : Nat) (cfg : ApnRateParams) (stored : Option ApnRateStatus) :
    ApnRateStatus :=
  match stored with
  | some s => if now < s.validUntil then s else ⟨cfg.maxPackets, cfg.exceptionExtra, now + period⟩
  | none => ⟨cfg.maxPackets, cfg.exceptionExtra, now + period⟩

theorem initialStatus_stored (now period : Nat) (cfg) (s : ApnRateStatus) (h : now < s.validUntil) :
    initialStatus now period cfg (some s) = s := by simp [initialStatus, h]

/-- The P-GW or SCEF may enforce the uplink rate by discarding or delaying. -/
@[req "REQ-23401-4.7.7.3-007"]
def gwEnforceUl (enforce : Bool) (limit offered : Nat) : Nat :=
  if enforce then shape limit offered else offered

/-- The P-GW or SCEF always enforces the downlink part of the maximum allowed rate. -/
@[req "REQ-23401-4.7.7.3-008"]
def gwEnforceDl (limit offered : Nat) : Nat := shape limit offered

theorem gwEnforceDl_le (l o : Nat) : gwEnforceDl l o ≤ l := Nat.min_le_left _ _

/-- The P-GW of the visited PLMN may send the APN Rate Control parameter for an
emergency PDN connection. -/
@[req "REQ-23401-4.7.7.1-001"]
def emergencyRateParam (configured : Option ApnRateParams) (emergency : Bool) :
    Option ApnRateParams := if emergency then configured else none

/-! ## QoS profile retrieval for NB-IoT (clause 4.7.8) -/

/-- The eNodeB may ask the MME, identified by the S-TMSI of the UE, for the negotiated
QoS profile of a Control Plane CIoT UE, for instance when its load exceeds a threshold. -/
@[req "REQ-23401-4.7.8-001" "REQ-23401-4.7.8-002"]
def enbQosProfileRequest (configured : Bool) (load threshold sTmsi : Nat) (needCache : Bool) :
    Option Nat :=
  if configured && (threshold < load || needCache) then some sTmsi else none

#guard ueSend ⟨0, 1, 100⟩ true = some ⟨0, 0, 100⟩
#guard servingPlmnRate 9 = none

end FiveGLean.TS23401
