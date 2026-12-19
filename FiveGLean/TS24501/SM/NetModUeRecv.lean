/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModSmf

/-!
# TS 24.501 clause 6.3.2.3: effects of the receipt of the PDU SESSION MODIFICATION COMMAND in the UE

* the back-off timers T3396, T3584 and T3585 stopped by the command (`stopBackoffs`);
* the PTI of the command: T3581 is stopped when it is the PTI of a UE-requested procedure;
* the Always-on PDU session status (`alwaysOnAfter`);
* the stored values: serving PLMN rate control, small data rate control parameters, protocol
  descriptions and ECN marking for L4S indications per QoS rule;
* the information handed to the upper layers (`upperOut`);
* the Alternative S-NSSAI IE.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-! ## Back-off timers -/

/-- The back-off timers stopped upon receipt of the command for the PDU session of `c`:
T3396 for the DNN provided (or no DNN, but not for an emergency PDU session), T3584 for the
[S-NSSAI, DNN] combination provided, T3585 for the S-NSSAI provided (or no S-NSSAI, but not for an
emergency PDU session). The scope (all PLMNs or equivalent SNPNs, registered PLMN or SNPN, the
access of T3585) is the one of `BoEntry.hits`. -/
@[req "REQ-24501-6.3.2.3-001" "REQ-24501-6.3.2.3-002" "REQ-24501-6.3.2.3-003"
  "REQ-24501-6.3.2.3-004" "REQ-24501-6.3.2.3-005" "REQ-24501-6.3.2.3-006"
  "REQ-24501-6.3.2.3-007" "REQ-24501-6.3.2.3-008" "REQ-24501-6.3.2.3-009"
  "REQ-24501-6.3.2.3-010"]
def stopBackoffs (c : Ctx) (t : Table) : Table :=
  let t1 := if c.key.dnn.isSome || !c.key.emergency then stopFor c .t3396 t else t
  let t2 := stopFor c .t3584 t1
  if c.key.snssai.isSome || !c.key.emergency then stopFor c .t3585 t2 else t2

/-! ## PTI -/

/-- The UE stops T3581 when the command carries the PTI of its UE-requested procedure. -/
@[req "REQ-24501-6.3.2.3-046" "REQ-24501-6.3.2.4-002"]
def stopsT3581 (pti : Pti) (own : Option Pti) : Bool := pti != 0 && own == some pti

/-- The PTI of the UE-requested procedure is kept for at least the default value of T3591 (NOTE 5):
it is not released before `holdTicks` ticks have elapsed. The retention time is a parameter. -/
@[req "REQ-24501-6.3.2.3-047" "REQ-24501-6.3.2.4-003"]
def ptiMayBeReleased (holdTicks elapsed : Nat) : Bool := holdTicks ≤ elapsed

/-! ## Always-on PDU session -/

/-- The UE's view of the always-on status. `requiredReceived`: the Always-on PDU session
indication "required" was received for this PDU session. -/
structure AlwaysOnSt where
  requiredReceived : Bool := false
  deriving DecidableEq, Repr

/-- Update by a command and the resulting status: "required" makes the session always-on, "not
allowed" not; without the IE the session is not always-on after the inter-system change from S1
mode (UE-requested modification of a PDN connection established in S1 mode), otherwise it is
always-on iff "required" was received before. -/
@[req "REQ-24501-6.3.2.3-072" "REQ-24501-6.3.2.3-073" "REQ-24501-6.3.2.3-074"
  "REQ-24501-6.3.2.3-075" "REQ-24501-6.3.2.3-076"]
def alwaysOnAfter (s : AlwaysOnSt) (iscFromS1 : Bool) : Option AlwaysOn → AlwaysOnSt × Bool
  | some .required => ({ requiredReceived := true }, true)
  | some .notAllowed => ({ requiredReceived := false }, false)
  | none => if iscFromS1 then (s, false) else (s, s.requiredReceived)

/-! ## Stored values -/

/-- The values the UE keeps for the PDU session. -/
structure Stored where
  servingPlmnRate : Option Nat := none
  smallDataRate : Option Nat := none
  smallDataRateException : Option Nat := none
  deriving DecidableEq, Repr

/-- The values received in the command. -/
structure RateIes where
  servingPlmnRate : Option Nat := none
  smallDataRate : Option Nat := none
  smallDataRateException : Option Nat := none
  deriving DecidableEq, Repr

/-- The UE stores each received value, replacing any previous one. The small data rate control
parameters are only used by a UE that indicated support for CIoT 5GS optimizations. -/
@[req "REQ-24501-6.3.2.3-061" "REQ-24501-6.3.2.3-062" "REQ-24501-6.3.2.3-063"
  "REQ-24501-6.3.2.3-064" "REQ-24501-6.3.2.3-078"]
def storeRates (ciot : Bool) (s : Stored) (r : RateIes) : Stored where
  servingPlmnRate := r.servingPlmnRate <|> s.servingPlmnRate
  smallDataRate := if ciot then r.smallDataRate <|> s.smallDataRate else s.smallDataRate
  smallDataRateException :=
    if ciot then r.smallDataRateException <|> s.smallDataRateException
    else s.smallDataRateException

/-! ## Protocol descriptions and ECN marking for L4S -/

/-- The protocol description of a QoS rule in the Protocol description IE: `none` is a protocol
description field of length 1 (delete), `some d` a field of length greater than 1. -/
abbrev ProtoEntry := Nat × Option Nat

/-- The stored protocol descriptions (QRI, description) after the IE: length 1 deletes the stored
description of the rule, greater length stores or replaces it. -/
@[req "REQ-24501-6.3.2.3-103" "REQ-24501-6.3.2.3-104"]
def applyProtoDesc (stored : List (Nat × Nat)) (es : List ProtoEntry) : List (Nat × Nat) :=
  es.foldl (fun acc e =>
    let rest := acc.filter fun p => p.1 != e.1
    match e.2 with
    | none => rest
    | some d => rest ++ [(e.1, d)]) stored

/-- The QoS rules for which the 5G-RG stores an ECN marking for L4S indication after the IE:
none when the length of the contents is 0; otherwise the existing rules indicated in the IE (the
indication of the other rules is deleted). -/
@[req "REQ-24501-6.3.2.3-106" "REQ-24501-6.3.2.3-107"]
def applyEcn (existingRules entries : List Nat) : List Nat :=
  if entries.isEmpty then [] else existingRules.filter fun q => entries.contains q

/-- The deletion of a QoS rule deletes its protocol description and, for a 5G-RG, its ECN marking
for L4S indication. -/
@[req "REQ-24501-6.3.2.3-012" "REQ-24501-6.3.2.3-013"]
def onRuleDeleted (qri : Nat) (proto : List (Nat × Nat)) (ecn : List Nat) :
    List (Nat × Nat) × List Nat :=
  (proto.filter fun p => p.1 != qri, ecn.filter fun q => q != qri)

/-- The UE may use the protocol description to identify PDUs of PDU sets (implementation
dependent). -/
@[req "REQ-24501-6.3.2.3-105" "REQ-24501-6.3.2.3-108"]
def mayUseDescription (ueChoice : Bool) (stored : List (Nat × Nat)) (qri : Nat) : Bool :=
  ueChoice && stored.any fun p => p.1 == qri

/-! ## Alternative S-NSSAI -/

/-- The S-NSSAI of a PDU session at the UE. -/
structure SessSnssai where
  snssai : Nat
  mapped : Option Nat := none
  alternative : Option Nat := none
  deriving DecidableEq, Repr

/-- The Alternative S-NSSAI IE of the command: its kind, the value, and the mapped S-NSSAI. -/
structure AltIe where
  kind : AltSnssai
  value : Nat
  mapped : Option Nat := none
  deriving DecidableEq, Repr

/-- The UE replaces the S-NSSAI (or the mapped S-NSSAI) of the PDU session according to the IE; the
S-NSSAI for the established PDU session remains the one to be replaced and the alternative
S-NSSAI on the UE side is the new value. -/
@[req "REQ-24501-6.3.2.3-101" "REQ-24501-6.3.2.3-102"]
def applyAlt (s : SessSnssai) : Option AltIe → SessSnssai
  | none => s
  | some a => { s with alternative := some a.value }

/-! ## Upper layers -/

/-- What the UE hands to the upper layers or to other entities. -/
inductive UpperOut where
  | ecsConfiguration
  | dnsServers
  | easRediscovery (ind : EasInd)
  | serviceLevelAa
  | edcAllowed
  | edcRequired
  | portManagement
  | pcscfAddresses
  deriving DecidableEq, Repr

/-- The capabilities of the UE that gate the items. -/
structure UeUpper where
  ecs : Bool := false
  dns : Bool := false
  eas : Bool := false
  edc : Bool := false
  deriving DecidableEq, Repr

/-- The items the UE passes on: ECS configuration if it indicated support; DNS server addresses if
it supports receiving them; the EAS rediscovery indication if it supports it (restricted to the
impacted ranges it supports); the service-level-AA contents when the procedure is triggered by a
UE-requested modification; the EDC indications if it supports EDC; the Port management
information container to the DS-TT. -/
@[req "REQ-24501-6.3.2.3-077" "REQ-24501-6.3.2.3-095" "REQ-24501-6.3.2.3-096"
  "REQ-24501-6.3.2.3-097" "REQ-24501-6.3.2.3-098" "REQ-24501-6.3.2.3-099"
  "REQ-24501-6.3.2.3-100"]
def upperOut (u : UeUpper) (easSupport : EasInd) (byUe : Bool) (c : Command) : List UpperOut :=
  (if u.ecs && c.epco.ecs then [.ecsConfiguration] else []) ++
  (if u.dns && c.epco.dns then [.dnsServers] else []) ++
  (match c.epco.eas with
   | some i =>
     if u.eas then
       [.easRediscovery { noImpact := i.noImpact, v4 := i.v4 && easSupport.v4,
                          v6 := i.v6 && easSupport.v6, fqdn := i.fqdn && easSupport.fqdn }]
     else []
   | none => []) ++
  (if byUe && c.slaa.isSome then [.serviceLevelAa] else []) ++
  (if u.edc && c.epco.edcAllowed then [.edcAllowed] else []) ++
  (if u.edc && c.epco.edcRequired then [.edcRequired] else []) ++
  (if c.portContainer then [.portManagement] else [])

end FiveGLean.TS24501.SM.NetMod
