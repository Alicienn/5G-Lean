/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clause 4.2.6.6: authorized QoS
-/

namespace FiveGLean.TS29512

/-! ## Where the authorized QoS goes (4.2.6.6.1) -/

/-- What an authorized QoS applies to. -/
inductive QosTarget where
  | pccRule (gbrSharing : Bool)
  | pduSession
  | defaultFlow
  | signalledCharacteristics
  | reflective
  deriving DecidableEq, Repr

/-- The clause under which the authorized QoS of a target is provisioned. -/
@[req "REQ-29512-4.2.6.6.1-001" "REQ-29512-4.2.6.6.1-002" "REQ-29512-4.2.6.6.1-003"
  "REQ-29512-4.2.6.6.1-004"]
def provisioningClauses : QosTarget → List String
  | .pccRule sharing => "4.2.6.6.2" :: (if sharing then ["4.2.6.2.8"] else [])
  | .pduSession => ["4.2.6.3.1"]
  | .defaultFlow => ["4.2.6.3.1"]
  | .signalledCharacteristics => ["4.2.6.6.3"]
  | .reflective => ["4.2.6.5.7"]

@[req "REQ-29512-4.2.6.6.1-005" "REQ-29512-4.2.6.6.1-006" "REQ-29512-4.2.6.6.1-007"
  "REQ-29512-4.2.6.6.1-008"]
theorem provisioningClauses_session :
    provisioningClauses .pduSession = ["4.2.6.3.1"] ∧
    provisioningClauses .defaultFlow = ["4.2.6.3.1"] ∧
    provisioningClauses .signalledCharacteristics = ["4.2.6.6.3"] ∧
    provisioningClauses .reflective = ["4.2.6.5.7"] := ⟨rfl, rfl, rfl, rfl⟩

/-- The SMF enforces the authorization towards access network, UPF and UE, of
dynamic or predefined rules, any parameter of which may change. -/
@[req "REQ-29512-4.2.6.6.1-009" "REQ-29512-4.2.6.6.1-010" "REQ-29512-4.2.6.6.1-011"]
def enforceQos {α : Type} (authorized : α) : List (EnforcementTarget × α) :=
  [(.accessNetwork, authorized), (.upf, authorized), (.ue, authorized)]

/-- A PCF unable to decide rejects the request. -/
@[req "REQ-29512-4.2.6.6.1-012"]
def decideOrReject {α : Type} (decision : Option α) : α ⊕ String :=
  match decision with
  | some d => .inl d
  | none => .inr "REJECT"

/-! ## Authorized QoS of a service data flow (4.2.6.6.2) -/

/-- PDU Set QoS parameters. -/
structure PduSetQos where
  pduSetDelayBudget : Option Nat := none
  pduSetErrRate : Option String := none
  pduSetHandlingInfo : Option String := none
  deriving DecidableEq, Repr

/-- At least the handling information, or both delay budget and error rate. -/
@[req "REQ-29512-4.2.6.6.2-014"]
def PduSetQos.enables (q : PduSetQos) : Bool :=
  q.pduSetHandlingInfo.isSome || (q.pduSetDelayBudget.isSome && q.pduSetErrRate.isSome)

/-- The "QosData" decision of a service data flow. -/
structure FlowQosData where
  qosId : String
  fiveQi : Option Nat := none
  arp : Option Arp := none
  maxbrUl : Option Nat := none
  maxbrDl : Option Nat := none
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  qnc : Bool := false
  priorityLevel : Option Nat := none
  averWindow : Option Nat := none
  maxDataBurstVol : Option Nat := none
  extMaxDataBurstVol : Option Nat := none
  maxPacketLossRateUl : Option Nat := none
  maxPacketLossRateDl : Option Nat := none
  pduSetQosUl : Option PduSetQos := none
  pduSetQosDl : Option PduSetQos := none
  ulBrRecInd : Bool := false
  deriving DecidableEq, Repr

/-- With slice or 5G VN group data rate control, the authorized QoS of a GBR flow
is derived by those procedures. -/
@[req "REQ-29512-4.2.6.6.2-003" "REQ-29512-4.2.6.6.2-004"]
def derivationClauses (sliceControl groupControl gbr : Bool) : List String :=
  (if sliceControl && gbr then ["4.2.6.8"] else []) ++
    (if groupControl && gbr then ["4.2.6.9"] else [])

/-- The decision is in "qosDecs" and referred by the rule. -/
@[req "REQ-29512-4.2.6.6.2-001" "REQ-29512-4.2.6.6.2-002"]
def provisionFlowQos (q : FlowQosData) (r : PccRuleData) :
    MapChange FlowQosData × PccRuleData :=
  ([(q.qosId, some q)], { r with refQosData := some q.qosId })

/-- A GBR or delay critical GBR decision has 5QI, ARP, maximum and guaranteed
rates; a non-GBR one 5QI and ARP. -/
@[req "REQ-29512-4.2.6.6.2-005" "REQ-29512-4.2.6.6.2-007" "REQ-29512-4.2.6.6.2-008"]
def FlowQosData.valid (gbr : Bool) (q : FlowQosData) : Bool :=
  q.fiveQi.isSome && q.arp.isSome &&
    (!gbr || ((q.maxbrUl.isSome || q.maxbrDl.isSome) && (q.gbrUl.isSome || q.gbrDl.isSome)))

/-- "qnc" asks for notifications when an adaptable application may lose its
guaranteed rate. -/
@[req "REQ-29512-4.2.6.6.2-006"]
def notificationControl (adaptable : Bool) (q : FlowQosData) : FlowQosData :=
  { q with qnc := adaptable }

/-- Overrides of the standardized priority level, averaging window and burst
volume, the extended burst volume when supported. -/
@[req "REQ-29512-4.2.6.6.2-009"]
def withOverrides (extSupported : Bool) (priority window volume : Option Nat)
    (q : FlowQosData) : FlowQosData :=
  { q with priorityLevel := priority, averWindow := window,
           maxDataBurstVol := if extSupported && volume.any (4095 < ·) then none else volume,
           extMaxDataBurstVol := if extSupported then volume.filter (4095 < ·) else none }

/-- With "RAN-Support-Info", a flow with 5QI 1 carries maximum packet loss
rates. -/
@[req "REQ-29512-4.2.6.6.2-010" "REQ-29512-4.2.6.6.2-011"]
def withLossRates (f : Features) (ul dl : Nat) (q : FlowQosData) : FlowQosData :=
  if f.has "RAN-Support-Info" && q.fiveQi == some 1 then
    { q with maxPacketLossRateUl := some ul, maxPacketLossRateDl := some dl }
  else q

/-- A rule always bound to the default QoS flow is provisioned as for the default
flow. -/
@[req "REQ-29512-4.2.6.6.2-012"]
def alwaysDefaultClause : String := "4.2.6.2.10"

/-- PDU Set parameters of both directions, with "PDUSetHandling". -/
@[req "REQ-29512-4.2.6.6.2-013"]
def withPduSetQos (f : Features) (ul dl : Option PduSetQos) (q : FlowQosData) : FlowQosData :=
  if f.has "PDUSetHandling" then
    { q with pduSetQosUl := ul.filter (·.enables), pduSetQosDl := dl.filter (·.enables) }
  else q

/-- With "ExtQoSR19", delay budget and error rate of the flow repeat in the
alternative sets; otherwise the alternative sets have none. -/
@[req "REQ-29512-4.2.6.6.2-015"]
def alternativePduSet (f : Features) (main alt : Option PduSetQos) : Option PduSetQos :=
  if f.has "ExtQoSR19" &&
      main.any (fun m => m.pduSetDelayBudget.isSome && m.pduSetErrRate.isSome) then alt
  else alt.map fun a => { a with pduSetDelayBudget := none, pduSetErrRate := none }

/-- Alternative sets may also give window and burst volume. -/
@[req "REQ-29512-4.2.6.6.2-016" "REQ-29512-4.2.6.6.2-017"]
def alternativeSet (window volume extVolume : Option Nat) (recommend : Bool)
    (q : FlowQosData) : FlowQosData :=
  { q with averWindow := window, maxDataBurstVol := volume, extMaxDataBurstVol := extVolume,
           ulBrRecInd := recommend }

/-! ### SMF enforcement -/

/-- A rule bound to a QoS flow with its rates and loss rates. -/
structure BoundRule where
  gbr : Nat := 0
  mbr : Nat := 0
  lossRate : Option Nat := none
  qos : FlowQosData
  deriving DecidableEq, Repr

/-- The guaranteed and maximum rates of a GBR flow are the sums over its rules. -/
@[req "REQ-29512-4.2.6.6.2-018" "REQ-29512-4.2.6.6.2-019" "REQ-29512-4.2.6.6.2-020"
  "REQ-29512-4.2.6.6.2-021"]
def flowRates (rules : List BoundRule) : Nat × Nat :=
  ((rules.map (·.gbr)).sum, (rules.map (·.mbr)).sum)

theorem flowRates_cons (r rs) :
    flowRates (r :: rs) = (r.gbr + (flowRates rs).1, r.mbr + (flowRates rs).2) := by
  simp [flowRates]

/-- The QFI assignment and the information derived for access network, UE and
UPF. -/
@[req "REQ-29512-4.2.6.6.2-022"]
def newFlow (used : List Nat) : Option (Nat × List String) :=
  ((List.range 64).find? fun i => 0 < i && !used.contains i).map
    fun i => (i, ["QoS profile", "QoS rule", "PDR"])

/-- The lowest maximum packet loss rate of the bound rules, per direction. -/
@[req "REQ-29512-4.2.6.6.2-023"]
def lowestLossRate (rules : List BoundRule) : Option Nat :=
  (rules.filterMap (·.lossRate)).min?

/-- In PIN scenarios the CN packet delay budget of a GBR flow may follow the non
3GPP delay budget requested by the UE. -/
@[req "REQ-29512-4.2.6.6.2-024"]
def pinCnDelayBudget (ueRequested : Option Nat) (operatorAllows gbr : Bool) (cnPdb : Nat) : Nat :=
  match ueRequested with
  | some d => if operatorAllows && gbr then min cnPdb d else cnPdb
  | none => cnPdb

/-- When all rules of a flow change to the same value, the flow changes. -/
@[req "REQ-29512-4.2.6.6.2-025"]
def commonValue {α : Type} [DecidableEq α] (values : List α) : Option α :=
  match values with
  | [] => none
  | v :: vs => if vs.all (· == v) then some v else none

/-- Removing a rule frees its resources. -/
@[req "REQ-29512-4.2.6.6.2-026"]
def removeBound (rule : BoundRule) (rules : List BoundRule) : List BoundRule :=
  rules.erase rule

/-! ## Explicitly signalled QoS characteristics (4.2.6.6.3) -/

/-- A "QosCharacteristics" instance. -/
structure QosCharacteristics where
  fiveQi : Nat
  resourceType : String
  priorityLevel : Nat
  packetDelayBudget : Nat
  packetErrorRate : String
  averagingWindow : Option Nat := none
  maxDataBurstVol : Option Nat := none
  extMaxDataBurstVol : Option Nat := none
  deriving DecidableEq, Repr

/-- Signalled characteristics are provided once: a later change or removal of the
same 5QI is not accepted. -/
@[req "REQ-29512-4.2.6.6.3-001" "REQ-29512-4.2.6.6.3-002" "REQ-29512-4.2.6.6.3-003"
  "REQ-29512-4.2.6.6.3-004"]
def addCharacteristics (dynamicRange : Nat → Bool) (held : List QosCharacteristics)
    (c : QosCharacteristics) : List QosCharacteristics :=
  if dynamicRange c.fiveQi && !held.any (·.fiveQi == c.fiveQi) then held ++ [c] else held

theorem addCharacteristics_keeps (p held c) : held <+: addCharacteristics p held c := by
  unfold addCharacteristics
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

/-- The SMF derives the access network profile from them. -/
@[req "REQ-29512-4.2.6.6.3-005"]
def accessNetworkProfile (held : List QosCharacteristics) (fiveQi : Nat) :
    Option QosCharacteristics :=
  held.find? (·.fiveQi == fiveQi)

end FiveGLean.TS29512
