/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Provisioning

/-!
# TS 29.212 clause 4.5.1: the request for PCC rules

The CC-Request that the PCEF sends at IP-CAN session establishment (`INITIAL_REQUEST`) and at
modification (`UPDATE_REQUEST`), the UE initiated resource modification, and the rejections of
the PCRF. AVPs are represented by name in the set of AVPs that a request carries.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- `CC-Request-Type`. -/
inductive CcRequestType where
  | initial | update | termination
  deriving DecidableEq, Repr

/-- The packet filter operation of a UE initiated resource modification. -/
inductive FilterOp where
  | addition | modification | deletion
  deriving DecidableEq, Repr

/-- IP-CAN types that change the content of the request. -/
inductive IpCan where
  | threeGppEps | threeGpp2 | threeGppGprs | xdsl | other
  deriving DecidableEq, Repr

/-- What the PCEF knows when it builds the request. A field is `none` when the information is
not available. -/
structure SessionInfo where
  ipCan : IpCan
  noGxIndicator : Bool := false
  subscriptionId : Option String := none
  imeisv : Option String := none
  otherEquipment : Option String := none
  ueiExtSupported : Bool := false
  ratType : Option Nat := none
  apn : Option String := none
  pdnConnectionId : Option String := none
  ipv4 : Option Nat := none
  ipv6 : Option Nat := none
  timeZone : Option Nat := none
  anChargingAddress : Option Nat := none
  anChargingId : Option Nat := none
  sgsnAddress : Option Nat := none
  userLocation : Option Nat := none
  rai : Option Nat := none
  plmn : Option Nat := none
  anTrusted : Option Bool := none
  chargingCharacteristics : Option Nat := none
  networkRequestSupport : Option Bool := none
  apnAmbr : Option (Nat × Nat) := none
  extendedAmbr : Bool := false
  imsSignallingBearer : Option Bool := none
  tdfInfo : Option Nat := none
  controlPlaneAddress : Option Nat := none
  selectionMode : Option Nat := none
  dynamicAddress : Option Bool := none
  chargingIdPdn : Option Nat := none
  lateHandling : Bool := false
  originationTime : Option Nat := none
  maxWaitTime : Option Nat := none
  defaultBearerQos : Option (Nat × Nat) := none
  multipleBearers : Bool := false
  sgwAddress : Option Nat := none
  logicalAccessId : Option String := none
  physicalAccessId : Option String := none
  deriving Repr

/-- The AVP is included when the information is available. -/
def incl {α : Type} (o : Option α) (name : String) : List String :=
  if o.isSome then [name] else []

/-- The PCEF does not set up the Gx session when the signalling asks it not to (the decision
holds for the life of the IP-CAN session); otherwise it sends the initial request. -/
@[req "REQ-29212-4.5.1-001" "REQ-29212-4.5.1-002" "REQ-29212-4.5.1-003"]
def initialRequestType (i : SessionInfo) : Option CcRequestType :=
  if i.noGxIndicator then none else some .initial

theorem no_gx_no_request (i : SessionInfo) (h : i.noGxIndicator = true) :
    initialRequestType i = none := by
  simp [initialRequestType, h]

/-- Identification and equipment AVPs of the initial request. -/
@[req "REQ-29212-4.5.1-004" "REQ-29212-4.5.1-005" "REQ-29212-4.5.1-006"]
def identificationAvps (i : SessionInfo) : List String :=
  "IP-CAN-Type" :: incl i.subscriptionId "Subscription-Id" ++
  incl i.imeisv (if i.ueiExtSupported then "User-Equipment-Info-Extension" else "User-Equipment-Info") ++
  incl i.ratType "RAT-Type" ++ incl i.apn "Called-Station-Id" ++
  incl i.pdnConnectionId "PDN-Connection-ID" ++ incl i.ipv4 "Framed-IP-Address" ++
  incl i.ipv6 "Framed-Ipv6-Prefix" ++ incl i.timeZone "3GPP-MS-TimeZone"

/-- Optional network information. -/
@[req "REQ-29212-4.5.1-007" "REQ-29212-4.5.1-008"]
def networkAvps (i : SessionInfo) : List String :=
  incl i.anChargingAddress "Access-Network-Charging-Address" ++
  incl i.anChargingId "Access-Network-Charging-Identifier-Gx" ++
  incl i.sgsnAddress "3GPP-SGSN-Address" ++ incl i.userLocation "3GPP-User-Location-Info" ++
  incl i.rai "RAI" ++ incl i.plmn "3GPP-SGSN-MCC-MNC" ++
  (if i.imeisv.isNone then
    incl i.otherEquipment (if i.ueiExtSupported then "User-Equipment-Info-Extension" else "User-Equipment-Info")
   else []) ++
  incl i.anTrusted "AN-Trusted" ++ incl i.chargingCharacteristics "3GPP-Charging-Characteristics" ++
  incl i.networkRequestSupport "Network-Request-Support"

/-- APN-AMBR, with the extended AVPs when the values need them (clause 4.5.30), and the
indication of IMS signalling on the default bearer. -/
@[req "REQ-29212-4.5.1-009" "REQ-29212-4.5.1-010" "REQ-29212-4.5.1-011" "REQ-29212-4.5.1-012"]
def bearerAvps (i : SessionInfo) : List String :=
  (match i.apnAmbr with
   | some _ => ["APN-Aggregate-Max-Bitrate-UL", "APN-Aggregate-Max-Bitrate-DL"] ++
       (if i.extendedAmbr then ["Extended-APN-AMBR-UL", "Extended-APN-AMBR-DL"] else [])
   | none => []) ++
  incl i.imsSignallingBearer "Bearer-Usage" ++ incl i.tdfInfo "TDF-Information" ++
  incl i.controlPlaneAddress "3GPP-GGSN-Address" ++ incl i.selectionMode "3GPP-Selection-Mode" ++
  incl i.dynamicAddress "Dynamic-Address-Flag" ++ incl i.chargingIdPdn "PDN-Connection-Charging-ID"

/-- Late arriving requests, the default bearer QoS and the gateway address. -/
@[req "REQ-29212-4.5.1-013" "REQ-29212-4.5.1-014" "REQ-29212-4.5.1-015"]
def timingAndGatewayAvps (i : SessionInfo) : List String :=
  (if i.lateHandling then
    incl i.originationTime "Origination-Time-Stamp" ++ incl i.maxWaitTime "Maximum-Wait-Time"
   else []) ++
  (if i.multipleBearers then incl i.defaultBearerQos "Default-EPS-Bearer-QoS" else []) ++
  (if i.ipCan = .threeGppEps ∨ i.ipCan = .threeGpp2 then incl i.sgwAddress "AN-GW-Address" else [])

/-- The AVPs of the initial request. An xDSL IP-CAN never reports a `RAT-Type`, but it reports
the logical and physical access identifiers. -/
@[req "REQ-29212-4.5.1-016"]
def initialAvps (i : SessionInfo) : List String :=
  let base := identificationAvps i ++ networkAvps i ++ bearerAvps i ++ timingAndGatewayAvps i
  if i.ipCan = .xdsl then
    base.filter (· != "RAT-Type") ++ incl i.logicalAccessId "Logical-Access-ID" ++
      incl i.physicalAccessId "Physical-Access-ID"
  else base

theorem xdsl_no_rat (i : SessionInfo) (h : i.ipCan = .xdsl) : "RAT-Type" ∉ initialAvps i := by
  have hl : ∀ {α} (o : Option α) (s : String), "RAT-Type" ≠ s → "RAT-Type" ∉ incl o s := by
    intro α o s hs
    unfold incl
    split <;> simp_all
  simp [initialAvps, h, hl _ "Logical-Access-ID" (by decide), hl _ "Physical-Access-ID" (by decide)]

/-- An update request carries the events that caused it, the data they affect, the rule status
changes in `Charging-Rule-Report` and, for IP flow mobility, routing rule installs or removals. -/
@[req "REQ-29212-4.5.1-017" "REQ-29212-4.5.1-019" "REQ-29212-4.5.1-020" "REQ-29212-4.3.2-016"]
def updateAvps (events : List String) (affected : List String) (ruleStatusChanged : Bool)
    (routingChanged : Bool) : List String :=
  (if events.isEmpty then [] else ["Event-Trigger"]) ++ affected ++
  (if ruleStatusChanged then ["Charging-Rule-Report"] else []) ++
  (if routingChanged then ["Event-Trigger"] else [])

/-- The charging address and identifier may also be sent in an update. -/
@[req "REQ-29212-4.5.1-018"]
def updateChargingAvps (i : SessionInfo) : List String :=
  incl i.anChargingAddress "Access-Network-Charging-Address" ++
  incl i.anChargingId "Access-Network-Charging-Identifier-Gx"

/-! ## Routing rules (clause 4.3a, extracted under 4.3.2) -/

/-- The routing rule content of a CC-Request: installs (new and modified rules) and removals. -/
structure RoutingChanges where
  install : List RoutingRule := []
  remove : List Nat := []
  deriving Repr

/-- At establishment a PCEF that installs routing rules sends them in `Routing-Rule-Install`,
including a default route made of wildcarded filters. -/
@[req "REQ-29212-4.3.2-010" "REQ-29212-4.3.2-011" "REQ-29212-4.3.2-012"]
def establishmentRouting (rules : List RoutingRule) (defaultId defaultAddress : Nat) :
    RoutingChanges :=
  { install := rules ++ [defaultRoute rules defaultId defaultAddress] }

/-- At modification: new and changed rules in `Routing-Rule-Install`, removed rules by
identifier in `Routing-Rule-Remove`. -/
@[req "REQ-29212-4.3.2-013" "REQ-29212-4.3.2-014" "REQ-29212-4.3.2-015"]
def routingDiff (old new : List RoutingRule) : RoutingChanges :=
  { install := new.filter (fun r => !old.contains r)
    remove := (old.filter (fun o => new.all (·.id != o.id))).map (·.id) }

/-- The PCRF applies a routing rule definition: the attributes present overwrite those of the
installed rule with the same identifier. -/
@[req "REQ-29212-4.3.2-017" "REQ-29212-4.3.2-018" "REQ-29212-4.3.2-019" "REQ-29212-4.3.2-020"]
def applyRoutingDefinition (rules : List RoutingRule) (id : Nat) (filters : Option (List Filter))
    (precedence address : Option Nat) : List RoutingRule :=
  match rules.find? (·.id == id) with
  | some r =>
    rules.filter (·.id != id) ++
      [{ id, filters := filters.getD r.filters, precedence := precedence.getD r.precedence,
         address := address.getD r.address }]
  | none => rules ++ [{ id, filters := filters.getD [], precedence := precedence.getD 0,
                        address := address.getD 0 }]

/-! ## UE initiated resource modification -/

/-- A packet filter of the request: identifier (absent for a new filter) and, when the content
is given, precedence and content. -/
structure FilterInfo where
  id : Option Nat := none
  precedence : Option Nat := none
  content : Option Filter := none
  deriving DecidableEq, Repr

/-- What the UE asks for. -/
inductive UeRequest where
  /-- New filters, possibly linked to an existing filter. -/
  | add (filters : List (Nat × Filter)) (linked : Option Nat) (qos : Qos)
  /-- Modify existing filters (identifier, precedence, content), with QoS if it changed. -/
  | modify (filters : List (Nat × Nat × Filter)) (qos : Option Qos)
  /-- Modify only the QoS of existing filters. -/
  | modifyQos (ids : List Nat) (qos : Qos)
  | delete (ids : List Nat) (qos : Qos)

/-- The content of the resulting CC-Request. -/
structure ModificationRequest where
  eventResourceModification : Bool
  operation : FilterOp
  filters : List FilterInfo
  qos : Option Qos
  deriving DecidableEq, Repr

/-- Build the request: the `RESOURCE_MODIFICATION_REQUEST` event trigger, the
`Packet-Filter-Operation`, one `Packet-Filter-Information` per affected filter (with precedence
and content when a filter is added or modified) and the `QoS-Information`. -/
@[req "REQ-29212-4.5.1-021" "REQ-29212-4.5.1-022" "REQ-29212-4.5.1-023" "REQ-29212-4.5.1-024"]
def modificationRequest : UeRequest → ModificationRequest
  | .add fs linked qos =>
    ⟨true, .addition,
      fs.map (fun (p, f) => { precedence := some p, content := some f }) ++
        (linked.map (fun i => ({ id := some i } : FilterInfo))).toList,
      some qos⟩
  | .modify fs qos =>
    ⟨true, .modification, fs.map (fun (i, p, f) => ⟨some i, some p, some f⟩), qos⟩
  | .modifyQos ids qos =>
    ⟨true, .modification, ids.map (fun i => { id := some i }), some qos⟩
  | .delete ids qos =>
    ⟨true, .deletion, ids.map (fun i => { id := some i }), some qos⟩

/-- A linked addition carries the new filters and one entry with only the linked identifier. -/
@[req "REQ-29212-4.5.1-025" "REQ-29212-4.5.1-026" "REQ-29212-4.5.1-027" "REQ-29212-4.5.1-028"]
theorem add_linked (fs : List (Nat × Filter)) (l : Nat) (q : Qos) :
    (modificationRequest (.add fs (some l) q)).filters.length = fs.length + 1 ∧
      ({ id := some l } : FilterInfo) ∈ (modificationRequest (.add fs (some l) q)).filters ∧
      (modificationRequest (.add fs (some l) q)).qos = some q := by
  simp [modificationRequest]

/-- A filter modification keeps identifiers, and carries the QoS only if the UE changed it. -/
@[req "REQ-29212-4.5.1-029" "REQ-29212-4.5.1-030" "REQ-29212-4.5.1-031" "REQ-29212-4.5.1-042"]
theorem modify_ids (fs : List (Nat × Nat × Filter)) (q : Option Qos) :
    (modificationRequest (.modify fs q)).filters.map (·.id) = fs.map (fun x => some x.1) ∧
      (modificationRequest (.modify fs q)).filters.all (fun i => i.precedence.isSome && i.content.isSome) = true ∧
      (modificationRequest (.modify fs q)).qos = q := by
  simp [modificationRequest, List.all_eq_true]

/-- A QoS only modification carries identifier-only entries. -/
@[req "REQ-29212-4.5.1-032" "REQ-29212-4.5.1-033" "REQ-29212-4.5.1-034"]
theorem modifyQos_ids_only (ids : List Nat) (q : Qos) :
    (modificationRequest (.modifyQos ids q)).filters.all (fun i => i.content.isNone) = true ∧
      (modificationRequest (.modifyQos ids q)).qos = some q := by
  simp [modificationRequest, List.all_eq_true]

/-- A deletion names each deleted filter by the identifier given by the PCRF. -/
@[req "REQ-29212-4.5.1-035" "REQ-29212-4.5.1-036" "REQ-29212-4.5.1-037" "REQ-29212-4.5.1-038"]
theorem delete_ids (ids : List Nat) (q : Qos) :
    (modificationRequest (.delete ids q)).filters.map (·.id) = ids.map some ∧
      (modificationRequest (.delete ids q)).operation = .deletion ∧
      (modificationRequest (.delete ids q)).qos = some q := by
  simp [modificationRequest]

/-- A PCC rule is affected when one of its packet filter identifiers is in the request. -/
def affected (request : List Nat) (ruleFilterIds : List Nat) : Bool :=
  ruleFilterIds.any request.contains

/-- Requested GBR of a GBR QCI: the previously authorized GBR of the affected rules plus the
difference between the requested and the previously negotiated GBR of the bearer. -/
@[req "REQ-29212-4.5.1-039"]
def requestedGbr (authorizedAffected : List Nat) (requestedBearer negotiatedBearer : Nat) : Int :=
  (authorizedAffected.sum : Int) + ((requestedBearer : Int) - negotiatedBearer)

/-- For new filters without link, the GBR asked by the UE is used. -/
@[req "REQ-29212-4.5.1-040"]
def requestedGbrNew (ueGbr : Nat) : Nat := ueGbr

/-- The QCI of existing filters may change only if the request covers all the rules bound to
the bearer. -/
@[req "REQ-29212-4.5.1-041"]
def mayChangeQci (request : List Nat) (bearerRules : List (List Nat)) : Bool :=
  bearerRules.all (affected request)

/-! ## Rejections by the PCRF -/

/-- Experimental result codes of a rejection of a request for PCC rules. -/
inductive Rejection where
  | initialParameters | conflictingRequest | trafficMappingRejected
  deriving DecidableEq, Repr

/-- The code values. -/
@[req "REQ-29212-4.5.1-043" "REQ-29212-4.5.1-045" "REQ-29212-4.5.1-047"]
def Rejection.code : Rejection → Nat
  | .initialParameters => 5140
  | .conflictingRequest => 5147
  | .trafficMappingRejected => 5144

theorem Rejection.code_injective : ∀ a b : Rejection, a.code = b.code → a = b := by
  intro a b
  cases a <;> cases b <;> decide

/-- The reason the PCRF has for rejecting, checked in turn: missing information, a request
already covered by the filters being provisioned, or unacceptable traffic mapping filters. -/
def rejectionFor (incomplete covered badMapping : Bool) : Option Rejection :=
  if incomplete then some .initialParameters
  else if covered then some .conflictingRequest
  else if badMapping then some .trafficMappingRejected
  else none

/-- A CC-Answer either rejects or provisions, never both. -/
inductive CcAnswer where
  | rejected (reason : Rejection)
  | accepted (ops : List RuleOp)

/-- The answer of the PCRF. -/
@[req "REQ-29212-4.5.1-049"]
def answer (reason : Option Rejection) (ops : List RuleOp) : CcAnswer :=
  match reason with
  | some r => .rejected r
  | none => .accepted ops

theorem rejected_no_ops (r : Rejection) (ops : List RuleOp) : answer (some r) ops = .rejected r := rfl

/-- What the PCEF does with the procedure that triggered a rejected request. -/
inductive PcefOutcome where
  | proceed | rejectProcedure
  deriving DecidableEq, Repr

/-- A rejection makes the PCEF reject the establishment or modification that started the
request. -/
@[req "REQ-29212-4.5.1-044" "REQ-29212-4.5.1-046" "REQ-29212-4.5.1-048"]
def pcefOutcome : CcAnswer → PcefOutcome
  | .rejected _ => .rejectProcedure
  | .accepted _ => .proceed

end FiveGLean.TS29212
