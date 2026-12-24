/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstRequest
import FiveGLean.TS24501.SM.EstQos

/-!
# TS 24.501 clause 6.4.1.3: the UE handles the PDU SESSION ESTABLISHMENT ACCEPT

`handle` is the pure function of the UE on the receipt of a PDU SESSION ESTABLISHMENT ACCEPT (the
timer T3580 and the PTI are handled by the machine of `EstUe`): it stores, replaces and deletes the
authorized QoS rules, QoS flow descriptions, session-AMBR and mapped EPS bearer contexts, verifies
them (`EstQos`, `epsActions`), considers the PDU session an always-on PDU session or not, applies
the IPv4v6 single-stack rules, removes the EPS bearer identities when the interworking is not
possible, passes the received parameters to the upper layers (`Ind`), processes the received MBS
container and the PDU session pair ID and RSN.

`Lockout` records "the UE shall not subsequently request another PDU session [...] until": the
conditions that end it are `Lockout.reset`.
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.IE.Common2

/-- A parameter of the Extended protocol configuration options IE of the ACCEPT, as far as the UE
reacts to it in clause 6.4.1.3. -/
inductive EpcoRx where
  | ipv4LinkMtu (size : Nat)
  | ethernetFramePayloadMtu (size : Nat)
  | unstructuredLinkMtu (size : Nat)
  | nonIpLinkMtu (size : Nat)
  | acsInformation (url : Bytes)
  | smallDataRate (v : Bytes)
  | additionalSmallDataRateExceptionData (v : Bytes)
  | initialSmallDataRate (v : Bytes)
  | initialAdditionalSmallDataRateExceptionData (v : Bytes)
  | apnRateControl (v : Bytes)
  | additionalApnRateControlExceptionData (v : Bytes)
  | initialApnRateControl (v : Bytes)
  | initialAdditionalApnRateControlExceptionData (v : Bytes)
  | apnRateControlStatus (v : Bytes)
  | rdsAccepted
  | dnsSecurityInformation (v : Bytes)
  | pvsAddresses (v : Bytes)
  | ecsConfiguration (v : Bytes)
  | dnsServers (v : Bytes)
  | pcscfAddresses (v : Bytes)
  | edcUsageAllowed
  | edcUsageRequired
  | macAddressRangeSupport
  | urspProvisioningInEps
  deriving DecidableEq, Repr

/-- The PDU SESSION ESTABLISHMENT ACCEPT as seen by the UE. -/
structure AcceptMsg where
  pduType : PduSessionType
  ssc : SscMode
  qosRules : List QosRule
  ambr : SessionAmbr
  cause : Option Cause5GSM := none
  pduAddress : Option PduAddress := none
  snssai : Option SNssai := none
  alwaysOn : Option AlwaysOnIndication := none
  mapped : Option (List MappedEpsBearerContext) := none
  flows : Option (List QosFlowDescription) := none
  epco : List EpcoRx := []
  dnn : Option Dnn := none
  nfs : Option NetworkFeatureSupport5GSM := none
  servingPlmnRate : Option ServingPlmnRateControl := none
  atsss : Option AtsssContainer := none
  cpOnly : Bool := false
  ipHc : Bool := false
  ehc : Bool := false
  slaa : Option Bytes := none
  mbs : Option ReceivedMbsContainer := none
  eap : Bool := false
  rqTimer : Option Nat := none
  n3qai : Bool := false
  protocolDescription : Bool := false
  ecnL4s : Bool := false
  /-- The contents of the Service-level-AA container IE. -/
  serviceLevelAa : Option Bytes := none
  deriving DecidableEq

/-- The TFT errors of a mapped EPS bearer context (clause 6.4.1.3 b). The TFT is coded as in
TS 24.301; detecting the error is a parameter of `AccCfg`. -/
inductive TftErr where
  | semanticOperation
  | syntacticalOperation
  | pfSemantic
  | pfDuplicateIds
  | pfDuplicatePrecedenceOldNonDefault
  | pfDuplicatePrecedenceOldDefault
  | pfOther
  deriving DecidableEq, Repr

/-- Configuration of the UE for the handling of the ACCEPT. -/
structure AccCfg where
  qos : QosCtx := {}
  /-- The UE supports inter-system change from N1 mode to S1 mode. -/
  supportsS1 : Bool := false
  /-- The UE supports a PDN connection of "non-IP" PDN type in S1 mode. -/
  supportsNonIpPdn : Bool := true
  /-- The UE and the network both support the Ethernet PDN type in S1 mode. -/
  ethS1 : Bool := true
  /-- The UE is registered for disaster roaming services. -/
  disasterRoaming : Bool := false
  /-- The UE has indicated support for CIoT 5GS optimizations. -/
  ciot : Bool := false
  /-- The UE supports EDC. -/
  edc : Bool := false
  /-- The UE supports receiving DNS server addresses. -/
  dnsSupport : Bool := false
  /-- The UE supports network slice usage control. -/
  nslu : Bool := false
  /-- The established PDU session is for an on-demand S-NSSAI. -/
  onDemandSnssai : Bool := false
  /-- Maximum numbers of the UE: QoS rules, packet filters, QoS flow descriptions. -/
  maxRules : Nat := 1024
  maxFilters : Nat := 1024
  maxFlows : Nat := 1024
  /-- Implementation choice: release the PDU session when a maximum is reached ("may"). -/
  releaseAtLimit : Bool := false
  /-- A packet-filter-independent, TFT check of the EPS bearer context (TS 24.301). -/
  tftErr : MappedEpsBearerContext → Option TftErr := fun _ => none
  /-- The mapped EPS bearer context has invalid or missing mandatory parameters. -/
  epsParamsInvalid : MappedEpsBearerContext → Bool := fun _ => false
  /-- The PDU session is for emergency services. -/
  emergency : Bool := false
  /-- The MA PDU session has a PDN connection established as a user-plane resource. -/
  pdnLeg : Bool := false
  /-- The PDU session is for C2 communication. -/
  c2 : Bool := false

/-- What the UE stores for the PDU session. -/
structure Stored where
  rules : List QosRule := []
  ambr : Option SessionAmbr := none
  flows : List QosFlowDescription := []
  mapped : List MappedEpsBearerContext := []
  alwaysOn : Bool := false
  cpOnly : Bool := false
  pduType : Option PduSessionType := none
  ssc : Option SscMode := none
  snssai : Option SNssai := none
  address : Option PduAddress := none
  pairId : Option PduSessionPairId := none
  rsn : Option Rsn := none
  /-- Stored parameters of the EPCO IE (small data rate control, APN rate control ...). -/
  epcoStored : List EpcoRx := []
  servingPlmnRate : Option ServingPlmnRateControl := none
  multicastJoined : List Bytes := []
  /-- A protocol description (PDU sets) and the ECN marking for L4S indication are stored for every
  QoS rule. -/
  protocolDescription : Bool := false
  ecnL4s : Bool := false
  deriving DecidableEq

/-- Indications to the upper layers and other layers. -/
inductive Ind where
  | mtu (e : EpcoRx)
  | acsUrl (url : Bytes)
  | dnsSecurityInfo (v : Bytes)
  | pvs (v : Bytes)
  | ecs (v : Bytes)
  | dnsServers (v : Bytes)
  | edcAllowed
  | edcRequired
  | macRangeSupported
  | napsSupported
  | slaaContainer (v : Bytes)
  | rdsAccepted
  | stopSliceDeregTimer (bothAccesses : Bool)
  | mbsJoined (tmgi : Bytes)
  | mbsRejected (tmgi : Bytes) (cause : Nat)
  | mbsStartTime (tmgi : Bytes)
  | mbsBarredUntilTaiChange (tmgi : Bytes)
  | mbsBackoff (tmgi : Bytes) (b : UInt8)
  | mbsLeaveLocally
  | controlPlaneOnly
  | lockoutIpv4Only
  | lockoutIpv6Only
  | mayRequestOtherIpVersion (other : PduSessionType)
  | localDeleteEbis
  /-- The service-level-AA contents forwarded to the upper layers. -/
  | serviceLevelAaContainer (v : Bytes)
  deriving DecidableEq, Repr

/-- The requested PDU session type was "IPv4v6" and the network selected a single stack: the UE may
request the other IP version, except when the cause #50 or #51 was received, in which case the UE
shall not request another PDU session for the other type until the lockout is reset. -/
inductive Lockout where
  | none
  | ipv4Only
  | ipv6Only
  deriving DecidableEq, Repr

/-- Events that end the lockout of clause 6.4.1.3: new PLMN, switch off, USIM removed, update of the
entry in the list of subscriber data of the SNPN. -/
inductive ResetEvent where
  | newPlmn | switchOff | usimRemoved | snpnEntryUpdated
  deriving DecidableEq, Repr

def Lockout.reset (_ : ResetEvent) (_ : Lockout) : Lockout := .none

/-- The lockout set by an ACCEPT for a request of "IPv4v6". -/
def lockoutOf (requested : PduSessionType) (m : AcceptMsg) : Lockout :=
  if requested == .ipv4v6 then
    match m.pduType, m.cause with
    | .ipv4, some ⟨50⟩ => .ipv4Only
    | .ipv6, some ⟨51⟩ => .ipv6Only
    | _, _ => .none
  else .none

/-- The other IP version, when the UE requested "IPv4v6" and received a single stack without the
cause #50 or #51. -/
def otherVersion (requested : PduSessionType) (m : AcceptMsg) : Option PduSessionType :=
  if requested == .ipv4v6 && lockoutOf requested m == .none then
    match m.pduType with
    | .ipv4 => some .ipv6
    | .ipv6 => some .ipv4
    | _ => none
  else none

/-- A further PDU session that the UE may request: the PDU session type, the DNN and the S-NSSAI
(with the mapped S-NSSAI, if any); `none` for a DNN or an S-NSSAI that was not indicated. -/
structure OtherSession where
  type : PduSessionType
  dnn : Option Dnn
  snssai : Option SNssai
  deriving DecidableEq, Repr

/-- The UE may request another PDU session for the other IP version, to the DNN and the S-NSSAI of
the accepted request (`sent`). -/
@[req "REQ-24501-6.4.1.3-110"]
def otherSession (requested : PduSessionType) (sent : FiveGLean.TS24501.MM.Transport.PduSessionInfo)
    (m : AcceptMsg) : Option OtherSession :=
  (otherVersion requested m).map fun t => ⟨t, sent.dnn, sent.snssai⟩

/-- A request for a PDU session type is blocked by a lockout: the type must be the one allowed. -/
def Lockout.blocks : Lockout → PduSessionType → Bool
  | .none, _ => false
  | .ipv4Only, t => t != .ipv4
  | .ipv6Only, t => t != .ipv6

/-! ## The mapped EPS bearer contexts -/

/-- The reaction to the errors of the mapped EPS bearer contexts (clause 6.4.1.3 a and b). -/
@[req "REQ-24501-6.4.1.3-096" "REQ-24501-6.4.1.3-098"]
def epsActions (cfg : AccCfg) (otherEbis : List Nat) (ms : List MappedEpsBearerContext) :
    List Action :=
  ms.flatMap fun c =>
    let ebi := c.ebi.val
    -- an EBI of this PDU session is no error (case 2): see `storeMapped`
    let semantic : Bool := c.op != .create || otherEbis.contains ebi || cfg.epsParamsInvalid c
    let tft : Option Action :=
      match cfg.tftErr c with
      | some .semanticOperation => some (.deleteEps ebi 41)
      | some .syntacticalOperation => some (.deleteEps ebi 42)
      | some .pfSemantic => some (.deleteEps ebi 44)
      | some .pfDuplicateIds | some .pfDuplicatePrecedenceOldDefault | some .pfOther =>
        some (.deleteEps ebi 45)
      | some .pfDuplicatePrecedenceOldNonDefault => none
      | none => none
    if semantic then [.deleteEps ebi 85] else tft.toList

/-- The mapped EPS bearer contexts stored after the ACCEPT, the contexts of `new` being processed
in order: a context processed successfully replaces the stored one with the same EPS bearer
identity; a context for which an error is diagnosed (`failed`) does not delete it. -/
def storeMapped (failed : List Nat) (old new : List MappedEpsBearerContext) :
    List MappedEpsBearerContext :=
  new.foldl (fun ms c =>
    if failed.contains c.ebi.val && ms.any (·.ebi == c.ebi) then ms
    else ms.filter (·.ebi != c.ebi) ++ [c]) old

/-- The EPS bearer identities of the mapped EPS bearer contexts of the PDU sessions other than
`psi`: the ones a new mapped EPS bearer context cannot use. -/
def otherSessionEbis (sessions : List (Nat × List MappedEpsBearerContext)) (psi : Nat) : List Nat :=
  (sessions.filter (·.1 != psi)).flatMap fun p => p.2.map (·.ebi.val)

/-- The QFI of the default QoS rule among the rules. -/
def defaultQfi (rules : List QosRule) : Option Nat := (rules.find? (·.dqr)).bind QosRule.qfi?

/-- The mapped EPS bearer contexts exist but none is associated (through the EPS bearer identity of
the QoS flow description) with the default QoS rule. -/
def noneAssociatedWithDefault (rules : List QosRule) (flows : List QosFlowDescription)
    (ms : List MappedEpsBearerContext) : Bool :=
  !ms.isEmpty &&
  match defaultQfi rules with
  | none => false
  | some q =>
    !(flows.any fun d => d.qfi.val == q && d.params.any fun
        | .epsBearerId i => ms.any (·.ebi == i)
        | _ => false)

/-- The causes that a single combined PDU SESSION MODIFICATION REQUEST may carry (NOTE 12). -/
def combinedCauses : List Nat := [41, 42, 44, 45, 83, 84, 85]

/-- One PDU SESSION MODIFICATION REQUEST that deletes several erroneous mapped EPS bearer
contexts, QoS rules or QoS flow descriptions, with its one 5GSM cause. -/
structure CombinedRequest where
  deletes : List Action
  cause : Nat
  deriving DecidableEq

/-- The UE's requests for several errors: it may send the deletions in a single PDU SESSION
MODIFICATION REQUEST with the one cause `c` it chooses (clause 6.4.1.3); a `c` that is none of the
causes of NOTE 12 keeps the requests separate. A release is not part of the single request. -/
@[req "REQ-24501-6.4.1.3-106" "REQ-24501-6.4.1.3-107"]
def combine (c : Nat) (acts : List Action) : List Action × Option CombinedRequest :=
  let mods := acts.filter fun | .release _ => false | _ => true
  if mods.length ≥ 2 ∧ c ∈ combinedCauses then
    (acts.filter (fun | .release _ => true | _ => false), some ⟨mods.map (fun
      | .deleteRule q _ => .deleteRule q c
      | .deleteFlow q _ => .deleteFlow q c
      | .clearDefaultFilters _ => .clearDefaultFilters c
      | .deleteFlowAndRules q _ => .deleteFlowAndRules q c
      | .deleteEps q _ => .deleteEps q c
      | a => a), c⟩)
  else (acts, none)

/-! ## Handling the ACCEPT -/

/-- Removes the EPS bearer identity from the parameters of the flow descriptions. -/
def stripEbi (d : QosFlowDescription) : QosFlowDescription :=
  { d with params := d.params.filter fun | .epsBearerId _ => false | _ => true }

def hasEbi (d : QosFlowDescription) : Bool := d.params.any fun | .epsBearerId _ => true | _ => false

/-- The result of the handling. -/
structure Result where
  stored : Stored
  actions : List Action
  inds : List Ind
  lockout : Lockout
  /-- The UE shall consider the PDU session an always-on PDU session. -/
  alwaysOn : Bool
  deriving DecidableEq

/-- The MBS handling of the Received MBS container (clause 6.4.1.3). -/
@[req "REQ-24501-6.4.1.3-159" "REQ-24501-6.4.1.3-163"]
def mbsInds (c : ReceivedMbsContainer) : List Bytes × List Ind :=
  c.infos.foldl (fun (acc : List Bytes × List Ind) i =>
    match i.decision with
    | .joinAccepted =>
      (acc.1 ++ [i.tmgi],
       acc.2 ++ [.mbsJoined i.tmgi] ++
         (match i.timers with | .startTime _ => [.mbsStartTime i.tmgi] | _ => []))
    | .joinRejected =>
      (acc.1,
       acc.2 ++ [.mbsRejected i.tmgi i.cause.val] ++
         (if i.cause.val == 4 then [.mbsBarredUntilTaiChange i.tmgi] else []) ++
         (match i.cause.val, i.timers with
          | 3, .backoff b => [.mbsBackoff i.tmgi b]
          | _, _ => []))
    | _ => acc) ([], [])

/-- The indications of the EPCO parameters of the ACCEPT. -/
@[req "REQ-24501-6.4.1.3-129" "REQ-24501-6.4.1.3-130" "REQ-24501-6.4.1.3-142"
  "REQ-24501-6.4.1.3-154" "REQ-24501-6.4.1.3-156" "REQ-24501-6.4.1.3-158" "REQ-24501-6.4.1.3-176"
  "REQ-24501-6.4.1.3-178" "REQ-24501-6.4.1.3-182"]
def epcoInds (cfg : AccCfg) : EpcoRx → List Ind
  | e@(.ipv4LinkMtu _) | e@(.ethernetFramePayloadMtu _) | e@(.unstructuredLinkMtu _)
  | e@(.nonIpLinkMtu _) => [.mtu e]
  | .acsInformation u => [.acsUrl u]
  | .dnsSecurityInformation v => [.dnsSecurityInfo v]
  | .pvsAddresses v => [.pvs v]
  | .ecsConfiguration v => [.ecs v]
  | .dnsServers v => if cfg.dnsSupport then [.dnsServers v] else []
  | .rdsAccepted => [.rdsAccepted]
  | .edcUsageAllowed => if cfg.edc then [.edcAllowed] else []
  | .edcUsageRequired => if cfg.edc then [.edcRequired] else []
  | .macAddressRangeSupport => [.macRangeSupported]
  | _ => []

/-- The EPCO parameters the UE stores: with CIoT 5GS optimizations the small data rate control and
APN rate control parameters (each replaces the previous one of its kind; the status replaces the
status). -/
@[req "REQ-24501-6.4.1.3-137" "REQ-24501-6.4.1.3-139"]
def epcoStore (cfg : AccCfg) (old : List EpcoRx) (rx : List EpcoRx) : List EpcoRx :=
  let storable : EpcoRx → Bool
    | .smallDataRate _ | .additionalSmallDataRateExceptionData _ | .initialSmallDataRate _
    | .initialAdditionalSmallDataRateExceptionData _ => cfg.ciot
    | .apnRateControl _ | .additionalApnRateControlExceptionData _ | .initialApnRateControl _
    | .initialAdditionalApnRateControlExceptionData _ | .apnRateControlStatus _ => true
    | _ => false
  let kind : EpcoRx → Nat
    | .smallDataRate _ => 1 | .additionalSmallDataRateExceptionData _ => 2
    | .initialSmallDataRate _ => 3 | .initialAdditionalSmallDataRateExceptionData _ => 4
    | .apnRateControl _ => 5 | .additionalApnRateControlExceptionData _ => 6
    | .initialApnRateControl _ => 7 | .initialAdditionalApnRateControlExceptionData _ => 8
    | .apnRateControlStatus _ => 9 | _ => 0
  let new := rx.filter storable
  (old.filter fun o => !(new.any fun n => kind n == kind o)) ++ new

/-- The handling of the PDU SESSION ESTABLISHMENT ACCEPT by the UE, for the request of the kind `i`
with the requested PDU session type `requested`; `old` is the PDU session context stored before
(for a handover or the second access of an MA PDU session) and `otherEbis` are the EPS bearer
identities of the mapped EPS bearer contexts of the other PDU sessions. -/
@[req "REQ-24501-6.4.1.3-064" "REQ-24501-6.4.1.3-066" "REQ-24501-6.4.1.3-067"
  "REQ-24501-6.4.1.3-068" "REQ-24501-6.4.1.3-069" "REQ-24501-6.4.1.3-070" "REQ-24501-6.4.1.3-071"
  "REQ-24501-6.4.1.3-072" "REQ-24501-6.4.1.3-073" "REQ-24501-6.4.1.3-074" "REQ-24501-6.4.1.3-091"
  "REQ-24501-6.4.1.3-092" "REQ-24501-6.4.1.3-093" "REQ-24501-6.4.1.3-094" "REQ-24501-6.4.1.3-109"
  "REQ-24501-6.4.1.3-123" "REQ-24501-6.4.1.3-124" "REQ-24501-6.4.1.3-125" "REQ-24501-6.4.1.3-126"
  "REQ-24501-6.4.1.3-127" "REQ-24501-6.4.1.3-128" "REQ-24501-6.4.1.3-149" "REQ-24501-6.4.1.3-172"
  "REQ-24501-6.4.1.3-173" "REQ-24501-6.4.1.3-108"]
def handle (cfg : AccCfg) (i : Intent) (req : Request) (requested : PduSessionType)
    (old : Stored) (m : AcceptMsg) (otherEbis : List Nat := []) : Result :=
  -- the stored information that is deleted before the new one is processed
  let isHandover := i.kind == .handover
  -- an MA PDU session with a PDN connection as a user-plane resource keeps what is stored
  let isMaSecond := i.kind == .maOtherAccess && !cfg.pdnLeg
  let base : Stored :=
    if isHandover then
      { old with rules := [], ambr := none, flows := [], epcoStored := []
                 mapped := if i.access == .nonThreeGpp then [] else old.mapped
                 multicastJoined := if i.access == .nonThreeGpp then [] else old.multicastJoined }
    else if isMaSecond then
      { old with rules := [], ambr := none
                 flows := if m.flows.isSome then [] else old.flows
                 mapped := if m.mapped.isSome then [] else old.mapped }
    else old
  -- storing
  let qctx : QosCtx := { cfg.qos with pduType := m.pduType, existingRules := base.rules,
                                       existingFlows := base.flows }
  let flows := m.flows.getD []
  let qosActs := qosActions qctx m.qosRules flows
  let rules1 := base.rules ++ m.qosRules
  let flows1 := base.flows ++ flows
  -- N1 to S1 mode: EPS bearer identities that cannot be used
  let noEps :=
    (cfg.supportsS1 && !cfg.supportsNonIpPdn &&
      (m.pduType == .unstructured || m.pduType == .ethernet)) ||
    (cfg.supportsS1 && !cfg.supportsNonIpPdn && m.pduType == .ethernet && !cfg.ethS1)
  let disaster := cfg.disasterRoaming && !cfg.emergency
  let stripping := (noEps || disaster) && flows1.any hasEbi
  let mappedIn := m.mapped.getD []
  -- no mapped context goes with the default QoS rule: the contexts are deleted and so are the EBIs
  let noneAssoc := !disaster && noneAssociatedWithDefault rules1 flows1 mappedIn
  let flows2 := if noEps || disaster || noneAssoc then flows1.map stripEbi else flows1
  let epsActs : List Action :=
    if disaster then []
    else if noEps && stripping then
      mappedIn.map (fun c => .deleteEps c.ebi.val 85)
    else epsActions cfg otherEbis mappedIn
  let epsActs2 :=
    if noneAssoc then mappedIn.map (fun c => .deleteEps c.ebi.val 85) else epsActs
  let failed := epsActs2.filterMap fun
    | .deleteEps ebi _ => some ebi
    | _ => none
  let mapped1 := if disaster then [] else storeMapped failed base.mapped mappedIn
  let limit : List Action :=
    if cfg.releaseAtLimit && (cfg.maxRules ≤ rules1.length || cfg.maxFlows ≤ flows2.length ||
        cfg.maxFilters ≤ (rules1.map (fun r => r.filters.length)).sum)
    then [.release 26] else []
  let alwaysOn := match m.alwaysOn with | some a => a.required | none => false
  let mbs := match m.mbs with | some c => mbsInds c | none => ([], [])
  let lock := lockoutOf requested m
  let other := match otherVersion requested m with
    | some t => [Ind.mayRequestOtherIpVersion t]
    | none => []
  let inds : List Ind :=
    (if cfg.nslu && cfg.onDemandSnssai then [.stopSliceDeregTimer (i.kind.isMa)] else []) ++
    (if m.cpOnly then [.controlPlaneOnly] else []) ++
    (match m.nfs with | some n => if n.naps then [.napsSupported] else [] | none => []) ++
    (m.epco.flatMap (epcoInds cfg)) ++
    (match m.slaa with | some v => [.slaaContainer v] | none => []) ++
    (match m.serviceLevelAa with
      | some v => if cfg.c2 then [.serviceLevelAaContainer v] else []
      | none => []) ++
    (if isHandover && i.access == .nonThreeGpp then [.mbsLeaveLocally] else []) ++
    mbs.2 ++
    (match lock with | .ipv4Only => [.lockoutIpv4Only] | .ipv6Only => [.lockoutIpv6Only] | .none => []) ++
    other ++
    (if noneAssoc || stripping then [.localDeleteEbis] else [])
  { stored :=
      { base with
        rules := rules1, ambr := some m.ambr, flows := flows2, mapped := mapped1
        alwaysOn := alwaysOn
        cpOnly := m.cpOnly
        pduType := some m.pduType, ssc := some m.ssc
        snssai := m.snssai.orElse (fun _ => base.snssai)
        address := m.pduAddress
        pairId := req.pairId, rsn := req.rsn
        protocolDescription := m.protocolDescription
        ecnL4s := m.ecnL4s
        epcoStored := epcoStore cfg base.epcoStored m.epco
        servingPlmnRate := m.servingPlmnRate.orElse (fun _ => base.servingPlmnRate)
        multicastJoined := base.multicastJoined ++ mbs.1 }
    actions := qosActs ++ epsActs2 ++ limit
    inds := inds
    lockout := lock
    alwaysOn := alwaysOn }

/-- The small data rate control parameters in use: the initial parameters until their validity
period expires, then the regular ones (clause 6.4.1.3). -/
@[req "REQ-24501-6.4.1.3-134"]
def sdrcInUse (initialExpired : Bool) (initial regular : Option Bytes) : Option Bytes :=
  if initialExpired then regular else initial <|> regular

/-- T3587 when the UE, switched off while the timer was running, is switched on again (clause
6.4.1.3): with the same USIM, `t1` time remaining at switch off and `t` time elapsed until switch
on, the timer is restarted with `t1 - t` iff `t1 > t`. -/
@[req "REQ-24501-6.4.1.3-170"]
def t3587AfterSwitchOn (sameUsim : Bool) (t1 t : Nat) : Option Nat :=
  if sameUsim && decide (t < t1) then some (t1 - t) else none

theorem t3587_restart (t1 t : Nat) : (t3587AfterSwitchOn true t1 t).isSome = true ↔ t < t1 := by
  unfold t3587AfterSwitchOn; split <;> simp_all

/-! ## Theorems -/

/-- The PDU session is an always-on PDU session iff the Always-on PDU session indication IE says
"Always-on PDU session required"; without the IE it is not. -/
theorem handle_alwaysOn (cfg : AccCfg) (i : Intent) (req : Request) (rq : PduSessionType)
    (old : Stored) (m : AcceptMsg) (oe : List Nat) :
    (handle cfg i req rq old m oe).alwaysOn = true ↔ ∃ a, m.alwaysOn = some a ∧ a.required = true := by
  unfold handle
  cases h : m.alwaysOn with
  | none => simp
  | some a => simp

theorem handle_alwaysOn_none (cfg : AccCfg) (i : Intent) (req : Request) (rq : PduSessionType)
    (old : Stored) (m : AcceptMsg) (oe : List Nat) (h : m.alwaysOn = none) :
    (handle cfg i req rq old m oe).alwaysOn = false := by
  unfold handle; simp [h]

/-- The PDU session uses the control plane CIoT 5GS optimization only if the indication is included. -/
theorem handle_cpOnly (cfg : AccCfg) (i : Intent) (req : Request) (rq : PduSessionType)
    (old : Stored) (m : AcceptMsg) (oe : List Nat) : (handle cfg i req rq old m oe).stored.cpOnly = m.cpOnly := by
  unfold handle; rfl

/-- The received session-AMBR is stored. -/
theorem handle_ambr (cfg : AccCfg) (i : Intent) (req : Request) (rq : PduSessionType)
    (old : Stored) (m : AcceptMsg) (oe : List Nat) : (handle cfg i req rq old m oe).stored.ambr = some m.ambr := by
  unfold handle; rfl

/-- A handover from non-3GPP deletes the stored QoS information before the new one is stored: after
the handling the rules are exactly the received ones. -/
theorem handle_handover_rules (cfg : AccCfg) (i : Intent) (req : Request) (rq : PduSessionType)
    (old : Stored) (m : AcceptMsg) (oe : List Nat) (h : i.kind = .handover) :
    (handle cfg i req rq old m oe).stored.rules = m.qosRules := by
  unfold handle; simp [h]

/-- The second access of an MA PDU session deletes the stored QoS rules too. -/
theorem handle_maOther_rules (cfg : AccCfg) (i : Intent) (req : Request) (rq : PduSessionType)
    (old : Stored) (m : AcceptMsg) (oe : List Nat) (h : i.kind = .maOtherAccess)
    (hp : cfg.pdnLeg = false) : (handle cfg i req rq old m oe).stored.rules = m.qosRules := by
  unfold handle; simp [h, hp]

/-- A new PDU session stores the rules received in addition to the stored ones (none initially). -/
theorem handle_new_rules (cfg : AccCfg) (req : Request) (rq : PduSessionType) (m : AcceptMsg) (oe : List Nat)
    (i : Intent) (h : i.kind = .new) :
    (handle cfg i req rq {} m oe).stored.rules = m.qosRules := by
  unfold handle; simp [h]

/-- The lockout is only set when "IPv4v6" was requested with cause #50 / #51 and a single stack. -/
theorem lockoutOf_ne (rq : PduSessionType) (m : AcceptMsg) (h : lockoutOf rq m ≠ .none) :
    rq = .ipv4v6 := by
  unfold lockoutOf at h
  by_cases hr : (rq == .ipv4v6) = true
  · simpa using hr
  · simp [hr] at h

theorem lockoutOf_ipv4 (m : AcceptMsg) (h1 : m.pduType = .ipv4) (h2 : m.cause = some ⟨50⟩) :
    lockoutOf .ipv4v6 m = .ipv4Only := by
  simp [lockoutOf, h1, h2]

theorem lockoutOf_ipv6 (m : AcceptMsg) (h1 : m.pduType = .ipv6) (h2 : m.cause = some ⟨51⟩) :
    lockoutOf .ipv4v6 m = .ipv6Only := by
  simp [lockoutOf, h1, h2]

/-- Every reset event ends the lockout. -/
theorem reset_none (e : ResetEvent) (l : Lockout) : l.reset e = .none := rfl

/-- During a lockout only the type allowed by the network may be requested (clause 6.4.1.3). -/
theorem lockout_allows (t : PduSessionType) : Lockout.ipv4Only.blocks t = false ↔ t = .ipv4 := by
  simp [Lockout.blocks]

/-- Another IP version is proposed only if no lockout applies. -/
theorem otherVersion_nolock (rq : PduSessionType) (m : AcceptMsg) (t : PduSessionType)
    (h : otherVersion rq m = some t) : lockoutOf rq m = .none := by
  unfold otherVersion at h
  by_cases hc : (rq == .ipv4v6 && lockoutOf rq m == .none) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  · simp [hc] at h

theorem otherVersion_ne (rq : PduSessionType) (m : AcceptMsg) (t : PduSessionType)
    (h : otherVersion rq m = some t) : t ≠ m.pduType := by
  unfold otherVersion at h
  split at h
  · rename_i hc
    cases hp : m.pduType <;> simp [hp] at h <;> subst h <;> decide
  · simp at h

/-- A combined request carries a single cause. -/
theorem combine_single_cause (c : Nat) (acts : List Action) (r : CombinedRequest)
    (h : (combine c acts).2 = some r) : r.cause = c ∧ c ∈ combinedCauses := by
  unfold combine at h
  by_cases hh : ((acts.filter fun | .release _ => false | _ => true).length ≥ 2 ∧ c ∈ combinedCauses)
  · simp only [hh, and_self, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hh.2⟩
  · simp [hh] at h

/-- The TMGI of an accepted join is among those the MBS container makes the UE keep. -/
theorem mem_mbsInds_joined {c : ReceivedMbsContainer} {x : ReceivedMbsInfo} (hx : x ∈ c.infos)
    (hd : x.decision = .joinAccepted) : x.tmgi ∈ (mbsInds c).1 := by
  unfold mbsInds
  suffices ∀ (l : List ReceivedMbsInfo) (acc : List Bytes × List Ind),
      x.tmgi ∈ acc.1 ∨ x ∈ l → x.tmgi ∈ (l.foldl (fun (acc : List Bytes × List Ind) i =>
        match i.decision with
        | .joinAccepted =>
          (acc.1 ++ [i.tmgi],
           acc.2 ++ [.mbsJoined i.tmgi] ++
             (match i.timers with | .startTime _ => [.mbsStartTime i.tmgi] | _ => []))
        | .joinRejected =>
          (acc.1,
           acc.2 ++ [.mbsRejected i.tmgi i.cause.val] ++
             (if i.cause.val == 4 then [.mbsBarredUntilTaiChange i.tmgi] else []) ++
             (match i.cause.val, i.timers with
              | 3, .backoff b => [.mbsBackoff i.tmgi b]
              | _, _ => []))
        | _ => acc) acc).1 from this _ _ (Or.inr hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons y ys ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left
      split <;> simp [h]
    · rcases List.mem_cons.mp h with rfl | h
      · left; simp [hd]
      · exact Or.inr h

/-- The UE stores the TMGI of every multicast MBS session whose join the ACCEPT accepts, and it
is under that TMGI that it uses the session afterwards. -/
@[req "REQ-24501-6.4.1.3-160"]
theorem handle_mbsJoined_stored (cfg : AccCfg) (i : Intent) (req : Request)
    (requested : PduSessionType) (old : Stored) (m : AcceptMsg) (otherEbis : List Nat)
    {c : ReceivedMbsContainer} {x : ReceivedMbsInfo} (hm : m.mbs = some c) (hx : x ∈ c.infos)
    (hd : x.decision = .joinAccepted) :
    x.tmgi ∈ (handle cfg i req requested old m otherEbis).stored.multicastJoined := by
  simp only [handle, hm]
  exact List.mem_append_right _ (mem_mbsInds_joined hx hd)

/-- A create request for an EPS bearer identity that no other PDU session uses is no error for
this PDU session, and once processed it replaces the context stored under that identity. -/
@[req "REQ-24501-6.4.1.3-097"]
theorem same_session_ebi_replaced (cfg : AccCfg) (otherEbis : List Nat)
    (old : List MappedEpsBearerContext) (c : MappedEpsBearerContext) (hop : c.op = .create)
    (hother : otherEbis.contains c.ebi.val = false) (hparams : cfg.epsParamsInvalid c = false)
    (htft : cfg.tftErr c = none) :
    epsActions cfg otherEbis [c] = [] ∧
      storeMapped [] old [c] = old.filter (·.ebi != c.ebi) ++ [c] := by
  constructor
  · simp at hother
    simp [epsActions, hop, hother, hparams, htft]
  · simp [storeMapped]

end FiveGLean.TS24501.SM.Est
