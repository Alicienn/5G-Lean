/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Integrated access and backhaul: topology adaptation, traffic mapping,
release, addressing, authorization and integration
(TS 38.401 clauses 8.2.3 to 8.2.5, 8.9.8 to 8.9.17, 8.12)

Below, `du` is the source (or first) parent node, `tDu` the target (or second)
parent node, `cu` the IAB-donor-CU and `iabMt` the migrating IAB-MT.
-/

namespace FiveGLean.TS38401

/-! ## Intra-CU topology adaptation in SA (8.2.3.1) -/

/-- Facts about the two paths. -/
structure PathPair where
  sourceNodes : List Nat
  targetNodes : List Nat
  sourceDonorDu : Nat
  targetDonorDu : Nat
  deriving DecidableEq, Repr

/-- The paths may differ in donor-DU and may share nodes: nothing forbids it. A
new TNL address is needed only when the donor-DU changes. -/
@[req "REQ-38401-8.2.3.1-001" "REQ-38401-8.2.3.1-002"]
def needsNewTnlAddress (p : PathPair) : Bool := p.sourceDonorDu != p.targetDonorDu

theorem same_donor_no_new_address (p : PathPair) (h : p.sourceDonorDu = p.targetDonorDu) :
    needsNewTnlAddress p = false := by simp [needsNewTnlAddress, h]

/-- Content of the RRC reconfiguration built at step 5. -/
structure MigrationReconfiguration where
  defaultBhRlcChannel : Nat
  defaultBapRoutingId : Nat
  additionalBhRlcChannels : List Nat := []
  /-- New TNL addresses, as opaque octets. -/
  newTnlAddresses : List (List UInt8) := []
  deriving Repr

/-- Additional channels and replacement addresses are optional; a replacement
address is included only when the donor-DU changes. -/
@[req "REQ-38401-8.2.3.1-003" "REQ-38401-8.2.3.1-004" "REQ-38401-8.2.3.1-005"]
def migrationReconfiguration (p : PathPair) (ch rid : Nat) (more : List Nat)
    (addresses : List (List UInt8)) : MigrationReconfiguration :=
  { defaultBhRlcChannel := ch, defaultBapRoutingId := rid, additionalBhRlcChannels := more,
    newTnlAddresses := if needsNewTnlAddress p then addresses else [] }

/-- Backhaul configuration of the target path may be done earlier, and more
channels may be added. -/
@[req "REQ-38401-8.2.3.1-006" "REQ-38401-8.2.3.1-007"]
def configureTargetPath : Flow :=
  [(f1 .cu .donorDu "UEContextModificationRequest").o,
   (f1 .cu .donorDu "BAPMappingConfiguration").o]

/-- Switching the F1 connections to the new addresses. -/
@[req "REQ-38401-8.2.3.1-008" "REQ-38401-8.2.3.1-009" "REQ-38401-8.2.3.1-010"]
def switchF1 : Flow :=
  [(act .iabMt "switch F1-C to new TNL addresses"),
   (e1 .cucp .cuup "BearerContextModificationRequest").o,
   (f1 .cu .iabNode "UEContextModificationRequest").o]

/-- IPsec migration with MOBIKE, new SCTP associations and the configuration
update of the migrating node. -/
@[req "REQ-38401-8.2.3.1-011" "REQ-38401-8.2.3.1-012" "REQ-38401-8.2.3.1-013"]
def migrateTransport : Flow :=
  [(tnl .iabNode .cu "MOBIKE").o, (tnl .iabNode .cu "new SCTP association").o,
   f1 .iabNode .cu "GNBDUConfigurationUpdate",
   f1 .cu .iabNode "GNBDUConfigurationUpdateAcknowledge"]

def topologyAdaptationSa : Flow :=
  ulRrc .du .cu "MeasurementReport" ++ ctxSetup .cu .tDu ++
  [f1 .cu .du "UEContextModificationRequest", rrc .du .ue "RRCReconfiguration",
   f1 .du .cu "UEContextModificationResponse", radio .ue .tDu "random access"] ++
  ulRrc .tDu .cu "RRCReconfigurationComplete" ++ configureTargetPath ++ switchF1 ++
  migrateTransport ++ ctxRelease .cu .du ++ [act .cu "release source path"]

theorem topologyAdaptation_release_after_switch {t : List Msg}
    (h : accepts topologyAdaptationSa t = true)
    (hr : (f1 .cu .du "UEContextReleaseCommand").msg ∈ t) :
    [(f1 .cu .iabNode "GNBDUConfigurationUpdateAcknowledge").msg,
      (f1 .cu .du "UEContextReleaseCommand").msg].Sublist t :=
  before_of_precedes (f := topologyAdaptationSa) (by decide) h hr

/-- The steps also apply to descendant nodes: new addresses and default UL
mapping may be given to them by RRC, possibly while the migrating node is still
connected to the source parent, in which case delivery is conditional. -/
@[req "REQ-38401-8.2.3.1-014" "REQ-38401-8.2.3.1-015" "REQ-38401-8.2.3.1-016"
  "REQ-38401-8.2.3.1-017"]
def descendantAdaptation (inParallel : Bool) : Flow :=
  [{ (f1 .cu .du "UEContextModificationRequest") with opt := !inParallel },
   rrc .du .ue "RRCReconfiguration", (act .cu "configure BAP on target path").o]

/-! ## In NSA (8.2.3.2, 8.2.3.3) -/

@[req "REQ-38401-8.2.3.2-001" "REQ-38401-8.2.3.2-002" "REQ-38401-8.2.3.2-003"]
def topologyAdaptationNsaQuery : Flow :=
  [rrc .iabMt .mn "ULInformationTransferMRDC", x2 .mn .cu "RRCTransfer"] ++
  optional (ctxMod .cu .du)

@[req "REQ-38401-8.2.3.2-004"]
def topologyAdaptationNsaModification : Flow :=
  [x2 .cu .mn "SgNBModificationRequired", (x2 .mn .cu "SgNBModificationRequest").o,
   (x2 .cu .mn "SgNBModificationRequestAcknowledge").o]

/-- With SRB3 the SA procedure applies, with CG-ConfigInfo in step 3. -/
@[req "REQ-38401-8.2.3.3-001" "REQ-38401-8.2.3.3-002"]
def topologyAdaptationSrb3 : Flow := topologyAdaptationSa

/-! ## Intra-CU topological redundancy (8.2.4) -/

/-- The redundant paths may use different donor-DUs and share nodes. Redundancy
relies on NR-DC, so only SA IAB-nodes support it. -/
@[req "REQ-38401-8.2.4-001" "REQ-38401-8.2.4-002"]
def redundancySupported (standalone : Bool) (_ : PathPair) : Bool := standalone

/-- Addresses anchored at the second donor-DU are needed only when it differs. -/
@[req "REQ-38401-8.2.4-003" "REQ-38401-8.2.4-009"]
def secondPathAddresses (p : PathPair) (addresses : List (List UInt8)) : List (List UInt8) :=
  if needsNewTnlAddress p then addresses else []

/-- Establishment of the second path, with its optional steps. -/
@[req "REQ-38401-8.2.4-004" "REQ-38401-8.2.4-005" "REQ-38401-8.2.4-006" "REQ-38401-8.2.4-007"]
def redundantPathSetup : Flow :=
  ulRrc .du .cu "MeasurementReport" ++ ctxSetup .cu .tDu ++ dlRrc .cu .du "RRCReconfiguration" ++
  ulRrc .du .cu "RRCReconfigurationComplete" ++
  [radio .ue .tDu "random access", act .cu "configure BH on second path",
   (act .cu "configure UL BH information for F1AP").o,
   (tnl .iabNode .cu "new SCTP association").o, (f1 .iabNode .cu "GNBDUConfigurationUpdate").o]

/-- Tunnel migration, also for descendants, and release of the redundant path. -/
@[req "REQ-38401-8.2.4-008" "REQ-38401-8.2.4-010" "REQ-38401-8.2.4-011" "REQ-38401-8.2.4-012"]
def redundantPathUse : Flow :=
  optional (ctxMod .cu .iabNode) ++ [(act .cu "release redundant path").o]

/-! ## Backhaul RLF recovery in SA (8.2.5) -/

@[req "REQ-38401-8.2.5-001" "REQ-38401-8.2.5-002"]
def rlfRecoveryIntraCu : Flow :=
  [act .iabMt "declare backhaul RLF", rrc .iabMt .tDu "RRCReestablishmentRequest",
   f1 .tDu .cu "InitialULRRCMessageTransfer", f1 .cu .tDu "DLRRCMessageTransfer",
   rrc .tDu .iabMt "RRCReestablishment",
   (rrc .tDu .iabMt "RRCReconfiguration").o]

@[req "REQ-38401-8.2.5-003" "REQ-38401-8.2.5-004"]
def rlfRecoveryDescendants (p : PathPair) : Flow :=
  if needsNewTnlAddress p then optional [rrc .iabNode .ue "RRCReconfiguration"] else []

/-! ## BH RLC channel establishment and traffic mapping (8.9.8, 8.9.9) -/

/-- A BH RLC channel may be established when a UE accesses and sets up a DRB.
The parent side is configured with F1 procedures, the child side with RRC; each
pair of steps only when a new channel is needed on that link. -/
@[req "REQ-38401-8.9.8-001"]
def bhChannelSetup (newOnFirst newOnSecond : Bool) : Flow :=
  (if newOnFirst then ctxMod .cu .donorDu ++ dlRrc .cu .donorDu "RRCReconfiguration" ++
      ulRrc .donorDu .cu "RRCReconfigurationComplete" else []) ++
  (if newOnSecond then ctxMod .cu .iabNode ++ dlRrc .cu .iabNode "RRCReconfiguration" ++
      ulRrc .iabNode .cu "RRCReconfigurationComplete" else [])

/-- How a mapping is configured. -/
inductive MappingSignalling where
  | ueContextSetupOrModification | bapMappingConfiguration
  deriving DecidableEq, Repr

@[req "REQ-38401-8.9.9.1-001" "REQ-38401-8.9.9.2-001"]
def mappingSignalling : List MappingSignalling :=
  [.ueContextSetupOrModification, .bapMappingConfiguration]

/-- The headers of a downlink IP packet at the IAB-donor-DU. -/
structure IpHeader where
  destination : List UInt8
  flowLabel : Option (BitVec 20) := none
  dscp : BitVec 6 := 0
  deriving DecidableEq, Repr

/-- IPsec tunnel mode: the security gateway copies the flow label of the inner
header to the outer one. -/
@[req "REQ-38401-8.9.9.1-002" "REQ-38401-8.9.9.1-003"]
def ipsecEncapsulate (inner : IpHeader) (outerDestination : List UInt8) : IpHeader × IpHeader :=
  ({ inner with destination := outerDestination }, inner)

theorem ipsec_copies_flowLabel (h : IpHeader) (d : List UInt8) :
    (ipsecEncapsulate h d).1.flowLabel = h.flowLabel := rfl

/-- The destination a DL mapping entry matches. -/
inductive IpMatch where
  | ipv4 (address : List UInt8)
  | ipv6 (address : List UInt8)
  | ipv6Prefix (prefix64 : List UInt8)
  deriving DecidableEq, Repr

structure DlMapping where
  dst : IpMatch
  routingId : Nat
  channels : List (Nat × Nat)
  deriving DecidableEq, Repr

def IpMatch.matches : IpMatch → List UInt8 → Bool
  | .ipv4 a, d => a == d
  | .ipv6 a, d => a == d
  | .ipv6Prefix p, d => d.length == 16 && d.take 8 == p

/-- DL mapping at the donor-DU: an entry with the full IPv6 address takes
precedence over one with a matching prefix. -/
@[req "REQ-38401-8.9.13-006"]
def lookupDl (table : List DlMapping) (d : List UInt8) : Option DlMapping :=
  (table.find? fun m => m.dst == .ipv6 d).or (table.find? fun m => m.dst.matches d)

theorem lookupDl_full_address_wins {table : List DlMapping} {d : List UInt8} {m : DlMapping}
    (hm : m ∈ table) (h : m.dst = .ipv6 d) :
    ∃ m', lookupDl table d = some m' ∧ m'.dst = .ipv6 d := by
  unfold lookupDl
  cases e : table.find? (fun m => m.dst == .ipv6 d) with
  | none =>
    exact absurd (List.find?_eq_none.1 e m hm) (by simp [h])
  | some m' =>
    exact ⟨m', by simp, by simpa using List.find?_some e⟩

/-! ## IAB-node release, OAM and addresses (8.9.10 to 8.9.13) -/

inductive Departure where
  | orderly | disorderly
  deriving DecidableEq, Repr

/-- Orderly release: the F1 interface goes before the collocated IAB-MT; the
donor first moves or releases the UEs and may stop accepting new ones. -/
@[req "REQ-38401-8.9.10-001" "REQ-38401-8.9.10.1-001" "REQ-38401-8.9.10.1-002"
  "REQ-38401-8.9.10.1-003"]
def orderlyRelease (releaseMt : Bool) : Flow :=
  [act .cu "hand over or release UEs and child nodes",
   (act .cu "update BH RLC channels of intermediate hops").o, f1 .cu .iabNode "F1RemovalRequest",
   f1 .iabNode .cu "F1RemovalResponse"] ++
  (if releaseMt then [radio .iabMt .amf "NAS deregistration"] else [])

theorem orderlyRelease_f1_before_mt {t : List Msg} (h : accepts (orderlyRelease true) t = true)
    (hr : (radio .iabMt .amf "NAS deregistration").msg ∈ t) :
    [(f1 .iabNode .cu "F1RemovalResponse").msg, (radio .iabMt .amf "NAS deregistration").msg].Sublist t :=
  before_of_precedes (f := orderlyRelease true) (by decide) h hr

/-- OAM traffic classes of an IAB-node. -/
inductive OamTraffic where
  | alarm | command | counter | configuration | software
  deriving DecidableEq, Repr

/-- Bearer priority of OAM traffic: alarms and commands high, counters and
software download lower; configuration is delay sensitive. -/
@[req "REQ-38401-8.9.11-001" "REQ-38401-8.9.11-002" "REQ-38401-8.9.11-003"]
def oamPriority : OamTraffic → Nat
  | .alarm | .command => 0
  | .configuration => 1
  | .counter => 2
  | .software => 3

/-- Whether the transport of this OAM traffic has to be real-time. Counter
transport, which is bursty, need not be. -/
def oamNeedsRealTime : OamTraffic → Bool
  | .alarm | .command => true
  | .counter | .configuration | .software => false

@[req "REQ-38401-8.9.11-004"]
theorem counters_not_real_time : oamNeedsRealTime .counter = false := rfl

#guard oamPriority .alarm < oamPriority .counter && oamPriority .software > oamPriority .counter

inductive IpSource where
  | donorCu | donorDu | oam
  deriving DecidableEq, Repr

inductive IpUsage where
  | all | f1U | f1C | nonF1
  deriving DecidableEq, Repr

/-- Addresses come from the donor or from OAM; per usage, one or several
addresses or a /64 prefix; the BAP address mapping must be known to node and
donor before use. -/
@[req "REQ-38401-8.9.13-001" "REQ-38401-8.9.13-002" "REQ-38401-8.9.13-004"
  "REQ-38401-8.9.13-005"]
structure IabIpAllocation where
  source : IpSource
  usage : IpUsage
  addresses : List IpMatch
  anchorBapAddress : Option Nat
  deriving DecidableEq, Repr

def IabIpAllocation.usable (a : IabIpAllocation) : Bool := a.anchorBapAddress.isSome

/-- Inter-CU: the F1-terminating donor may get addresses from the other
donor's topology. -/
@[req "REQ-38401-8.9.13-003"]
def interCuAddressRequest : Flow :=
  optional [xn .cu .tCu "IABTransportMigrationManagementRequest",
    xn .tCu .cu "IABTransportMigrationManagementResponse"]

/-- In NSA IAB the LTE and NR legs of F1-C use separate address pairs. -/
@[req "REQ-38401-8.9.13-007"]
def nsaF1cPairsValid (lte nr : List UInt8 × List UInt8) : Bool := lte != nr

/-! ## Mobile IAB and authorization (8.9.14 to 8.9.17) -/

structure IabResources where
  ues : List Nat
  f1Up : Bool
  backhaul : Bool
  bapAddress : Option Nat
  deriving DecidableEq, Repr

/-- The steps taken, in this order, when an IAB-node becomes not authorized. -/
inductive DeauthStep where
  | handOverUes | releaseF1 | releaseBackhaul | indicateDeregistration
  deriving DecidableEq, Repr

def deauthorize (mayIndicate : Bool) : List DeauthStep :=
  [.handOverUes, .releaseF1, .releaseBackhaul] ++
  (if mayIndicate then [.indicateDeregistration] else [])

/-- A first "not authorized" status means no backhaul resources, BAP address or
TNL address are ever allocated. -/
def initialResources (authorized : Bool) (bap : Nat) : IabResources :=
  { ues := [], f1Up := false, backhaul := authorized,
    bapAddress := if authorized then some bap else none }

theorem initialResources_unauthorized (b : Nat) :
    (initialResources false b).backhaul = false ∧ (initialResources false b).bapAddress = none :=
  ⟨rfl, rfl⟩

/-- Passing the status to the F1-terminating donor, once the migration
management procedure exists, and asking it to deregister the IAB-MT. -/
@[req "REQ-38401-8.9.14-001" "REQ-38401-8.9.14-002"]
def mobileIabDeauthorization : Flow :=
  [(xn .cu .tCu "IABTransportMigrationModificationRequest").o,
   (xn .tCu .cu "IABTransportMigrationModificationResponse").o,
   act .tCu "hand over UEs", f1 .tCu .iabNode "F1RemovalRequest",
   f1 .iabNode .tCu "F1RemovalResponse",
   xn .tCu .cu "IABTransportMigrationManagementRequest",
   act .cu "release offloaded traffic and backhaul resources",
   (ng .cu .amf "UEContextReleaseRequest").o]

/-- A changed NR cell identity is reported to the OAM of the mobile IAB-DU. -/
@[req "REQ-38401-8.9.15-001"]
def reconfigureNci (cellLocalId : Nat) (collides : Nat → Bool) (pool : List Nat) :
    Nat × List Nat :=
  if collides cellLocalId then
    match pool.find? (!collides ·) with
    | some c => (c, [c])
    | none => (cellLocalId, [])
  else (cellLocalId, [])

/-- A change is always reported. -/
theorem reconfigureNci_reports (c : Nat) (f : Nat → Bool) (p : List Nat)
    (h : (reconfigureNci c f p).1 ≠ c) : (reconfigureNci c f p).1 ∈ (reconfigureNci c f p).2 := by
  unfold reconfigureNci at h ⊢
  split at h <;> split <;> (try split at h) <;> simp_all

/-- TAC and RANAC of a mobile IAB-DU cell are independent of those of the
serving cell of its IAB-MT. -/
@[req "REQ-38401-8.9.16-001"]
structure MobileIabAreaCodes where
  duTac : Nat
  mtServingTac : Nat

/-- NSA: the donor may tell the eNB that the release is complete, and the eNB
may tell the EPC to deregister the IAB-MT. -/
@[req "REQ-38401-8.9.17.1-001" "REQ-38401-8.9.17.1-002"]
def nsaDeauthorizationReport : Flow :=
  optional [x2 .cu .mn "SgNBReleaseRequired", act .mn "indicate IAB-MT deregistration to the CN"]

@[req "REQ-38401-8.9.17.2.1-001"]
def saDeauthorizationReport : Flow := optional [act .cu "indicate IAB-MT deregistration to the CN"]

/-- Dual-connected to a gNB as MN and a donor as SN. -/
@[req "REQ-38401-8.9.17.2.2-001" "REQ-38401-8.9.17.2.2-002"]
def dcDeauthorizationReport : Flow :=
  optional [xn .sn .mn "SNodeModificationRequired", act .mn "indicate IAB-MT deregistration to the CN"]

/-- Served by two donors. -/
@[req "REQ-38401-8.9.17.3-001"]
def twoDonorDeauthorization : Flow :=
  [(xn .cu .tCu "IABTransportMigrationModificationRequest").o,
   xn .tCu .cu "IABTransportMigrationManagementRequest",
   act .cu "release offloaded traffic and backhaul resources",
   (act .cu "indicate IAB-MT deregistration to the CN").o]

/-! ## IAB-node integration (8.12) -/

inductive IntegrationPhase where
  | mtSetup | sgnbAddition | bhRlcChannel | routingUpdate | duSetup
  deriving DecidableEq, Repr

def saIntegration : List IntegrationPhase := [.mtSetup, .bhRlcChannel, .routingUpdate, .duSetup]
def nsaIntegration : List IntegrationPhase :=
  [.mtSetup, .sgnbAddition, .bhRlcChannel, .routingUpdate, .duSetup]

/-- Optional actions of the bootstrapping and routing phases; address allocation
may happen at any time after the RRC connection exists. -/
@[req "REQ-38401-8.12.1-001" "REQ-38401-8.12.1-002" "REQ-38401-8.12.1-003"]
def integrationBackhaul : Flow :=
  optional (ctxMod .cu .donorDu) ++ optional [f1 .cu .donorDu "BAPMappingConfiguration"]

@[req "REQ-38401-8.12.1-004" "REQ-38401-8.12.1-005" "REQ-38401-8.12.1-006"
  "REQ-38401-8.12.1-007"]
def integrationAddressAllocation : Flow :=
  optional [rrc .iabMt .cu "IAB IP address request",
    f1 .cu .donorDu "IABTNLAddressRequest", f1 .donorDu .cu "IABTNLAddressResponse",
    rrc .cu .iabMt "IAB IP address configuration"]

/-- In NSA the BH channel may be set up during SgNB addition, F1-C IP traffic
may go through the MeNB, and the choice of leg may be configured or changed
after the DU part is set up. -/
@[req "REQ-38401-8.12.2-001" "REQ-38401-8.12.2-002" "REQ-38401-8.12.2-003"]
def nsaIntegrationViaMenb (viaMenb : Bool) : Flow :=
  if viaMenb then [(x2 .mn .cu "F1CTrafficTransfer").o] else []

inductive F1cLeg where
  | lte | nr
  deriving DecidableEq, Repr

/-- Legs used for F1-C. Without a configuration before the DU part setup the NR
leg is the default. -/
@[req "REQ-38401-8.12.2-004" "REQ-38401-8.12.2-005"]
def f1cLegs (configured : Option (List F1cLeg)) : List F1cLeg := configured.getD [.nr]

#guard f1cLegs none == [.nr]

end FiveGLean.TS38401
