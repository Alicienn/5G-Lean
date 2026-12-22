/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SbaAuthz

/-!
# TS 33.501 clause 5: security requirements and features

Clause 5 lists what each entity has to support. Each entity is modelled as a
record of the features it offers, with a conformance check: an implementation
description can be evaluated against the clause, and the requirement behind each
missing feature found through the check that fails.

The behaviour behind these features is modelled in the other modules of this
directory.
-/

namespace FiveGLean.TS33501

/-- System wide security features (clauses 5.1 and 5.11). -/
structure SystemSecurity where
  biddingDownPrevented : Bool
  lists : Bool
  supiAuthenticated : Bool
  networkAuthenticated : Bool
  ueAuthorized : Bool
  servingNetworkAuthorized : Bool
  accessNetworkAuthorized : Bool
  emergencySupported : Bool
  emergencyForbiddenRespected : Bool
  keys128 : Bool
  transports256 : Bool
  keysBoundToAlgorithm : Bool
  agreedAlgorithms : Bool
  networkSelects : Bool
  capabilitiesComplete : Bool
  selectionProtected : Bool
  capabilitiesProtected : Bool
  asNasMayDiffer : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.1.1-001" "REQ-33501-5.1.2-001" "REQ-33501-5.1.2-002" "REQ-33501-5.1.2-003"]
def SystemSecurity.check1 (x : SystemSecurity) : Bool :=
  x.biddingDownPrevented && x.lists && x.supiAuthenticated && x.networkAuthenticated

@[req "REQ-33501-5.1.2-004" "REQ-33501-5.1.2-005" "REQ-33501-5.1.2-006" "REQ-33501-5.1.2-007"]
def SystemSecurity.check2 (x : SystemSecurity) : Bool :=
  x.ueAuthorized && x.servingNetworkAuthorized && x.accessNetworkAuthorized && x.emergencySupported

@[req "REQ-33501-5.1.2-008" "REQ-33501-5.1.3-001" "REQ-33501-5.1.3-002" "REQ-33501-5.1.3-003"]
def SystemSecurity.check3 (x : SystemSecurity) : Bool :=
  x.emergencyForbiddenRespected && x.keys128 && x.transports256 && x.keysBoundToAlgorithm

@[req "REQ-33501-5.11.2-001" "REQ-33501-5.11.2-002" "REQ-33501-5.11.2-003" "REQ-33501-5.11.2-004"]
def SystemSecurity.check4 (x : SystemSecurity) : Bool :=
  x.agreedAlgorithms && x.networkSelects && x.capabilitiesComplete && x.selectionProtected

@[req "REQ-33501-5.11.2-005" "REQ-33501-5.11.2-006"]
def SystemSecurity.check5 (x : SystemSecurity) : Bool :=
  x.capabilitiesProtected && x.asNasMayDiffer

def SystemSecurity.conforms (x : SystemSecurity) : Bool :=
  SystemSecurity.check1 x &&
  SystemSecurity.check2 x &&
  SystemSecurity.check3 x &&
  SystemSecurity.check4 x &&
  SystemSecurity.check5 x

/-- Features of the UE (clause 5.2). -/
structure UeSecurity where
  ngEnbIntegrity : Bool
  peiStored : Bool
  cipherUp : Bool
  cipherOnIndication : Bool
  cipherRrcNas : Bool
  mandatoryCiphers : Bool
  optionalCiphers : Bool
  eutraCiphers : Bool
  cipherWhenAllowed : Bool
  integrityUp : Bool
  fullRateIntegrity : Bool
  integrityOnIndication : Bool
  integrityRrcNas : Bool
  mandatoryIntegrity : Bool
  optionalIntegrity : Bool
  eutraIntegrity : Bool
  nasProtected : Bool
  rrcNotNull : Bool
  nia0Implemented : Bool
  credentialsTamperResistant : Bool
  longTermKeyNeverClear : Bool
  authInsideHardware : Bool
  hardwareEvaluable : Bool
  guti : Bool
  supiNotClear : Bool
  hnKeyInUsim : Bool
  schemeInUsim : Bool
  keyIdInUsim : Bool
  suciIndicationInUsim : Bool
  nullScheme : Bool
  calculationChoice : Bool
  homeProvisions : Bool
  homeControlsPrivacy : Bool
  peiAfterSecurity : Bool
  routingIndicatorStored : Bool
  defaultRoutingIndicator : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.2.1-001" "REQ-33501-5.2.1-002" "REQ-33501-5.2.1-003" "REQ-33501-5.2.2-001"]
def UeSecurity.check1 (x : UeSecurity) : Bool :=
  x.ngEnbIntegrity && x.peiStored && x.cipherUp

@[req "REQ-33501-5.2.2-002" "REQ-33501-5.2.2-003" "REQ-33501-5.2.2-004" "REQ-33501-5.2.2-005"]
def UeSecurity.check2 (x : UeSecurity) : Bool :=
  x.cipherOnIndication && x.cipherRrcNas && x.mandatoryCiphers && x.optionalCiphers

@[req "REQ-33501-5.2.2-006" "REQ-33501-5.2.2-007" "REQ-33501-5.2.3-001" "REQ-33501-5.2.3-002"]
def UeSecurity.check3 (x : UeSecurity) : Bool :=
  x.eutraCiphers && x.cipherWhenAllowed && x.integrityUp && x.fullRateIntegrity

@[req "REQ-33501-5.2.3-003" "REQ-33501-5.2.3-004" "REQ-33501-5.2.3-005" "REQ-33501-5.2.3-006"]
def UeSecurity.check4 (x : UeSecurity) : Bool :=
  x.integrityOnIndication && x.integrityRrcNas && x.mandatoryIntegrity && x.optionalIntegrity

@[req "REQ-33501-5.2.3-007" "REQ-33501-5.2.3-008" "REQ-33501-5.2.3-009" "REQ-33501-5.2.3-010"]
def UeSecurity.check5 (x : UeSecurity) : Bool :=
  x.eutraIntegrity && x.nasProtected && x.rrcNotNull && x.nia0Implemented

@[req "REQ-33501-5.2.4-001" "REQ-33501-5.2.4-002" "REQ-33501-5.2.4-003" "REQ-33501-5.2.4-004"]
def UeSecurity.check6 (x : UeSecurity) : Bool :=
  x.credentialsTamperResistant && x.longTermKeyNeverClear && x.authInsideHardware

@[req "REQ-33501-5.2.4-005" "REQ-33501-5.2.5-001" "REQ-33501-5.2.5-002" "REQ-33501-5.2.5-003"]
def UeSecurity.check7 (x : UeSecurity) : Bool :=
  x.hardwareEvaluable && x.guti && x.supiNotClear && x.hnKeyInUsim

@[req "REQ-33501-5.2.5-004" "REQ-33501-5.2.5-005" "REQ-33501-5.2.5-006"]
def UeSecurity.check8 (x : UeSecurity) : Bool :=
  x.schemeInUsim && x.keyIdInUsim && x.suciIndicationInUsim

@[req "REQ-33501-5.2.5-007" "REQ-33501-5.2.5-008" "REQ-33501-5.2.5-009" "REQ-33501-5.2.5-010"]
def UeSecurity.check9 (x : UeSecurity) : Bool :=
  x.nullScheme && x.calculationChoice && x.homeProvisions

@[req "REQ-33501-5.2.5-011" "REQ-33501-5.2.5-012" "REQ-33501-5.2.5-013" "REQ-33501-5.2.5-014"]
def UeSecurity.check10 (x : UeSecurity) : Bool :=
  x.homeControlsPrivacy && x.peiAfterSecurity && x.routingIndicatorStored && x.defaultRoutingIndicator

def UeSecurity.conforms (x : UeSecurity) : Bool :=
  UeSecurity.check1 x &&
  UeSecurity.check2 x &&
  UeSecurity.check3 x &&
  UeSecurity.check4 x &&
  UeSecurity.check5 x &&
  UeSecurity.check6 x &&
  UeSecurity.check7 x &&
  UeSecurity.check8 x &&
  UeSecurity.check9 x &&
  UeSecurity.check10 x

/-- Features and protections of the gNB (clause 5.3) and ng-eNB (clause 5.4). -/
structure GnbSecurity where
  stricterTypesAllowed : Bool
  cipherUp : Bool
  cipherByPolicy : Bool
  cipherRrc : Bool
  mandatoryCiphers : Bool
  optionalCiphers : Bool
  cipherWhenAllowed : Bool
  integrityUp : Bool
  integrityByPolicy : Bool
  integrityRrc : Bool
  mandatoryIntegrity : Bool
  optionalIntegrity : Bool
  upNotNull : Bool
  rrcNotNull : Bool
  nia0Disabled : Bool
  oamAuthorized : Bool
  certificateEnrolment : Bool
  oamProtected : Bool
  coreAssociations : Bool
  softwareChangeAuthorized : Bool
  secureBoot : Bool
  softwareTransferProtected : Bool
  updateVerified : Bool
  keysPhysicallyProtected : Bool
  keysStayInside : Bool
  userDataProtected : Bool
  controlDataProtected : Bool
  secureStorage : Bool
  sensitiveFunctions : Bool
  bootInside : Bool
  environmentIntegrity : Bool
  authorizedAccessOnly : Bool
  f1cProtected : Bool
  f1ManagementProtected : Bool
  f1uProtected : Bool
  f1Independent : Bool
  e1Protected : Bool
  ngEnbIntegrity : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.3.1-001" "REQ-33501-5.3.2-001" "REQ-33501-5.3.2-002" "REQ-33501-5.3.2-003"]
def GnbSecurity.check1 (x : GnbSecurity) : Bool :=
  x.stricterTypesAllowed && x.cipherUp && x.cipherByPolicy && x.cipherRrc

@[req "REQ-33501-5.3.2-004" "REQ-33501-5.3.2-005" "REQ-33501-5.3.2-006" "REQ-33501-5.3.2-007"]
def GnbSecurity.check2 (x : GnbSecurity) : Bool :=
  x.mandatoryCiphers && x.optionalCiphers

@[req "REQ-33501-5.3.2-008" "REQ-33501-5.3.3-001" "REQ-33501-5.3.3-002" "REQ-33501-5.3.3-003"]
def GnbSecurity.check3 (x : GnbSecurity) : Bool :=
  x.cipherWhenAllowed && x.integrityUp && x.integrityByPolicy && x.integrityRrc

@[req "REQ-33501-5.3.3-004" "REQ-33501-5.3.3-005" "REQ-33501-5.3.3-006" "REQ-33501-5.3.3-007"]
def GnbSecurity.check4 (x : GnbSecurity) : Bool :=
  x.mandatoryIntegrity && x.optionalIntegrity

@[req "REQ-33501-5.3.3-008" "REQ-33501-5.3.3-009" "REQ-33501-5.3.3-010" "REQ-33501-5.3.4-001"]
def GnbSecurity.check5 (x : GnbSecurity) : Bool :=
  x.upNotNull && x.rrcNotNull && x.nia0Disabled && x.oamAuthorized

@[req "REQ-33501-5.3.4-002" "REQ-33501-5.3.4-003"]
def GnbSecurity.check6 (x : GnbSecurity) : Bool :=
  x.certificateEnrolment && x.oamProtected

@[req "REQ-33501-5.3.4-004" "REQ-33501-5.3.4-005" "REQ-33501-5.3.4-006"]
def GnbSecurity.check7 (x : GnbSecurity) : Bool :=
  x.coreAssociations

@[req "REQ-33501-5.3.4-007" "REQ-33501-5.3.4-008" "REQ-33501-5.3.4-009"]
def GnbSecurity.check8 (x : GnbSecurity) : Bool :=
  x.softwareChangeAuthorized && x.secureBoot

@[req "REQ-33501-5.3.4-010" "REQ-33501-5.3.4-011" "REQ-33501-5.3.4-012"]
def GnbSecurity.check9 (x : GnbSecurity) : Bool :=
  x.softwareTransferProtected && x.updateVerified

@[req "REQ-33501-5.3.5-001" "REQ-33501-5.3.5-002" "REQ-33501-5.3.5-003"]
def GnbSecurity.check10 (x : GnbSecurity) : Bool :=
  x.keysPhysicallyProtected && x.keysStayInside

@[req "REQ-33501-5.3.6-001" "REQ-33501-5.3.6-002" "REQ-33501-5.3.7-001" "REQ-33501-5.3.7-002"]
def GnbSecurity.check11 (x : GnbSecurity) : Bool :=
  x.userDataProtected && x.controlDataProtected

@[req "REQ-33501-5.3.8-001" "REQ-33501-5.3.8-002" "REQ-33501-5.3.8-003" "REQ-33501-5.3.8-004"]
def GnbSecurity.check12 (x : GnbSecurity) : Bool :=
  x.secureStorage && x.sensitiveFunctions && x.bootInside && x.environmentIntegrity

@[req "REQ-33501-5.3.8-005" "REQ-33501-5.3.9-001" "REQ-33501-5.3.9-002" "REQ-33501-5.3.9-003"]
def GnbSecurity.check13 (x : GnbSecurity) : Bool :=
  x.authorizedAccessOnly && x.f1cProtected && x.f1ManagementProtected && x.f1uProtected

@[req "REQ-33501-5.3.9-004" "REQ-33501-5.3.10-001" "REQ-33501-5.4-001"]
def GnbSecurity.check14 (x : GnbSecurity) : Bool :=
  x.f1Independent && x.e1Protected && x.ngEnbIntegrity

def GnbSecurity.conforms (x : GnbSecurity) : Bool :=
  GnbSecurity.check1 x &&
  GnbSecurity.check2 x &&
  GnbSecurity.check3 x &&
  GnbSecurity.check4 x &&
  GnbSecurity.check5 x &&
  GnbSecurity.check6 x &&
  GnbSecurity.check7 x &&
  GnbSecurity.check8 x &&
  GnbSecurity.check9 x &&
  GnbSecurity.check10 x &&
  GnbSecurity.check11 x &&
  GnbSecurity.check12 x &&
  GnbSecurity.check13 x &&
  GnbSecurity.check14 x

/-- Features of the AMF, SEAF, UDM, AUSF and UDR (clauses 5.5, 5.6 and 5.8). -/
structure CoreSecurity where
  nasCiphering : Bool
  mandatoryCiphers : Bool
  optionalCiphers : Bool
  cipherWhenAllowed : Bool
  nasIntegrity : Bool
  mandatoryIntegrity : Bool
  optionalIntegrity : Bool
  nia0Disabled : Bool
  nasProtected : Bool
  authWithSuci : Bool
  assignsGuti : Bool
  reallocatesGuti : Bool
  confirmsSupi : Bool
  deniesOnFailure : Bool
  seafRequirements : Bool
  seafSuci : Bool
  longTermKeysInside : Bool
  sidf : Bool
  sidfInUdm : Bool
  resolvesByScheme : Bool
  privateKeyProtected : Bool
  holdsKeyIds : Bool
  privacyInSecureEnvironment : Bool
  bothAccesses : Bool
  supiAfterConfirmation : Bool
  informsUdm : Bool
  udrProtected : Bool
  onlyUdmUpdates : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.5.1-001" "REQ-33501-5.5.1-002" "REQ-33501-5.5.1-003"]
def CoreSecurity.check1 (x : CoreSecurity) : Bool :=
  x.nasCiphering && x.mandatoryCiphers

@[req "REQ-33501-5.5.1-004" "REQ-33501-5.5.1-005" "REQ-33501-5.5.1-006" "REQ-33501-5.5.2-001"]
def CoreSecurity.check2 (x : CoreSecurity) : Bool :=
  x.optionalCiphers && x.cipherWhenAllowed && x.nasIntegrity

@[req "REQ-33501-5.5.2-002" "REQ-33501-5.5.2-003" "REQ-33501-5.5.2-004" "REQ-33501-5.5.2-005"]
def CoreSecurity.check3 (x : CoreSecurity) : Bool :=
  x.mandatoryIntegrity && x.optionalIntegrity

@[req "REQ-33501-5.5.2-006" "REQ-33501-5.5.2-007" "REQ-33501-5.5.3-001" "REQ-33501-5.5.3-002"]
def CoreSecurity.check4 (x : CoreSecurity) : Bool :=
  x.nia0Disabled && x.nasProtected && x.authWithSuci && x.assignsGuti

@[req "REQ-33501-5.5.3-003" "REQ-33501-5.5.3-004" "REQ-33501-5.5.3-005" "REQ-33501-5.6-001"]
def CoreSecurity.check5 (x : CoreSecurity) : Bool :=
  x.reallocatesGuti && x.confirmsSupi && x.deniesOnFailure && x.seafRequirements

@[req "REQ-33501-5.6-002" "REQ-33501-5.8.1-001" "REQ-33501-5.8.2-001" "REQ-33501-5.8.2-002"]
def CoreSecurity.check6 (x : CoreSecurity) : Bool :=
  x.seafSuci && x.longTermKeysInside && x.sidf && x.sidfInUdm

@[req "REQ-33501-5.8.2-003" "REQ-33501-5.8.2-004" "REQ-33501-5.8.2-005" "REQ-33501-5.8.2-006"]
def CoreSecurity.check7 (x : CoreSecurity) : Bool :=
  x.resolvesByScheme && x.privateKeyProtected && x.holdsKeyIds && x.privacyInSecureEnvironment

@[req "REQ-33501-5.8.2-007" "REQ-33501-5.8.2-008" "REQ-33501-5.8.2-009" "REQ-33501-5.8.2-010"]
def CoreSecurity.check8 (x : CoreSecurity) : Bool :=
  x.bothAccesses && x.supiAfterConfirmation && x.informsUdm && x.udrProtected

@[req "REQ-33501-5.8.2-011"]
def CoreSecurity.check9 (x : CoreSecurity) : Bool :=
  x.onlyUdmUpdates

def CoreSecurity.conforms (x : CoreSecurity) : Bool :=
  CoreSecurity.check1 x &&
  CoreSecurity.check2 x &&
  CoreSecurity.check3 x &&
  CoreSecurity.check4 x &&
  CoreSecurity.check5 x &&
  CoreSecurity.check6 x &&
  CoreSecurity.check7 x &&
  CoreSecurity.check8 x &&
  CoreSecurity.check9 x

/-- Trust boundaries, service based interfaces, NRF, NEF and SCP (clauses 5.9.1 and 5.9.2). -/
structure SbaSecurity where
  boundaryProtected : Bool
  discoveryProtected : Bool
  discoveryAuthorized : Bool
  topologyHidden : Bool
  directMutualAuth : Bool
  validatesInput : Bool
  rejectsInvalid : Bool
  nrfAuthorizationServer : Bool
  nrfRequirements : Bool
  nrfMutualAuth : Bool
  nrfAssistsAuth : Bool
  nefRequirements : Bool
  nefAfProtected : Bool
  nefAfMutualAuth : Bool
  internalInfoStaysInside : Bool
  supiStaysInside : Bool
  afAuthorized : Bool
  scpRequirements : Bool
  scpMutualAuth : Bool
  scpProtected : Bool
  colocationSuffices : Bool
  scpInternalProtected : Bool
  originatingIdHandled : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.9.1-001" "REQ-33501-5.9.2.1-001" "REQ-33501-5.9.2.1-002" "REQ-33501-5.9.2.1-003"]
def SbaSecurity.check1 (x : SbaSecurity) : Bool :=
  x.boundaryProtected && x.discoveryProtected && x.discoveryAuthorized && x.topologyHidden

@[req "REQ-33501-5.9.2.1-004" "REQ-33501-5.9.2.1-005" "REQ-33501-5.9.2.1-006" "REQ-33501-5.9.2.2-001"]
def SbaSecurity.check2 (x : SbaSecurity) : Bool :=
  x.directMutualAuth && x.validatesInput && x.rejectsInvalid && x.nrfAuthorizationServer

@[req "REQ-33501-5.9.2.2-002" "REQ-33501-5.9.2.2-003" "REQ-33501-5.9.2.2-004" "REQ-33501-5.9.2.3-001"]
def SbaSecurity.check3 (x : SbaSecurity) : Bool :=
  x.nrfRequirements && x.nrfMutualAuth && x.nrfAssistsAuth && x.nefRequirements

@[req "REQ-33501-5.9.2.3-002" "REQ-33501-5.9.2.3-003" "REQ-33501-5.9.2.3-004" "REQ-33501-5.9.2.3-005"]
def SbaSecurity.check4 (x : SbaSecurity) : Bool :=
  x.nefAfProtected && x.nefAfMutualAuth && x.internalInfoStaysInside && x.supiStaysInside

@[req "REQ-33501-5.9.2.3-006" "REQ-33501-5.9.2.4-001" "REQ-33501-5.9.2.4-002" "REQ-33501-5.9.2.4-003"]
def SbaSecurity.check5 (x : SbaSecurity) : Bool :=
  x.afAuthorized && x.scpRequirements && x.scpMutualAuth && x.scpProtected

@[req "REQ-33501-5.9.2.4-004" "REQ-33501-5.9.2.4-005" "REQ-33501-5.9.2.4-006"]
def SbaSecurity.check6 (x : SbaSecurity) : Bool :=
  x.colocationSuffices && x.scpInternalProtected && x.originatingIdHandled

def SbaSecurity.conforms (x : SbaSecurity) : Bool :=
  SbaSecurity.check1 x &&
  SbaSecurity.check2 x &&
  SbaSecurity.check3 x &&
  SbaSecurity.check4 x &&
  SbaSecurity.check5 x &&
  SbaSecurity.check6 x

/-- Interconnect security and the SEPP (clauses 5.9.3.1 to 5.9.3.2). -/
structure SeppSecurity where
  requirements : Bool
  riModifications : Bool
  endToEndElements : Bool
  seppAtEdge : Bool
  sourceAuthenticity : Bool
  seppSuffices : Bool
  minimalImpact : Bool
  standardProtocols : Bool
  roamingInterfaces : Bool
  performance : Bool
  replayPrevention : Bool
  negotiation : Bool
  keyOperations : Bool
  roamingHubFeature : Bool
  olderReleasePrins : Bool
  nonTransparentProxy : Bool
  protectsControlPlane : Bool
  mutualAuth : Bool
  suiteNegotiation : Bool
  keyManagement : Bool
  topologyHiding : Bool
  reverseProxy : Bool
  verifiesSenderPlmn : Bool
  upToTwoRis : Bool
  riChangesIdentifiable : Bool
  separatesCertificates : Bool
  multipleAnchors : Bool
  discardsMalformed : Bool
  rejectsEncBlockIndex : Bool
  rejectsRelocatedIndex : Bool
  rateLimits : Bool
  antiSpoofing : Bool
  multiplePlmnIds : Bool
  sharedConnection : Bool
  separateConnections : Bool
  identifiableErrors : Bool
  errorsToHub : Bool
  hubErrors : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.9.3.1-001" "REQ-33501-5.9.3.1-002" "REQ-33501-5.9.3.1-003" "REQ-33501-5.9.3.1-004"]
def SeppSecurity.check1 (x : SeppSecurity) : Bool :=
  x.requirements && x.riModifications && x.endToEndElements && x.seppAtEdge

@[req "REQ-33501-5.9.3.1-005" "REQ-33501-5.9.3.1-006" "REQ-33501-5.9.3.1-007" "REQ-33501-5.9.3.1-008"]
def SeppSecurity.check2 (x : SeppSecurity) : Bool :=
  x.sourceAuthenticity && x.seppSuffices && x.minimalImpact && x.standardProtocols

@[req "REQ-33501-5.9.3.1-009" "REQ-33501-5.9.3.1-010" "REQ-33501-5.9.3.1-011" "REQ-33501-5.9.3.1-012"]
def SeppSecurity.check3 (x : SeppSecurity) : Bool :=
  x.roamingInterfaces && x.performance && x.replayPrevention && x.negotiation

@[req "REQ-33501-5.9.3.1-013" "REQ-33501-5.9.3.2-001" "REQ-33501-5.9.3.2-002" "REQ-33501-5.9.3.2-003"]
def SeppSecurity.check4 (x : SeppSecurity) : Bool :=
  x.keyOperations && x.roamingHubFeature && x.olderReleasePrins && x.nonTransparentProxy

@[req "REQ-33501-5.9.3.2-004" "REQ-33501-5.9.3.2-005" "REQ-33501-5.9.3.2-006" "REQ-33501-5.9.3.2-007"]
def SeppSecurity.check5 (x : SeppSecurity) : Bool :=
  x.protectsControlPlane && x.mutualAuth && x.suiteNegotiation && x.keyManagement

@[req "REQ-33501-5.9.3.2-008" "REQ-33501-5.9.3.2-009" "REQ-33501-5.9.3.2-010" "REQ-33501-5.9.3.2-011"]
def SeppSecurity.check6 (x : SeppSecurity) : Bool :=
  x.topologyHiding && x.reverseProxy && x.verifiesSenderPlmn && x.upToTwoRis

@[req "REQ-33501-5.9.3.2-012" "REQ-33501-5.9.3.2-013" "REQ-33501-5.9.3.2-014" "REQ-33501-5.9.3.2-015"]
def SeppSecurity.check7 (x : SeppSecurity) : Bool :=
  x.riChangesIdentifiable && x.separatesCertificates && x.multipleAnchors && x.discardsMalformed

@[req "REQ-33501-5.9.3.2-016" "REQ-33501-5.9.3.2-017" "REQ-33501-5.9.3.2-018" "REQ-33501-5.9.3.2-019"]
def SeppSecurity.check8 (x : SeppSecurity) : Bool :=
  x.rejectsEncBlockIndex && x.rejectsRelocatedIndex && x.rateLimits && x.antiSpoofing

@[req "REQ-33501-5.9.3.2-020" "REQ-33501-5.9.3.2-021" "REQ-33501-5.9.3.2-022" "REQ-33501-5.9.3.2-023"]
def SeppSecurity.check9 (x : SeppSecurity) : Bool :=
  x.multiplePlmnIds && x.sharedConnection && x.separateConnections && x.identifiableErrors

@[req "REQ-33501-5.9.3.2-024" "REQ-33501-5.9.3.2-025"]
def SeppSecurity.check10 (x : SeppSecurity) : Bool :=
  x.errorsToHub && x.hubErrors

def SeppSecurity.conforms (x : SeppSecurity) : Bool :=
  SeppSecurity.check1 x &&
  SeppSecurity.check2 x &&
  SeppSecurity.check3 x &&
  SeppSecurity.check4 x &&
  SeppSecurity.check5 x &&
  SeppSecurity.check6 x &&
  SeppSecurity.check7 x &&
  SeppSecurity.check8 x &&
  SeppSecurity.check9 x &&
  SeppSecurity.check10 x

/-- Signalling traffic monitoring (clause 5.9.4) and the last entities of clause 5. -/
structure MonitoringSecurity where
  configMutualAuth : Bool
  consumerAuthorized : Bool
  configProtected : Bool
  streamMutualAuth : Bool
  streamProtected : Bool
  keysStayInNf : Bool
  transportedKeysHandled : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.9.4.1-001" "REQ-33501-5.9.4.1-002" "REQ-33501-5.9.4.1-003" "REQ-33501-5.9.4.2-001"]
def MonitoringSecurity.check1 (x : MonitoringSecurity) : Bool :=
  x.configMutualAuth && x.consumerAuthorized && x.configProtected && x.streamMutualAuth

@[req "REQ-33501-5.9.4.2-002" "REQ-33501-5.9.4.2-003" "REQ-33501-5.9.4.2-004"]
def MonitoringSecurity.check2 (x : MonitoringSecurity) : Bool :=
  x.streamProtected && x.keysStayInNf && x.transportedKeysHandled

def MonitoringSecurity.conforms (x : MonitoringSecurity) : Bool :=
  MonitoringSecurity.check1 x &&
  MonitoringSecurity.check2 x

/-- Protection of attributes on N32-f, IPUPS and NF identifiers (clauses 5.9.3.3 to 5.9.3.5). -/
structure AttributeProtection where
  allIntegrity : Bool
  policyConfidentiality : Bool
  alwaysConfidentialList : Bool
  authVectors : Bool
  cryptoMaterial : Bool
  locationData : Bool
  smsContent : Bool
  authTokens : Bool
  recommendedList : Bool
  supi : Bool
  ipupsActiveTeidOnly : Bool
  ipupsDiscardsMalformed : Bool
  nfSendsNetworkId : Bool
  nfSendsActingId : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.9.3.3-001" "REQ-33501-5.9.3.3-002" "REQ-33501-5.9.3.3-003" "REQ-33501-5.9.3.3-004"]
def AttributeProtection.check1 (x : AttributeProtection) : Bool :=
  x.allIntegrity && x.policyConfidentiality && x.alwaysConfidentialList && x.authVectors

@[req "REQ-33501-5.9.3.3-005" "REQ-33501-5.9.3.3-006" "REQ-33501-5.9.3.3-007" "REQ-33501-5.9.3.3-008"]
def AttributeProtection.check2 (x : AttributeProtection) : Bool :=
  x.cryptoMaterial && x.locationData && x.smsContent && x.authTokens

@[req "REQ-33501-5.9.3.3-009" "REQ-33501-5.9.3.3-010" "REQ-33501-5.9.3.4-001" "REQ-33501-5.9.3.4-002"]
def AttributeProtection.check3 (x : AttributeProtection) : Bool :=
  x.recommendedList && x.supi && x.ipupsActiveTeidOnly && x.ipupsDiscardsMalformed

@[req "REQ-33501-5.9.3.5-001" "REQ-33501-5.9.3.5-002"]
def AttributeProtection.check4 (x : AttributeProtection) : Bool :=
  x.nfSendsNetworkId && x.nfSendsActingId

def AttributeProtection.conforms (x : AttributeProtection) : Bool :=
  AttributeProtection.check1 x &&
  AttributeProtection.check2 x &&
  AttributeProtection.check3 x &&
  AttributeProtection.check4 x

/-- Visibility and configurability (clause 5.10), 5G-RG (clause 5.12) and NSSAAF (clause 5.13). -/
structure ExposureAndDevices where
  informsUser : Bool
  asConfidentiality : Bool
  asIntegrity : Bool
  nasConfidentiality : Bool
  nasIntegrity : Bool
  perPduSessionApi : Bool
  servingNetworkIdApi : Bool
  configurable : Bool
  usimAccessControl : Bool
  rgUicc : Bool
  rgStoresKey : Bool
  rgUeRequirements : Bool
  nssaafHandles : Bool
  nssaafReauthRevocation : Bool
  nssaafTranslates : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-5.10.1-001" "REQ-33501-5.10.1-002" "REQ-33501-5.10.1-003" "REQ-33501-5.10.1-004"]
def ExposureAndDevices.check1 (x : ExposureAndDevices) : Bool :=
  x.informsUser && x.asConfidentiality && x.asIntegrity && x.nasConfidentiality

@[req "REQ-33501-5.10.1-005" "REQ-33501-5.10.1-006" "REQ-33501-5.10.1-007" "REQ-33501-5.10.2-001"]
def ExposureAndDevices.check2 (x : ExposureAndDevices) : Bool :=
  x.nasIntegrity && x.perPduSessionApi && x.servingNetworkIdApi && x.configurable

@[req "REQ-33501-5.10.2-002" "REQ-33501-5.12-001" "REQ-33501-5.12-002" "REQ-33501-5.12-003"]
def ExposureAndDevices.check3 (x : ExposureAndDevices) : Bool :=
  x.usimAccessControl && x.rgUicc && x.rgStoresKey && x.rgUeRequirements

@[req "REQ-33501-5.13-001" "REQ-33501-5.13-002" "REQ-33501-5.13-003"]
def ExposureAndDevices.check4 (x : ExposureAndDevices) : Bool :=
  x.nssaafHandles && x.nssaafReauthRevocation && x.nssaafTranslates

def ExposureAndDevices.conforms (x : ExposureAndDevices) : Bool :=
  ExposureAndDevices.check1 x &&
  ExposureAndDevices.check2 x &&
  ExposureAndDevices.check3 x &&
  ExposureAndDevices.check4 x

/-! ## Originating network identifier (clause 5.9.3.2) -/

/-- The sending SEPP inserts its identifier when the header is absent and it
represents one network, and discards a message naming a network it does not
represent. -/
@[req "REQ-33501-5.9.3.2-026" "REQ-33501-5.9.3.2-027" "REQ-33501-5.9.3.2-028" "REQ-33501-5.9.3.2-029"]
def sendingSeppHeader (represented : List String) (configured : String) :
    Option String → Option String
  | some id => if represented.contains id then some id else none
  | none => match represented with
    | [only] => some only
    | _ => some configured

@[req "REQ-33501-5.9.3.2-030" "REQ-33501-5.9.3.2-031"]
theorem single_network_header (id c : String) : sendingSeppHeader [id] c none = some id := rfl

/-- The receiving SEPP accepts only an identifier of the peer. -/
@[req "REQ-33501-5.9.3.2-032" "REQ-33501-5.9.3.2-033" "REQ-33501-5.9.3.2-034"]
def receivingSeppAccepts (peer : List String) (header : String) : Bool := peer.contains header

/-- Messages generated by roaming hubs are handled like any other N32-f message,
and the N32-c set up through a chain identifies the target and the hubs. -/
@[req "REQ-33501-5.9.3.2-035" "REQ-33501-5.9.3.2-036" "REQ-33501-5.9.3.2-037" "REQ-33501-5.9.3.2-038"]
structure HubRoute where
  targetPlmn : String
  hubs : List String
  deriving DecidableEq, Repr

@[req "REQ-33501-5.9.3.2-039" "REQ-33501-5.9.3.2-040"]
def onHubMessage {α : Type} (handle : String → α) (message : String) : α := handle message

end FiveGLean.TS33501
