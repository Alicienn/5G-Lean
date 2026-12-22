/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Common
import FiveGLean.TS29571.Subscription2

/-!
# TS 29.531 clause 6.1.6: data model of `Nnssf_NSSelection`

The structured types of the Release 19 OpenAPI description. `Snssai`, `PlmnId`
and `Tai` are those of TS 29.571. Optional arrays with a minimum of one item are
lists, empty when the attribute is absent.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2 (ExtSnssai)
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

abbrev Uri := String
abbrev NfInstanceId := String
abbrev NsiId := String
abbrev NsSrg := String

inductive Access where
  | threeGpp | nonThreeGpp
  deriving DecidableEq, Repr

structure SubscribedSnssai where
  subscribedSnssai : Snssai
  defaultIndication : Bool := false
  subscribedNsSrgList : List NsSrg := []
  deriving DecidableEq, Repr

structure NsiInformation where
  /-- NFDiscovery API URI of the NRF of the slice instance. -/
  nrfId : Uri
  nsiId : Option NsiId := none
  nrfNfMgtUri : Option Uri := none
  nrfAccessTokenUri : Option Uri := none
  /-- Keyed by NRF service name, for example `nnrf-nfm`. -/
  nrfOauth2Required : List (String × Bool) := []
  deriving DecidableEq, Repr

structure AllowedSnssai where
  allowedSnssai : Snssai
  nsiInformationList : List NsiInformation := []
  mappedHomeSnssai : Option Snssai := none
  deriving DecidableEq, Repr

structure AllowedNssai where
  allowedSnssaiList : List AllowedSnssai
  accessType : Access
  deriving DecidableEq, Repr

structure ConfiguredSnssai where
  configuredSnssai : Snssai
  mappedHomeSnssai : Option Snssai := none
  deriving DecidableEq, Repr

structure MappingOfSnssai where
  servingSnssai : Snssai
  homeSnssai : Snssai
  deriving DecidableEq, Repr

/-- A range of tracking areas of one PLMN (TS 29.510), bounds as TAC strings. -/
structure TaiRange where
  plmnId : PlmnId
  start : String
  stop : String
  deriving DecidableEq, Repr

def TaiRange.contains (r : TaiRange) (t : Tai) : Bool :=
  decide (t.plmnId = r.plmnId) && decide (r.start ≤ t.tac) && decide (t.tac ≤ r.stop)

structure NsagInfo where
  nsagIds : List Nat
  snssaiList : List Snssai
  taiList : List Tai := []
  taiRangeList : List TaiRange := []
  deriving DecidableEq, Repr

structure SliceInfoForRegistration where
  subscribedNssai : List SubscribedSnssai := []
  allowedNssaiCurrentAccess : Option AllowedNssai := none
  allowedNssaiOtherAccess : Option AllowedNssai := none
  sNssaiForMapping : List Snssai := []
  requestedNssai : List Snssai := []
  defaultConfiguredSnssaiInd : Bool := false
  mappingOfNssai : List MappingOfSnssai := []
  requestMapping : Bool := false
  ueSupNssrgInd : Option Bool := none
  suppressNssrgInd : Option Bool := none
  nsagSupported : Bool := false
  deriving DecidableEq, Repr

inductive RoamingIndication where
  | nonRoaming | localBreakout | homeRouted
  deriving DecidableEq, Repr

structure SliceInfoForPduSession where
  sNssai : Snssai
  roamingIndication : RoamingIndication
  homeSnssai : Option Snssai := none
  deriving DecidableEq, Repr

structure SliceInfoForUeCu where
  subscribedNssai : List SubscribedSnssai := []
  allowedNssaiCurrentAccess : Option AllowedNssai := none
  allowedNssaiOtherAccess : Option AllowedNssai := none
  defaultConfiguredSnssaiInd : Bool := false
  requestedNssai : List Snssai := []
  mappingOfNssai : List MappingOfSnssai := []
  ueSupNssrgInd : Option Bool := none
  suppressNssrgInd : Option Bool := none
  rejectedNssaiRa : List Snssai := []
  nsagSupported : Bool := false
  deriving DecidableEq, Repr

/-- The URI query parameters of `GET /network-slice-information`. -/
structure SelectionQuery where
  nfType : String
  nfId : NfInstanceId
  registration : Option SliceInfoForRegistration := none
  pduSession : Option SliceInfoForPduSession := none
  ueCu : Option SliceInfoForUeCu := none
  pdnConnection : List Snssai := []
  otherPurpose : List Snssai := []
  homePlmnId : Option PlmnId := none
  tai : Option Tai := none
  supportedFeatures : Option (List SelFeature) := none
  deriving Repr

structure AuthorizedNetworkSliceInfo where
  allowedNssaiList : List AllowedNssai := []
  configuredNssai : List ConfiguredSnssai := []
  targetAmfSet : Option String := none
  candidateAmfList : List NfInstanceId := []
  rejectedNssaiInPlmn : List Snssai := []
  rejectedNssaiInTa : List Snssai := []
  nsiInformation : Option NsiInformation := none
  supportedFeatures : Option (List SelFeature) := none
  nrfAmfSet : Option Uri := none
  nrfAmfSetNfMgtUri : Option Uri := none
  nrfAmfSetAccessTokenUri : Option Uri := none
  nrfOauth2Required : List (String × Bool) := []
  targetAmfServiceSet : Option String := none
  targetNssai : List Snssai := []
  nsagInfos : List NsagInfo := []
  mappingOfNssai : List MappingOfSnssai := []
  snssaiInfoRspData : List (Snssai × List NsiId) := []
  deriving DecidableEq, Repr

/-! ## Validity of the types -/

/-- `targetAmfSet` and `amfSetId`: `MCC-MNC-region-set`, region on 8 bits and set
on 10 bits (pattern of Table 6.1.6.2.2-1). -/
def amfSetIdOk (s : String) : Bool :=
  let digits (n m : Nat) (p : List Char) := decide (n ≤ p.length) && decide (p.length ≤ m) &&
    p.all Char.isDigit
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  match (s.toList.splitOn '-') with
  | [mcc, mnc, region, set] =>
    digits 3 3 mcc && digits 2 3 mnc && (region.length == 2 && region.all hex) &&
      match set with
      | [a, b, c] => ('0' ≤ a && a ≤ '3') && hex b && hex c
      | _ => false
  | _ => false

#guard amfSetIdOk "208-93-0A-3ff"
#guard !amfSetIdOk "208-93-0A-4ff"

@[req "REQ-29531-6.1.6.2.2-008"]
def AuthorizedNetworkSliceInfo.amfSetWellFormed (i : AuthorizedNetworkSliceInfo) : Bool :=
  i.targetAmfSet.all amfSetIdOk

/-- A `SubscribedSnssai` carries the S-NSSAI and, when known, its NSSRG groups. -/
@[req "REQ-29531-6.1.6.2.3-001" "REQ-29531-6.1.6.2.3-002"]
def subscribedOf (s : Snssai) (groups : List NsSrg) (dflt : Bool := false) : SubscribedSnssai :=
  { subscribedSnssai := s, defaultIndication := dflt, subscribedNsSrgList := groups }

/-- An `AllowedSnssai` with the slice instances and the mapped home value. -/
@[req "REQ-29531-6.1.6.2.5-001" "REQ-29531-6.1.6.2.5-002" "REQ-29531-6.1.6.2.5-003" "REQ-29531-6.1.6.2.5-004"]
def allowedOf (s : Snssai) (nsi : List NsiInformation) (home : Option Snssai) : AllowedSnssai :=
  { allowedSnssai := s, nsiInformationList := nsi, mappedHomeSnssai := home }

/-- The allowed NSSAI of one access type; at most eight S-NSSAIs (TS 24.501). -/
def maxAllowed : Nat := 8

@[req "REQ-29531-6.1.6.2.6-001" "REQ-29531-6.1.6.2.6-002"]
def allowedNssaiOf (a : Access) (l : List AllowedSnssai) : AllowedNssai :=
  { allowedSnssaiList := l.take maxAllowed, accessType := a }

theorem allowedNssaiOf_bound (a : Access) (l : List AllowedSnssai) :
    (allowedNssaiOf a l).allowedSnssaiList.length ≤ maxAllowed := by
  simpa [allowedNssaiOf] using Nat.min_le_left _ _

/-- `NsiInformation`: the NFDiscovery URI is mandatory; the instance identifier,
the NFManagement and AccessToken URIs are optional. -/
@[req "REQ-29531-6.1.6.2.7-001" "REQ-29531-6.1.6.2.7-002" "REQ-29531-6.1.6.2.7-003"]
def nsiInfoOf (nrfId : Uri) (nsiId : Option NsiId) : NsiInformation :=
  { nrfId := nrfId, nsiId := nsiId }

@[req "REQ-29531-6.1.6.2.7-004" "REQ-29531-6.1.6.2.7-005" "REQ-29531-6.1.6.2.7-006"]
def NsiInformation.withNrfServices (i : NsiInformation) (mgmt token : Option Uri) :
    NsiInformation :=
  { i with nrfNfMgtUri := mgmt, nrfAccessTokenUri := token }

/-- `nrfOauth2Required` maps an NRF service name to whether OAuth2 is required. -/
@[req "REQ-29531-6.1.6.2.7-007" "REQ-29531-6.1.6.2.7-008" "REQ-29531-6.1.6.2.7-009" "REQ-29531-6.1.6.2.7-010"]
def NsiInformation.oauth2For (i : NsiInformation) (service : String) : Option Bool :=
  (i.nrfOauth2Required.find? (·.1 == service)).map (·.2)

/-- The same map in the OpenAPI form of annex A.2. -/
@[req "REQ-29531-A.2-001" "REQ-29531-A.2-002"]
def oauth2MapKeysOk (m : List (String × Bool)) : Bool := m.all (·.1.startsWith "nnrf-")

@[req "REQ-29531-6.1.6.2.8-001" "REQ-29531-6.1.6.2.8-002"]
def mappingOf (serving home : Snssai) : MappingOfSnssai :=
  { servingSnssai := serving, homeSnssai := home }

@[req "REQ-29531-6.1.6.2.12-001" "REQ-29531-6.1.6.2.12-002"]
def configuredOf (s : Snssai) (home : Option Snssai) : ConfiguredSnssai :=
  { configuredSnssai := s, mappedHomeSnssai := home }

/-- `SnssaiInfo`: the NSI identifiers of an S-NSSAI, for an NWDAF request. -/
@[req "REQ-29531-6.1.6.2.15-001" "REQ-29531-6.1.6.2.15-002"]
def snssaiInfoOf (s : Snssai) (ids : List NsiId) : Snssai × List NsiId := (s, ids)

/-- The simple data types of Table 6.1.6.3.2-1 (`NsiId` is a string). -/
@[req "REQ-29531-6.1.6.3.2-001"]
def nsiIdOfString (s : String) : NsiId := s

end FiveGLean.TS29531
