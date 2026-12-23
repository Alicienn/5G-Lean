/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.Common
import FiveGLean.TS29274.MessageRules

/-!
# TS 29.274 clause 7.2.1: when the elements of a Create Session Request are sent

Each rule takes the facts its condition cell names and returns whether the
element is sent, or what is sent, on the given interface. The Indication flags
are in `CreateSessionFlags`.
-/

namespace FiveGLean.TS29274.CreateSession

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.Transport (Interface)
open FiveGLean.TS29274.MessageRules (Node)

/-! ## Subscriber identities -/

/-- How an IMSI is carried. -/
inductive ImsiUse where
  | absent | notIdentifier | identifier
  deriving DecidableEq, Repr

/-- IMSI from the MME or SGSN, and from the SGW when it was given one. An
emergency or RLOS attached UE without UICC has none; with an unauthenticated IMSI
it is sent but does not identify the UE. -/
@[req "REQ-29274-7.2.1-043" "REQ-29274-7.2.1-044"]
def coreImsi (emergencyOrRlos uiccless authenticated providedByCore : Bool) (i : Interface) :
    ImsiUse :=
  if fromCore i || (toPgw i && providedByCore) then
    if emergencyOrRlos && uiccless then .absent
    else if emergencyOrRlos && !authenticated then .notIdentifier
    else .identifier
  else .absent

/-- IMSI from the TWAN or ePDG. -/
@[req "REQ-29274-7.2.1-045" "REQ-29274-7.2.1-046"]
def accessImsi (emergency uiccless authenticated : Bool) (i : Interface) : ImsiUse :=
  if fromAccess i then
    if emergency && uiccless then .absent
    else if emergency && !authenticated then .notIdentifier
    else .identifier
  else .absent

/-- MSISDN from the MME or SGSN: from the subscription data for an attach or a
PDP context activation, or stored in the MME for a new connection. -/
@[req "REQ-29274-7.2.1-047" "REQ-29274-7.2.1-048" "REQ-29274-7.2.1-049"]
def coreMsisdn (p : Procedure) (subscribed stored : Bool) (i : Interface) : Bool :=
  (i == .s11 && [Procedure.eutranAttach, .handoverNon3gppToEutran].contains p && subscribed) ||
    (i == .s4 && [Procedure.pdpContextActivation, .handoverNon3gppToUtran].contains p &&
      subscribed) ||
    (i == .s11 && p == .ueRequestedPdn && stored)

/-- The SGW passes on the MSISDN it received. -/
@[req "REQ-29274-7.2.1-050"]
def sgwMsisdn (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- MSISDN from the ePDG or TWAN, if the HSS or AAA server gave one. -/
@[req "REQ-29274-7.2.1-051" "REQ-29274-7.2.1-052"]
def accessMsisdn (p : Procedure) (provided : Bool) (i : Interface) : Bool :=
  provided && ((i == .s2b && s2bSetups.contains p) || (i == .s2a && s2aSetups.contains p))

/-- At a restoration the MME sends the MSISDN to a new SGW. -/
@[req "REQ-29274-7.2.1-053"]
def restorationMsisdn (newSgw available : Bool) (i : Interface) : Bool :=
  i == .s11 && newSgw && available

/-- The MME sends the MSISDN to the SGW it relocates to. -/
@[req "REQ-29274-7.2.1-054"]
def relocationMsisdn (p : Procedure) (available : Bool) (i : Interface) : Bool :=
  i == .s11 && available &&
    [Procedure.relocation .x2Handover, .relocation .s1Handover, .relocation .tau,
      .fiveGsToEpsHandover true, .fiveGsToEpsHandover false].contains p

/-- ME Identity from the MME or SGSN: always for an emergency attached UE
without UICC or authenticated IMSI, and on S11 for such an RLOS attached UE;
otherwise when available. -/
@[req "REQ-29274-7.2.1-055" "REQ-29274-7.2.1-056" "REQ-29274-7.2.1-057"]
def coreMei (emergency rlos uiccless authenticated available : Bool) (i : Interface) : Bool :=
  fromCore i &&
    ((emergency && (uiccless || !authenticated)) || available ||
      (i == .s11 && rlos && (uiccless || !authenticated)))

/-- The SGW passes on the ME Identity. -/
@[req "REQ-29274-7.2.1-058"]
def sgwMei (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- ME Identity from the TWAN or ePDG. -/
@[req "REQ-29274-7.2.1-059" "REQ-29274-7.2.1-060"]
def accessMei (emergency uiccless authenticated available : Bool) (i : Interface) : Bool :=
  fromAccess i && ((emergency && (uiccless || !authenticated)) || available)

/-! ## User location -/

/-- A part of the User Location Information. -/
inductive LocationPart where
  | cgi | sai | rai | tai | ecgi | eNodeBId | macroENodeBId | rncId
  deriving DecidableEq, Repr

/-- The MME sends the E-UTRAN cell and the tracking area for an attach, a
handover to E-UTRAN or a new connection asked by the UE. -/
@[req "REQ-29274-7.2.1-061" "REQ-29274-7.2.1-062"]
def attachLocation (p : Procedure) (i : Interface) : Option (List LocationPart) :=
  if i == .s11 &&
      [Procedure.eutranAttach, .handoverNon3gppToEutran, .ueRequestedPdn].contains p then
    some [.ecgi, .tai]
  else none

/-- The location is also sent in a mobility when the PGW or PCRF asked for
location reporting and the node supports it. -/
@[req "REQ-29274-7.2.1-063"]
def reportedLocation (p : Procedure) (requested supported : Bool) (i : Interface) : Bool :=
  fromCore i && requested && supported &&
    [Mobility.tau, .rau, .x2Handover, .enhancedSrns].any (fun m => p == .relocation m)

/-- The SGSN sends CGI or SAI together with RAI at a PDP context activation. -/
@[req "REQ-29274-7.2.1-064" "REQ-29274-7.2.1-065"]
def pdpLocation (p : Procedure) (areaCode : LocationPart) (i : Interface) :
    List LocationPart :=
  if i == .s4 && p == .pdpContextActivation && (areaCode == .cgi || areaCode == .sai) then
    [areaCode, .rai]
  else []

/-- A TAU or RAU also carries the location when the level of reporting support
changes, or the target cannot tell the level of a Gn/Gp source. -/
@[req "REQ-29274-7.2.1-066"]
def supportChangeLocation (p : Procedure) (levelChanges sourceLevelUnknown : Bool)
    (i : Interface) : Bool :=
  fromCore i && (p == .relocation .tau || p == .relocation .rau) &&
    (levelChanges || sourceLevelUnknown)

/-- What that location may consist of, for the MME and for the S4-SGSN. -/
@[req "REQ-29274-7.2.1-067"]
def supportChangeLocationValid (sgsn : Bool) (parts : List LocationPart) : Bool :=
  if sgsn then
    [[LocationPart.cgi], [.sai], [.rai], [.cgi, .rai], [.sai, .rai]].contains parts
  else [[LocationPart.ecgi], [.tai], [.ecgi, .tai]].contains parts

/-- The location is sent for a TAU with S4-SGSN interaction, or a RAU with MME
interaction, when the sending node supports location reporting: ECGI and TAI from
the MME, CGI or SAI with RAI from the SGSN. -/
@[req "REQ-29274-7.2.1-068" "REQ-29274-7.2.1-069"]
def interSystemLocation (p : Procedure) (otherSystem supported sgsn : Bool)
    (areaCode : LocationPart) (i : Interface) : Option (List LocationPart) :=
  if fromCore i && otherSystem && supported &&
      (p == .relocation .tau || p == .relocation .rau) then
    some (if sgsn then [areaCode, .rai] else [.ecgi, .tai])
  else none

/-- What a restoration after a PGW-C or SMF change asks of an element: the MME
shall send it to a new SGW and may send it otherwise. -/
@[req "REQ-29274-7.2.1-070"]
def restorationLocation (newSgw : Bool) (i : Interface) : Presence :=
  if i != .s11 then .none else if newSgw then .shall else .may

/-- The last known location is the newest one the node observed, whether or not
it was signalled to the PGW-C. -/
@[req "REQ-29274-7.2.1-071"]
def lastKnownLocation {α : Type} (observed : List α) : Option α := observed.getLast?

/-- A later observation replaces the earlier ones. -/
theorem lastKnownLocation_newest {α : Type} (observed : List α) (x : α) :
    lastKnownLocation (observed ++ [x]) = some x := by
  simp [lastKnownLocation]

/-- The SGW passes on the location it received. -/
@[req "REQ-29274-7.2.1-072"]
def sgwLocation (received : Option (List LocationPart)) (i : Interface) :
    Option (List LocationPart) :=
  if toPgw i then received else none

/-- The user location for the SGW: sent when policy wants parts that the ULI of
this message does not already report. -/
@[req "REQ-29274-7.2.1-269" "REQ-29274-7.2.1-270" "REQ-29274-7.2.7-198"
  "REQ-29274-7.2.7-199"]
def locationForSgw (wanted reported : List LocationPart) (i : Interface) :
    Option (List LocationPart) :=
  if fromCore i && !wanted.all (fun x => reported.contains x) then some wanted else none

/-! ## PLMN identities and Serving Network -/

/-- The set ups for which the Serving Network is sent on S4, S11, S5, S8 and
S2b. -/
@[req "REQ-29274-7.2.1-073"]
def setupServingNetwork (p : Procedure) (i : Interface) : Bool :=
  (fromCore i || toPgw i || i == .s2b) && (threeGppSetups ++ s2bSetups).contains p

/-- The Serving Network is sent when the SGW is relocated. -/
@[req "REQ-29274-7.2.1-074"]
def relocationServingNetwork (p : Procedure) (i : Interface) : Bool :=
  fromCore i && isTauRauHandover p

/-- At a restoration the MME sends it to a new SGW; the MME or ePDG may send it
otherwise. -/
@[req "REQ-29274-7.2.1-075"]
def restorationServingNetwork (newSgw : Bool) (i : Interface) : Presence :=
  if i == .s11 && newSgw then .shall
  else if i == .s11 || i == .s2b then .may
  else .none

/-- It is then the last Serving Network known for the UE. -/
@[req "REQ-29274-7.2.1-076"]
def lastKnownServingNetwork (observed : List Nat) : Option Nat := observed.getLast?

/-- The TWAN sends the Serving Network on S2a for its set ups. -/
@[req "REQ-29274-7.2.1-077"]
def twanServingNetwork (p : Procedure) (i : Interface) : Bool :=
  i == .s2a && s2aSetups.contains p

/-- Its value is the PLMN selected for the 3GPP based authentication. -/
@[req "REQ-29274-7.2.1-078"]
def twanServingPlmn (authenticationPlmn : Nat) (i : Interface) : Option Nat :=
  if i == .s2a then some authenticationPlmn else none

/-- In a shared network where the MME or SGSN and the PGW have the same PLMN, the
PGW gets the primary PLMN in the ECGI and the common PLMN in the SAI or CGI. -/
@[req "REQ-29274-7.2.1-285"]
def sharedPlmnToPgw (samePlmn : Bool) (primary common : Nat) : Option (Nat × Nat) :=
  if samePlmn then some (primary, common) else none

/-- The fields that name the core network operator. -/
structure OperatorFields where
  tai : Nat
  rai : Nat
  uci : Nat
  servingNetwork : Nat
  deriving DecidableEq, Repr

/-- The selected or allocated core network operator is the PLMN of the TAI, RAI,
UCI and Serving Network. -/
@[req "REQ-29274-7.2.1-286"]
def operatorFields (coreOperator : Nat) : OperatorFields :=
  ⟨coreOperator, coreOperator, coreOperator, coreOperator⟩

/-! ## RAT Type -/

/-- The radio access technology. -/
inductive Rat where
  | utran | geran | wlan | virtual | wbEutran | nbIot | lteM
  deriving DecidableEq, Repr

/-- The MME reports LTE-M when the eNodeB indicated it. -/
@[req "REQ-29274-7.2.1-080"]
def mmeRat (lteMIndication : Bool) (used : Rat) : Rat := if lteMIndication then .lteM else used

/-- The ePDG reports the access technology of the untrusted network if it could
learn it, and Virtual otherwise. -/
@[req "REQ-29274-7.2.1-081"]
def epdgRat (acquired : Option Rat) : Rat := acquired.getD .virtual

/-- The TWAN reports WLAN. -/
@[req "REQ-29274-7.2.1-082"]
def twanRat (i : Interface) : Option Rat := if i == .s2a then some .wlan else none

/-- What the SGW signals for a received LTE-M: LTE-M only when the MME sent the
reporting flag. -/
@[req "REQ-29274-7.2.1-083"]
def sgwLteMRat (received : Rat) (reportingFlag : Bool) : Rat :=
  if received = .lteM then (if reportingFlag then .lteM else .wbEutran) else received

/-- The same for a satellite access: without the reporting flag the RAT type is
signalled without "satellite". -/
@[req "REQ-29274-7.2.1-084"]
def sgwSatelliteRat (rat : Rat) (satellite reportingFlag : Bool) : Rat × Bool :=
  (rat, satellite && reportingFlag)

/-! ## APN, selection mode and PDN type -/

/-- The PGW address for control plane is sent by the MME or SGSN. -/
@[req "REQ-29274-7.2.1-131"]
def corePgwAddress (i : Interface) : Bool := fromCore i

/-- Set ups over 3GPP access on which Selection Mode, PDN Type and Maximum APN
Restriction are sent. -/
@[req "REQ-29274-7.2.1-132" "REQ-29274-7.2.1-140" "REQ-29274-7.2.1-159"]
def threeGppSetupElement (p : Procedure) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && threeGppSetups.contains p

/-- Selection Mode on S2b and on S2a. -/
@[req "REQ-29274-7.2.1-133" "REQ-29274-7.2.1-135"]
def accessSelectionMode (p : Procedure) (i : Interface) : Bool :=
  (i == .s2b && s2bSetups.contains p) || (i == .s2a && s2aSetups.contains p)

/-- Selection Mode values: verified subscription, or an APN given by the UE or by
the network without verification. -/
@[req "REQ-29274-7.2.1-134"]
def selectionModeValue (verified chosenByUe : Bool) : Nat :=
  if verified then 0 else if chosenByUe then 1 else 2

/-- The TWAN always says the subscription was verified. -/
@[req "REQ-29274-7.2.1-136"]
def twanSelectionMode (i : Interface) : Option Nat := if i == .s2a then some 0 else none

/-- At a restoration with a new SGW the MME repeats the Selection Mode and the
PDN Type of the connection's creation. -/
@[req "REQ-29274-7.2.1-137" "REQ-29274-7.2.1-138" "REQ-29274-7.2.1-142"
  "REQ-29274-7.2.1-143"]
def restorationCopy (atCreation : Nat) (newSgw : Bool) (i : Interface) : Option Nat :=
  if i == .s11 && newSgw then some atCreation else none

/-- Selection Mode goes with a SGW relocation when the node has it. -/
@[req "REQ-29274-7.2.1-139"]
def relocationSelectionMode (p : Procedure) (available : Option Nat) (i : Interface) :
    Option Nat :=
  if fromCore i && isTauRauHandover p then available else none

/-- The PDN type of a connection. -/
inductive PdnKind where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

/-! ## PDN Address Allocation -/

/-- An IPv6 prefix length, prefix and interface identifier. -/
structure Ipv6 where
  prefixLength : Nat
  prefixBits : Nat
  interfaceId : Nat
  deriving DecidableEq, Repr

/-- The addresses of a PDN Address Allocation; `none` is an absent field. -/
structure Addresses where
  ipv4 : Option Nat
  ipv6 : Option Ipv6
  deriving DecidableEq, Repr

/-- Whether the PDN type has an IPv4 address. -/
def hasIpv4 (k : PdnKind) : Bool := k == .ipv4 || k == .ipv4v6

/-- Whether the PDN type has an IPv6 prefix. -/
def hasIpv6 (k : PdnKind) : Bool := k == .ipv6 || k == .ipv4v6

/-- The static addresses of the subscription, with zeros for a version that is
not provisioned. -/
@[req "REQ-29274-7.2.1-149" "REQ-29274-7.2.1-151"]
def staticAddresses (k : PdnKind) (subscribed : Addresses) : Addresses :=
  { ipv4 := if hasIpv4 k then some (subscribed.ipv4.getD 0) else none
    ipv6 := if hasIpv6 k then some (subscribed.ipv6.getD ⟨0, 0, 0⟩) else none }

/-- The addresses of the request: absent for Non-IP and Ethernet, those of the UE
at a handover to untrusted access, else the static ones or zeros. -/
@[req "REQ-29274-7.2.1-153" "REQ-29274-7.2.1-154" "REQ-29274-7.2.1-155"]
def paaAddresses (k : PdnKind) (p : Procedure) (fromUe subscribed : Addresses) : Addresses :=
  if k == .nonIp || k == .ethernet then ⟨none, none⟩
  else if p == .handoverToUntrusted then fromUe
  else staticAddresses k subscribed

/-- Without a static address both fields of an IPv4v6 request are zero. -/
theorem staticAddresses_dynamic :
    staticAddresses .ipv4v6 ⟨none, none⟩ = ⟨some 0, some ⟨0, 0, 0⟩⟩ := rfl

/-- A statically provisioned IPv4 address alone leaves a zero IPv6 prefix. -/
theorem staticAddresses_partial (a : Nat) :
    staticAddresses .ipv4v6 ⟨some a, none⟩ = ⟨some a, some ⟨0, 0, 0⟩⟩ := rfl

/-- The PDN type of the PAA agrees with the PDN Type element when both are
present. -/
@[req "REQ-29274-7.2.1-152"]
def paaConsistent (paaType : PdnKind) (pdnTypeElement : Option PdnKind) : Bool :=
  pdnTypeElement.all (· == paaType)

/-- The set ups that carry a PDN Address Allocation. -/
@[req "REQ-29274-7.2.1-144"]
def setupPaa (p : Procedure) (i : Interface) : Bool :=
  (fromCore i || toPgw i || fromAccess i) &&
    (threeGppSetups ++ s2bSetups ++ s2aSetups).contains p

/-- With PMIP on S5/S8 it is also sent on S4 and S11 at a SGW relocation. -/
@[req "REQ-29274-7.2.1-145"]
def pmipRelocationPaa (p : Procedure) (pmip : Bool) (i : Interface) : Bool :=
  fromCore i && pmip && isTauRauHandover p

/-- The MME or SGSN sends it at a SGW relocation. -/
@[req "REQ-29274-7.2.1-156"]
def relocationPaa (p : Procedure) (i : Interface) : Bool := fromCore i && isTauRauHandover p

/-- At a restoration with a new SGW the MME sends the addresses assigned at the
creation of the connection. -/
@[req "REQ-29274-7.2.1-157" "REQ-29274-7.2.1-158"]
def restorationPaa (assigned : Addresses) (newSgw : Bool) (i : Interface) : Option Addresses :=
  if i == .s11 && newSgw then some assigned else none

/-! ## AMBR, bearer identities and bearer lists -/

/-- The APN-AMBR accompanies every set up and a TAU, RAU or handover from a
Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.1-160"]
def apnAmbrPresent (p : Procedure) (i : Interface) : Bool :=
  (fromCore i || toPgw i || fromAccess i) &&
    (threeGppSetups ++ s2bSetups ++ s2aSetups ++ [Procedure.relocation .gnGp]).contains p

/-- The Linked EPS Bearer ID is the default bearer: sent on S4 and S11 in a TAU,
RAU or handover that does not come from a Gn/Gp SGSN, and at a restoration on
S11, S5, S8 and S2b. -/
@[req "REQ-29274-7.2.1-161" "REQ-29274-7.2.1-162"]
def linkedBearer (defaultBearer : Nat) (p : Procedure) (i : Interface) : Option Nat :=
  if (fromCore i && isTauRauHandover p && p != .relocation .gnGp) ||
      ((i == .s11 || toPgw i || i == .s2b) &&
        (p == .pgwRestoration true || p == .pgwRestoration false)) then
    some defaultBearer
  else none

/-- How many bearer contexts a list may have. -/
inductive Count where
  | one | oneOrMore
  deriving DecidableEq, Repr

/-- Bearer contexts to be created: one for a set up, one or more at a SGW
relocation or a restoration triggered by the MME or ePDG. -/
@[req "REQ-29274-7.2.1-170" "REQ-29274-7.2.1-171" "REQ-29274-7.2.1-172"]
def createdBearerCount (p : Procedure) : Option Count :=
  if (threeGppSetups ++ s2bSetups ++ s2aSetups).contains p then some .one
  else if isTauRauHandover p || p == .mmeRestoration || p == .epdgRestoration then some .oneOrMore
  else none

/-- On S4, S11, S5 and S8 a list of bearers is several elements of one type and
instance. -/
@[req "REQ-29274-7.2.1-169"]
def bearerElements (bearers : List Nat) (instance_ : Nat) (i : Interface) : List (Nat × Nat) :=
  if fromCore i || toPgw i then bearers.map (fun b => (instance_, b)) else []

/-- Bearers that the mobility will deactivate are listed for removal, one element
each. -/
@[req "REQ-29274-7.2.1-173" "REQ-29274-7.2.1-174"]
def removedBearers (existing : List Nat) (deactivated : Nat → Bool) (p : Procedure)
    (i : Interface) : List Nat :=
  if fromCore i && isTauRauHandover p then existing.filter deactivated else []

/-! ## WLAN mode and protocol configuration options -/

/-- The WLAN mode of a TWAN access. -/
inductive WlanMode where
  | transparentSingle | single | multiple
  deriving DecidableEq, Repr

/-- The TWAN sends the mode indication at its set ups, except in transparent
single-connection mode. -/
@[req "REQ-29274-7.2.1-163" "REQ-29274-7.2.1-164"]
def wlanModeSent (p : Procedure) (m : WlanMode) (i : Interface) : Option WlanMode :=
  if i == .s2a && [Procedure.attachWlan, .handoverToTwan, .additionalPdnS2a].contains p &&
      m != .transparentSingle then some m
  else none

/-- The PGW reads a missing indication as transparent single-connection mode. -/
@[req "REQ-29274-7.2.1-165"]
def pgwWlanMode (received : Option WlanMode) : WlanMode := received.getD .transparentSingle

/-- The MME or SGSN forwards the options of the UE at an attach, a new connection
or a handover to 3GPP access, and the SGW forwards them on. -/
@[req "REQ-29274-7.2.1-166" "REQ-29274-7.2.1-167"]
def forwardedPco (p : Procedure) (fromUe : Option (List UInt8)) (i : Interface) :
    Option (List UInt8) :=
  if (fromCore i || toPgw i) && threeGppSetups.contains p then fromUe else none

/-- The TWAN forwards them in multi-connection and single-connection mode. -/
@[req "REQ-29274-7.2.1-168"]
def twanPco (p : Procedure) (m : WlanMode) (fromUe : Option (List UInt8)) (i : Interface) :
    Option (List UInt8) :=
  if i == .s2a && [Procedure.attachWlan, .handoverToTwan, .additionalPdnS2a].contains p &&
      m != .transparentSingle then fromUe
  else none

/-- The MME forwards the extended options at an attach or a new connection when
it supports them. -/
@[req "REQ-29274-7.2.1-258"]
def mmeExtendedPco (p : Procedure) (supports : Bool) (fromUe : Option (List UInt8))
    (i : Interface) : Option (List UInt8) :=
  if i == .s11 && supports && [Procedure.eutranAttach, .ueRequestedPdn].contains p then fromUe
  else none

/-- The SGW forwards them when it supports them too. -/
@[req "REQ-29274-7.2.1-259"]
def sgwExtendedPco (supports : Bool) (received : Option (List UInt8)) (i : Interface) :
    Option (List UInt8) :=
  if toPgw i && supports then received else none

/-! ## Trace, recovery, restart identifiers and names -/

/-- Trace Information follows the gateway being traced. -/
@[req "REQ-29274-7.2.1-175"]
def traceInformation (sgwTrace pgwTrace : Bool) (i : Interface) : Bool :=
  (fromCore i && sgwTrace) || ((toPgw i || fromAccess i) && pgwTrace)

/-- Recovery is sent when the peer is contacted for the first time. -/
@[req "REQ-29274-7.2.1-176"]
def recoveryPresent (firstContact : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i || fromAccess i) && firstContact

/-- Which node's FQ-CSID instance is sent on which interface, when the partial
failure procedures of TS 23.007 apply. -/
@[req "REQ-29274-7.2.1-178" "REQ-29274-7.2.1-179" "REQ-29274-7.2.1-180"]
def gatewayFqCsid (sender : Node) (applies : Bool) (i : Interface) : Option Nat :=
  if !applies then none
  else if sender == .sgw && toPgw i then some 1
  else if sender == .epdg && i == .s2b then some 2
  else if sender == .twan && i == .s2a then some 3
  else none

/-- The MME's FQ-CSID goes on S11, and the SGW forwards it on S5 and S8. -/
@[req "REQ-29274-7.2.1-177"]
def mmeFqCsid (applies : Bool) (own : Option Nat) (i : Interface) : Option Nat :=
  if applies && (i == .s11 || toPgw i) then own else none

/-- Charging Characteristics, as TS 32.251 asks. -/
@[req "REQ-29274-7.2.1-193"]
def chargingCharacteristics (required : Bool) (i : Interface) : Bool :=
  required && (fromCore i || toPgw i || fromAccess i)

/-- A node may send its Local Distinguished Name when it first contacts the
peer. -/
@[req "REQ-29274-7.2.1-194" "REQ-29274-7.2.1-195" "REQ-29274-7.2.1-196"
  "REQ-29274-7.2.1-197"]
def ldnMayBeSent (sender : Node) (firstContact : Bool) (i : Interface) : Bool :=
  firstContact &&
    [(Node.mme, Interface.s11), (.s4sgsn, .s4), (.sgw, .s5), (.sgw, .s8), (.epdg, .s2b),
      (.twan, .s2a)].contains (sender, i)

/-! ## Time zone and CSG information -/

/-- The MME sends the time zone at its set ups. -/
@[req "REQ-29274-7.2.1-181"]
def mmeTimeZone (p : Procedure) (i : Interface) : Bool :=
  i == .s11 &&
    [Procedure.eutranAttach, .handoverNon3gppToEutran, .ueRequestedPdn].contains p

/-- The SGSN sends it at its set ups. -/
@[req "REQ-29274-7.2.1-182"]
def sgsnTimeZone (p : Procedure) (i : Interface) : Bool :=
  i == .s4 && [Procedure.pdpContextActivation, .handoverNon3gppToUtran].contains p

/-- Both send it at a SGW relocation. -/
@[req "REQ-29274-7.2.1-183"]
def relocationTimeZone (p : Procedure) (i : Interface) : Bool := fromCore i && isTauRauHandover p

/-- At a restoration the MME shall send it to a new SGW and may send it
otherwise. -/
@[req "REQ-29274-7.2.1-184"]
def restorationTimeZone (newSgw : Bool) (i : Interface) : Presence :=
  if i != .s11 then .none else if newSgw then .shall else .may

/-- It is then the last known time zone. -/
@[req "REQ-29274-7.2.1-185"]
def lastKnownTimeZone (observed : List Nat) : Option Nat := observed.getLast?

/-- The SGW passes the time zone on. -/
@[req "REQ-29274-7.2.1-186"]
def sgwTimeZone (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- The TWAN sends its time zone at its set ups. -/
@[req "REQ-29274-7.2.1-187"]
def twanTimeZone (p : Procedure) (i : Interface) : Bool :=
  i == .s2a && [Procedure.attachWlan, .additionalPdnS2a, .handoverToTwan].contains p

/-- User CSG Information at a set up through a CSG or hybrid cell. -/
@[req "REQ-29274-7.2.1-188"]
def setupCsg (p : Procedure) (viaCsgCell : Bool) (i : Interface) : Bool :=
  fromCore i && threeGppSetups.contains p && viaCsgCell

/-- At a SGW relocation: from a CSG cell, or on leaving one when reporting was
requested and is supported. -/
@[req "REQ-29274-7.2.1-189"]
def relocationCsg (p : Procedure) (viaCsgCell leaves requested supported : Bool)
    (i : Interface) : Bool :=
  fromCore i && isTauRauHandover p && (viaCsgCell || (leaves && requested && supported))

/-- The SGW passes it on. -/
@[req "REQ-29274-7.2.1-190"]
def sgwCsg (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- At a restoration: the MME shall send it to a new SGW for a UE in a CSG cell,
and may send it otherwise. -/
@[req "REQ-29274-7.2.1-191"]
def restorationCsg (newSgw viaCsgCell : Bool) (i : Interface) : Presence :=
  if i != .s11 then .none else if newSgw && viaCsgCell then .shall else .may

/-- It is then the last known UCI. -/
@[req "REQ-29274-7.2.1-192"]
def lastKnownCsg (observed : List Nat) : Option Nat := observed.getLast?

/-! ## Priority, local addresses and ports -/

/-- The MME or SGSN signals low access priority when the UE indicated it. -/
@[req "REQ-29274-7.2.1-198"]
def signallingPriority (ueLowPriority : Bool) (i : Interface) : Bool :=
  fromCore i && ueLowPriority

/-- The SGW forwards it. -/
@[req "REQ-29274-7.2.1-199"]
def sgwSignallingPriority (received : Bool) (i : Interface) : Bool := toPgw i && received

/-- The ePDG sends the local IP address of the UE for an emergency attach, and
otherwise as its policy says. -/
@[req "REQ-29274-7.2.1-200" "REQ-29274-7.2.1-201"]
def epdgLocalAddress (p : Procedure) (policy : Bool) (i : Interface) : Bool :=
  i == .s2b && (p == .emergencyAttachS2b || policy)

/-- At a restoration the ePDG may send the UE's local address and ports and the
WLAN location and its timestamp. -/
@[req "REQ-29274-7.2.1-202" "REQ-29274-7.2.1-205" "REQ-29274-7.2.1-247"
  "REQ-29274-7.2.1-250"]
def epdgRestorationElement (restoring : Bool) (i : Interface) : Presence :=
  if i == .s2b && restoring then .may else .none

/-- The same for the TCP port. -/
@[req "REQ-29274-7.2.1-264"]
def epdgRestorationTcpPort (restoring : Bool) (i : Interface) : Presence :=
  if i == .s2b && restoring then .may else .none

/-- The last known local address. -/
@[req "REQ-29274-7.2.1-203"]
def lastKnownLocalAddress (observed : List Nat) : Option Nat := observed.getLast?

/-- The last known UDP and TCP ports. -/
@[req "REQ-29274-7.2.1-206" "REQ-29274-7.2.1-265"]
def lastKnownPort (observed : List Nat) : Option Nat := observed.getLast?

/-- The last known WLAN location and timestamp. -/
@[req "REQ-29274-7.2.1-248" "REQ-29274-7.2.1-251"]
def lastKnownWlan {α : Type} (observed : List α) : Option α := observed.getLast?

/-- Behind a NAT with UDP encapsulation the ePDG sends the UE's UDP port along
with its local address. -/
@[req "REQ-29274-7.2.1-204"]
def epdgUdpPort (nat udpEncapsulation addressPresent : Bool) (i : Interface) : Bool :=
  i == .s2b && nat && udpEncapsulation && addressPresent

/-- And the TCP port with TCP encapsulation. -/
@[req "REQ-29274-7.2.1-263"]
def epdgTcpPort (nat tcpEncapsulation addressPresent : Bool) (i : Interface) : Bool :=
  i == .s2b && nat && tcpEncapsulation && addressPresent

/-! ## Additional protocol configuration options -/

/-- An ePDG that supports multiple authentications sends the APCO. -/
@[req "REQ-29274-7.2.1-207"]
def apcoForAuthentication (multipleAuthentications : Bool) (i : Interface) : Bool :=
  i == .s2b && multipleAuthentications

/-- It may send it when the UE asks for DNS server addresses. -/
@[req "REQ-29274-7.2.1-208"]
def apcoForDns (ueRequestsDns supportsApco : Bool) (i : Interface) : Presence :=
  if i == .s2b && ueRequestsDns && supportsApco then .may else .none

/-- What the UE asks for in the P-CSCF address attributes. -/
structure PcscfRequest where
  ipv6 : Bool
  ipv4 : Bool
  deriving DecidableEq, Repr

/-- The ePDG shall pass on a request for P-CSCF addresses it supports. -/
@[req "REQ-29274-7.2.1-209"]
def apcoForPcscf (fromUe : PcscfRequest) (supports : Bool) (i : Interface) :
    Option PcscfRequest :=
  if i == .s2b && supports && (fromUe.ipv4 || fromUe.ipv6) then some fromUe else none

/-- And the UE's support of P-CSCF reselection, when the ePDG supports the
restoration extension. -/
@[req "REQ-29274-7.2.1-210"]
def apcoForReselection (ueSupports epdgSupports : Bool) (i : Interface) : Bool :=
  i == .s2b && ueSupports && epdgSupports

/-- The TWAN may send it in transparent single-connection mode. -/
@[req "REQ-29274-7.2.1-211"]
def twanApco (m : WlanMode) (i : Interface) : Presence :=
  if i == .s2a && m == .transparentSingle then .may else .none

/-- The PDU session ID goes with a UE in N1 mode whose connection may interwork
with 5GS. -/
@[req "REQ-29274-7.2.1-212"]
def apcoPduSession (ueN1Capable supports restricted : Bool) (id : Nat) (i : Interface) :
    Option Nat :=
  if i == .s2b && ueN1Capable && supports && !restricted then some id else none

/-- The ATSSS request goes with a connection set up as a leg of a multi-access
PDU session. -/
@[req "REQ-29274-7.2.1-213"]
def apcoAtsss (ueRequestsAtsss supports : Bool) (i : Interface) : Bool :=
  i == .s2b && ueRequestsAtsss && supports

/-! ## H(e)NB, core node identifier and TWAN elements -/

/-- The MME or SGSN sends what the H(e)NB gave it, at a set up, or at a mobility
when the PGW or PCRF asked for it. -/
@[req "REQ-29274-7.2.1-214" "REQ-29274-7.2.1-217"]
def henbElement (p : Procedure) (requested : Bool) (fromHenb : Option Nat) (i : Interface) :
    Option Nat :=
  if fromCore i &&
      (threeGppSetups.contains p ||
        (requested &&
          [Mobility.tau, .rau, .x2Handover, .enhancedSrns].any (fun m => p == .relocation m)))
  then fromHenb else none

/-- The SGW forwards it. -/
@[req "REQ-29274-7.2.1-215" "REQ-29274-7.2.1-218"]
def sgwHenbElement (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- At a restoration the MME may send it. -/
@[req "REQ-29274-7.2.1-216" "REQ-29274-7.2.1-219"]
def restorationHenbElement (restoring : Bool) (fromHenb : Option Nat) (i : Interface) :
    Presence :=
  if i == .s11 && restoring && fromHenb.isSome then .may else .none

/-- The MME or SGSN identifies itself when PGW triggered SGW restoration is
supported, and the SGW forwards it on S5. -/
@[req "REQ-29274-7.2.1-220"]
def restorationNodeIdentifier (supported : Bool) (coreNode : Nat) (i : Interface) : Option Nat :=
  if (fromCore i || i == .s5) && supported then some coreNode else none

/-- It also does so when overload control is supported and active for the PLMN of
the PGW, and the SGW forwards it. -/
@[req "REQ-29274-7.2.1-221" "REQ-29274-7.2.1-222"]
def overloadNodeIdentifier (supported activated : Bool) (coreNode : Nat) (i : Interface) :
    Option Nat :=
  if (fromCore i || toPgw i) && supported && activated then some coreNode else none

/-- The TWAN identifier is sent at the TWAN set ups. -/
@[req "REQ-29274-7.2.1-223"]
def twanIdentifier (p : Procedure) (i : Interface) : Bool :=
  i == .s2a && [Procedure.attachWlan, .additionalPdnS2a, .handoverToTwan].contains p

/-- The ePDG may send the address it ends the IKEv2 tunnel on, for fixed
broadband interworking. -/
@[req "REQ-29274-7.2.1-224" "REQ-29274-7.2.1-225"]
def epdgTunnelAddress (policy : Bool) (ikeEndpoint : Nat) (i : Interface) : Option Nat :=
  if i == .s2b && policy then some ikeEndpoint else none

/-- In a shared network the SGSN says who selected the serving network. -/
@[req "REQ-29274-7.2.1-226"]
def operatorSelection (shared available : Bool) (p : Procedure) (i : Interface) : Bool :=
  i == .s4 && shared && available &&
    [Procedure.pdpContextActivation, .handoverNon3gppToUtran, .relocation .rau].contains p

/-- The SGW forwards it. -/
@[req "REQ-29274-7.2.1-227"]
def sgwOperatorSelection (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-! ## Presence reporting areas -/

/-- Where the UE is relative to a Presence Reporting Area. -/
inductive AreaState where
  | inside | outside | inactive
  deriving DecidableEq, Repr

/-- The areas reported at a TAU, RAU, X2 handover or enhanced SRNS relocation
with SGW relocation: all active ones with their state from a new MME or SGSN,
and otherwise only those the UE entered or left. -/
@[req "REQ-29274-7.2.1-228" "REQ-29274-7.2.1-229" "REQ-29274-7.2.1-230"]
def presenceReport (p : Procedure) (requested supported nodeChanges : Bool)
    (active : List (Nat × AreaState)) (before : Nat → AreaState) : List (Nat × AreaState) :=
  if !(requested && supported &&
      [Mobility.tau, .rau, .x2Handover, .enhancedSrns].any (fun m => p == .relocation m)) then []
  else if nodeChanges then active
  else active.filter fun a => a.2 != .inactive && a.2 != before a.1

/-- Without a node change an area the UE has not crossed is not reported. -/
theorem presenceReport_unchanged (a : Nat) (s : AreaState) (before : Nat → AreaState)
    (h : before a = s) :
    presenceReport (.relocation .tau) true true false [(a, s)] before = [] := by
  simp [presenceReport, h]

/-- At a restoration the MME shall send the element to a new SGW and may send it
otherwise. -/
@[req "REQ-29274-7.2.1-231"]
def restorationPresenceReport (newSgw : Bool) (i : Interface) : Presence :=
  if i != .s11 then .none else if newSgw then .shall else .may

/-! ## Overload, timing and containers -/

/-- A SGW that supports overload control forwards the information of the MME or
SGSN. -/
@[req "REQ-29274-7.2.1-235"]
def sgwOverload (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i && supports then received else none

/-- Origination Time Stamp, under the conditions of clause 13.2: the time the
originator started the request. -/
@[req "REQ-29274-7.2.1-240" "REQ-29274-7.2.1-241"]
def originationTime (applies : Bool) (initiatedAt : Nat) (i : Interface) : Option Nat :=
  if (fromCore i || fromAccess i) && applies then some initiatedAt else none

/-- The SGW forwards it if it supports the procedure. -/
@[req "REQ-29274-7.2.1-242"]
def sgwOriginationTime (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i && supports then received else none

/-- Maximum Wait Time, under the conditions of clause 13.3: how long after the
time stamp the originator waits, in milliseconds. -/
@[req "REQ-29274-7.2.1-243" "REQ-29274-7.2.1-244"]
def maximumWaitTime (applies : Bool) (waitMilliseconds : Nat) (i : Interface) : Option Nat :=
  if (fromCore i || fromAccess i) && applies then some waitMilliseconds else none

/-- The SGW forwards it if it supports the procedure. -/
@[req "REQ-29274-7.2.1-245"]
def sgwMaximumWaitTime (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i && supports then received else none

/-- The ePDG sends the WLAN location and its timestamp when it has them. -/
@[req "REQ-29274-7.2.1-246" "REQ-29274-7.2.1-249"]
def epdgWlanElement (available : Option Nat) (i : Interface) : Option Nat :=
  if i == .s2b then available else none

/-- The NBIFOM container of the UE, of container type 4. -/
@[req "REQ-29274-7.2.1-252" "REQ-29274-7.2.1-253"]
def nbifomContainer (fromUe : Option (List UInt8)) (i : Interface) :
    Option (Nat × List UInt8) :=
  if fromCore i || fromAccess i then fromUe.map (fun c => (4, c)) else none

/-- The SGW forwards it. -/
@[req "REQ-29274-7.2.1-254"]
def sgwNbifomContainer (received : Option (Nat × List UInt8)) (i : Interface) :
    Option (Nat × List UInt8) :=
  if toPgw i then received else none

/-- The MME lists connected remote UEs at a SGW relocation when it knows them. -/
@[req "REQ-29274-7.2.1-255"]
def remoteUes (p : Procedure) (known : List Nat) (i : Interface) : List Nat :=
  if i == .s11 && isRelocation p then known else []

/-- The ePDG or TWAN may name the selected 3GPP AAA server. -/
@[req "REQ-29274-7.2.1-257"]
def aaaServerIdentifier (i : Interface) : Presence := if fromAccess i then .may else .none

/-! ## Rate control, counters and usage -/

/-- Serving PLMN Rate Control: configured, on a Control Plane Only connection, at
an attach or new connection, an inter MME TAU with SGW relocation, or a
restoration with a new SGW. -/
@[req "REQ-29274-7.2.1-260"]
def servingRateControl (configured controlPlaneOnly mmeChanges : Bool) (p : Procedure)
    (i : Interface) : Bool :=
  i == .s11 && configured && controlPlaneOnly &&
    ([Procedure.eutranAttach, .ueRequestedPdn, .pgwRestoration true].contains p ||
      (p == .relocation .tau && mmeChanges))

/-- The SGW forwards it. -/
@[req "REQ-29274-7.2.1-261"]
def sgwRateControl (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- A target MME that supports only the control plane optimisation does not send
it when the source had not set Control Plane Only. -/
@[req "REQ-29274-7.2.1-287"]
def targetMayIncludeRateControl (sourceSetControlPlaneOnly targetControlPlaneOnly : Bool) :
    Bool :=
  !(!sourceSetControlPlaneOnly && targetControlPlaneOnly)

/-- The MO exception data counter received in the Context Response of a TAU with
MME and SGW change. -/
@[req "REQ-29274-7.2.1-262"]
def moExceptionCounter (mmeAndSgwChange : Bool) (received : Option Nat) : Option Nat :=
  if mmeAndSgwChange then received else none

/-- The mapped UE usage type of the connection, from the MME or SGSN. -/
@[req "REQ-29274-7.2.1-266" "REQ-29274-7.2.1-267"]
def mappedUsageType (connectionType : Option Nat) (i : Interface) : Option Nat :=
  if fromCore i then connectionType else none

/-- The SGW sends it on S5. -/
@[req "REQ-29274-7.2.1-268"]
def sgwMappedUsageType (received : Option Nat) (i : Interface) : Option Nat :=
  if i == .s5 then received else none

/-- The SGW-C names its SGW-U on S5. -/
@[req "REQ-29274-7.2.1-271"]
def sgwUserPlaneName (available : Option Nat) (i : Interface) : Option Nat :=
  if i == .s5 then available else none

/-- The secondary RAT usage report at an X2 handover with SGW relocation, with
the IRSGW value it forces. -/
@[req "REQ-29274-7.2.1-272" "REQ-29274-7.2.1-273"]
def secondaryRatReport (configured pgwReporting received : Bool) (p : Procedure)
    (i : Interface) : Option Bool :=
  if i == .s11 && p == .relocation .x2Handover && configured && pgwReporting && received then
    some false
  else none

/-- APN RATE Control Status, when the MME or SGSN has it. -/
@[req "REQ-29274-7.2.1-278"]
def apnRateStatus (available : Option Nat) (i : Interface) : Option Nat :=
  if fromCore i then available else none

/-- The SGW passes it on. -/
@[req "REQ-29274-7.2.1-279"]
def sgwApnRateStatus (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- The PSCell ID the eNodeB gave the MME. -/
@[req "REQ-29274-7.2.1-280" "REQ-29274-7.2.7-206"]
def mmePsCell (fromEnodeb : Option Nat) (i : Interface) : Option Nat :=
  if i == .s11 then fromEnodeb else none

/-- The Trace Collection Entity URI may be sent with a trace. -/
@[req "REQ-29274-7.2.1-281"]
def traceUri (sgwTrace pgwTrace traceInformationPresent : Bool) (i : Interface) : Presence :=
  if traceInformationPresent &&
      ((fromCore i && sgwTrace) || ((toPgw i || fromAccess i) && pgwTrace)) then .may
  else .none

/-- What it contains, and what a receiver that supports streaming reporting does
with the IP address of the Trace Information. -/
structure TraceTarget where
  uri : Option String
  address : Option Nat
  deriving DecidableEq

/-- A receiver that supports streaming based reporting ignores the address when a
URI is present. -/
@[req "REQ-29274-7.2.1-283"]
def traceTarget (supportsStreaming : Bool) (received : TraceTarget) : TraceTarget :=
  if supportsStreaming && received.uri.isSome then { received with address := none }
  else received

/-- A Private Extension may be sent on every interface of the message. -/
@[req "REQ-29274-7.2.1-284"]
def privateExtension (i : Interface) : Presence :=
  if fromCore i || toPgw i || fromAccess i then .may else .none

end FiveGLean.TS29274.CreateSession
