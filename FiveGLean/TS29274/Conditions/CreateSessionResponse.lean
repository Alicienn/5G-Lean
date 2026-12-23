/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.CreateSession

/-!
# TS 29.274 clause 7.2.2: when the elements of a Create Session Response are sent

Each rule takes the facts its condition cell names and returns whether the
element is sent, or what is sent, on the given interface. The response travels
from the PGW on S5, S8, S2a and S2b, and from the SGW on S11 and S4.
-/

namespace FiveGLean.TS29274.CreateSessionResponse

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.Transport (Interface)

/-- All the connection set ups, over 3GPP and non-3GPP access. -/
def allSetups : List Procedure := threeGppSetups ++ s2bSetups ++ s2aSetups

/-! ## Control plane endpoints -/

/-- The SGW's F-TEID goes on S11 and S4. -/
@[req "REQ-29274-7.2.2-010"]
def senderFteid (i : Interface) : Bool := fromCore i

/-- The PGW's control plane F-TEID on S5 and S8 at the 3GPP set ups. -/
@[req "REQ-29274-7.2.2-011"]
def pgwFteid (p : Procedure) (i : Interface) : Bool := toPgw i && threeGppSetups.contains p

/-- The PGW's control plane F-TEID on S2b and on S2a at their set ups. -/
@[req "REQ-29274-7.2.2-015" "REQ-29274-7.2.2-016"]
def accessPgwFteid (p : Procedure) (i : Interface) : Bool :=
  (i == .s2b && s2bSetups.contains p) || (i == .s2a && s2aSetups.contains p)

/-- The SGW forwards it to the MME or SGSN. -/
@[req "REQ-29274-7.2.2-012"]
def sgwPgwFteid (received : Option Nat) (i : Interface) : Option Nat :=
  if fromCore i then received else none

/-- What identifies the PGW side of the S5/S8 bearer: a TEID with GTP, the
uplink GRE key with PMIP. -/
inductive PgwKey where
  | teid (value : Nat)
  | greKey (uplink : Nat)
  deriving DecidableEq, Repr

/-- The key carried by the PGW F-TEID. -/
@[req "REQ-29274-7.2.2-013" "REQ-29274-7.3.6-077" "REQ-29274-7.3.1-112"]
def pgwKey (pmip : Bool) (teid greKey : Nat) : PgwKey :=
  if pmip then .greKey greKey else .teid teid

/-- With PMIP on S5/S8 the element on S11 and S4 has the PGW's control plane
address, which also serves the user plane unless the bearer context names
another. -/
@[req "REQ-29274-7.2.2-014"]
def pmipUserAddress (controlAddress : Nat) (bearerUserAddress : Option Nat) : Nat :=
  bearerUserAddress.getD controlAddress

/-- At a restoration after a PGW-C change, the element is on S5, S8 and S11, or
on S2b. -/
@[req "REQ-29274-7.2.2-017"]
def restorationPgwFteid (p : Procedure) (i : Interface) : Bool :=
  (p == .pgwRestoration true || p == .pgwRestoration false) &&
    (toPgw i || i == .s11 || i == .s2b)

/-! ## PDN address -/

/-- The PDN Address Allocation at the set ups. -/
@[req "REQ-29274-7.2.2-018"]
def setupPaa (p : Procedure) (i : Interface) : Bool :=
  (toPgw i || fromCore i || fromAccess i) && allSetups.contains p

/-- The IPv4 field on S4, S11, S5 and S8: 0.0.0.0 when the PGW allocates by
DHCPv4, and a non zero address otherwise. On the other interfaces the clause
states no rule. -/
@[req "REQ-29274-7.2.2-020"]
def paaIpv4 (usesDhcpv4 : Bool) (assigned : Nat) (i : Interface) : Option Nat :=
  if !(toPgw i || fromCore i) then some assigned
  else if usesDhcpv4 then some 0
  else if assigned != 0 then some assigned else none

/-- An IPv6 interface identifier is only sent when it is not zero. -/
@[req "REQ-29274-7.2.2-021"]
def paaInterfaceId (assigned : Nat) : Option Nat :=
  if assigned != 0 then some assigned else none

/-- The PDN address on S5 and S8 at a restoration after a PGW-C change. -/
@[req "REQ-29274-7.2.2-023"]
def restorationPaa (p : Procedure) (i : Interface) : Bool :=
  toPgw i && (p == .pgwRestoration true || p == .pgwRestoration false)

/-- The prefix length and default router that the Trusted WLAN IPv4 Parameters
contain. -/
structure Ip4Parameters where
  subnetPrefixLength : Nat
  defaultRouter : Nat
  deriving DecidableEq, Repr

/-- Sent to a trusted WLAN for an IPv4 or IPv4v6 connection in transparent
single-connection mode. -/
@[req "REQ-29274-7.2.2-050" "REQ-29274-7.2.2-051"]
def trustedWlanIpv4 (k : CreateSession.PdnKind) (m : CreateSession.WlanMode)
    (parameters : Ip4Parameters) (i : Interface) : Option Ip4Parameters :=
  if i == .s2a && CreateSession.hasIpv4 k && m == .transparentSingle then some parameters
  else none

/-! ## APN restriction, bearer identity and options -/

/-- APN Restriction on S5, S8, S4 and S11 at the 3GPP set ups, and on S4 and S11
in a RAU or TAU from a Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.2-025" "REQ-29274-7.2.2-026"]
def apnRestriction (p : Procedure) (i : Interface) : Bool :=
  ((toPgw i || fromCore i) && threeGppSetups.contains p) ||
    (fromCore i && p == .relocation .gnGp)

/-- The default bearer the PGW chose, after a RAU or TAU from a Gn/Gp SGSN. -/
@[req "REQ-29274-7.2.2-028"]
def chosenDefaultBearer (p : Procedure) (defaultBearer : Nat) (i : Interface) : Option Nat :=
  if fromCore i && p == .relocation .gnGp then some defaultBearer else none

/-- The SGW forwards the options to the MME or SGSN. -/
@[req "REQ-29274-7.2.2-030" "REQ-29274-7.2.10.1-020"]
def sgwPco (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if fromCore i then received else none

/-- A trusted WLAN in single or multiple connection mode may be sent options for
the UE. -/
@[req "REQ-29274-7.2.2-031"]
def twanPco (m : CreateSession.WlanMode) (i : Interface) : Presence :=
  if i == .s2a && m != .transparentSingle then .may else .none

/-- Each bearer marked for removal has its own element on S4 and S11. -/
@[req "REQ-29274-7.2.2-036" "REQ-29274-7.2.8-010"]
def removedBearers (bearers : List Nat) (i : Interface) : List Nat :=
  if fromCore i then bearers else []

/-- Recovery at the first contact with the peer. -/
@[req "REQ-29274-7.2.2-037" "REQ-29274-7.2.10.1-018" "REQ-29274-7.2.4-007" "REQ-29274-7.2.8-018"]
def recoveryPresent (firstContact : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i || fromAccess i) && firstContact

/-- The charging gateway's name and address on S5 when one is configured. -/
@[req "REQ-29274-7.2.2-038" "REQ-29274-7.2.2-039"]
def chargingGateway {α : Type} (configured : Option α) (i : Interface) : Option α :=
  if i == .s5 then configured else none

/-- A back off time may accompany a rejection for APN congestion. -/
@[req "REQ-29274-7.2.2-042"]
def backOffTime (apnCongestion : Bool) (i : Interface) : Presence :=
  if (toPgw i || fromCore i) && apnCongestion then .may else .none

/-! ## Additional protocol configuration options -/

/-- A PGW with multiple authentications answers an APCO on S2b. -/
@[req "REQ-29274-7.2.2-044"]
def apcoForAuthentication (multipleAuthentications received : Bool) (i : Interface) : Bool :=
  i == .s2b && multipleAuthentications && received

/-- What the ePDG asked in the APCO of its request. -/
structure ApcoRequest where
  dns : Bool
  pcscfIpv4 : Bool
  pcscfIpv6 : Bool
  pduSessionId : Bool
  atsss : Bool
  lapcosi : Bool
  deriving DecidableEq, Repr

/-- A PGW that supports APCO may answer a request for DNS servers. -/
@[req "REQ-29274-7.2.2-045"]
def apcoDns (supports : Bool) (r : ApcoRequest) (i : Interface) : Presence :=
  if i == .s2b && supports && r.dns then .may else .none

/-- Which P-CSCF addresses the answer may give: those asked for. -/
@[req "REQ-29274-7.2.2-046"]
def apcoPcscf (supports : Bool) (r : ApcoRequest) (i : Interface) : Bool × Bool :=
  if i == .s2b && supports then (r.pcscfIpv4, r.pcscfIpv6) else (false, false)

/-- With a PDU session ID in the request, it may give the S-NSSAI and its PLMN. -/
@[req "REQ-29274-7.2.2-047"]
def apcoSlice (supports : Bool) (r : ApcoRequest) (i : Interface) : Presence :=
  if i == .s2b && supports && r.pduSessionId then .may else .none

/-- The TWAN may be given further configuration it asked for. -/
@[req "REQ-29274-7.2.2-048"]
def apcoForTwan (requested : Bool) (i : Interface) : Presence :=
  if i == .s2a && requested then .may else .none

/-- With an ATSSS request and LAPCOSI set, it may carry the ATSSS response. -/
@[req "REQ-29274-7.2.2-049"]
def apcoAtsss (supports : Bool) (r : ApcoRequest) (i : Interface) : Presence :=
  if i == .s2b && supports && r.atsss && r.lapcosi then .may else .none

/-! ## Indication flags -/

/-- PDN Pause Support and PDN Pause Enable. -/
@[req "REQ-29274-7.2.2-053" "REQ-29274-7.2.2-054"]
def pauseFlags (supports enables : Bool) (i : Interface) : Bool × Bool :=
  (toPgw i && supports, toPgw i && enables)

/-- The SGW passes on the association of the overload information with the PGW's
node identity when it supports overload control. -/
@[req "REQ-29274-7.2.2-057" "REQ-29274-7.2.3-021" "REQ-29274-7.2.10.1-024" "REQ-29274-7.2.8-025"]
def sgwOciAssociationFlag (supports setOnS5 : Bool) (i : Interface) : Bool :=
  fromCore i && supports && setOnS5

/-- Delay Tolerant Connection. -/
@[req "REQ-29274-7.2.2-060"]
def delayTolerantFlag (delayTolerant : Bool) (i : Interface) : Bool :=
  (toPgw i || fromCore i) && delayTolerant

/-- Triggering SGSN initiated PDP context changes: network initiated NBIFOM mode
is used. -/
@[req "REQ-29274-7.2.2-061"]
def sgsnTriggerFlag (networkInitiatedNbifom : Bool) (i : Interface) : Bool :=
  toPgw i && networkInitiatedNbifom

/-- The SGW sets it on S4 when it supports NBIFOM. -/
@[req "REQ-29274-7.2.2-062"]
def sgwSgsnTriggerFlag (supportsNbifom setOnS5 : Bool) (i : Interface) : Bool :=
  i == .s4 && supportsNbifom && setOnS5

/-! ## Reporting, load, overload and containers -/

/-- A Presence Reporting Area Action when reporting is to start, stop or
change. -/
@[req "REQ-29274-7.2.2-064" "REQ-29274-7.2.3-016" "REQ-29274-7.2.8-029"]
def areaAction (action : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i || fromCore i then action else none

/-- A SGW that supports the load control feature concerned, node or APN level,
forwards the PGW's load information. -/
@[req "REQ-29274-7.2.2-068" "REQ-29274-7.2.3-025" "REQ-29274-7.2.3-028" "REQ-29274-7.2.10.1-027"]
def sgwLoad (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if fromCore i && supports then received else none

/-- A SGW that supports overload control forwards the PGW's overload
information. -/
@[req "REQ-29274-7.2.2-076" "REQ-29274-7.2.3-033" "REQ-29274-7.2.10.1-035" "REQ-29274-7.2.8-040"]
def sgwOverload (supports : Bool) (received : Option Nat) (i : Interface) : Option Nat :=
  if fromCore i && supports then received else none

/-- Overload information of the PGW: one instance for the node, and up to ten for
lists of APNs. -/
@[req "REQ-29274-7.2.2-075" "REQ-29274-7.2.3-032" "REQ-29274-7.2.10.1-034" "REQ-29274-7.2.8-039"]
def overloadInstancesValid (nodeLevel apnLevel : Nat) : Bool :=
  nodeLevel ≤ 1 && apnLevel ≤ 10 && 0 < nodeLevel + apnLevel

/-- The NBIFOM container the PGW needs to send. -/
@[req "REQ-29274-7.2.2-079"
  "REQ-29274-7.2.3-036"]
def nbifomContainer (needed : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if toPgw i || fromAccess i then needed else none

/-- The SGW forwards it. -/
@[req "REQ-29274-7.2.2-081"
  "REQ-29274-7.2.3-038"]
def sgwNbifomContainer (received : Option (List UInt8)) (i : Interface) :
    Option (List UInt8) :=
  if fromCore i then received else none

/-- The Charging ID of the connection, with NBIFOM, at an initial attach or
connection, a restoration after a PGW-C change or the addition of an access. -/
@[req "REQ-29274-7.2.2-082"]
def connectionChargingId (nbifom : Bool) (p : Procedure) (chargingId : Nat) (i : Interface) :
    Option Nat :=
  if (toPgw i || fromAccess i) && nbifom &&
      [Procedure.eutranAttach, .ueRequestedPdn, .attachS2b, .attachWlan, .pgwRestoration true,
        .pgwRestoration false, .nbifomAdd3gpp, .nbifomAddS2b, .nbifomAddS2a].contains p then
    some chargingId
  else none

/-- The SGW forwards the extended options to the MME. -/
@[req "REQ-29274-7.2.2-084" "REQ-29274-7.2.10.1-039"]
def sgwExtendedPco (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if i == .s11 then received else none

/-- The SGW forwards to the MME on S11 what the PGW said of itself: its node name,
the other addresses of the PGW-C/SMF set, and the PGW Change Info. -/
@[req "REQ-29274-7.2.2-087" "REQ-29274-7.2.2-093" "REQ-29274-7.2.2-097"
  "REQ-29274-7.2.3-041"]
def sgwPgwNaming (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if i == .s11 then received else none

/-- A PGW that supports restoration after a PGW-C change says so when the request
did. -/
@[req "REQ-29274-7.2.2-090"]
def pgwChangeInfo (supports requestFlag : Bool) (i : Interface) : Bool :=
  (toPgw i || i == .s2b) && supports && requestFlag

/-! ## User plane security and private extension -/

/-- How strongly user plane integrity protection is wanted. -/
inductive IntegrityPolicy where
  | required | preferred | notNeeded
  deriving DecidableEq, Repr

/-- The UP Security Policy at an attach or new connection whose request had the
UPIPSI flag, when a policy exists for the connection. -/
@[req "REQ-29274-7.2.2-100" "REQ-29274-7.2.2-101"]
def upSecurityPolicy (p : Procedure) (upipsi : Bool) (policy : Option IntegrityPolicy)
    (i : Interface) : Option IntegrityPolicy :=
  if (toPgw i || i == .s11) && upipsi &&
      [Procedure.eutranAttach, .ueRequestedPdn].contains p then policy
  else none

/-- At a restoration after a PGW-C change the PGW-C sends it on S5 and S8. -/
@[req "REQ-29274-7.2.2-102"]
def restorationSecurityPolicy (p : Procedure) (policy : IntegrityPolicy) (i : Interface) :
    Option IntegrityPolicy :=
  if toPgw i && (p == .pgwRestoration true || p == .pgwRestoration false) then some policy
  else none

/-- A Private Extension may be sent on every interface of the message. -/
@[req "REQ-29274-7.2.2-103" "REQ-29274-7.2.3-047" "REQ-29274-7.2.10.1-042" "REQ-29274-7.2.4-042"]
def privateExtension (i : Interface) : Presence :=
  if fromCore i || toPgw i || fromAccess i then .may else .none

/-! ## Bearer contexts -/

/-- With GTP on S5/S8 the PGW's user plane endpoint on S4, S11, S5 and S8, at the
3GPP set ups and an MME triggered restoration. -/
@[req "REQ-29274-7.2.2-109"]
def pgwUserEndpoint (gtp : Bool) (p : Procedure) (i : Interface) : Bool :=
  gtp && (fromCore i || toPgw i) && (threeGppSetups.contains p || p == .mmeRestoration)

/-- With PMIP, on S4 and S11 the PGW's alternate user plane address and the
uplink GRE key, when that address differs from the control plane one. -/
@[req "REQ-29274-7.2.2-110" "REQ-29274-7.2.2-111"]
def pmipUserEndpoint (p : Procedure) (controlAddress : Nat) (alternate : Option Nat)
    (uplinkGreKey : Nat) (i : Interface) : Option (Nat × Nat) :=
  if fromCore i && threeGppSetups.contains p then
    (alternate.filter (· != controlAddress)).map (·, uplinkGreKey)
  else none

/-- The SGW's S12 endpoint on S4 when S12 is used. -/
@[req "REQ-29274-7.2.2-112"
  "REQ-29274-7.2.3-053"]
def s12Endpoint (s12Used : Bool) (i : Interface) : Bool := i == .s4 && s12Used

/-- The PGW's S2b-U endpoint at the S2b set ups and restoration. -/
@[req "REQ-29274-7.2.2-113"]
def epdgUserEndpoint (p : Procedure) (i : Interface) : Bool :=
  i == .s2b && (s2bSetups.contains p || p == .epdgRestoration)

/-- The PGW's S2a-U endpoint at the S2a set ups. -/
@[req "REQ-29274-7.2.2-114"]
def twanUserEndpoint (p : Procedure) (i : Interface) : Bool := i == .s2a && s2aSetups.contains p

/-- The bearer's Charging Id on S5 and S8 at the 3GPP set ups. -/
@[req "REQ-29274-7.2.2-116"]
def pgwChargingId (p : Procedure) (i : Interface) : Bool := toPgw i && threeGppSetups.contains p

/-- With GTP on S5/S8 it may be on S4 for CAMEL charging at the SGSN. -/
@[req "REQ-29274-7.2.2-117"]
def sgsnChargingId (gtp sgwChange : Bool) (p : Procedure) (i : Interface) : Presence :=
  if i == .s4 && gtp &&
      ([Procedure.pdpContextActivation, .handoverNon3gppToUtran, .relocation .gnGp].contains p ||
        (p == .relocation .rau && sgwChange)) then .may
  else .none

/-- On S2a and S2b at their set ups. -/
@[req "REQ-29274-7.2.2-119"]
def accessChargingId (p : Procedure) (i : Interface) : Bool :=
  fromAccess i && (s2aSetups ++ s2bSetups).contains p

/-- Prohibit Payload Compression may be set on S5, S8 and S4. -/
@[req "REQ-29274-7.2.2-120"
  "REQ-29274-7.2.3-060"]
def payloadCompressionFlag (i : Interface) : Presence :=
  if toPgw i || i == .s4 then .may else .none

/-- A SGW with both IP versions sends both addresses of its user plane endpoint,
on S11-U and on S1-U. -/
@[req "REQ-29274-7.2.2-122"
  "REQ-29274-7.2.3-050"]
def s11uAddresses (supportsBoth : Bool) (ipv4 ipv6 chosen : Nat) : List Nat :=
  if supportsBoth then [ipv4, ipv6] else [chosen]

/-- With one address the MME assumes the other version is not supported. -/
@[req "REQ-29274-7.2.2-123"]
def sgwSupports (ipv4 ipv6 : Option Nat) : Bool × Bool := (ipv4.isSome, ipv6.isSome)

/-- The cause of a bearer marked for removal: accepted (16) when it was handled,
and otherwise the reason. -/
@[req "REQ-29274-7.2.2-126"]
def removalCause (handled : Bool) (reason : Nat) : Nat := if handled then 16 else reason

/-! ## Grouped elements -/

/-- The load control information a list of APNs may sit in. -/
inductive Grouped where
  | apnLoad | apnOverload | other
  deriving DecidableEq, Repr

/-- The APN and Relative Capacity list only appears in the APN level load
information. -/
@[req "REQ-29274-7.2.2-127" "REQ-29274-7.2.3-067" "REQ-29274-7.2.10.1-043" "REQ-29274-7.2.8-066"]
def relativeCapacityAllowed (within : Grouped) : Bool := within == .apnLoad

/-- APN level load names from one to ten APNs. -/
@[req "REQ-29274-7.2.2-128" "REQ-29274-7.2.3-068" "REQ-29274-7.2.10.1-044" "REQ-29274-7.2.8-067"]
def relativeCapacityCountValid (instances : Nat) : Bool := 0 < instances && instances ≤ 10

/-- The APN list only appears in the PGW's overload information. -/
@[req "REQ-29274-7.2.2-131" "REQ-29274-7.2.3-071" "REQ-29274-7.2.10.1-047" "REQ-29274-7.2.8-070"]
def apnListAllowed (within : Grouped) : Bool := within == .apnOverload

/-- APN level overload names from one to ten APNs. -/
@[req "REQ-29274-7.2.2-132" "REQ-29274-7.2.3-072" "REQ-29274-7.2.10.1-048" "REQ-29274-7.2.8-071"]
def apnListCountValid (instances : Nat) : Bool := 0 < instances && instances ≤ 10

/-- A PGW-C/SMF set: its FQDN and, for each member, its address and FQDN. -/
structure PgwSet where
  fqdn : List UInt8
  members : List (Nat × List UInt8)
  deriving DecidableEq

/-- What the PGW Change Info says about the set of the sending PGW-C/SMF: the set
FQDN, and the addresses and FQDNs of the other members. -/
@[req "REQ-29274-7.2.2-133" "REQ-29274-7.2.2-134" "REQ-29274-7.2.2-136"]
def changeInfo (sets : List PgwSet) (own : Nat) :
    Option (List UInt8 × List Nat × List (List UInt8)) :=
  (sets.find? fun s => s.members.any (·.1 == own)).map fun s =>
    let others := s.members.filter (·.1 != own)
    (s.fqdn, others.map (·.1), others.map (·.2))

end FiveGLean.TS29274.CreateSessionResponse
