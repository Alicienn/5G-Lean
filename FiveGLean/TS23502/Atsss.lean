/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: ATSSS, multi-access PDU sessions (clause 4.22)

The rules that decide whether a multi-access (MA) PDU Session is accepted or
upgraded, which user plane resources exist on each access, and the non-3GPP
access path switching.
-/

namespace FiveGLean.TS23502.Atsss

open FiveGLean.Spec

/-- Access of a user plane leg. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- The other access. -/
def Access.other : Access → Access
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

/-- Core network serving a leg; an MA PDU Session may mix EPC and 5GC legs. -/
inductive Core where
  | epc
  | fiveGc
  deriving DecidableEq, Repr

/-- A MA PDU Session may use one access on EPC and the other on 5GC. -/
@[req "REQ-23502-4.22.1-001"]
def validCombination (c3 cN : Core) : Bool := c3 == .fiveGc || cN == .fiveGc

/-- Procedures a UE may start to use ATSSS: MA PDU Session establishment, establishment with
"MA PDU Network-Upgrade Allowed", addition of an access, modification into a MA session. -/
inductive UeProcedure where
  | establishMa
  | establishUpgradeAllowed
  | addResources
  | modifyToMa
  deriving DecidableEq, Repr

/-- The procedures the UE may initiate: none of them in a network without ATSSS support. -/
@[req "REQ-23502-4.22.1-002" "REQ-23502-4.22.1-003" "REQ-23502-4.22.1-004" "REQ-23502-4.22.1-005"]
def allowedUeProcedures (networkSupportsAtsss : Bool) : List UeProcedure :=
  if networkSupportsAtsss then [.establishMa, .establishUpgradeAllowed, .addResources, .modifyToMa]
  else []

/-- A PDU Session Modification asking for a MA session after a move from EPC needs a
network that supports ATSSS. -/
@[req "REQ-23502-4.22.1-006"]
def mayRequestMaByModification (networkSupportsAtsss movedFromEpc : Bool) : Bool :=
  movedFromEpc && (allowedUeProcedures networkSupportsAtsss).contains .modifyToMa

/-- Steering functionalities of a MA PDU Session. -/
structure Atsss where
  ll : Bool
  mptcp : Bool
  mpquicIpUdp : Bool
  mpquicE : Bool
  deriving DecidableEq, Repr

/-- PDU Session type. -/
inductive PduType where
  | ip
  | ethernet
  deriving DecidableEq, Repr

/-- Instructions of the SMF to the UPF for a MA PDU Session. -/
inductive UpfInstruction where
  | measurePerformance
  | activateMptcp
  | activateMpquicIpUdp
  | activateMpquicE
  deriving DecidableEq, Repr

/-- With ATSSS-LL supported, the SMF may instruct the UPF to start performance
measurement. -/
@[req "REQ-23502-4.22.2.1-006"]
def measurementInstruction (a : Atsss) (instruct : Bool) : List UpfInstruction :=
  if a.ll && instruct then [.measurePerformance] else []

/-- For an IP session supporting MPTCP or MPQUIC over IP or UDP, the SMF may instruct the
UPF to activate the supported ones. -/
@[req "REQ-23502-4.22.2.1-007"]
def ipActivation (t : PduType) (a : Atsss) (instruct : Bool) : List UpfInstruction :=
  if t == .ip && instruct then
    (if a.mptcp then [.activateMptcp] else []) ++
    (if a.mpquicIpUdp then [.activateMpquicIpUdp] else [])
  else []

/-- For an Ethernet session supporting MPQUIC-E, the SMF may instruct the UPF to
activate it. -/
@[req "REQ-23502-4.22.2.1-008"]
def ethernetActivation (t : PduType) (a : Atsss) (instruct : Bool) : List UpfInstruction :=
  if t == .ethernet && a.mpquicE && instruct then [.activateMpquicE] else []

/-- Multipath addresses or prefixes of the UE and the proxy information. -/
structure LinkSpecific where
  ueAddresses : List Nat
  proxy : Nat
  deriving DecidableEq, Repr

/-- Measurement Assistance Information. -/
structure MeasurementInfo where
  pmfAddress : Option Nat := none
  deriving DecidableEq, Repr

/-- When the UE indicates the "ATSSS-LL Capability", the SMF may derive the Measurement
Assistance Information. -/
@[req "REQ-23502-4.22.2.1-005"]
def deriveMeasurementInfo (ueAtsssLl derive : Bool) : Option MeasurementInfo :=
  if ueAtsssLl && derive then some {} else none

/-- With ATSSS-LL supported for the session, the SMF may put the addressing of the PMF
in the UPF into the information. -/
@[req "REQ-23502-4.22.2.1-012"]
def withPmfAddress (llSupported include_ : Bool) (pmf : Nat) (info : MeasurementInfo) :
    MeasurementInfo :=
  if llSupported && include_ then { info with pmfAddress := some pmf } else info

/-- With MPTCP supported, the SMF includes the "MPTCP link-specific multipath"
addresses of the UE and the MPTCP proxy information. -/
@[req "REQ-23502-4.22.2.1-013"]
def mptcpParameters (a : Atsss) (mptcp : LinkSpecific) : Option LinkSpecific :=
  if a.mptcp then some mptcp else none

/-- With an MPQUIC functionality supported, the SMF includes the "MPQUIC link-specific
multipath" addresses of the UE and the proxy information of each activated
functionality. -/
@[req "REQ-23502-4.22.2.1-014"]
def mpquicParameters (a : Atsss) (ueAddresses : List Nat) (ipUdpProxy ethernetProxy : Nat) :
    Option (List Nat × List Nat) :=
  if a.mpquicIpUdp || a.mpquicE then
    some (ueAddresses,
      (if a.mpquicIpUdp then [ipUdpProxy] else []) ++
      (if a.mpquicE then [ethernetProxy] else []))
  else none

/-- The MPTCP and MPQUIC link-specific addresses may be the same. -/
@[req "REQ-23502-4.22.2.1-010"]
def mpquicAddresses (shareWithMptcp : Bool) (mptcp own : List Nat) : List Nat :=
  if shareWithMptcp then mptcp else own

/-- One UDP port or MAC address per QoS flow and access for performance measurements. -/
@[req "REQ-23502-4.22.2.1-009"]
def measurementPorts (base : Nat) (flows : List Nat) : List (Nat × Access × Nat) :=
  flows.zipIdx.flatMap fun (f, i) =>
    [(f, .threeGpp, base + 2 * i), (f, .nonThreeGpp, base + 2 * i + 1)]

/-- Inputs of the AMF check of a MA PDU Session request. -/
structure MaRequest where
  registeredBoth : Bool
  allowedOnBoth : Bool
  ladn : Bool
  deriving DecidableEq, Repr

/-- The AMF rejects the MA establishment when the UE is registered over both accesses and
the S-NSSAI is not allowed on both, and for a LADN. -/
@[req "REQ-23502-4.22.2.1-003" "REQ-23502-4.22.2.1-004"]
def amfAcceptsMa (r : MaRequest) : Bool := !(r.registeredBoth && !r.allowedOnBoth) && !r.ladn

/-- LADN requests are always rejected. -/
theorem amf_rejects_ladn (r : MaRequest) (h : r.ladn = true) : amfAcceptsMa r = false := by
  simp [amfAcceptsMa, h]

/-- A UE registered over both accesses requests only an S-NSSAI allowed on both. -/
@[req "REQ-23502-4.22.2.1-002"]
def ueMayRequestSnssai (registeredBoth : Bool) (allowed3gpp allowedNon3gpp : List Nat)
    (snssai : Nat) : Bool :=
  !registeredBoth || (allowed3gpp.contains snssai && allowedNon3gpp.contains snssai)

/-- Namf_Communication_N1N2MessageTransfer of the SMF for a MA session. -/
structure ResourceTransfer where
  maAccepted : Bool
  n2Access : Access
  n2SmInfo : List UInt8
  deriving DecidableEq, Repr

/-- The resource transfers of the SMF: over the access of the request with "MA PDU session
Accepted", then, when the UE is registered over both accesses, one over the other access
without that indication. -/
@[req "REQ-23502-4.22.2.1-011" "REQ-23502-4.22.2.1-015" "REQ-23502-4.22.2.2.1-005"]
def resourceTransfers (over : Access) (registeredBoth : Bool) (n2 n2Other : List UInt8) :
    List ResourceTransfer :=
  ⟨true, over, n2⟩ :: (if registeredBoth then [⟨false, over.other, n2Other⟩] else [])

/-- Home-routed: a V-SMF that received two UL N9 tunnel infos also sends the N2 SM
information with the other access type, so that it is sent over that access. -/
@[req "REQ-23502-4.22.2.2.1-003"]
def vsmfOtherTransfer (ulN9Infos : List Nat) (current : Access) (n2SmInfo : List UInt8) :
    Option (Access × List UInt8) :=
  if ulN9Infos.length == 2 then some (current.other, n2SmInfo) else none

/-- The accept message carries the ATSSS rules derived by the H-SMF and may carry
Measurement Assistance Information. -/
@[req "REQ-23502-4.22.2.2.1-004" "REQ-23502-4.22.2.2.2-003"]
def acceptContents (hsmfRules : List Nat) (info : MeasurementInfo) (includeInfo : Bool) :
    List Nat × Option MeasurementInfo :=
  (hsmfRules, if includeInfo then some info else none)

/-- What the H-SMF does for a home-routed Ethernet MA session when operator
configuration does not allow MPQUIC-E. -/
inductive EthernetChoice where
  | withoutMpquicE
  | rejectSession
  deriving DecidableEq, Repr

/-- Either MPQUIC-E is left out of the ATSSS Capabilities sent to the H-PCF, or the MA
session is not accepted (`none`); other session types are unchanged. -/
@[req "REQ-23502-4.22.2.2.1-002" "REQ-23502-4.22.2.2.2-002"]
def homeRoutedAtsss (t : PduType) (choice : EthernetChoice) (a : Atsss) : Option Atsss :=
  if t == .ethernet then
    match choice with
    | .withoutMpquicE => some { a with mpquicE := false }
    | .rejectSession => none
  else some a

/-- With path switching supported by AMF and UE, the AMF may select a V-SMF and an H-SMF
that support it: one candidate list per role, (SMF, supports switching). -/
@[req "REQ-23502-4.22.2.2.2-001"]
def switchingSmfCandidates (amfSupports ueSupports prefer : Bool)
    (roles : List (List (Nat × Bool))) : List (List (Nat × Bool)) :=
  if amfSupports && ueSupports && prefer then roles.map (·.filter (·.2)) else roles

/-- An AMF that supports switching with two N2 connections for non-3GPP access may
select a V-SMF that supports it. -/
@[req "REQ-23502-4.22.2.2.2-008"]
def switchingVsmfCandidates (amfSupportsTwoN2 prefer : Bool) (vsmfs : List (Nat × Bool)) :
    List (Nat × Bool) :=
  if amfSupportsTwoN2 && prefer then vsmfs.filter (·.2) else vsmfs

/-- The AMF tells the V-SMF that the UE supports path switching when both do. -/
@[req "REQ-23502-4.22.2.2.2-009"]
def amfTellsVsmf (amfSupports ueIndicated : Bool) : Option Bool :=
  if amfSupports && ueIndicated then some true else none

/-- After establishment on one access, the UE requests the second with the same PDU Session
ID and "MA PDU Request". -/
structure SecondLeg where
  pduSessionId : Nat
  maRequest : Bool
  pathSwitching : Bool
  deriving DecidableEq, Repr

/-- The request on the other access. -/
@[req "REQ-23502-4.22.2.2.2-006" "REQ-23502-4.22.2.2.2-007"]
def secondLeg (id : Nat) (supportsSwitching : Bool) : SecondLeg :=
  ⟨id, true, supportsSwitching⟩

/-- The second leg keeps the identity of the session. -/
theorem secondLeg_id (id : Nat) (b : Bool) : (secondLeg id b).pduSessionId = id := rfl

/-- After a successful establishment on one access only, the UE initiates the procedure
again over the other access, with the same PDU Session ID. -/
@[req "REQ-23502-4.22.2.2.2-004" "REQ-23502-4.22.2.2.2-005" "REQ-23502-4.22.3.4-005"]
def secondEstablishment (established : List Access) (id : Nat) (supportsSwitching : Bool) :
    Option (Access × SecondLeg) :=
  match established with
  | [a] => some (a.other, secondLeg id supportsSwitching)
  | _ => none

/-- User plane tunnels of a home-routed MA session: with two V-UPFs both legs use N9, else
the non-3GPP leg reaches the H-UPF directly. -/
structure Tunnels where
  n3 : Nat
  n9 : Nat
  deriving DecidableEq, Repr

/-- Tunnels established after the second leg. -/
@[req "REQ-23502-4.22.2.2.2-013"]
def tunnels (bothViaVupf : Bool) : Tunnels := if bothViaVupf then ⟨2, 2⟩ else ⟨2, 1⟩

/-- The new UL N9 tunnel CN information is allocated by the H-SMF or by the H-UPF. -/
@[req "REQ-23502-4.22.2.2.2-010"]
def n9TunnelAllocation (byHsmf : Bool) (teid : Nat) : String × Nat :=
  (if byHsmf then "H-SMF" else "H-UPF", teid)

/-- A V-SMF that supports non-3GPP path switching says so in the accept message. -/
@[req "REQ-23502-4.22.2.2.2-011"]
def acceptSwitchingSupport (vsmfSupports : Bool) : Option Bool :=
  if vsmfSupports then some true else none

/-- A PDU Session Establishment Accept of a MA session, with the ATSSS rules that it may
carry. -/
structure MaAccept where
  maSessionId : Nat
  updatedRules : Option (List Nat)
  deriving DecidableEq, Repr

/-- The later accept message that the UE receives for the MA session may contain updated
ATSSS rules: (receiver, message). -/
@[req "REQ-23502-4.22.2.2.2-012" "REQ-23502-4.22.7-002"]
def laterAccept (maSessionId : Nat) (updated : Option (List Nat)) : String × MaAccept :=
  ("UE", { maSessionId, updatedRules := updated })

/-- Legs of a MA session, each on EPC or 5GC. -/
structure Legs where
  threeGpp : Option Core
  nonThreeGpp : Option Core
  deriving DecidableEq, Repr

/-- Set the leg of an access. -/
def Legs.set (l : Legs) (a : Access) (c : Option Core) : Legs :=
  match a with
  | .threeGpp => { l with threeGpp := c }
  | .nonThreeGpp => { l with nonThreeGpp := c }

/-- Leg of an access. -/
def Legs.get (l : Legs) : Access → Option Core
  | .threeGpp => l.threeGpp
  | .nonThreeGpp => l.nonThreeGpp

/-- A MA session may be extended over an access by a PDN Connection in EPC. -/
@[req "REQ-23502-4.22.2.3.1-002" "REQ-23502-4.22.2.4.1-002"]
def extendWithPdn (l : Legs) (a : Access) : Legs := l.set a (some .epc)

/-- Extension on one access leaves the other leg unchanged. -/
theorem extendWithPdn_other (l : Legs) (a : Access) :
    (extendWithPdn l a).get a.other = l.get a.other := by
  cases a <;> rfl

/-- Where supported and allowed in UE and network, ATSSS may be provided with one access
to EPC and the other to 5GC (either way). -/
@[req "REQ-23502-4.22.2.3.1-001" "REQ-23502-4.22.2.4.1-001"]
def mayProvideAtsss (supportedAndAllowed : Bool) (l : Legs) : Bool :=
  supportedAndAllowed &&
    ((l.threeGpp == some .epc && l.nonThreeGpp == some .fiveGc) ||
      (l.threeGpp == some .fiveGc && l.nonThreeGpp == some .epc))

/-- ATSSS rules may be provided via the EPC. -/
@[req "REQ-23502-4.22.2.3.1-004" "REQ-23502-4.22.2.4.1-004"]
def atsssRulesPath (viaEpc : Bool) (rules : List Nat) : Core × List Nat :=
  (if viaEpc then .epc else .fiveGc, rules)

/-- When the session moves to EPS, the SMF releases the non-3GPP access or not
according to whether the UE supports a 3GPP leg over EPC. -/
@[req "REQ-23502-4.22.2.3.1-005"]
def nonThreeGppOnEps (ueSupportsEpcLeg : Bool) (l : Legs) : Legs :=
  if ueSupportsEpcLeg then l else l.set .nonThreeGpp none

/-- MPQUIC-E may be enabled if the session does not support EPS interworking; MPTCP and
MPQUIC over IP are not used with a leg on EPS. -/
@[req "REQ-23502-4.22.2.3.1-007"]
def epsAtsss (interworking : Bool) (a : Atsss) : Atsss :=
  { a with mptcp := false, mpquicIpUdp := false, mpquicE := a.mpquicE && !interworking }

/-- For an Ethernet session, one option of the PGW-C+SMF is to leave MPQUIC-E out of the
capabilities: only ATSSS-LL may then be enabled. -/
@[req "REQ-23502-4.22.2.3.1-006" "REQ-23502-4.22.2.3.2-007"]
def withoutMpquicE (t : PduType) (a : Atsss) : Atsss :=
  if t == .ethernet then { ll := a.ll, mptcp := false, mpquicIpUdp := false, mpquicE := false }
  else a

/-- The PMF protocol may run over any user plane connection of the session. -/
@[req "REQ-23502-4.22.2.3.1-008" "REQ-23502-4.22.2.4.1-005"]
def pmfConnections (l : Legs) : List (Access × Core) :=
  (l.threeGpp.toList.map (Access.threeGpp, ·)) ++ (l.nonThreeGpp.toList.map (Access.nonThreeGpp, ·))

/-- With a PDN Connection on EPS there may be one user plane tunnel per access between
the AN and the PGW-U+UPF. -/
@[req "REQ-23502-4.22.2.3.3-001" "REQ-23502-4.22.2.4.3-001"]
def tunnelsPerAccess (l : Legs) (teid : Access → Nat) : List (Access × Nat) :=
  (pmfConnections l).map fun c => (c.1, teid c.1)

/-- By operator configuration several QoS flows may map to one EPS bearer. -/
@[req "REQ-23502-4.22.2.3.3-002"]
def flowsOfBearer (configuration : Nat → Nat) (qfis : List Nat) (ebi : Nat) : List Nat :=
  qfis.filter (configuration · == ebi)

/-- The UE treats uplink traffic sent via EPC with the EPS QoS information and uplink
traffic sent via 5GC with the 5G QoS rules. -/
@[req "REQ-23502-4.22.2.3.3-003"]
def uplinkTreatment {Packet Out : Type} (epsQos fiveGQos : Packet → Out) (via : Core)
    (p : Packet) : Out :=
  match via with
  | .epc => epsQos p
  | .fiveGc => fiveGQos p

/-- The UPF treats downlink traffic by the N4 rules received from the PGW-C+SMF:
(flow, rule). -/
@[req "REQ-23502-4.22.2.3.3-004"]
def downlinkTreatment (fromSmf : List (Nat × Nat)) (flow : Nat) : Option Nat :=
  fromSmf.lookup flow

/-- The AMF selects the SMF from the SMF data of the UE context in the UDM for the PDU
Session ID: (PDU Session ID, SMF). -/
@[req "REQ-23502-4.22.2.4.2-003"]
def smfFromUeContext (ueContext : List (Nat × Nat)) (pduSessionId : Nat) : Option Nat :=
  ueContext.lookup pduSessionId

/-- The ePDG selects the PGW-C/SMF whose identity the 3GPP AAA server provided. -/
@[req "REQ-23502-4.22.2.4.2-006"]
def epdgSelectsPgw (fromAaa : Nat) (pgws : List Nat) : Option Nat :=
  pgws.find? (· == fromAaa)

/-- Where the UE is when it adds resources. -/
structure UeState where
  registeredEpcNon3gpp : Bool
  attachedEpc3gpp : Bool
  deriving DecidableEq, Repr

/-- How the UE adds the other leg. -/
inductive AddMessage where
  | pduSessionMaRequest
  | pdnConnection (access : Access) (handover : Bool)
  | none
  deriving DecidableEq, Repr

/-- A UE registered to 5GC adds non-3GPP resources with a PDU Session Establishment with
"MA PDU Request"; a UE registered over non-3GPP access in EPC does not add an EPC leg. -/
@[req "REQ-23502-4.22.2.3.2-002" "REQ-23502-4.22.2.3.2-003"]
def addThreeGppLeg (s : UeState) (toEpc : Bool) : AddMessage :=
  if s.registeredEpcNon3gpp then .none
  else if toEpc then .pdnConnection .threeGpp true
  else .pduSessionMaRequest

/-- At most one EPC leg is requested when the other leg is already on EPC. -/
theorem no_second_epc_leg (s : UeState) (h : s.registeredEpcNon3gpp = true) :
    addThreeGppLeg s true = .none := by simp [addThreeGppLeg, h]

/-- While the UE is in EPC over both accesses it adds no further EPC leg. -/
@[req "REQ-23502-4.22.2.4.2-011"]
def addNon3gppLeg (s : UeState) (toEpc : Bool) : AddMessage :=
  if s.attachedEpc3gpp && toEpc then .none
  else if toEpc then .pdnConnection .nonThreeGpp false
  else .pduSessionMaRequest

/-- A UE attached in E-UTRAN/EPC triggers no PDN Connection to add an E-UTRAN/EPC
access, and likewise for non-3GPP access in EPC. -/
@[req "REQ-23502-4.22.2.4.2-004"]
def mayTriggerPdn (access : Access) (attachedEutran registeredNon3gppEpc : Bool) : Bool :=
  match access with
  | .threeGpp => !attachedEutran
  | .nonThreeGpp => !registeredNon3gppEpc

/-- A request of the UE that adds an access. -/
structure AddRequest where
  over : Access
  pduSessionId : Nat
  maRequest : Bool
  handover : Bool
  ipAddress : Option Nat
  atsssCapabilities : Option Atsss
  deriving DecidableEq, Repr

/-- A UE registered to 5GC that wants 3GPP resources sends a PDU Session Establishment
Request over that access with "MA PDU Request". -/
@[req "REQ-23502-4.22.2.4.2-002"]
def fiveGcAddRequest (registeredTo5gc wants : Bool) (pduSessionId : Nat) :
    Option (String × AddRequest) :=
  if registeredTo5gc && wants then
    some ("PDU Session Establishment Request",
      ⟨.threeGpp, pduSessionId, true, false, none, none⟩)
  else none

/-- A UE registered to EPC that wants resources over an access sends a PDN Connection
Establishment Request over it: over 3GPP access with "handover", "MA PDU Request" and the
PDU Session ID; over non-3GPP access with the IP address, "MA PDU Request", the ATSSS
capabilities and the PDU Session ID. -/
@[req "REQ-23502-4.22.2.3.2-004" "REQ-23502-4.22.2.4.2-005"]
def epcAddRequest (registeredToEpc wants : Bool) (over : Access) (pduSessionId ip : Nat)
    (capabilities : Atsss) : Option (String × AddRequest) :=
  if registeredToEpc && wants then
    some ("PDN Connection Establishment Request",
      match over with
      | .threeGpp => ⟨.threeGpp, pduSessionId, true, true, none, none⟩
      | .nonThreeGpp => ⟨.nonThreeGpp, pduSessionId, true, false, some ip, some capabilities⟩)
  else none

/-- PDN type of the added leg: without the Ethernet type in EPS, the UE may use a non-IP
PDN Connection for an Ethernet MA session. -/
@[req "REQ-23502-4.22.2.3.2-005"]
def addedLegPdnType (t : PduType) (ethernetInEps useNonIp : Bool) : String :=
  match t with
  | .ethernet => if !ethernetInEps && useNonIp then "non-IP" else "Ethernet"
  | .ip => "IP"

/-- When a non-IP PDN Connection carries the leg of an Ethernet session, UE and SMF both
associate it as an Ethernet PDU Session: (connections of the UE, connections of the SMF). -/
@[req "REQ-23502-4.22.2.3.2-006"]
def associateNonIp (nonIpForEthernet : Bool) (ue smf : List (Nat × PduType)) (connection : Nat) :
    List (Nat × PduType) × List (Nat × PduType) :=
  if nonIpForEthernet then ((connection, .ethernet) :: ue, (connection, .ethernet) :: smf)
  else (ue, smf)

/-- With one leg on EPS the 3GPP leg may use EN-DC (on EPC) or Dual Connectivity (on
5GC). -/
@[req "REQ-23502-4.22.2.3.2-008" "REQ-23502-4.22.2.4.2-007"]
def dualConnectivityFor (l : Legs) : Option String :=
  match l.threeGpp, l.nonThreeGpp with
  | some .epc, some .fiveGc => some "EN-DC"
  | some .fiveGc, some .epc => some "Dual Connectivity"
  | _, _ => none

/-- Depending on the RAT types of the UE, the 3GPP leg may be handed over to the other
core. -/
@[req "REQ-23502-4.22.2.3.2-009" "REQ-23502-4.22.2.4.2-008"]
def handOverThreeGppLeg (supportsEutranEpc supportsNgRan5gc handOver : Bool) (target : Core)
    (l : Legs) : Legs :=
  if handOver &&
      ((target == .epc && supportsEutranEpc) || (target == .fiveGc && supportsNgRan5gc)) then
    l.set .threeGpp (some target)
  else l

/-- A UE supporting both may have the 3GPP resources moved between the two cores. -/
@[req "REQ-23502-4.22.2.3.2-010" "REQ-23502-4.22.2.4.2-009"]
def moveThreeGppResources (supportsEutranEpc supportsNgRan5gc move : Bool) (l : Legs) : Legs :=
  if supportsEutranEpc && supportsNgRan5gc && move then
    l.set .threeGpp (l.threeGpp.map fun c => match c with | .epc => .fiveGc | .fiveGc => .epc)
  else l

/-- With both legs on EPC and not allowed by operator policy, the SMF+PGW-C may release
either access. -/
@[req "REQ-23502-4.22.2.4.2-010" "REQ-23502-4.22.6.2.1-003" "REQ-23502-4.22.6.2.2-003"]
def releaseAfterMoveToEps (bothEpcAllowed : Bool) (release : Option Access) (l : Legs) : Legs :=
  match release with
  | some a =>
      if !bothEpcAllowed && l.threeGpp == some .epc && l.nonThreeGpp == some .epc then l.set a none
      else l
  | none => l

/-- The UE may ask for an upgrade when the 5GC is ATSSS capable and nothing mandates a
single access. -/
@[req "REQ-23502-4.22.3.2-001"]
def upgradeIndication (atsssCapable5gc singleAccessMandated : Bool) : Bool :=
  atsssCapable5gc && !singleAccessMandated

/-- The network may decide to turn the single-access session requested by an ATSSS
capable UE into a MA session when nothing in the UE or locally mandates a single
access. -/
@[req "REQ-23502-4.22.3.1-001"]
def networkMayUpgrade (ueAtsssCapable singleAccessRequested singleAccessMandated
    decide_ : Bool) : Bool :=
  ueAtsssCapable && singleAccessRequested && !singleAccessMandated && decide_

/-- The indication means that the session may be converted if the network wants to. -/
@[req "REQ-23502-4.22.3.2-002"]
def mayConvert (indication networkWants : Bool) : Bool := indication && networkWants

/-- PDU Session Establishment of the UE that may allow an upgrade. -/
structure UeEstablishment where
  requestType : String
  upgradeAllowed : Bool
  capabilities : Option Atsss
  deriving DecidableEq, Repr

/-- The request type is "initial request". In an ATSSS capable PLMN and with no single
access mandated, the UE may add "MA PDU Network-Upgrade Allowed" and its ATSSS
Capabilities. -/
@[req "REQ-23502-4.22.3.3-001" "REQ-23502-4.22.3.4-001"]
def ueEstablishment (atsssCapablePlmn singleAccessMandated include_ : Bool)
    (capabilities : Atsss) : UeEstablishment :=
  let allow := atsssCapablePlmn && !singleAccessMandated && include_
  { requestType := "initial request", upgradeAllowed := allow,
    capabilities := if allow then some capabilities else none }

/-- An AMF that receives the indication may select an SMF, or a V-SMF and an H-SMF, that
support MA PDU sessions: one candidate list per role, (SMF, supports MA). -/
@[req "REQ-23502-4.22.3.2-003" "REQ-23502-4.22.3.3-002" "REQ-23502-4.22.3.4-002"]
def maSmfCandidates (indication prefer : Bool) (roles : List (List (Nat × Bool))) :
    List (List (Nat × Bool)) :=
  if indication && prefer then roles.map (·.filter (·.2)) else roles

/-- The AMF forwards the indication only for an S-NSSAI allowed on both accesses and not for
a LADN, together with whether the UE is registered on both. -/
@[req "REQ-23502-4.22.3.2-004" "REQ-23502-4.22.3.2-005" "REQ-23502-4.22.3.2-006"
  "REQ-23502-4.22.3.3-004"]
def amfForwardUpgrade (indicated : Bool) (r : MaRequest) : Option Bool :=
  if indicated && r.allowedOnBoth && !r.ladn then some r.registeredBoth else none

/-- No indication is forwarded for an S-NSSAI not allowed on both accesses. -/
@[req "REQ-23502-4.22.3.3-003"]
theorem amfForwardUpgrade_nssai (r : MaRequest) (h : r.allowedOnBoth = false) :
    amfForwardUpgrade true r = none := by simp [amfForwardUpgrade, h]

/-- Inputs of the SMF decision to upgrade. -/
structure UpgradeInputs where
  indicationFromAmf : Bool
  capabilities : Bool
  dynamicPcc : Bool
  subscriptionAllows : Bool
  operatorPolicy : Bool
  wantsOffload : Bool
  deriving DecidableEq, Repr

/-- The SMF converts to MA only with the indication from the AMF, not under dynamic PCC, and
by operator policy and subscription. -/
@[req "REQ-23502-4.22.3.2-007" "REQ-23502-4.22.3.2-008" "REQ-23502-4.22.3.2-009"]
def smfUpgrade (i : UpgradeInputs) : Bool :=
  i.indicationFromAmf && !i.dynamicPcc && i.subscriptionAllows && i.operatorPolicy &&
    i.wantsOffload

/-- The H-SMF decides on the same conditions. -/
@[req "REQ-23502-4.22.3.3-005" "REQ-23502-4.22.3.3-006" "REQ-23502-4.22.3.4-003"
  "REQ-23502-4.22.3.4-004"]
def hsmfUpgrade (i : UpgradeInputs) : Bool := smfUpgrade i

/-- Without the indication from the AMF nothing is converted, even when the UE sent ATSSS
capabilities. -/
@[req "REQ-23502-4.22.3.3-007"]
theorem smfUpgrade_needs_indication (i : UpgradeInputs) (h : i.indicationFromAmf = false) :
    smfUpgrade i = false := by simp [smfUpgrade, h]

/-- The PMF attributes a measurement packet to the access it was sent on:
(packet, access). -/
@[req "REQ-23502-4.22.4-001"]
def accessOfMeasurement (sent : List (Nat × Access)) (reply : Nat) : Option Access :=
  sent.lookup reply

/-- The UPF records the round trip time against the N3 or N9 tunnel:
(tunnel, round trip time). -/
@[req "REQ-23502-4.22.4-002"]
def recordRtt (table : List (Nat × Nat)) (tunnel rtt : Nat) : List (Nat × Nat) :=
  (tunnel, rtt) :: table.filter (·.1 != tunnel)

/-- The UPF uses the access availability report to choose the access of downlink
packets. -/
@[req "REQ-23502-4.22.5-001"]
def downlinkByReport (available : Access → Bool) (preferred : Access) : Option Access :=
  if available preferred then some preferred
  else if available preferred.other then some preferred.other
  else none

/-- With an established MA session in redundant steering mode, the UPF may suspend
traffic duplication by a request over any available access. -/
@[req "REQ-23502-4.22.5A-001"]
def pmfSuspendDuplication (established redundant suspend : Bool) (via : Access)
    (available : Access → Bool) : Option (String × Access) :=
  if established && redundant && suspend && available via then
    some ("PMF-Suspend Duplication Request", via)
  else none

/-- The UPF may resume duplication by a request over any available access. -/
@[req "REQ-23502-4.22.5A-002"]
def pmfResumeDuplication (resume : Bool) (via : Access) (available : Access → Bool) :
    Option (String × Access) :=
  if resume && available via then some ("PMF-Resume Duplication Request", via) else none

/-- With UE and network supporting a 3GPP leg on EPC, the SMF keeps the non-3GPP
resources in 5GC and uses the PDN Connection as 3GPP leg. -/
@[req "REQ-23502-4.22.6.2.1-001" "REQ-23502-4.22.6.2.2-001"]
def keepNonThreeGppOnMove (supported : Bool) (l : Legs) : Legs :=
  if supported then l.set .threeGpp (some .epc) else l

/-- Without N26, when the MA session is established in both accesses and UE and network support
a 3GPP leg on EPC, the UE includes "MA PDU
Request" and the PDU Session ID in the PCO and the SMF keeps the non-3GPP resources in 5GC,
using the PDN Connection as 3GPP leg: (PCO, legs). -/
@[req "REQ-23502-4.22.6.2.5-001" "REQ-23502-4.22.6.2.5-002"]
def moveWithoutN26 (supported : Bool) (pduSessionId : Nat) (l : Legs) :
    Option (String × Nat) × Legs :=
  if supported && l.threeGpp.isSome && l.nonThreeGpp.isSome then
    (some ("MA PDU Request", pduSessionId), l.set .threeGpp (some .epc))
  else (none, l)

/-- With the 3GPP leg on 5GC and the non-3GPP leg on EPC, supported by UE and network, the
SMF may keep the MA session on a move to EPS. -/
@[req "REQ-23502-4.22.6.2.1-002" "REQ-23502-4.22.6.2.2-002"]
def mayKeepMaOnEps (movedToEps supportsNonThreeGppEpc keep : Bool) (l : Legs) : Bool :=
  keep && movedToEps && supportsNonThreeGppEpc && l.threeGpp == some .fiveGc &&
    l.nonThreeGpp == some .epc

/-- While on EPC over both accesses the UE adds no further EPC leg. -/
@[req "REQ-23502-4.22.6.2.1-004" "REQ-23502-4.22.6.2.2-004"]
def mayAddEpcLeg (l : Legs) : Bool := !(l.threeGpp == some .epc && l.nonThreeGpp == some .epc)

/-- A MA request for an S-NSSAI not allowed on both accesses of the same PLMN is rejected,
and an upgrade indication is then not forwarded. -/
@[req "REQ-23502-4.22.6.3-002"]
def onModifyToMa (maRequest upgradeAllowed allowedOnBoth samePlmnBoth : Bool) :
    Except String Bool :=
  if samePlmnBoth && !allowedOnBoth then
    if maRequest then .error "rejected" else .ok false
  else .ok upgradeAllowed

/-- An AMF that receives the upgrade indication may send it to the SMF. -/
@[req "REQ-23502-4.22.6.3-001"]
def amfSendsIndication (received send : Bool) : Bool := received && send

/-- An SMF that changes the session to MA includes the ATSSS rules in the command and may
also include Measurement Assistance Information. -/
@[req "REQ-23502-4.22.6.3-003"]
def modificationCommand (changeToMa : Bool) (rules : List Nat) (info : MeasurementInfo)
    (includeInfo : Bool) : Option (List Nat × Option MeasurementInfo) :=
  if changeToMa then some (rules, if includeInfo then some info else none) else none

/-- With different PLMNs, or without a non-3GPP registration, the UE may add the second
access over non-3GPP access once it is registered there. -/
@[req "REQ-23502-4.22.6.3-004"]
def mayAddSecondLater (differentPlmns registeredBefore registeredNow : Bool) : Bool :=
  (differentPlmns || !registeredBefore) && registeredNow

/-- User plane resources per access of an established MA session. -/
structure Resources where
  contexts : List Access
  active : List Access
  deriving DecidableEq, Repr

/-- An SMF with a context already on the access keeps it and reactivates the resources. -/
@[req "REQ-23502-4.22.7-003"]
def addResources (r : Resources) (a : Access) : Resources :=
  { contexts := if r.contexts.contains a then r.contexts else r.contexts ++ [a],
    active := if r.active.contains a then r.active else r.active ++ [a] }

/-- Existing SM contexts are never released by a new establishment. -/
theorem addResources_keeps (r : Resources) (a b : Access) (h : b ∈ r.contexts) :
    b ∈ (addResources r a).contexts := by
  unfold addResources
  simp only
  split
  · exact h
  · exact List.mem_append_left _ h

/-- A UE that wants resources over an access of the MA session that has none initiates a
PDU Session Establishment over that access. -/
@[req "REQ-23502-4.22.7-001"]
def ueAddsResources (established : List Access) (wants : Bool) (over : Access) :
    Option (String × Access) :=
  if wants && !established.contains over then
    some ("UE Requested PDU Session Establishment", over)
  else none

/-- Procedures used to reactivate or deactivate resources. -/
@[req "REQ-23502-4.22.7-004" "REQ-23502-4.22.7-005" "REQ-23502-4.22.7-006"]
def procedureFor (byUe deactivate : Bool) : String :=
  if deactivate then "CN-initiated UP deactivation"
  else if byUe then "Registration or Service Request"
  else "Network Triggered Service Request"

/-- Resources over 3GPP access are not set up unless it can enforce the required UP
security, even when already established over non-3GPP access. -/
@[req "REQ-23502-4.22.7-007"]
def mayEstablish (a : Access) (securityRequired accessCanEnforce : Bool) : Bool :=
  !(a == .threeGpp && securityRequired && !accessCanEnforce)

/-- The rules of a MA session that a modification updates: ATSSS rules, N4 rules or both. -/
structure MaRuleUpdate where
  atsssRules : Option (List Nat) := none
  n4Rules : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The SMF (or H-SMF) may update the ATSSS rules, the N4 rules or both, derived from the
updated PCC rules; without updated PCC rules nothing changes. -/
@[req "REQ-23502-4.22.8.2-001" "REQ-23502-4.22.8.3-001"]
def updateRulesFromPcc (updatedPcc : Option (List Nat)) (atsssOf n4Of : List Nat → List Nat)
    (updateAtsss updateN4 : Bool) : MaRuleUpdate :=
  match updatedPcc with
  | some pcc =>
      { atsssRules := if updateAtsss then some (atsssOf pcc) else none,
        n4Rules := if updateN4 then some (n4Of pcc) else none }
  | none => {}

/-- A UPF that cannot send GBR traffic over the current access sends an Access
Availability report. -/
@[req "REQ-23502-4.22.8.2-002" "REQ-23502-4.22.8.3-002"]
def accessAvailabilityReport (canSendGbr : Access → Bool) (current : Access) :
    Option (String × Access) :=
  if canSendGbr current then none else some ("Access Availability report", current)

/-- On that report the SMF may move the GBR QoS Flow to the other access. -/
@[req "REQ-23502-4.22.8.2-003" "REQ-23502-4.22.8.3-003"]
def moveGbrFlow (reportReceived move : Bool) (current : Access) : Access :=
  if reportReceived && move then current.other else current

/-- After deciding to move the GBR QoS Flow the SMF may send updated N4 rules to the UPF:
(receiver, rules). -/
@[req "REQ-23502-4.22.8.2-004"]
def gbrRulesUpdate (moved send : Bool) (n4Rules : List Nat) : Option (String × List Nat) :=
  if moved && send then some ("UPF", n4Rules) else none

/-- The SMF may use the Steering Mode to determine the target access. -/
@[req "REQ-23502-4.22.9.4-001"]
def targetAccess (considerSteeringMode : Bool) (bySteeringMode otherwise : Access) : Access :=
  if considerSteeringMode then bySteeringMode else otherwise

/-- In a secondary re-authentication the SMF may give the target access of the N1 NAS
message. -/
@[req "REQ-23502-4.22.9.4-002"]
def reauthenticationTransfer (indicate : Bool) (target : Access) (n1 : List UInt8) :
    Option Access × List UInt8 :=
  (if indicate then some target else none, n1)

/-- Reaction of the AMF when the UE is unreachable over the requested access. -/
inductive Unreachable where
  | notifyUnreachable
  | rejectRequest
  deriving DecidableEq, Repr

/-- Over 3GPP access the AMF notifies that the UE is unreachable; over non-3GPP access it
rejects the request. -/
@[req "REQ-23502-4.22.9.4-003" "REQ-23502-4.22.9.4-005"]
def onUnreachable : Access → Unreachable × Access
  | .threeGpp => (.notifyUnreachable, .threeGpp)
  | .nonThreeGpp => (.rejectRequest, .nonThreeGpp)

/-- When the UE is unreachable over the access, the (H-)SMF tells the anchor UPF by an N4
Session Modification that the resources on it are unavailable. -/
@[req "REQ-23502-4.22.9.4-004" "REQ-23502-4.22.9.4-006"]
def anchorUpfUnavailable (unreachable : Bool) (access : Access) : Option (String × Access) :=
  if unreachable then some ("N4 Session Modification", access) else none

/-- Conditions of a non-3GPP access path switch. -/
structure Switch where
  ueSupports : Bool
  networkSupports : Bool
  samePlmn : Bool
  oldUpUsable : Bool
  deriving DecidableEq, Repr

/-- A path switch needs support of UE and network and the same PLMN; it does not depend on
the SMF. -/
@[req "REQ-23502-4.22.9.5-001" "REQ-23502-4.22.9.5-002" "REQ-23502-4.22.9.5-006"]
def maySwitch (s : Switch) : Bool := s.ueSupports && s.networkSupports && s.samePlmn

/-- The "using old AN resources" indication is given only while the old user plane can still
be used. -/
@[req "REQ-23502-4.22.9.5-004" "REQ-23502-4.22.9.5-005"]
def oldResourcesIndication (s : Switch) : Bool := maySwitch s && s.oldUpUsable

/-- A switch to another PLMN never happens. -/
theorem no_switch_across_plmn (s : Switch) (h : s.samePlmn = false) : maySwitch s = false := by
  simp [maySwitch, h]

/-- The sessions reactivated may be both MA and single-access PDU Sessions. -/
@[req "REQ-23502-4.22.9.5-003"]
def reactivatedSessions (wantedMa wantedSingleAccess : List Nat) : List Nat :=
  wantedMa ++ wantedSingleAccess

/-- Steps of the AMF around the old non-3GPP access. -/
inductive SwitchStep where
  | releaseUserPlane (pduSessionId : Nat)
  | releaseOldContext
  | registerOnNew
  deriving DecidableEq, Repr

/-- Unless the release is delayed (UE indication, two N2 connections at the AMF and SMF
support), the AMF may release the old access before the registration on the new one, after
telling the SMF to release the activated user plane resources. -/
@[req "REQ-23502-4.22.9.5-007" "REQ-23502-4.22.9.5-008"]
def pathSwitchSteps (ueIndication amfTwoN2 smfSupports releaseFirst : Bool)
    (activated : List Nat) : List SwitchStep :=
  if !(ueIndication && amfTwoN2 && smfSupports) && releaseFirst then
    activated.map .releaseUserPlane ++ [.releaseOldContext, .registerOnNew]
  else [.registerOnNew]

/-- Only activated sessions are released; the SMF is not asked to deactivate the others. -/
@[req "REQ-23502-4.22.9.5-014"]
def releaseOld (sessions : List (Nat × Bool)) : List Nat :=
  (sessions.filter (·.2)).map (·.1)

/-- The SMF may ask for user plane resources for pending downlink data before the path
switching has finished. -/
@[req "REQ-23502-4.22.9.5-009"]
def requestDuringSwitch (pendingDownlink switchFinished request : Bool) : Bool :=
  pendingDownlink && !switchFinished && request

/-- The AMF may then reject the transfer as temporarily rejected. -/
@[req "REQ-23502-4.22.9.5-010"]
def amfTemporaryReject (switchOngoing reject : Bool) : Option String :=
  if switchOngoing && reject then some "temporarily rejected" else none

/-- The SMF waits with a guard timer after a temporary rejection. -/
inductive SmfState where
  | idle
  | waiting (guardTimer : Nat)
  | reinvoked
  deriving DecidableEq, Repr

/-- Events seen by the SMF. -/
inductive SmfEvent where
  | pendingData
  | temporaryReject
  | amfMessage
  deriving DecidableEq, Repr

/-- A temporary rejection starts the guard timer; a message from an AMF makes the SMF
invoke again. -/
@[req "REQ-23502-4.22.9.5-011" "REQ-23502-4.22.9.5-012"]
def smfStep (timer : Nat) : SmfState → SmfEvent → SmfState
  | _, .temporaryReject => .waiting timer
  | .waiting _, .amfMessage => .reinvoked
  | s, _ => s

/-- The network may release one access, for example on deregistration over it or when the
S-NSSAI is no longer allowed on it. -/
@[req "REQ-23502-4.22.10.1-001"]
def accessToRelease (access : Access) (deregistered : List Access) (allowed : Access → Bool) :
    Option Access :=
  if deregistered.contains access || !allowed access then some access else none

/-- A release over one access names the access and omits "skip indicator" (`false`). -/
@[req "REQ-23502-4.22.10.2-001" "REQ-23502-4.22.10.2-002"]
def releaseAccess (r : Resources) (a : Access) : Resources × Option Access × Bool :=
  ({ contexts := r.contexts.filter (· != a), active := r.active.filter (· != a) },
    some a, false)

/-- The V-AMF may ask for the release with Nsmf_PDUSession_UpdateSMContext, naming the
access. -/
@[req "REQ-23502-4.22.10.3-001" "REQ-23502-4.22.10.3-002"]
def vamfReleaseRequest (needed invoke : Bool) (access : Access) : Option (String × Access) :=
  if needed && invoke then some ("Nsmf_PDUSession_UpdateSMContext", access) else none

/-- The N1N2 transfer of a V-SMF releasing one access. -/
structure ReleaseTransfer where
  access : Access
  skipIndicator : Bool
  deriving DecidableEq, Repr

/-- The V-SMF names the access in Nsmf_PDUSession_Update. -/
@[req "REQ-23502-4.22.10.3-003"]
def vsmfUpdateRequest (access : Access) : String × Access :=
  ("Nsmf_PDUSession_Update", access)

/-- When releasing one access, the V-SMF does not include "skip indicator". -/
@[req "REQ-23502-4.22.10.3-004"]
def vsmfReleaseTransfer (access : Access) : ReleaseTransfer := ⟨access, false⟩

end FiveGLean.TS23502.Atsss
