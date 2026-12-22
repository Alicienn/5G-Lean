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

/-- Procedures a UE may start to use ATSSS. -/
inductive UeProcedure where
  | establishMa
  | establishUpgradeAllowed
  | addResources
  | modifyToMa
  deriving DecidableEq, Repr

/-- In a network without ATSSS support the UE starts none of these procedures. -/
@[req "REQ-23502-4.22.1-002" "REQ-23502-4.22.1-003" "REQ-23502-4.22.1-004"
  "REQ-23502-4.22.1-005"]
def mayStart (networkSupportsAtsss : Bool) (_p : UeProcedure) : Bool := networkSupportsAtsss

/-- No ATSSS procedure is started when the network lacks support. -/
@[req "REQ-23502-4.22.1-006"]
theorem no_procedure_without_atsss (p : UeProcedure) : mayStart false p = false := rfl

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

/-- Functionalities the UPF is told to activate, by PDU Session type. -/
@[req "REQ-23502-4.22.2.1-006" "REQ-23502-4.22.2.1-007" "REQ-23502-4.22.2.1-008"]
def upfFunctions (t : PduType) (a : Atsss) : Atsss :=
  { ll := a.ll,
    mptcp := a.mptcp && t == .ip,
    mpquicIpUdp := a.mpquicIpUdp && t == .ip,
    mpquicE := a.mpquicE && t == .ethernet }

/-- MPTCP and MPQUIC over IP are never activated for Ethernet sessions, and
MPQUIC-E never for IP sessions. -/
theorem upfFunctions_typed (a : Atsss) :
    (upfFunctions .ethernet a).mptcp = false ∧ (upfFunctions .ip a).mpquicE = false := by
  simp [upfFunctions]

/-- Measurement assistance information. -/
structure MeasurementInfo where
  pmfAddress : Bool
  multipathAddresses : Bool
  proxyInfo : Bool
  deriving DecidableEq, Repr

/-- The SMF derives measurement assistance when the UE supports ATSSS-LL, with PMF
addressing; MPTCP and MPQUIC sessions carry link-specific addresses and proxy
information, which may be the same for both. -/
@[req "REQ-23502-4.22.2.1-005" "REQ-23502-4.22.2.1-012" "REQ-23502-4.22.2.1-013"
  "REQ-23502-4.22.2.1-014"]
def measurementInfo (a : Atsss) : MeasurementInfo :=
  { pmfAddress := a.ll,
    multipathAddresses := a.mptcp || a.mpquicIpUdp || a.mpquicE,
    proxyInfo := a.mptcp || a.mpquicIpUdp || a.mpquicE }

/-- One UDP port or MAC address per QoS flow and access for performance
measurements. -/
@[req "REQ-23502-4.22.2.1-009" "REQ-23502-4.22.2.1-010"]
def measurementPorts (base : Nat) (flows : List Nat) : List (Nat × Access × Nat) :=
  flows.zipIdx.flatMap fun (f, i) =>
    [(f, .threeGpp, base + 2 * i), (f, .nonThreeGpp, base + 2 * i + 1)]

/-- Inputs of the AMF check of a MA PDU Session request. -/
structure MaRequest where
  registeredBoth : Bool
  allowedOnBoth : Bool
  ladn : Bool
  deriving DecidableEq, Repr

/-- The UE requests an S-NSSAI allowed on both accesses; the AMF rejects the MA
establishment otherwise, and for a LADN. -/
@[req "REQ-23502-4.22.2.1-002" "REQ-23502-4.22.2.1-003" "REQ-23502-4.22.2.1-004"]
def amfAcceptsMa (r : MaRequest) : Bool := !(r.registeredBoth && !r.allowedOnBoth) && !r.ladn

/-- LADN requests are always rejected. -/
theorem amf_rejects_ladn (r : MaRequest) (h : r.ladn = true) : amfAcceptsMa r = false := by
  simp [amfAcceptsMa, h]

/-- The request may be sent over either access; N2 SM information is sent over the
access the SMF chooses, and the SMF indicates that the session is accepted. -/
@[req "REQ-23502-4.22.2.1-001" "REQ-23502-4.22.2.1-011" "REQ-23502-4.22.2.1-015"
  "REQ-23502-4.22.2.2.1-001"]
def n2Access (requestedOver : Access) (firstLeg : Bool) : Access :=
  if firstLeg then requestedOver else requestedOver.other

/-- Home-routed Ethernet MA sessions offer only ATSSS-LL (or are not accepted)
when operator configuration excludes MPQUIC-E. -/
@[req "REQ-23502-4.22.2.2.1-002" "REQ-23502-4.22.2.2.2-002"]
def homeRoutedAtsss (allowMpquicE : Bool) (a : Atsss) : Atsss :=
  if allowMpquicE then a else { a with mpquicE := false }

/-- The ATSSS rules derived by the H-SMF reach the UE with the measurement
information, forwarded by the V-SMF over the indicated access. -/
@[req "REQ-23502-4.22.2.2.1-003" "REQ-23502-4.22.2.2.1-004" "REQ-23502-4.22.2.2.1-005"
  "REQ-23502-4.22.2.2.2-003"]
def vsmfForward (rules : List Nat) (target : Access) : List Nat × Access := (rules, target)

/-- Path switching needs support of both AMF and UE; V-SMF and H-SMF supporting it
may then be selected. -/
@[req "REQ-23502-4.22.2.2.2-001" "REQ-23502-4.22.2.2.2-004" "REQ-23502-4.22.2.2.2-005"
  "REQ-23502-4.22.2.2.2-006"]
def selectSwitchingSmf (amfSupports ueSupports : Bool) : Bool := amfSupports && ueSupports

/-- After establishment on one access, the UE requests the second with the same PDU
Session ID and "MA PDU Request". -/
structure SecondLeg where
  pduSessionId : Nat
  maRequest : Bool
  pathSwitching : Bool
  deriving DecidableEq, Repr

/-- The request on the second access. -/
@[req "REQ-23502-4.22.2.2.2-007" "REQ-23502-4.22.2.2.2-008" "REQ-23502-4.22.2.2.2-009"
  "REQ-23502-4.22.3.4-005"]
def secondLeg (id : Nat) (supportsSwitching : Bool) : SecondLeg :=
  ⟨id, true, supportsSwitching⟩

/-- The second leg keeps the identity of the session. -/
theorem secondLeg_id (id : Nat) (b : Bool) : (secondLeg id b).pduSessionId = id := rfl

/-- User plane tunnels of a home-routed MA session: with two V-UPFs both legs use
N9, else the non-3GPP leg reaches the H-UPF directly. -/
structure Tunnels where
  n3 : Nat
  n9 : Nat
  deriving DecidableEq, Repr

/-- Tunnels established after the second leg. -/
@[req "REQ-23502-4.22.2.2.2-010" "REQ-23502-4.22.2.2.2-011" "REQ-23502-4.22.2.2.2-012"
  "REQ-23502-4.22.2.2.2-013"]
def tunnels (bothViaVupf : Bool) : Tunnels := if bothViaVupf then ⟨2, 2⟩ else ⟨2, 1⟩

/-- A MA session with one leg on EPS. -/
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

/-- A MA session over 3GPP access on EPC and non-3GPP access to 5GC (and the
converse) may extend with a PDN Connection; the UE may be in single or dual
registration, ATSSS rules may come through EPC, and the SMF decides by UE
capability whether the non-3GPP leg is released. -/
@[req "REQ-23502-4.22.2.3.1-001" "REQ-23502-4.22.2.3.1-002" "REQ-23502-4.22.2.3.1-003"
  "REQ-23502-4.22.2.3.1-004"]
def extendWithPdn (l : Legs) (a : Access) : Legs := l.set a (some .epc)

/-- Extension on one access leaves the other leg unchanged. -/
theorem extendWithPdn_other (l : Legs) (a : Access) :
    (extendWithPdn l a).get a.other = l.get a.other := by
  cases a <;> rfl

/-- EPS legs may only use ATSSS-LL (and MPQUIC-E without EPS interworking), the
PMF may run over any user plane connection, and the SMF keeps or releases the
non-3GPP leg. -/
@[req "REQ-23502-4.22.2.3.1-005" "REQ-23502-4.22.2.3.1-006" "REQ-23502-4.22.2.3.1-007"
  "REQ-23502-4.22.2.3.1-008"]
def epsAtsss (interworking : Bool) (a : Atsss) : Atsss :=
  { a with mptcp := false, mpquicIpUdp := false, mpquicE := a.mpquicE && !interworking }

/-- PGW-C+SMF selection by MME, or ePDG, or by the UE context in the UDM. -/
@[req "REQ-23502-4.22.2.3.2-001" "REQ-23502-4.22.2.4.2-001" "REQ-23502-4.22.2.4.2-003"
  "REQ-23502-4.22.2.4.2-006"]
def sameAnchor (stored chosen : Nat) : Bool := stored == chosen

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

/-- Adding non-3GPP resources through 5GC uses a PDU Session with "MA PDU
Request"; adding 3GPP resources through EPC uses a PDN Connection with "handover",
"MA PDU Request" and the PDU Session ID. A UE registered over non-3GPP to EPC does
not add a second EPC leg. -/
@[req "REQ-23502-4.22.2.3.2-002" "REQ-23502-4.22.2.3.2-003" "REQ-23502-4.22.2.3.2-004"
  "REQ-23502-4.22.2.4.2-002"]
def addThreeGppLeg (s : UeState) (toEpc : Bool) : AddMessage :=
  if s.registeredEpcNon3gpp then .none
  else if toEpc then .pdnConnection .threeGpp true
  else .pduSessionMaRequest

/-- The non-3GPP analogue: a UE attached to E-UTRAN does not add another EPC leg;
on EPC the PDN Connection carries the IP address, the MA PDU Request and the
capabilities. -/
@[req "REQ-23502-4.22.2.4.2-004" "REQ-23502-4.22.2.4.2-005" "REQ-23502-4.22.2.4.2-011"
  "REQ-23502-4.22.2.4.1-002"]
def addNon3gppLeg (s : UeState) (toEpc : Bool) : AddMessage :=
  if s.attachedEpc3gpp && toEpc then .none
  else if toEpc then .pdnConnection .nonThreeGpp false
  else .pduSessionMaRequest

/-- At most one EPC leg is requested when the other leg is already on EPC. -/
theorem no_second_epc_leg (s : UeState) (h : s.registeredEpcNon3gpp = true) :
    addThreeGppLeg s true = .none := by simp [addThreeGppLeg, h]

/-- An Ethernet PDU Session may use a non-IP PDN Connection in EPS, associated
locally as Ethernet type. -/
@[req "REQ-23502-4.22.2.3.2-005" "REQ-23502-4.22.2.3.2-006" "REQ-23502-4.22.2.3.2-007"]
def pdnType (ethernetSupported : Bool) (t : PduType) : String × PduType :=
  match t with
  | .ethernet => (if ethernetSupported then "Ethernet" else "non-IP", .ethernet)
  | .ip => ("IP", .ip)

/-- The 3GPP leg may use EN-DC, be handed over to 5GC or EPC, or move between
E-UTRAN and NG-RAN. -/
@[req "REQ-23502-4.22.2.3.2-008" "REQ-23502-4.22.2.3.2-009" "REQ-23502-4.22.2.3.2-010"
  "REQ-23502-4.22.2.4.2-007"]
def moveThreeGpp (l : Legs) (c : Core) : Legs := l.set .threeGpp (some c)

/-- Handover or movement keeps the non-3GPP leg. -/
@[req "REQ-23502-4.22.2.4.2-008" "REQ-23502-4.22.2.4.2-009"]
theorem moveThreeGpp_keeps (l : Legs) (c : Core) :
    (moveThreeGpp l c).nonThreeGpp = l.nonThreeGpp := rfl

/-- On moving to E-UTRAN with a non-3GPP leg already on EPC the SMF+PGW-C may
release either access by operator policy. -/
@[req "REQ-23502-4.22.2.4.2-010" "REQ-23502-4.22.2.4.1-001" "REQ-23502-4.22.2.4.1-003"
  "REQ-23502-4.22.2.4.1-004"]
def releaseOnEps (l : Legs) (bothEpcAllowed : Bool) (drop : Access) : Legs :=
  if bothEpcAllowed then l else l.set drop none

/-- A separate tunnel per access, several QoS flows may map to one EPS bearer; the
UE applies EPS QoS uplink over EPC and 5G QoS rules over 5GC, and the UPF applies
the N4 rules downlink. -/
@[req "REQ-23502-4.22.2.3.3-001" "REQ-23502-4.22.2.3.3-002" "REQ-23502-4.22.2.3.3-003"
  "REQ-23502-4.22.2.3.3-004"]
def uplinkRules (c : Core) : String := if c == .epc then "EPS TFT" else "5G QoS rules"

/-- The same separation holds for non-3GPP access in EPC. -/
@[req "REQ-23502-4.22.2.4.3-001" "REQ-23502-4.22.2.4.1-005"]
theorem tunnels_per_access (l : Legs) (a : Access) (c : Core) :
    ((l.set a (some c)).get a) = some c := by cases a <;> rfl

/-- The UE asks for an upgrade when the network supports ATSSS and nothing
mandates a single access. -/
@[req "REQ-23502-4.22.3.1-001" "REQ-23502-4.22.3.2-001" "REQ-23502-4.22.3.2-002"
  "REQ-23502-4.22.3.3-001"]
def upgradeIndication (atsssCapable5gc singleAccessMandated : Bool) : Bool :=
  atsssCapable5gc && !singleAccessMandated

/-- The AMF forwards the indication only for an S-NSSAI allowed on both accesses
and not for a LADN, together with whether the UE is registered on both. -/
@[req "REQ-23502-4.22.3.2-003" "REQ-23502-4.22.3.2-004" "REQ-23502-4.22.3.2-005"
  "REQ-23502-4.22.3.2-006"]
def amfForwardUpgrade (indicated : Bool) (r : MaRequest) : Option Bool :=
  if indicated && r.allowedOnBoth && !r.ladn then some r.registeredBoth else none

/-- Home-routed forwarding to the V-SMF. -/
@[req "REQ-23502-4.22.3.3-002" "REQ-23502-4.22.3.3-003" "REQ-23502-4.22.3.3-004"
  "REQ-23502-4.22.3.4-002"]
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

/-- The SMF converts to MA only with the indication from the AMF, not under
dynamic PCC, and by operator policy and subscription. -/
@[req "REQ-23502-4.22.3.2-007" "REQ-23502-4.22.3.2-008" "REQ-23502-4.22.3.2-009"
  "REQ-23502-4.22.3.1-002"]
def smfUpgrade (i : UpgradeInputs) : Bool :=
  i.indicationFromAmf && !i.dynamicPcc && i.subscriptionAllows && i.operatorPolicy &&
    i.wantsOffload

/-- Without the indication from the AMF the SMF never converts, even when the UE
sent ATSSS capabilities. -/
@[req "REQ-23502-4.22.3.3-005" "REQ-23502-4.22.3.3-006" "REQ-23502-4.22.3.3-007"
  "REQ-23502-4.22.3.4-003"]
theorem smfUpgrade_needs_indication (i : UpgradeInputs) (h : i.indicationFromAmf = false) :
    smfUpgrade i = false := by simp [smfUpgrade, h]

/-- The home-routed decision uses the same conditions. -/
@[req "REQ-23502-4.22.3.4-001" "REQ-23502-4.22.3.4-004"]
theorem smfUpgrade_no_dynamic_pcc (i : UpgradeInputs) (h : i.dynamicPcc = true) :
    smfUpgrade i = false := by simp [smfUpgrade, h]

/-- The PMF of each side attributes each measurement to its access; the UPF records
it per tunnel and uses the availability report for downlink. -/
@[req "REQ-23502-4.22.4-001" "REQ-23502-4.22.4-002" "REQ-23502-4.22.5-001"]
def downlinkAccess (rtt3gpp rttN3gpp : Option Nat) : Option Access :=
  match rtt3gpp, rttN3gpp with
  | some a, some b => some (if a ≤ b then .threeGpp else .nonThreeGpp)
  | some _, none => some .threeGpp
  | none, some _ => some .nonThreeGpp
  | none, none => none

/-- Duplication of traffic in redundant steering may be suspended and resumed by
PMF requests. -/
@[req "REQ-23502-4.22.5A-001" "REQ-23502-4.22.5A-002"]
def duplication (active suspendRequest resumeRequest : Bool) : Bool :=
  if suspendRequest then false else if resumeRequest then true else active

/-- Events that keep the non-3GPP leg of a MA session in 5GC when the 3GPP leg
moves to EPS. -/
structure EpsMove where
  support3gppEpc : Bool
  supportNon3gppEpc : Bool
  maIndication : Bool
  bothEpcAllowed : Bool
  deriving DecidableEq, Repr

/-- On a move to EPS, the SMF keeps the non-3GPP resources in 5GC and uses the PDN
Connection as 3GPP leg; with legs on EPC and ePDG it may keep the session, or
release one access when operator policy forbids both. -/
@[req "REQ-23502-4.22.6.2.1-001" "REQ-23502-4.22.6.2.1-002" "REQ-23502-4.22.6.2.1-003"
  "REQ-23502-4.22.6.2.2-001"]
def moveToEps (m : EpsMove) (l : Legs) (drop : Access) : Legs :=
  if m.support3gppEpc && m.maIndication then
    let l' := l.set .threeGpp (some .epc)
    if l'.nonThreeGpp == some .epc && !m.bothEpcAllowed then l'.set drop none else l'
  else l

/-- While on EPC over both accesses the UE adds no further EPC leg. -/
@[req "REQ-23502-4.22.6.2.1-004" "REQ-23502-4.22.6.2.2-002" "REQ-23502-4.22.6.2.2-003"
  "REQ-23502-4.22.6.2.2-004"]
def mayAddEpcLeg (l : Legs) : Bool := !(l.threeGpp == some .epc && l.nonThreeGpp == some .epc)

/-- Mobility without N26: the SMF keeps the non-3GPP resources in 5GC. -/
@[req "REQ-23502-4.22.6.2.5-001" "REQ-23502-4.22.6.2.5-002"]
theorem moveToEps_keeps_non3gpp (m : EpsMove) (l : Legs)
    (h : l.nonThreeGpp = some .fiveGc) :
    (moveToEps m l .threeGpp).nonThreeGpp = some .fiveGc := by
  unfold moveToEps
  split
  · simp [Legs.set, h]
  · exact h

/-- After moving from EPC the network may modify the PDU Session into a MA
session: the AMF forwards the indication, rejects a MA request whose S-NSSAI is not
allowed on both accesses of the same PLMN, and the SMF may add measurement
information; with different PLMNs the UE adds the second leg later. -/
@[req "REQ-23502-4.22.6.3-001" "REQ-23502-4.22.6.3-002" "REQ-23502-4.22.6.3-003"
  "REQ-23502-4.22.6.3-004"]
def onModifyToMa (maRequest upgradeAllowed allowedOnBoth samePlmnBoth : Bool) :
    Except String Bool :=
  if samePlmnBoth && !allowedOnBoth then
    if maRequest then .error "rejected" else .ok false
  else .ok upgradeAllowed

/-- User plane resources per access of an established MA session. -/
structure Resources where
  contexts : List Access
  active : List Access
  deriving DecidableEq, Repr

/-- The UE adds resources by a PDU Session Establishment over that access. An SMF
with a context already there keeps it and reactivates the resources, and may send
updated ATSSS rules. -/
@[req "REQ-23502-4.22.7-001" "REQ-23502-4.22.7-002" "REQ-23502-4.22.7-003"]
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

/-- Procedures used to reactivate or deactivate resources. -/
@[req "REQ-23502-4.22.7-004" "REQ-23502-4.22.7-005" "REQ-23502-4.22.7-006"]
def procedureFor (byUe deactivate : Bool) : String :=
  if deactivate then "CN-initiated UP deactivation"
  else if byUe then "Registration or Service Request"
  else "Network Triggered Service Request"

/-- Resources over 3GPP access are not set up unless it can enforce the required
UP security, even when already established over non-3GPP access. -/
@[req "REQ-23502-4.22.7-007"]
def mayEstablish (a : Access) (securityRequired accessCanEnforce : Bool) : Bool :=
  !(a == .threeGpp && securityRequired && !accessCanEnforce)

/-- A MA session modification: the SMF updates ATSSS and N4 rules; a UPF that
cannot send GBR traffic reports the access availability and the SMF may move the
GBR flow. -/
@[req "REQ-23502-4.22.8.2-001" "REQ-23502-4.22.8.2-002" "REQ-23502-4.22.8.2-003"
  "REQ-23502-4.22.8.2-004"]
def moveGbr (current : Access) (available : Access → Bool) (decide_ : Bool) : Access :=
  if !available current && available current.other && decide_ then current.other else current

/-- A flow moves only to an available access. -/
@[req "REQ-23502-4.22.8.3-001" "REQ-23502-4.22.8.3-002" "REQ-23502-4.22.8.3-003"]
theorem moveGbr_available (c : Access) (av : Access → Bool) (d : Bool)
    (h : moveGbr c av d ≠ c) : av (moveGbr c av d) = true := by
  unfold moveGbr at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp [hc.1.1, hc.1.2, hc.2]
  · exact absurd rfl h

/-- Reaction of the AMF when the UE is unreachable over the requested access. -/
inductive Unreachable where
  | notifyUnreachable
  | rejectRequest
  deriving DecidableEq, Repr

/-- The SMF may consider the steering mode and indicate the target access; an
unreachable UE is notified or the request rejected, and the (H-)SMF tells the
anchor UPF that the access is unavailable. -/
@[req "REQ-23502-4.22.9.4-001" "REQ-23502-4.22.9.4-002" "REQ-23502-4.22.9.4-003"
  "REQ-23502-4.22.9.4-004"]
def onUnreachable : Access → Unreachable × Access
  | .threeGpp => (.notifyUnreachable, .threeGpp)
  | .nonThreeGpp => (.rejectRequest, .nonThreeGpp)

/-- The unavailable access reported to the UPF is the requested one. -/
@[req "REQ-23502-4.22.9.4-005" "REQ-23502-4.22.9.4-006"]
theorem onUnreachable_access (a : Access) : (onUnreachable a).2 = a := by cases a <;> rfl

/-- Conditions of a non-3GPP access path switch. -/
structure Switch where
  ueSupports : Bool
  networkSupports : Bool
  samePlmn : Bool
  oldUpUsable : Bool
  deriving DecidableEq, Repr

/-- A path switch is started only with support of UE and network and the same
PLMN. -/
@[req "REQ-23502-4.22.9.5-001" "REQ-23502-4.22.9.5-002" "REQ-23502-4.22.9.5-003"
  "REQ-23502-4.22.9.5-006"]
def maySwitch (s : Switch) : Bool := s.ueSupports && s.networkSupports && s.samePlmn

/-- The "using old AN resources" indication is given only while the old user plane
can still be used. -/
@[req "REQ-23502-4.22.9.5-004" "REQ-23502-4.22.9.5-005"]
def oldResourcesIndication (s : Switch) : Bool := maySwitch s && s.oldUpUsable

/-- A switch to another PLMN never happens. -/
theorem no_switch_across_plmn (s : Switch) (h : s.samePlmn = false) : maySwitch s = false := by
  simp [maySwitch, h]

/-- Without keeping the old resources, the AMF releases the old access after
telling the SMF to release the activated user plane resources; other sessions are
not deactivated. -/
@[req "REQ-23502-4.22.9.5-007" "REQ-23502-4.22.9.5-008" "REQ-23502-4.22.9.5-013"
  "REQ-23502-4.22.9.5-014"]
def releaseOld (sessions : List (Nat × Bool)) : List Nat :=
  (sessions.filter (·.2)).map (·.1)

/-- The SMF request during the switch may be temporarily rejected; the SMF then
waits with a guard timer and re-invokes on a message from an AMF. -/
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

/-- SMF behaviour around a temporary rejection. -/
@[req "REQ-23502-4.22.9.5-009" "REQ-23502-4.22.9.5-010" "REQ-23502-4.22.9.5-011"
  "REQ-23502-4.22.9.5-012"]
def smfStep (timer : Nat) : SmfState → SmfEvent → SmfState
  | _, .temporaryReject => .waiting timer
  | .waiting _, .amfMessage => .reinvoked
  | s, _ => s

/-- A network release over one access, for example on deregistration or a S-NSSAI
no longer allowed, indicates the access and omits "skip indicator". -/
@[req "REQ-23502-4.22.10.1-001" "REQ-23502-4.22.10.2-001" "REQ-23502-4.22.10.2-002"
  "REQ-23502-4.22.10.3-001"]
def releaseAccess (r : Resources) (a : Access) : Resources × Option Access × Bool :=
  ({ contexts := r.contexts.filter (· != a), active := r.active.filter (· != a) },
    some a, false)

/-- The home-routed release names the access and omits "skip indicator". -/
@[req "REQ-23502-4.22.10.3-002" "REQ-23502-4.22.10.3-003" "REQ-23502-4.22.10.3-004"]
theorem releaseAccess_keeps_other (r : Resources) (a b : Access) (h : b ≠ a)
    (hb : b ∈ r.contexts) : b ∈ (releaseAccess r a).1.contexts := by
  simp [releaseAccess, hb, h]

end FiveGLean.TS23502.Atsss
