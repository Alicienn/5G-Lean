/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Overload

/-!
# TS 36.300 clauses 4.0 to 4.6: HeNB, HeNB GW, LIPA, SIPTO and X2 GW

The functional split between a HeNB, the HeNB GW and the EPC, stated as configuration rules of
a small topology model, plus the interfaces and functions that LIPA and SIPTO add.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Interfaces for local breakout (4.0, 4.6.1) -/

inductive Interface where | s1 | s5 | sgi | x2 | s2
  deriving DecidableEq, Repr

structure NodeSupport where
  lipa : Bool := false
  siptoLocalGw : Bool := false
  deriving DecidableEq, Repr

/-- A node with a collocated L-GW (LIPA or SIPTO@LN) adds S5 towards the S-GW and SGi towards
the IP network. -/
@[req "REQ-36300-4.0-001" "REQ-36300-4.6.1-006" "REQ-36300-4.6.1-007"]
def requiredInterfaces (n : NodeSupport) : List Interface :=
  if n.lipa || n.siptoLocalGw then [.s1, .x2, .s5, .sgi] else [.s1, .x2]

theorem local_gw_needs_s5_sgi (n : NodeSupport) (h : n.lipa = true ∨ n.siptoLocalGw = true) :
    Interface.s5 ∈ requiredInterfaces n ∧ Interface.sgi ∈ requiredInterfaces n := by
  have hb : (n.lipa || n.siptoLocalGw) = true := by
    rcases h with h | h <;> simp [h]
  simp [requiredInterfaces, hb]

/-- The network may comprise location measurement units for uplink positioning. -/
structure EutranDeployment where
  enbs : List Nat
  lmus : List Nat := []
  deriving Repr

@[req "REQ-36300-4.0-002"]
def EutranDeployment.uplinkPositioning (d : EutranDeployment) : Bool := !d.lmus.isEmpty

/-! ## Transport addresses, synchronisation and fragmentation (4.1, 4.4, 4.5) -/

inductive IpVersion where | v4 | v6
  deriving DecidableEq, Repr

/-- The MME may put two addresses of different versions so that an en-gNB can choose, and it
does so towards a HeNB only through a HeNB GW that does not terminate the user plane. -/
@[req "REQ-36300-4.1-001" "REQ-36300-4.6.2-020"]
def transportAddresses (gwPresent gwTerminatesUp dual : Bool) : List IpVersion :=
  if dual && !(gwPresent && gwTerminatesUp) then [.v4, .v6] else [.v4]

theorem two_versions_only_if_not_terminating (gw t d : Bool)
    (h : (transportAddresses gw t d).length = 2) : (gw && t) = false := by
  unfold transportAddresses at h
  cases gw <;> cases t <;> cases d <;> simp_all

/-- An en-gNB picks the address of a version it supports. -/
def pickAddress (supports : IpVersion → Bool) (l : List IpVersion) : Option IpVersion :=
  l.find? supports

/-- Phase, frequency and timing inputs that a synchronisation method may need. -/
inductive SyncSignal where | frequency | phase | time
  deriving DecidableEq, Repr

inductive SyncMethod where | gnss | ptp | syncE | networkListening
  deriving DecidableEq, Repr

/-- A logical port receives the inputs the chosen method needs; no single method fits all
deployments. -/
@[req "REQ-36300-4.4-001"]
def syncPortInputs : SyncMethod → List SyncSignal
  | .gnss => [.frequency, .phase, .time]
  | .ptp => [.frequency, .phase, .time]
  | .syncE => [.frequency]
  | .networkListening => [.frequency, .phase]

/-- Split a payload into fragments of at most `mtu` octets. -/
def fragment (mtu : Nat) (payload : List Nat) : List (List Nat) :=
  if _h : mtu = 0 ∨ payload = [] then [payload]
  else payload.take mtu :: fragment mtu (payload.drop mtu)
termination_by payload.length
decreasing_by
  simp only [not_or] at _h
  have hl : 0 < payload.length := List.length_pos_iff.mpr _h.2
  simp only [List.length_drop]
  omega

/-- IP fragmentation is supported on S1 and X2: the receiver recovers the payload. -/
@[req "REQ-36300-4.5-001"]
theorem fragment_flatten (mtu : Nat) (payload : List Nat) :
    (fragment mtu payload).flatten = payload := by
  induction payload using fragment.induct (mtu := mtu) with
  | case1 p h =>
    unfold fragment
    simp [h]
  | case2 p h ih =>
    unfold fragment
    simp [h, ih, List.take_append_drop]

/-- Every fragment fits the MTU when the MTU is positive. -/
theorem fragment_le (mtu : Nat) (hm : 0 < mtu) (payload : List Nat) :
    ∀ f ∈ fragment mtu payload, f.length ≤ mtu := by
  induction payload using fragment.induct (mtu := mtu) with
  | case1 p h =>
    intro f hf
    unfold fragment at hf
    simp only [dite_eq_left h, List.mem_singleton] at hf
    rcases h with h | h
    · omega
    · simp [hf, h]
  | case2 p h ih =>
    intro f hf
    unfold fragment at hf
    simp only [dite_eq_right h, List.mem_cons] at hf
    rcases hf with rfl | hf
    · simp only [List.length_take]
      omega
    · exact ih f hf

/-- How a deployment handles fragmentation: by configured link MTU, path MTU discovery or
fragmentation itself. The choice is left to the deployment and its implementation. -/
inductive IpHandling where
  | configuredMtu (mtu : Nat)
  | pathMtuDiscovery (mtu : Nat)
  | fragmentation (mtu : Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-4.5-002" "REQ-36300-4.5-003"]
def IpHandling.carry (h : IpHandling) (payload : List Nat) : List (List Nat) :=
  match h with
  | .configuredMtu m | .pathMtuDiscovery m | .fragmentation m => fragment m payload

theorem carry_preserves (h : IpHandling) (p : List Nat) : (h.carry p).flatten = p := by
  cases h <;> exact fragment_flatten _ _

/-! ## HeNB and HeNB GW (4.6) -/

inductive HomeNode where | hnb | henb
  deriving DecidableEq, Repr

inductive Management where | homeManagementSystem
  deriving DecidableEq, Repr

/-- Configuration and authentication entities are common to HeNBs and HNBs. -/
@[req "REQ-36300-4.6.1-001"]
def managementEntity : HomeNode → Management := fun _ => .homeManagementSystem

theorem management_common : managementEntity .hnb = managementEntity .henb := rfl

/-- How a HeNB reaches the core network. -/
inductive HenbPath where
  | direct
  | viaGateway (gwTerminatesUp : Bool)
  | direct_u (gwTerminatesUp : Bool)
  deriving DecidableEq, Repr

/-- A HeNB GW may be deployed to scale the S1 interface; the S1-U may end at the GW or go
directly to the S-GW. -/
@[req "REQ-36300-4.6.1-002" "REQ-36300-4.6.1-003" "REQ-36300-4.6.3.1-001"]
def s1uTermination : HenbPath → List Nat
  | .direct => [0]
  | .viaGateway true => [1, 0]
  | .viaGateway false => [0]
  | .direct_u _ => [0]

/-- A relaying GW terminates both sides, so there are two S1-U legs. -/
theorem relay_two_legs : (s1uTermination (.viaGateway true)).length = 2 := rfl

/-- Mobility in cells served by the HeNB GW needs no inter-MME handover when the GW connects
the HeNBs to a common MME. -/
@[req "REQ-36300-4.6.1-004"]
def interMmeHandoverNeeded (gwMmes : List Nat) (sourceMme : Nat) : Bool := !gwMmes.contains sourceMme

theorem no_inter_mme_if_connected (l : List Nat) (m : Nat) (h : m ∈ l) :
    interMmeHandoverNeeded l m = false := by
  simp [interMmeHandoverNeeded, h]

/-- Functions of an eNB (the ones relevant to the split). -/
inductive EnbFunction where
  | radioResourceManagement | ipHeaderCompression | userPlaneRouting | mmeSelection | paging
  | broadcast | measurement | pwsMessage
  deriving DecidableEq, Repr

def enbFunctions : List EnbFunction :=
  [.radioResourceManagement, .ipHeaderCompression, .userPlaneRouting, .mmeSelection, .paging,
   .broadcast, .measurement, .pwsMessage]

/-- A HeNB has the functions of an eNB; behind a HeNB GW the MME selection is in the GW. -/
@[req "REQ-36300-4.6.1-005" "REQ-36300-4.6.2-004"]
def henbFunctions (viaGw : Bool) : List EnbFunction :=
  if viaGw then enbFunctions.filter (· ≠ .mmeSelection) else enbFunctions

theorem henb_has_all_but_selection (gw : Bool) (f : EnbFunction) (h : f ∈ enbFunctions)
    (hf : f ≠ .mmeSelection) : f ∈ henbFunctions gw := by
  cases gw <;> simp [henbFunctions, h, hf]

/-- The single S1 association of a HeNB. -/
structure HenbLink where
  peer : Option Nat := none
  deriving DecidableEq, Repr

/-- A HeNB connects to one HeNB GW (or MME) at a time: connecting replaces the peer. -/
@[req "REQ-36300-4.6.2-001" "REQ-36300-4.6.2-002"]
def HenbLink.connect (_l : HenbLink) (gw : Nat) : HenbLink := { peer := some gw }

/-- The number of simultaneous peers never exceeds one. -/
theorem henb_one_peer (l : HenbLink) : l.peer.toList.length ≤ 1 := by
  cases l.peer <;> simp

/-- The HeNB GW admits a HeNB only when it supports its TAC and PLMN identity. -/
@[req "REQ-36300-4.6.2-003"]
def gwSupports (tacs plmns : List Nat) (tac plmn : Nat) : Bool :=
  tacs.contains tac && plmns.contains plmn

/-- What goes into the INITIAL UE MESSAGE about the GUMMEI received from the UE. -/
structure InitialUeGummei where
  gummei : Option Nat
  gummeiType : Option Nat
  deriving DecidableEq, Repr

/-- A HeNB includes the GUMMEI of the UE, and its type when both it and the GW support it. A
relay node includes both. -/
@[req "REQ-36300-4.6.2-005" "REQ-36300-4.7.4-006"]
def includeGummei (gummei gummeiType : Option Nat) (typeSupported : Bool) : InitialUeGummei :=
  { gummei, gummeiType := if typeSupported then gummeiType else none }

theorem gummei_always_forwarded (g t : Option Nat) (b : Bool) :
    (includeGummei g t b).gummei = g := rfl

/-- HeNBs are deployed without planning and may move, so the GW depends on the location. -/
@[req "REQ-36300-4.6.2-006" "REQ-36300-4.6.2-007"]
def selectGw (gwOfArea : Nat → Option Nat) (area : Nat) : Option Nat := gwOfArea area

theorem moving_changes_gw (f : Nat → Option Nat) (a b : Nat) (h : f a ≠ f b) :
    selectGw f a ≠ selectGw f b := h

/-- A HeNB signals the GUMMEI of the source MME to the HeNB GW in PATH SWITCH REQUEST. -/
@[req "REQ-36300-4.6.2-008"]
def pathSwitchSourceMme (viaGw : Bool) (sourceGummei : Nat) : Option Nat :=
  if viaGw then some sourceGummei else none

/-- LIPA needs the optional function in both the HeNB and the MME. -/
@[req "REQ-36300-4.6.2-009" "REQ-36300-4.6.2-018"]
def lipaPossible (henbLipa mmeLipa : Bool) : Bool := henbLipa && mmeLipa

/-- Messages that carry the broadband access tunnel information. -/
inductive TunnelCarrier where
  | initialUeMessage | pathSwitchRequest | handoverNotify | senbAdditionAck
  | erabModificationIndication
  deriving DecidableEq, Repr

/-- HeNB IP address and, behind a NAT/NAPT, the UDP port. -/
structure TunnelInfo where
  henbIp : Nat
  udpPort : Option Nat
  deriving DecidableEq, Repr

/-- Fixed broadband access interworking: the tunnel information includes the UDP port only if
a NAT/NAPT is detected, and needs both the HeNB and the MME to support it. -/
@[req "REQ-36300-4.6.2-010" "REQ-36300-4.6.2-011" "REQ-36300-4.6.2-019"]
def tunnelInfo (supported nat : Bool) (ip port : Nat) (_via : TunnelCarrier) : Option TunnelInfo :=
  if supported then some ⟨ip, if nat then some port else none⟩ else none

theorem tunnel_port_iff_nat (ip port : Nat) (nat : Bool) (c : TunnelCarrier) (i : TunnelInfo)
    (h : tunnelInfo true nat ip port c = some i) : i.udpPort.isSome = nat := by
  cases nat <;> simp [tunnelInfo] at h <;> subst h <;> rfl

/-- X2 may run between eNBs and HeNBs but never between a HeNB GW and another node. -/
inductive X2Peer where | enb | henb | henbGw
  deriving DecidableEq, Repr

@[req "REQ-36300-4.6.2-015"]
def x2Allowed (a b : X2Peer) : Bool := a != .henbGw && b != .henbGw

theorem x2_never_at_gw (p : X2Peer) : x2Allowed .henbGw p = false ∧ x2Allowed p .henbGw = false := by
  cases p <;> decide

/-- The HeNB GW may use the CSG list of a PAGING message to page only the HeNBs of those
CSGs. -/
@[req "REQ-36300-4.6.2-016" "REQ-36300-4.6.2-017"]
def gwPagingTargets (henbs : List (Nat × Nat)) (csgList : Option (List Nat)) : List (Nat × Nat) :=
  match csgList with
  | none => henbs
  | some l => henbs.filter fun h => l.contains h.2

theorem paged_in_list (henbs : List (Nat × Nat)) (l : List Nat) (h : Nat × Nat)
    (hm : h ∈ gwPagingTargets henbs (some l)) : h.2 ∈ l := by
  simp [gwPagingTargets, List.mem_filter] at hm
  exact hm.2

/-- S1 procedures: UE-associated or not. -/
inductive S1ProcKind where | ueAssociated | nonUeAssociated
  deriving DecidableEq, Repr

/-- Where a function of an S1 procedure lives when a HeNB GW is present. -/
inductive Termination where
  | gatewayEndsBothSides
  | henbAndMmeOnly
  deriving DecidableEq, Repr

/-- The GW ends the non-UE-associated procedures towards the HeNB and the MME, whose scope is
then each leg; UE-associated functions live in the HeNB and the MME only. -/
@[req "REQ-36300-4.6.3.2-001" "REQ-36300-4.6.3.2-002" "REQ-36300-4.6.3.2-003"]
def procedureTermination : S1ProcKind → Termination
  | .nonUeAssociated => .gatewayEndsBothSides
  | .ueAssociated => .henbAndMmeOnly

/-! ## LIPA support in the MME (4.6.5) -/

/-- A LIPA PDN connection as the MME tracks it. -/
structure LipaConn where
  authorized : Bool
  lgwAddress : Nat
  correlationId : Nat
  released : Bool := false
  deriving DecidableEq, Repr

/-- The MME checks that the UE may activate LIPA for the APN at this CSG, keeps the received
L-GW address and passes the correlation id to the HeNB. -/
@[req "REQ-36300-4.6.5-001" "REQ-36300-4.6.5-002" "REQ-36300-4.6.5-003"]
def activateLipa (allowed : Nat → Nat → Bool) (apn csg lgw teid : Nat) : Option LipaConn :=
  if allowed apn csg then some ⟨true, lgw, teid, false⟩ else none

theorem activate_requires_authorization (allowed : Nat → Nat → Bool) (apn csg lgw t : Nat)
    (c : LipaConn) (h : activateLipa allowed apn csg lgw t = some c) : allowed apn csg = true := by
  unfold activateLipa at h
  split at h <;> simp_all

/-- During a handover the MME checks that the LIPA connection has been released. -/
@[req "REQ-36300-4.6.5-004"]
def handoverLipaCheck (c : LipaConn) : Bool := c.released

/-- An idle UE that left the coverage of the HeNB with the L-GW has its LIPA connection
deactivated. -/
@[req "REQ-36300-4.6.5-005"]
def idleLipaCheck (idle inCoverage : Bool) (c : LipaConn) : LipaConn :=
  if idle && !inCoverage then { c with released := true } else c

theorem idle_out_of_coverage_released (c : LipaConn) :
    (idleLipaCheck true false c).released = true := rfl

/-! ## X2 gateway (4.6.6) -/

/-- An eNB may connect to any number of X2 GWs. -/
@[req "REQ-36300-4.6.6-001"]
def connectX2Gw (gws : List Nat) (gw : Nat) : List Nat := gw :: gws.filter (· ≠ gw)

theorem connectX2Gw_mem (l : List Nat) (g h : Nat) (hm : h ∈ l) : h ∈ connectX2Gw l g := by
  by_cases e : h = g
  · simp [connectX2Gw, e]
  · simp [connectX2Gw, List.mem_filter, hm, e]

/-- eNB CONFIGURATION TRANSFER exchange of enhanced TNL address discovery. -/
structure TnlExchange where
  requestGwIp : Option Nat
  replyGwIps : List Nat
  deriving DecidableEq, Repr

/-- The requester tells its X2 GW address; the candidate may answer with it (indirect X2 via
that GW) and with the address of the GW it is connected to. -/
@[req "REQ-36300-4.6.6.1-001" "REQ-36300-4.6.6.1-002" "REQ-36300-4.6.6.1-003"]
def tnlDiscovery (initiatorIsHenb : Bool) (initiatorGw candidateGw : Option Nat)
    (supportsIndirect : Bool) : TnlExchange :=
  let requestGwIp := if initiatorIsHenb then initiatorGw else none
  let echo := if supportsIndirect then requestGwIp.toList else []
  { requestGwIp, replyGwIps := echo ++ candidateGw.toList }

theorem indirect_x2_echo (i c : Nat) (x : TnlExchange)
    (h : tnlDiscovery true (some i) (some c) true = x) : i ∈ x.replyGwIps := by
  subst h
  simp [tnlDiscovery]

end FiveGLean.TS36300
