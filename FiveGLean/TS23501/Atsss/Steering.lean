/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Atsss.Measurement

/-!
# TS 23.501: steering functionalities and ATSSS rules (clauses 5.32.6 and 5.32.8)

Which steering functionalities a UE has and which PDU Session types they work
with, the addresses and proxies they use, and the ATSSS rule: its well-formedness
conditions (NOTEs of Table 5.32.8-1) and the decision of each steering mode.
-/

namespace FiveGLean.TS23501.Atsss

open FiveGLean.Spec
open FiveGLean.TS23501 (PduType)

/-! ## Clause 5.32.6.1: functionalities -/

@[req "REQ-23501-5.32.6.1-001" "REQ-23501-5.32.6.1-002" "REQ-23501-5.32.6.1-005"
  "REQ-23501-5.32.6.1-010"]
inductive Functionality where
  | mptcp
  | mpquicUdp
  | mpquicIp
  | mpquicE
  | atsssLl
  deriving DecidableEq, Repr

/-- Traffic a flow carries. -/
inductive Traffic where
  | tcp
  | udp
  | otherIp
  | ethernet
  deriving DecidableEq, Repr

/-- What each functionality can steer, switch and split. -/
@[req "REQ-23501-5.32.6.1-003" "REQ-23501-5.32.6.1-007" "REQ-23501-5.32.6.1-008"
  "REQ-23501-5.32.6.1-009"]
def Functionality.carries : Functionality → Traffic → Bool
  | .mptcp, t => t == .tcp
  | .mpquicUdp, t => t == .udp
  | .mpquicIp, t => t == .tcp || t == .udp || t == .otherIp
  | .mpquicE, t => t == .ethernet
  | .atsssLl, _ => true

/-- The PDU Session types a functionality is used with. -/
@[req "REQ-23501-5.32.6.1-011" "REQ-23501-5.32.6.1-012" "REQ-23501-5.32.6.1-013"
  "REQ-23501-5.32.6.1-014"]
def Functionality.usableWith : Functionality → PduType → Bool
  | .mptcp, t | .mpquicUdp, t | .mpquicIp, t => t == .ipv4 || t == .ipv6 || t == .ipv4v6
  | .mpquicE, t => t == .ethernet
  | .atsssLl, t => t != .unstructured

/-- MPQUIC-IP is restricted to IP sessions; a UE supporting only MPQUIC-IP says
so. -/
@[req "REQ-23501-5.32.6.1-015" "REQ-23501-5.32.6.1-016"]
def reportsOnlyMpquicIp (supported : List Functionality) : Bool := supported == [.mpquicIp]

/-- A functionality is enabled when the UE and the network support it and the
session type allows it: never MPQUIC-UDP or MPQUIC-IP on Ethernet. -/
@[req "REQ-23501-5.32.6.2.2-001" "REQ-23501-5.32.6.2.2-002" "REQ-23501-5.32.6.2.2-003"
  "REQ-23501-5.32.6.2.2-004"]
def enabled (ue network : List Functionality) (t : PduType) (f : Functionality) : Bool :=
  ue.contains f && network.contains f && f.usableWith t

@[req "REQ-23501-5.32.6.2.2-005" "REQ-23501-5.32.6.3.1-002" "REQ-23501-5.32.6.3.1-003"]
theorem enabled_both_ends (ue net t f) (h : enabled ue net t f = true) :
    f ∈ ue ∧ f ∈ net ∧ f.usableWith t = true := by
  simp only [enabled, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem mpquic_udp_not_on_ethernet (ue net) : enabled ue net .ethernet .mpquicUdp = false := by
  simp [enabled, Functionality.usableWith]

/-! ## Clause 5.32.6.2: MPTCP and MPQUIC -/

/-- Addresses of a functionality: link-specific multipath addresses per access,
allocated by the UPF; the MA PDU Session address is used towards the final
destination. -/
@[req "REQ-23501-5.32.6.2.1-005" "REQ-23501-5.32.6.2.1-006" "REQ-23501-5.32.6.2.1-007"
  "REQ-23501-5.32.6.2.1-008"]
structure Multipath where
  maAddress : Nat
  linkSpecific : Leg → List Nat
  proxyAddresses : List Nat
  proxyPort : Nat

/-- The address used for a subflow on an access and the one towards the
destination. -/
@[req "REQ-23501-5.32.6.2.2-009" "REQ-23501-5.32.6.2.2-010" "REQ-23501-5.32.6.2.2-011"
  "REQ-23501-5.32.6.2.2-013"]
def Multipath.addresses (m : Multipath) (l : Leg) : List Nat × Nat := (m.linkSpecific l, m.maAddress)

/-- Link-specific addresses need not be routable over N6. -/
@[req "REQ-23501-5.32.6.2.2-014" "REQ-23501-5.32.6.2.2-015" "REQ-23501-5.32.6.2.2-017"]
def routableViaN6 (m : Multipath) (a : Nat) : Bool := a == m.maAddress

/-- Number of link-specific addresses or prefixes a session may get: one per IP
version and access; both versions for IPv4v6 and for MPQUIC over Ethernet. -/
@[req "REQ-23501-5.32.6.2.2-007" "REQ-23501-5.32.6.2.2-008"]
def linkAddressCount : PduType → Nat
  | .ipv4v6 | .ethernet => 4
  | .ipv4 | .ipv6 => 2
  | .unstructured => 0

/-- MPQUIC-E: the UPF gives both IPv4 and IPv6 proxy and link addresses; the
proxy talks to the destination with the MAC addresses of the frames. -/
@[req "REQ-23501-5.32.6.2.2-006" "REQ-23501-5.32.6.2.2-012" "REQ-23501-5.32.6.2.2-016"]
def proxyHasBothVersions (f : Functionality) : Bool := f == .mpquicE

/-- The MPTCP proxy type supported is the Transport Converter (RFC 8803), and
the UE implements its client extensions. -/
@[req "REQ-23501-5.32.6.2.1-009" "REQ-23501-5.32.6.2.1-010" "REQ-23501-5.32.6.2.1-011"]
inductive MptcpProxyType where
  | transportConverter
  deriving DecidableEq, Repr

@[req "REQ-23501-5.32.6.2.2.1-001"]
inductive TransportMode where
  | datagram1
  | datagram2
  | stream
  deriving DecidableEq, Repr

/-! ## Clause 5.32.8: steering modes and rules -/

@[req "REQ-23501-5.32.8-001" "REQ-23501-5.32.8-007"]
inductive Mode where
  | activeStandby (active : Leg) (standby : Option Leg)
  | smallestDelay
  | loadBalancing (share3Gpp : Fin 101)
  | priority (high : Leg)
  | redundant (primary : Option Leg)
  deriving DecidableEq, Repr

inductive Indicator where
  | autonomousLoadBalance
  | ueAssistance
  deriving DecidableEq, Repr

structure Thresholds where
  maxRtt : Option Nat
  maxLoss : Option Nat
  deriving DecidableEq, Repr

/-- The Access Selection Descriptor and Traffic Descriptor of an ATSSS rule. -/
@[req "REQ-23501-5.32.8-002" "REQ-23501-5.32.8-003" "REQ-23501-5.32.8-004"]
structure AtsssRule where
  id : Nat
  precedence : Nat
  apps : List Nat := []
  ipDescriptors : List Nat := []
  nonIpDescriptors : List Nat := []
  matchAll : Bool := false
  mode : Mode
  indicator : Option Indicator := none
  thresholds : Option Thresholds := none
  functionality : Option Functionality := none
  transport : Option TransportMode := none

def isLoadBalancing : Mode → Bool
  | .loadBalancing _ => true
  | _ => false

def isRedundant : Mode → Bool
  | .redundant _ => true
  | _ => false

/-- Whether thresholds may accompany a mode: priority, redundant, or load
balancing with fixed percentages. -/
@[req "REQ-23501-5.32.8-022" "REQ-23501-5.32.8-023" "REQ-23501-5.32.8-024"]
def thresholdsAllowed : Mode → Option Indicator → Thresholds → Bool
  | .priority _, _, _ => true
  | .redundant _, _, t => !(t.maxRtt.isSome && t.maxLoss.isSome)
  | .loadBalancing _, none, _ => true
  | _, _, _ => false

/-- Well-formedness of a rule (NOTEs of Table 5.32.8-1 and the indicator
conditions). -/
@[req "REQ-23501-5.32.8-013" "REQ-23501-5.32.8-014" "REQ-23501-5.32.8-015"
  "REQ-23501-5.32.8-019"]
def AtsssRule.wellFormed (r : AtsssRule) : Bool :=
  (r.matchAll || !r.apps.isEmpty || !r.ipDescriptors.isEmpty || !r.nonIpDescriptors.isEmpty) &&
  !(!r.ipDescriptors.isEmpty && !r.nonIpDescriptors.isEmpty) &&
  (r.indicator.isNone || isLoadBalancing r.mode) &&
  !(r.indicator.isSome && r.thresholds.isSome) &&
  r.thresholds.all (thresholdsAllowed r.mode r.indicator) &&
  !(r.functionality == some .atsssLl && isRedundant r.mode) &&
  (r.transport.isSome ==
    r.functionality.any (fun f => f == .mpquicUdp || f == .mpquicIp || f == .mpquicE))

/-- A "match all" rule is evaluated last: it has the largest precedence value. -/
@[req "REQ-23501-5.32.8-005" "REQ-23501-5.32.8-006"]
def matchAllLast (rules : List AtsssRule) : Bool :=
  rules.all fun r => !r.matchAll || rules.all fun s => s.precedence ≤ r.precedence

/-- Availability and measurements of the two accesses. -/
structure Measures where
  available : Leg → Bool
  rtt : Leg → Nat
  /-- Packet loss rate in hundredths of a percent. -/
  loss : Leg → Nat

def Thresholds.exceeded (t : Thresholds) (m : Measures) (l : Leg) : Bool :=
  t.maxRtt.any (· < m.rtt l) || t.maxLoss.any (· < m.loss l)

/-- The accesses with their shares (percent) of the SDF; duplication sends the
full traffic on both. -/
structure Distribution where
  share3Gpp : Nat
  shareNon3Gpp : Nat
  duplicated : Bool := false
  deriving DecidableEq, Repr

def Distribution.only : Leg → Distribution
  | .threeGpp => ⟨100, 0, false⟩
  | .non3Gpp => ⟨0, 100, false⟩

def Distribution.both : Distribution := ⟨100, 100, true⟩

/-- Whether the SDF is sent on a leg. -/
def Distribution.uses (d : Distribution) : Leg → Bool
  | .threeGpp => d.share3Gpp != 0
  | .non3Gpp => d.shareNon3Gpp != 0

/-- The access chosen when the primary access is left to implementation: the one
with the lowest RTT. -/
@[req "REQ-23501-5.32.8-033" "REQ-23501-5.32.8-034"]
def implementationPrimary (m : Measures) : Leg :=
  if m.rtt .threeGpp ≤ m.rtt .non3Gpp then .threeGpp else .non3Gpp

/-- The steering decision when both accesses are available. `reduced` is the
implementation specific share moved away from a congested access. -/
@[req "REQ-23501-5.32.8-008" "REQ-23501-5.32.8-009" "REQ-23501-5.32.8-025"
  "REQ-23501-5.32.8-026"]
def bothAvailable (mode : Mode) (th : Option Thresholds) (m : Measures) (reduced : Nat) :
    Distribution :=
  match mode with
  | .activeStandby active _ => .only active
  | .smallestDelay => .only (implementationPrimary m)
  | .loadBalancing p =>
    match th with
    | none => ⟨p.val, 100 - p.val, false⟩
    | some t =>
      if t.exceeded m .threeGpp && !t.exceeded m .non3Gpp then
        ⟨p.val - reduced, 100 - p.val + min reduced p.val, false⟩
      else if t.exceeded m .non3Gpp && !t.exceeded m .threeGpp then
        ⟨p.val + min reduced (100 - p.val), 100 - p.val - reduced, false⟩
      else ⟨p.val, 100 - p.val, false⟩
  | .priority high =>
    if th.any (·.exceeded m high) then ⟨50, 50, false⟩ else .only high
  | .redundant primary =>
    match th with
    | none => .both
    | some t =>
      match t.exceeded m .threeGpp, t.exceeded m .non3Gpp with
      | true, true => .both
      | true, false => .only .non3Gpp
      | false, true => .only .threeGpp
      | false, false => .only (primary.getD (implementationPrimary m))

/-- The steering decision: with one access unavailable all traffic moves to the
other one, except active-standby without a standby access, which is then not
sent. -/
@[req "REQ-23501-5.32.8-010" "REQ-23501-5.32.8-011" "REQ-23501-5.32.8-012"
  "REQ-23501-5.32.8-035"]
def steer (mode : Mode) (th : Option Thresholds) (m : Measures) (reduced : Nat) :
    Option Distribution :=
  match m.available .threeGpp, m.available .non3Gpp with
  | false, false => none
  | true, true => some (bothAvailable mode th m reduced)
  | a, _ =>
    let up : Leg := if a then .threeGpp else .non3Gpp
    match mode with
    | .activeStandby active standby =>
      if up == active || standby == some up then some (.only up) else none
    | _ => some (.only up)

/-- Traffic is only sent over available accesses. -/
theorem steer_only_available (mode th m r d) (h : steer mode th m r = some d) (l : Leg)
    (hl : m.available l = false) : d.uses l = false ∨ (m.available l.other = false) ∨
      m.available .threeGpp = true ∧ m.available .non3Gpp = true := by
  cases l
  all_goals
    simp only [Leg.other]
    cases h3 : m.available .threeGpp <;> cases hn : m.available .non3Gpp <;>
      simp_all [steer]
  all_goals
    cases mode
    all_goals
      simp only at h
      first
        | (split at h <;> cases h <;> simp [Distribution.only, Distribution.uses])
        | (cases h; simp [Distribution.only, Distribution.uses])

/-- Active-standby switches back as soon as the active access is available. -/
theorem activeStandby_returns (a s th m r) (h : m.available a = true) :
    ∃ d, steer (.activeStandby a s) th m r = some d ∧ d = .only a := by
  cases a <;> cases ho : m.available .non3Gpp <;> cases h3 : m.available .threeGpp <;>
    simp_all [steer, bothAvailable]

/-- Redundant mode duplicates on both when both exceed the loss threshold. -/
@[req "REQ-23501-5.32.8-029" "REQ-23501-5.32.8-030"]
theorem redundant_congested (p t m r) (h3 : t.exceeded m .threeGpp = true)
    (hn : t.exceeded m .non3Gpp = true) :
    bothAvailable (.redundant p) (some t) m r = .both := by
  simp [bothAvailable, h3, hn]

/-- With only one access above threshold the traffic goes on the other one. -/
@[req "REQ-23501-5.32.8-031"]
theorem redundant_one_congested (p t m r) (h3 : t.exceeded m .threeGpp = true)
    (hn : t.exceeded m .non3Gpp = false) :
    bothAvailable (.redundant p) (some t) m r = .only .non3Gpp := by
  simp [bothAvailable, h3, hn]

/-- Without congestion only the primary access is used. -/
@[req "REQ-23501-5.32.8-032"]
theorem redundant_primary (p t m r) (h3 : t.exceeded m .threeGpp = false)
    (hn : t.exceeded m .non3Gpp = false) :
    bothAvailable (.redundant (some p)) (some t) m r = .only p := by
  simp [bothAvailable, h3, hn]

/-- A priority-based flow moves to both accesses when the high priority one is
congested. -/
@[req "REQ-23501-5.32.8-027" "REQ-23501-5.32.8-028"]
theorem priority_congested (h t m r) (c : t.exceeded m h = true) :
    bothAvailable (.priority h) (some t) m r = ⟨50, 50, false⟩ := by
  simp [bothAvailable, c]

/-- Indicators: the UE may choose its own percentages (autonomous) or distribute
as indicated and inform the UPF (assistance, normally the network's). -/
@[req "REQ-23501-5.32.8-016" "REQ-23501-5.32.8-017" "REQ-23501-5.32.8-018"]
def ueShare (ind : Option Indicator) (network own : Fin 101) (specialState : Bool) : Fin 101 :=
  match ind with
  | some .autonomousLoadBalance => own
  | some .ueAssistance => if specialState then own else network
  | none => network

@[req "REQ-23501-5.32.8-020" "REQ-23501-5.32.8-021"]
theorem ueShare_assistance_normal (n o) : ueShare (some .ueAssistance) n o false = n := rfl

/-! ## One rule set, one functionality per flow -/

/-- MPTCP and MPQUIC reach their proxy in the UPF over one access or both. -/
@[req "REQ-23501-5.32.6.1-004" "REQ-23501-5.32.6.1-006" "REQ-23501-5.32.6.2.1-001"]
def proxyPaths (up3Gpp upNon3Gpp : Bool) : List Leg :=
  (if up3Gpp then [.threeGpp] else []) ++ (if upNon3Gpp then [.non3Gpp] else [])

/-- The MPTCP and MPQUIC functionalities may use the same link-specific
addresses. -/
@[req "REQ-23501-5.32.6.1-017"]
def mayShareAddresses (a b : Multipath) : Prop := a.linkSpecific = b.linkSpecific

/-- The one functionality applied to a packet flow: that of the first ATSSS rule
matching it, among those the UE supports. -/
@[req "REQ-23501-5.32.6.1-018" "REQ-23501-5.32.6.1-019" "REQ-23501-5.32.6.1-021"]
def functionalityFor (supported : List Functionality) (rules : List AtsssRule)
    (matches_ : AtsssRule → Bool) : Option Functionality :=
  (rules.find? matches_).bind fun r =>
    match r.functionality with
    | some f => if supported.contains f then some f else none
    | none => supported.head?

theorem functionalityFor_supported (s rules m f) (h : functionalityFor s rules m = some f) :
    f ∈ s := by
  unfold functionalityFor at h
  cases hr : rules.find? m with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.bind_some] at h
    cases hf : r.functionality with
    | none =>
      simp only [hf] at h
      exact List.mem_of_mem_head? h
    | some g =>
      simp only [hf] at h
      split at h
      · rename_i c
        cases h
        exact List.contains_iff_mem.mp c
      · cases h

/-- The UPF applies one set of N4 rules to all ATSSS decisions. -/
@[req "REQ-23501-5.32.6.1-020"]
structure UpfAtsss where
  n4Rules : List AtsssRule

/-- MPTCP needs the UE capability and an IP session. -/
@[req "REQ-23501-5.32.6.2.1-002" "REQ-23501-5.32.6.2.1-003"]
def mptcpEnabled (ueCapability network : Bool) (t : PduType) : Bool :=
  ueCapability && network && Functionality.usableWith .mptcp t

theorem mptcp_not_on_ethernet (u n) : mptcpEnabled u n .ethernet = false := by
  simp [mptcpEnabled, Functionality.usableWith]

/-- Link-specific addresses are not necessarily routable, and the applications
for which MPTCP applies may be listed to the UE. -/
@[req "REQ-23501-5.32.6.2.1-004" "REQ-23501-5.32.6.2.1-012"]
structure MptcpConfig where
  multipath : Multipath
  apps : List Nat := []

/-- With MPTCP and ATSSS-LL Active-Standby enabled, TCP traffic of the listed
applications is MPTCP traffic; all other traffic uses a single access according
to the rule for non-MPTCP traffic, and the N4 rules downlink. -/
@[req "REQ-23501-5.32.6.2.1-013" "REQ-23501-5.32.6.2.1-014" "REQ-23501-5.32.6.2.1-015"
  "REQ-23501-5.32.6.2.1-016"]
def routeViaMptcp (c : MptcpConfig) (t : Traffic) (app : Nat) : Bool :=
  t == .tcp && c.apps.contains app

theorem non_tcp_not_mptcp (c a) : routeViaMptcp c .udp a = false := rfl

/-- ATSSS-LL steers, switches and splits any traffic but not redundantly. -/
@[req "REQ-23501-5.32.6.3.1-001"]
def atsssLlSupports (mode : Mode) : Bool := !isRedundant mode

/-- The transport mode component accompanies the MPQUIC functionalities only; an
example loss threshold of 1% reduces traffic on the exceeding access. -/
@[req "REQ-23501-5.32.8-036" "REQ-23501-5.32.8-037"]
def reduceAt1Percent : Thresholds := ⟨none, some 100⟩

end FiveGLean.TS23501.Atsss
