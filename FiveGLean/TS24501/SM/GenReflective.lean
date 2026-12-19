/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.IE.SmC
import FiveGLean.TS24501.SM.GenQos
import FiveGLean.TS24501.SM.Core

/-!
# TS 24.501 clauses 6.2.5.1.1.3 and 6.2.5.1.4: derived QoS rules and reflective QoS

The reflective QoS of the UE creates derived QoS rules from DL user data packets marked with a QFI
and a reflective QoS indication (RQI). A derived QoS rule has a QFI, a packet filter for UL
direction and the precedence value 80; a timer T3583 runs for each rule.

* `deriveUlFilter` (clause 6.2.5.1.4.2): the packet filter for UL direction derived from a DL
  packet, for IPv4, IPv6 and Ethernet PDU sessions;
* `rqStep` (clauses 6.2.5.1.4.3 to 6.2.5.1.4.6): the pure step function on `RqState`: creation of
  a rule, restart of its T3583 and replacement of its QFI, expiry on ticks, removal on release of
  the session, on revocation of reflective QoS and on mobility to NB-N1 mode, the RQI ignored
  when no filter can be derived.

T3583 runs per derived rule, so the timers are the `remaining` fields of the rules: a deleted
rule has no timer. A timer value is in ticks of `tickSeconds` seconds.
-/

namespace FiveGLean.TS24501.SM.Gen

open FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.SM

/-- The precedence value of every derived QoS rule. -/
def derivedPrecedence : Nat := 80

/-! ## Clause 6.2.5.1.4.2: derivation of the packet filter for UL direction -/

/-- The uplink IPSec SA corresponding to the downlink IPSec SA of the SPI in a DL packet: it
does not exist, exists but its SPI is not known to the NAS layer, or exists with its SPI. -/
inductive UlSa where
  | none
  | unknownSpi
  | spi (n : Nat)
  deriving DecidableEq, Repr

/-- The fields of the IP header of a DL user data packet that the derivation uses (`nextHeader`
is the protocol field of IPv4 or the last next header field of IPv6). `udpEncapEsp` tells that a
UDP packet contains a UDP-encapsulated ESP header (IETF RFC 3948). -/
structure IpHdr where
  isV6 : Bool
  src : List UInt8
  dst : List UInt8
  nextHeader : UInt8
  srcPort : Nat
  dstPort : Nat
  sa : UlSa
  udpEncapEsp : Bool
  deriving DecidableEq, Repr

/-- An 802.1Q tag: VID, PCP and DEI of the outermost tag. -/
structure VlanTag where
  vid : Nat
  pcp : Fin 8
  dei : Bool
  deriving DecidableEq, Repr

/-- The fields of a DL Ethernet frame that the derivation uses. -/
structure EthFrame where
  dstMac : List UInt8
  srcMac : List UInt8
  cTag : Option VlanTag
  sTag : Option VlanTag
  ethertype : Nat
  ip : Option IpHdr
  deriving DecidableEq, Repr

/-- A DL user data packet of a PDU session. -/
inductive DlPacket where
  | ip (h : IpHdr)
  | eth (f : EthFrame)
  deriving DecidableEq, Repr

/-- The protocol numbers TCP, UDP and ESP. -/
def protoTcp : UInt8 := 6
def protoUdp : UInt8 := 17
def protoEsp : UInt8 := 50

/-- The IP-specific components of the packet filter for UL direction (clause 6.2.5.1.4.2, items
a) and b)): remote and local address (the source and destination of the DL packet, as full
length addresses), protocol identifier/next header, for TCP and UDP the local port (the
destination port) and the remote port (the source port), and the SPI of the corresponding
uplink IPSec SA for ESP, or for UDP with a UDP-encapsulated ESP header, if that SPI is known.
`none` when no filter can be derived: the protocol is neither TCP, UDP, nor ESP with an
uplink IPSec SA. -/
@[req "REQ-24501-6.2.5.1.4.2-001" "REQ-24501-6.2.5.1.4.2-002" "REQ-24501-6.2.5.1.4.2-003"
  "REQ-24501-6.2.5.1.4.2-004"]
def ipComps (h : IpHdr) : Option (List PfComponent) :=
  let tcpUdp := h.nextHeader == protoTcp || h.nextHeader == protoUdp
  let esp := h.nextHeader == protoEsp
  if tcpUdp || (esp && h.sa != .none) then
    some ((if h.isV6 then [PfComponent.ipv6Remote h.src 128, .ipv6Local h.dst 128]
           else [.ipv4Remote h.src [255, 255, 255, 255], .ipv4Local h.dst [255, 255, 255, 255]]) ++
          [.protocolId h.nextHeader] ++
          (if tcpUdp then [.localPort h.dstPort, .remotePort h.srcPort] else []) ++
          (match h.sa with
           | .spi n => if esp || (h.nextHeader == protoUdp && h.udpEncapEsp) then [.spi n] else []
           | _ => []))
  else none

/-- The Ethernet components (item c)): destination MAC address = source MAC address of the DL
frame, source MAC = destination MAC, the outermost C-TAG and S-TAG VID and PCP/DEI when the
frame has such tags, the Ethertype when it is 1536 or above; for an IPv4 or IPv6 payload
(Ethertype 0x0800 and 0x86DD) also the IP-specific components, when they can be derived. -/
@[req "REQ-24501-6.2.5.1.4.2-001" "REQ-24501-6.2.5.1.4.2-005" "REQ-24501-6.2.5.1.4.2-006"]
def ethComps (f : EthFrame) : List PfComponent :=
  [.dstMac f.srcMac, .srcMac f.dstMac] ++
  (match f.cTag with | some t => [.cVid t.vid, .cPcpDei t.pcp t.dei] | none => []) ++
  (match f.sTag with | some t => [.sVid t.vid, .sPcpDei t.pcp t.dei] | none => []) ++
  (if 1536 ≤ f.ethertype then [.ethertype f.ethertype] else []) ++
  (match f.ip with
   | some h => if f.ethertype = 0x0800 ∨ f.ethertype = 0x86DD then (ipComps h).getD [] else []
   | none => [])

/-- The packet filter for UL direction derived from a DL packet of a PDU session of the given
type; `none` when it is not possible (clause 6.2.5.1.4.2, items a), b) and d)). -/
@[req "REQ-24501-6.2.5.1.4.2-001" "REQ-24501-6.2.5.1.4.2-005" "REQ-24501-6.2.5.1.4.2-006"]
def deriveUlFilter (t : PduSessionType) (p : DlPacket) : Option (List PfComponent) :=
  match t, p with
  | .ipv4, .ip h => if h.isV6 then none else ipComps h
  | .ipv6, .ip h => if h.isV6 then ipComps h else none
  | .ipv4v6, .ip h => ipComps h
  | .ethernet, .eth f => some (ethComps f)
  | _, _ => none

/-- No filter for the types that carry neither IP nor Ethernet traffic (item d)). -/
theorem deriveUlFilter_other (t : PduSessionType) (p : DlPacket)
    (h : t = .unstructured ∨ t = .reserved) : deriveUlFilter t p = none := by
  rcases h with rfl | rfl <;> cases p <;> rfl

/-- The derived filter has remote address equal to the DL source (IPv4 case). -/
theorem deriveUlFilter_v4_remote (h : IpHdr) (hv : h.isV6 = false)
    (hp : h.nextHeader = protoTcp) :
    ∃ c, deriveUlFilter .ipv4 (.ip h) = some c ∧
      c.head? = some (.ipv4Remote h.src [255, 255, 255, 255]) := by
  simp [deriveUlFilter, ipComps, hv, hp, protoTcp]

/-! ## Clauses 6.2.5.1.4.3 to 6.2.5.1.4.6: the derived QoS rules of a PDU session -/

/-- A derived QoS rule: QFI, packet filter for UL direction (its components), and the
remaining ticks of its timer T3583 (always running, at least one). The precedence is
`derivedPrecedence`. -/
structure DerivedRule where
  qfi : Nat
  filter : List PfComponent
  remaining : Nat
  deriving DecidableEq, Repr

/-- The rule as seen by the packet classification of clause 6.2.5.1.3. -/
def DerivedRule.toQRule (r : DerivedRule) : QRule :=
  ⟨.derived, r.qfi, derivedPrecedence, [⟨.uplinkOnly, 0, r.filter⟩]⟩

/-- The RQ timer value provided by the network. A zero value is equivalent to "deactivated". -/
inductive RqTimer where
  | deactivated
  | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- The state of reflective QoS of one PDU session. `rqTimer` is the RQ timer value last
received in the PDU session establishment procedure or a network-requested modification
(`none`: never received, the default standardized value applies). -/
structure RqState where
  rules : List DerivedRule := []
  rqTimer : Option RqTimer := none
  inNbN1 : Bool := false
  deriving DecidableEq, Repr

/-- What the UE can do for a session: the PDU session type, whether the UE supports and has
indicated reflective QoS, and whether the session has the control plane only indication. -/
structure RqConfig where
  sessionType : PduSessionType
  supported : Bool
  controlPlaneOnly : Bool
  tickSeconds : Nat

/-- Reflective QoS is applicable to a session of IPv4, IPv6, IPv4v6 or Ethernet type, with
the UE support, without the control plane only indication and not in NB-N1 mode. -/
@[req "REQ-24501-6.2.5.1.4.1-001" "REQ-24501-6.2.5.1.4.1-002"]
def RqConfig.applicable (c : RqConfig) (s : RqState) : Bool :=
  c.supported && !c.controlPlaneOnly && !s.inNbN1 &&
    (match c.sessionType with
     | .ipv4 | .ipv6 | .ipv4v6 | .ethernet => true
     | _ => false)

/-- The T3583 value in ticks: the RQ timer value last received, or the default standardized
value (table 10.3.1) if none was received; `none` when the RQ timer is deactivated or zero (the
use of reflective QoS is revoked). A started timer lasts at least one tick. -/
@[req "REQ-24501-6.2.5.1.4.3-005" "REQ-24501-6.2.5.1.4.4-001"]
def t3583Ticks (tickSeconds : Nat) : Option RqTimer → Option Nat
  | none => some (max 1 (secondsToTicks tickSeconds UeTimer.t3583.defaultSeconds))
  | some .deactivated => none
  | some (.seconds 0) => none
  | some (.seconds n) => some (max 1 (n / tickSeconds))

/-- The effect of a DL packet that is marked with an RQI: creation of a derived rule, or the
restart of the timer of the existing rule with the same UL filter and replacement of its QFI. -/
inductive RqOut where
  | created (qfi : Nat)
  | restarted (qfi : Nat)
  | qfiReplaced (old new : Nat)
  /-- RQI ignored: no packet filter for UL direction can be derived (or reflective QoS is not
  applicable); the packet is handled normally. -/
  | rqiIgnored
  | expired (qfi : Nat)
  | allRemoved
  /-- A request to revoke the usage of reflective QoS is sent. -/
  | revokeRequested
  deriving DecidableEq, Repr

/-- Insert or refresh the derived rule of a filter: a rule with the same UL filter is restarted
with `ticks` and takes the new QFI; otherwise a new rule is created. -/
def upsert (ticks qfi : Nat) (f : List PfComponent) : List DerivedRule → List DerivedRule × List RqOut
  | [] => ([⟨qfi, f, ticks⟩], [.created qfi])
  | r :: rs =>
    if r.filter = f then
      (⟨qfi, f, ticks⟩ :: rs,
       .restarted qfi :: (if r.qfi = qfi then [] else [.qfiReplaced r.qfi qfi]))
    else
      let x := upsert ticks qfi f rs
      (r :: x.1, x.2)

/-- One tick for the rules: the timers that reach zero expire and their rules are removed. -/
def tickRules (rs : List DerivedRule) : List DerivedRule :=
  (rs.filter fun r => 1 < r.remaining).map fun r => { r with remaining := r.remaining - 1 }

/-- The rules whose timer expires at the tick. -/
def expiredRules (rs : List DerivedRule) : List RqOut :=
  (rs.filter fun r => !(1 < r.remaining)).map fun r => .expired r.qfi

/-- The inputs of reflective QoS. -/
inductive RqInput where
  /-- A DL user data packet marked with a QFI, and with an RQI when `rqi`. -/
  | dlPacket (pkt : DlPacket) (qfi : Nat) (rqi : Bool)
  | tick
  /-- The RQ timer value of the PDU session establishment or network-requested modification. -/
  | rqTimerReceived (v : RqTimer)
  /-- The UE asks to revoke the usage of reflective QoS (`supported` and indicated before). -/
  | revoke
  /-- The network accepts the revocation with the given RQ timer value. -/
  | revokeAccepted (v : RqTimer)
  /-- The PDU session is released. -/
  | released
  /-- Inter-system mobility to NB-N1 mode (from WB-N1 mode or NR connected to 5GCN) of a PDU
  session kept active. -/
  | enterNbN1
  /-- The UE leaves NB-N1 mode. -/
  | leaveNbN1
  deriving DecidableEq, Repr

/-- The step function. -/
@[req "REQ-24501-6.2.5.1.4.3-001" "REQ-24501-6.2.5.1.4.3-002" "REQ-24501-6.2.5.1.4.3-003"
  "REQ-24501-6.2.5.1.4.3-004" "REQ-24501-6.2.5.1.4.3-005" "REQ-24501-6.2.5.1.4.4-001"
  "REQ-24501-6.2.5.1.4.4-002" "REQ-24501-6.2.5.1.4.5-001" "REQ-24501-6.2.5.1.4.5-002"
  "REQ-24501-6.2.5.1.4.5-003" "REQ-24501-6.2.5.1.4.5-004" "REQ-24501-6.2.5.1.4.5-005"
  "REQ-24501-6.2.5.1.4.6-001" "REQ-24501-6.2.5.1.4.1-003"]
def rqStep (c : RqConfig) (s : RqState) : RqInput → RqState × List RqOut
  | .dlPacket pkt qfi rqi =>
    if !rqi || !c.applicable s then (s, [])
    else
      match t3583Ticks c.tickSeconds s.rqTimer, deriveUlFilter c.sessionType pkt with
      | some ticks, some f =>
        let x := upsert ticks qfi f s.rules
        ({ s with rules := x.1 }, x.2)
      | _, _ => (s, [.rqiIgnored])
  | .tick => ({ s with rules := tickRules s.rules }, expiredRules s.rules)
  | .rqTimerReceived v => ({ s with rqTimer := some v }, [])
  | .revoke => (s, if c.supported && !c.controlPlaneOnly then [.revokeRequested] else [])
  | .revokeAccepted v =>
    ({ s with rqTimer := some v, rules := if t3583Ticks c.tickSeconds (some v) = none then [] else s.rules },
     if t3583Ticks c.tickSeconds (some v) = none then [.allRemoved] else [])
  | .released => ({ s with rules := [] }, [.allRemoved])
  | .enterNbN1 => ({ s with rules := [], inNbN1 := true }, [.allRemoved])
  | .leaveNbN1 => ({ s with inNbN1 := false }, [])

/-- The invariant: each UL packet filter has at most one derived rule, and every timer runs. -/
def RqState.inv (s : RqState) : Prop :=
  s.rules.Pairwise (fun a b => a.filter ≠ b.filter) ∧ ∀ r ∈ s.rules, 1 ≤ r.remaining

theorem upsert_mem (ticks qfi : Nat) (f : List PfComponent) (l : List DerivedRule) :
    ∀ x ∈ (upsert ticks qfi f l).1, x.filter = f ∨ x ∈ l := by
  induction l with
  | nil => intro x hx; simp [upsert] at hx; simp [hx]
  | cons r rs ih =>
    intro x hx
    by_cases h : r.filter = f
    · simp only [upsert, h, ite_true, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · simp [hx]
    · simp only [upsert, h, ite_false, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · rcases ih x hx with e | e <;> simp [e]

theorem upsert_pairwise (ticks qfi : Nat) (f : List PfComponent) (l : List DerivedRule)
    (h : l.Pairwise (fun a b => a.filter ≠ b.filter)) :
    (upsert ticks qfi f l).1.Pairwise (fun a b => a.filter ≠ b.filter) := by
  induction l with
  | nil => simp [upsert]
  | cons r rs ih =>
    rw [List.pairwise_cons] at h
    by_cases hr : r.filter = f
    · simp only [upsert, hr, ite_true]
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, h.2⟩
      have := h.1 y hy
      show f ≠ y.filter
      rw [← hr]; exact this
    · simp only [upsert, hr, ite_false]
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih h.2⟩
      rcases upsert_mem ticks qfi f rs y hy with e | e
      · rw [e]; exact hr
      · exact h.1 y e

theorem upsert_remaining (ticks qfi : Nat) (f : List PfComponent) (l : List DerivedRule)
    (ht : 1 ≤ ticks) (h : ∀ r ∈ l, 1 ≤ r.remaining) :
    ∀ r ∈ (upsert ticks qfi f l).1, 1 ≤ r.remaining := by
  induction l with
  | nil => intro r hr; simp [upsert] at hr; simp [hr, ht]
  | cons x xs ih =>
    intro r hr
    by_cases hx : x.filter = f
    · simp only [upsert, hx, ite_true, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ht
      · exact h r (by simp [hr])
    · simp only [upsert, hx, ite_false, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact h _ (by simp)
      · exact ih (fun r hr => h r (by simp [hr])) r hr

theorem t3583Ticks_pos (ts : Nat) (v : Option RqTimer) (n : Nat) (h : t3583Ticks ts v = some n) :
    1 ≤ n := by
  rcases v with _ | _ | _ | m <;> simp [t3583Ticks] at h <;> omega

theorem tickRules_inv (s : RqState) (h : s.inv) : (RqState.inv { s with rules := tickRules s.rules }) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold tickRules
    apply List.Pairwise.map _ _ (h1.filter _)
    intro a b hab; simpa using hab
  · intro r hr
    simp only [tickRules, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hr
    simp only; omega

/-- The invariant holds initially and is preserved by every input: at most one derived QoS rule
per packet filter for UL direction, and a timer T3583 running for every rule. -/
theorem rqStep_inv (c : RqConfig) (s : RqState) (i : RqInput) (h : s.inv) :
    (rqStep c s i).1.inv := by
  have hrules : ∀ (s' : RqState), s'.rules = [] → s'.inv := fun s' e => by simp [RqState.inv, e]
  cases i with
  | dlPacket pkt qfi rqi =>
    simp only [rqStep]
    split
    · exact h
    · split
      · next ticks f hq _ =>
        have := t3583Ticks_pos _ _ _ hq
        exact ⟨upsert_pairwise _ _ _ _ h.1, upsert_remaining _ _ _ _ this h.2⟩
      · exact h
  | tick => exact tickRules_inv s h
  | rqTimerReceived v => exact h
  | revoke => exact h
  | revokeAccepted v =>
    simp only [rqStep]
    split
    · exact hrules _ rfl
    · exact h
  | released => exact hrules _ rfl
  | enterNbN1 => exact hrules _ rfl
  | leaveNbN1 => exact h

/-- The initial state satisfies the invariant. -/
theorem init_inv : RqState.inv {} := by simp [RqState.inv]

/-- Release of the PDU session removes every derived rule (so stops every T3583). -/
@[req "REQ-24501-6.2.5.1.4.5-002" "REQ-24501-6.2.5.1.4.5-005"]
theorem released_removes (c : RqConfig) (s : RqState) :
    (rqStep c s .released).1.rules = [] := rfl

/-- Mobility to NB-N1 mode removes every derived rule, and reflective QoS stops being applicable. -/
@[req "REQ-24501-6.2.5.1.4.5-004" "REQ-24501-6.2.5.1.4.5-005"]
theorem nbN1_removes (c : RqConfig) (s : RqState) :
    (rqStep c s .enterNbN1).1.rules = [] ∧ c.applicable (rqStep c s .enterNbN1).1 = false := by
  simp [rqStep, RqConfig.applicable]

/-- Acceptance of the revocation with a deactivated or zero RQ timer removes every derived rule. -/
@[req "REQ-24501-6.2.5.1.4.5-003" "REQ-24501-6.2.5.1.4.5-005"]
theorem revokeAccepted_removes (c : RqConfig) (s : RqState) (v : RqTimer)
    (hv : v = .deactivated ∨ v = .seconds 0) : (rqStep c s (.revokeAccepted v)).1.rules = [] := by
  rcases hv with rfl | rfl <;> simp [rqStep, t3583Ticks]

/-- A DL packet with an RQI and a derivable filter, with no rule yet with this filter, creates a
rule with the received QFI, precedence 80 and a running T3583 timer. -/
@[req "REQ-24501-6.2.5.1.4.3-001" "REQ-24501-6.2.5.1.4.3-002" "REQ-24501-6.2.5.1.4.3-003"
  "REQ-24501-6.2.5.1.4.3-004" "REQ-24501-6.2.5.1.4.3-005"]
theorem dl_creates (c : RqConfig) (s : RqState) (pkt : DlPacket) (qfi ticks : Nat)
    (f : List PfComponent) (ha : c.applicable s = true)
    (ht : t3583Ticks c.tickSeconds s.rqTimer = some ticks)
    (hf : deriveUlFilter c.sessionType pkt = some f) (hn : ∀ r ∈ s.rules, r.filter ≠ f) :
    ∃ r ∈ (rqStep c s (.dlPacket pkt qfi true)).1.rules,
      r.qfi = qfi ∧ r.filter = f ∧ r.remaining = ticks ∧ derivedPrecedence = 80 ∧
      (rqStep c s (.dlPacket pkt qfi true)).2 = [.created qfi] := by
  have key : ∀ l : List DerivedRule, (∀ r ∈ l, r.filter ≠ f) →
      (upsert ticks qfi f l).2 = [.created qfi] ∧ (⟨qfi, f, ticks⟩ : DerivedRule) ∈ (upsert ticks qfi f l).1 := by
    intro l
    induction l with
    | nil => intro _; simp [upsert]
    | cons x xs ih =>
      intro hl
      have hx := hl x (by simp)
      obtain ⟨a, b⟩ := ih (fun r hr => hl r (by simp [hr]))
      simp [upsert, hx, a, b]
  obtain ⟨k1, k2⟩ := key s.rules hn
  simp only [rqStep, ha, ht, hf, Bool.not_true, Bool.false_or, Bool.not_eq_true',
    Bool.false_eq_true, ite_false, not_false_eq_true]
  exact ⟨_, k2, rfl, rfl, rfl, rfl, k1⟩

/-- A DL packet with an RQI whose filter equals the one of an existing rule restarts its timer
and replaces its QFI. -/
@[req "REQ-24501-6.2.5.1.4.4-001" "REQ-24501-6.2.5.1.4.4-002"]
theorem upsert_restart (ticks qfi : Nat) (f : List PfComponent) (q : Nat) (rs : List DerivedRule) :
    (upsert ticks qfi f (⟨q, f, 1⟩ :: rs)).1 = ⟨qfi, f, ticks⟩ :: rs ∧
    (upsert ticks qfi f (⟨q, f, 1⟩ :: rs)).2 =
      .restarted qfi :: (if q = qfi then [] else [.qfiReplaced q qfi]) := by
  simp [upsert]

/-- The RQI is ignored, and the state unchanged, when no packet filter can be derived. -/
@[req "REQ-24501-6.2.5.1.4.6-001"]
theorem dl_ignored (c : RqConfig) (s : RqState) (pkt : DlPacket) (qfi : Nat)
    (hf : deriveUlFilter c.sessionType pkt = none) :
    (rqStep c s (.dlPacket pkt qfi true)).1 = s := by
  simp only [rqStep, Bool.not_true, Bool.false_or]
  split
  · rfl
  · simp [hf]

/-- A packet without RQI never changes the derived rules. -/
theorem dl_no_rqi (c : RqConfig) (s : RqState) (pkt : DlPacket) (qfi : Nat) :
    rqStep c s (.dlPacket pkt qfi false) = (s, []) := by simp [rqStep]

/-- A rule whose timer reaches zero at the tick is reported as expired (and removed, see
`tick_mem`). -/
@[req "REQ-24501-6.2.5.1.4.5-001"]
theorem tick_expiry (c : RqConfig) (s : RqState) (r : DerivedRule) (hr : r ∈ s.rules)
    (h : r.remaining ≤ 1) : RqOut.expired r.qfi ∈ (rqStep c s .tick).2 := by
  simp only [rqStep, expiredRules, List.mem_map, List.mem_filter]
  exact ⟨r, ⟨hr, by simp; omega⟩, rfl⟩

/-- Rules still present after a tick are the ones whose timer had not expired, decremented. -/
@[req "REQ-24501-6.2.5.1.4.5-001"]
theorem tick_mem (c : RqConfig) (s : RqState) (r : DerivedRule) :
    r ∈ (rqStep c s .tick).1.rules ↔ ∃ x ∈ s.rules, 1 < x.remaining ∧ r = { x with remaining := x.remaining - 1 } := by
  simp only [rqStep, tickRules, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨a, b⟩, e⟩; exact ⟨x, a, b, e.symm⟩
  · rintro ⟨x, a, b, e⟩; exact ⟨x, ⟨a, b⟩, e.symm⟩

/-- A request to revoke reflective QoS is only made by a UE that supports it. -/
@[req "REQ-24501-6.2.5.1.4.1-003"]
theorem revoke_only_if_supported (c : RqConfig) (s : RqState) (h : c.supported = false) :
    (rqStep c s .revoke).2 = [] := by simp [rqStep, h]

/-! ## Tests -/

private def cfg : RqConfig := ⟨.ipv4, true, false, 1⟩
private def v4 (proto : UInt8) : IpHdr :=
  ⟨false, [10, 0, 0, 1], [10, 0, 0, 2], proto, 80, 5000, .none, false⟩
private def udpPkt : DlPacket := .ip (v4 17)
private def run (c : RqConfig) (s : RqState) (is : List RqInput) : RqState × List RqOut :=
  is.foldl (fun (a : RqState × List RqOut) i => let r := rqStep c a.1 i; (r.1, a.2 ++ r.2)) (s, [])

#guard deriveUlFilter .ipv4 udpPkt = some
  [.ipv4Remote [10, 0, 0, 1] [255, 255, 255, 255], .ipv4Local [10, 0, 0, 2] [255, 255, 255, 255],
   .protocolId 17, .localPort 5000, .remotePort 80]
#guard deriveUlFilter .ipv6 udpPkt = none
#guard deriveUlFilter .ipv4v6 (.ip (v4 1)) = none           -- ICMP
#guard deriveUlFilter .ipv4v6 (.ip (v4 50)) = none          -- ESP without uplink SA
#guard deriveUlFilter .ipv4 (.ip { v4 50 with sa := .unknownSpi }) = some
  [.ipv4Remote [10, 0, 0, 1] [255, 255, 255, 255], .ipv4Local [10, 0, 0, 2] [255, 255, 255, 255],
   .protocolId 50]
#guard deriveUlFilter .ipv4 (.ip { v4 50 with sa := .spi 77 }) = some
  [.ipv4Remote [10, 0, 0, 1] [255, 255, 255, 255], .ipv4Local [10, 0, 0, 2] [255, 255, 255, 255],
   .protocolId 50, .spi 77]
#guard deriveUlFilter .ipv4 (.ip { v4 17 with sa := .spi 5, udpEncapEsp := true }) = some
  [.ipv4Remote [10, 0, 0, 1] [255, 255, 255, 255], .ipv4Local [10, 0, 0, 2] [255, 255, 255, 255],
   .protocolId 17, .localPort 5000, .remotePort 80, .spi 5]
#guard deriveUlFilter .unstructured udpPkt = none
#guard deriveUlFilter .ethernet (.eth ⟨[1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2], some ⟨7, 3, true⟩, none,
  0x88B5, none⟩) = some
  [.dstMac [2, 2, 2, 2, 2, 2], .srcMac [1, 1, 1, 1, 1, 1], .cVid 7, .cPcpDei 3 true, .ethertype 0x88B5]
#guard deriveUlFilter .ethernet (.eth ⟨[1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2], none, none,
  100, none⟩) = some [.dstMac [2, 2, 2, 2, 2, 2], .srcMac [1, 1, 1, 1, 1, 1]]
#guard (deriveUlFilter .ethernet (.eth ⟨[1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2], none, some ⟨1, 0, false⟩,
  0x0800, some (v4 6)⟩)).map List.length = some 10

-- creation, restart with QFI replacement, expiry after the default value (60 ticks of 1 s)
#guard (run cfg {} [.dlPacket udpPkt 5 true]).2 = [.created 5]
#guard (run cfg {} [.dlPacket udpPkt 5 true]).1.rules.map (·.remaining) = [60]
#guard (run cfg {} [.dlPacket udpPkt 5 true, .tick, .tick, .dlPacket udpPkt 6 true]).2 =
  [.created 5, .restarted 6, .qfiReplaced 5 6]
#guard (run cfg {} [.dlPacket udpPkt 5 true, .tick, .tick, .dlPacket udpPkt 6 true]).1.rules.map
  (fun r => (r.qfi, r.remaining)) = [(6, 60)]
#guard (run cfg {} ([.rqTimerReceived (.seconds 3), .dlPacket udpPkt 5 true] ++ List.replicate 2 .tick)).1.rules.length = 1
#guard (run cfg {} ([.rqTimerReceived (.seconds 3), .dlPacket udpPkt 5 true] ++ List.replicate 3 .tick)).1.rules = []
#guard (run cfg {} ([.rqTimerReceived (.seconds 3), .dlPacket udpPkt 5 true] ++ List.replicate 3 .tick)).2 =
  [.created 5, .expired 5]
-- release, NB-N1, revocation
#guard (run cfg {} [.dlPacket udpPkt 5 true, .released]).1.rules = []
#guard (run cfg {} [.dlPacket udpPkt 5 true, .enterNbN1, .dlPacket udpPkt 5 true]).1.rules = []
#guard (run cfg {} [.dlPacket udpPkt 5 true, .revoke, .revokeAccepted .deactivated]).2 =
  [.created 5, .revokeRequested, .allRemoved]
#guard (run cfg {} [.revokeAccepted (.seconds 0), .dlPacket udpPkt 5 true]).1.rules = []
-- RQI ignored when no filter can be derived or reflective QoS is not applicable
#guard (run cfg {} [.dlPacket (.ip (v4 1)) 5 true]).2 = [.rqiIgnored]
#guard (run { cfg with controlPlaneOnly := true } {} [.dlPacket udpPkt 5 true]).2 = []
#guard (run { cfg with sessionType := .unstructured } {} [.dlPacket udpPkt 5 true]).2 = []
#guard (run cfg {} [.dlPacket udpPkt 5 false]).2 = []
#guard (run { cfg with supported := false } {} [.revoke]).2 = []
-- two different filters, two rules; classification sees them with precedence 80
#guard (run cfg {} [.dlPacket udpPkt 5 true, .dlPacket (.ip { v4 17 with srcPort := 81 }) 6 true]).1.rules.length = 2
#guard (DerivedRule.toQRule ⟨5, [.protocolId 17], 3⟩).precedence = 80

end FiveGLean.TS24501.SM.Gen
