/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Ie.Part10

/-!
# TS 29.244 clause 5.33: edge computing

EAS discovery and relocation, DNS steering, address replacement, direct QoS
monitoring reporting, HR-SBO and N6 delay measurement.
-/

namespace FiveGLean.TS29244.EdgeComputing

/-- UP function features of this clause. -/
structure Features where
  iprep : Bool := false
  dnsts : Bool := false
  drqos : Bool := false
  un6tu : Bool := false
  umn6ip : Bool := false
  un6dm : Bool := false
  deriving DecidableEq, Repr

/-- An IP address and port of an inner packet. -/
structure Endpoint where
  address : Nat
  port : Nat
  deriving DecidableEq, Repr

/-- Replacement of the address and port of one side. -/
structure Replacement where
  address : Option Nat
  port : Option Nat
  deriving DecidableEq, Repr

/-- Apply a replacement to an endpoint. -/
def Replacement.apply (r : Replacement) (e : Endpoint) : Endpoint :=
  ⟨r.address.getD e.address, r.port.getD e.port⟩

/-- Edge relocation: the SMF instructs replacement of source or destination,
which needs a UPF with IPREP. -/
def replaceEndpoints (f : Features) (src dst : Option Replacement) (s d : Endpoint) :
    Endpoint × Endpoint :=
  if f.iprep then ((src.map (·.apply s)).getD s, (dst.map (·.apply d)).getD d) else (s, d)

theorem replaceEndpoints_unsupported (f : Features) (h : f.iprep = false)
    (a b : Option Replacement) (s d : Endpoint) : replaceEndpoints f a b s d = (s, d) := by
  simp [replaceEndpoints, h]

/-- Where DNS traffic of the matching rule goes. -/
inductive DnsTarget where
  | localDnsServer
  | localPsa
  | veasdf
  deriving DecidableEq, Repr

/-- Option C: the UL CL or BP routes traffic destined to the local DN, DNS query
messages included. -/
def localRoute (localPrefixes : List Nat) (dst : Nat) : Bool := localPrefixes.contains dst

/-- Option D: DNS queries of an FQDN range are routed locally by the UL CL and
the local PSA; the UPF must have DNSTS. -/
def dnsSteering (f : Features) (routable matched : Bool) : Option (DnsTarget × DnsTarget) :=
  if f.dnsts && routable && matched then some (.localPsa, .localDnsServer) else none

/-- Direct reporting of QoS monitoring events needs DRQOS and a Direct Reporting
Information IE in the SRR. -/
def directReportUri (f : Features) (uri : Option String) : Option String :=
  if f.drqos then uri else none

/-- HR-SBO with V-EASDF: queries are sent with address replacement, responses
have their source replaced. -/
def veasdfRules (veasdf real : Endpoint) : (Replacement × Replacement) :=
  (⟨some veasdf.address, some veasdf.port⟩, ⟨some real.address, some real.port⟩)

theorem veasdf_roundtrip (v r s : Endpoint) :
    (veasdfRules v r).1.apply s = v ∧ (veasdfRules v r).2.apply v = r := by
  simp [veasdfRules, Replacement.apply]

/-! ## HR-SBO with overlapping UE addresses (5.33.7) -/

/-- N6 tunnel routing information. -/
structure N6Tunnel where
  upfAddress : Nat
  upfPort : Option Nat
  easdfAddress : Nat
  easdfPort : Option Nat
  deriving DecidableEq, Repr

/-- The V-SMF may use tunnelling over N6 when the V-UPF indicates support of UN6TU: the UL FAR
carries N6 Routing Information; the DL PDR has the reverse endpoints (the V-UPF address is the
destination). -/
@[req "REQ-29244-5.33.7-002"]
def n6Route (f : Features) (requested : Bool) (t : N6Tunnel) : Option N6Tunnel :=
  if requested && f.un6tu then some t else none

/-- Source and destination in the N6 Routing Information of the UL FAR: from the V-UPF to
the V-EASDF. -/
@[req "REQ-29244-5.33.7-005"]
def n6Uplink (t : N6Tunnel) : Endpoint × Endpoint :=
  (⟨t.upfAddress, t.upfPort.getD 0⟩, ⟨t.easdfAddress, t.easdfPort.getD 0⟩)

/-- Source and destination in the N6 Routing Information of the DL PDR: from the V-EASDF to
the V-UPF. -/
@[req "REQ-29244-5.33.7-007"]
def n6Downlink (t : N6Tunnel) : Endpoint × Endpoint :=
  (⟨t.easdfAddress, t.easdfPort.getD 0⟩, ⟨t.upfAddress, t.upfPort.getD 0⟩)

/-- Sessions with overlapping addresses need distinct tunnels. -/
def tunnelsDistinct (sessions : List (Nat × Nat)) : Bool :=
  decide (sessions.map fun s => (s.1, s.2)).Nodup

/-- Alternatively the V-SMF may ask a V-UPF that supports UMN6IP to map the UE address to an N6
address that the V-UPF assigns. It may ask for the same address for the several DL PDRs of one
request or one Traffic Endpoint (`share`). The result pairs each PDR with its address. -/
@[req "REQ-29244-5.33.7-009" "REQ-29244-5.33.7-011"]
def assignMapped (f : Features) (requested share : Bool) (next : Nat) (pdrs : List Nat) :
    List (Nat × Nat) :=
  if requested && f.umn6ip then
    if share then pdrs.map (·, next) else pdrs.zipIdx.map fun x => (x.1, next + x.2)
  else []

theorem assignMapped_shared (f : Features) (r : Bool) (n : Nat) (p : List Nat) :
    ∀ x ∈ assignMapped f r true n p, x.2 = n := by
  intro x hx
  unfold assignMapped at hx
  split at hx
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl
  · cases hx

/-- Uplink replaces the UE address by the mapped one, downlink reverses it. -/
def mapAddress (ue mapped a : Nat) (uplink : Bool) : Nat :=
  if uplink then (if a = ue then mapped else a) else (if a = mapped then ue else a)

theorem mapAddress_roundtrip (ue mapped : Nat) :
    mapAddress ue mapped (mapAddress ue mapped ue true) false = ue := by simp [mapAddress]

/-- What the V-SMF instructs the V-UPF for the address mapping: CHOOSE IPV4 in the Mapped N6
IP Address IE, the UMN6RS bit in the UL FAR, and in the DL FAR the DIPV4 bit with the UE
private address as new destination. -/
structure N6MappingInstructions where
  chooseIpv4 : Bool
  umn6rs : Bool
  dlDestination : Option Nat
  deriving DecidableEq, Repr

/-- The V-UPF assigns a mapped N6 address (the free address `free`) and, as instructed,
replaces the source address of uplink packets by it and the destination address of downlink
packets sent to it by the UE address. The result is the assigned address and the new source
and destination addresses. -/
@[req "REQ-29244-5.33.7-014"]
def applyN6Mapping (i : N6MappingInstructions) (free : Nat) (uplink : Bool) (src dst : Nat) :
    Option Nat × Nat × Nat :=
  if !i.chooseIpv4 then (none, src, dst)
  else if uplink then (some free, if i.umn6rs then free else src, dst)
  else (some free, src,
    match i.dlDestination with
    | some ue => if dst = free then ue else dst
    | none => dst)

/-! ## N6 delay measurement (5.33.8) -/

/-- Measurement protocols. -/
inductive Protocol where
  | owamp
  | twamp
  | stamp
  deriving DecidableEq, Repr

/-- Roles the UPF supports per protocol. -/
def upfRoles : Protocol → List String
  | .owamp => ["Control-Client", "Fetch-Client", "Session-Sender"]
  | .twamp => ["Control-Client", "Session-Sender"]
  | .stamp => ["Session-Sender"]

/-- UN6DM and the supported protocols. -/
structure Capability where
  un6dm : Bool
  protocols : List Protocol
  deriving DecidableEq, Repr

/-- The reporting type. -/
inductive Mode where
  | periodic (period : Nat)
  | eventTriggered (minThreshold maxThreshold avgThreshold : Option Nat) (minWait : Nat)
  deriving DecidableEq, Repr

/-- The N6 Delay Measurement Control Information. -/
structure Control where
  id : Nat
  endpoints : List Nat
  networkInstance : Nat
  protocols : List Protocol
  port : Option Nat
  securityMode : Option Nat
  key : Option (Nat × List UInt8)
  mode : Option Mode
  immediate : Bool
  deriving DecidableEq, Repr

/-- Protocol parameters, reporting type, period, thresholds and wait time are
carried in the control; periodic and event triggered are exclusive by
construction and immediate reporting combines with either. -/
@[req "REQ-29244-5.33.8.2-012"]
def Control.valid (c : Control) : Bool :=
  !c.endpoints.isEmpty && !c.protocols.isEmpty && (c.mode.isSome || c.immediate)

/-- The N6 Delay Measurement Control Information that the SMF provisions: one or more
measurement endpoints, with the measurement protocols they support. -/
@[req "REQ-29244-5.33.8.2-003" "REQ-29244-5.33.8.2-005"]
def Control.request (id endpoint : Nat) (moreEndpoints : List Nat) (networkInstance : Nat)
    (protocol : Protocol) (moreProtocols : List Protocol) (mode : Option Mode)
    (immediate : Bool) : Control :=
  { id := id, endpoints := endpoint :: moreEndpoints, networkInstance := networkInstance
    protocols := protocol :: moreProtocols, port := none, securityMode := none, key := none
    mode := mode, immediate := immediate }

/-- The min wait time is part of event triggered reporting. -/
def minWaitOf (c : Control) : Option Nat :=
  match c.mode with
  | some (.eventTriggered _ _ _ w) => some w
  | _ => none

/-- The UPF instances of the control information. -/
abbrev Controls := List Control

/-- Provisioning adds new instances and replaces existing ones with the same id;
the others stay. -/
@[req "REQ-29244-5.33.8.2-013" "REQ-29244-5.33.8.2-015" "REQ-29244-5.33.8.2-016"
  "REQ-29244-5.33.8.2-017"]
def provision (cs : Controls) (c : Control) : Controls :=
  cs.filter (·.id != c.id) ++ [c]

theorem provision_keeps_others (cs : Controls) (c x : Control) (h : x ∈ cs) (hid : x.id ≠ c.id) :
    x ∈ provision cs c := by
  simp [provision, h, hid]

/-- An N6 Delay Measurement Control Information IE received in an Association Update Request:
`none` for a null length, otherwise its ID and, when it has other IEs, what they carry. -/
abbrev ReceivedControl := Option (Nat × Option Control)

/-- Apply a received IE: a null length stops all the instances, the ID alone stops that
instance, and other IEs replace all the earlier information of the instance. -/
@[req "REQ-29244-5.33.8.2-018" "REQ-29244-5.33.8.2-020" "REQ-29244-5.33.8.2-022"]
def applyUpdate (cs : Controls) : ReceivedControl → Controls
  | none => []
  | some (i, none) => cs.filter (·.id != i)
  | some (i, some c) => provision cs { c with id := i }

theorem stopAll_empty (cs : Controls) : applyUpdate cs none = [] := rfl

/-- The endpoints measured: those of the remaining instances. -/
def measured (cs : Controls) : List Nat := cs.flatMap (·.endpoints)

/-- Measurement results. -/
structure Delay where
  average : Nat
  minimum : Option Nat
  maximum : Option Nat
  deriving DecidableEq, Repr

/-- A measurement report or a failure report, with endpoint, network instance and
reporting type or cause. -/
structure Report where
  endpoint : Nat
  networkInstance : Nat
  mode : Option Mode
  result : Delay ⊕ Nat
  deriving Repr

/-- The report content: the measurements, one-way delays, or the failure cause. -/
@[req "REQ-29244-5.33.8.3-015" "REQ-29244-5.33.8.3-012" "REQ-29244-5.33.8.3-013"]
def report (c : Control) (endpoint : Nat) (result : Delay ⊕ Nat) : Report :=
  ⟨endpoint, c.networkInstance, c.mode, result⟩

/-- A failure report carries endpoint, network instance and cause. -/
@[req "REQ-29244-5.33.8.3-019" "REQ-29244-5.33.8.3-020" "REQ-29244-5.33.8.3-021"]
def failureReport (c : Control) (endpoint cause : Nat) : Report :=
  report c endpoint (.inr cause)

/-- Whether a measurement matches or exceeds a threshold. -/
def reaches (t : Option Nat) (v : Option Nat) : Bool :=
  match t, v with
  | some a, some b => decide (a ≤ b)
  | _, _ => false

/-- A measurement reaches one of the thresholds of an event triggered control. -/
def exceeds (mn mx av : Option Nat) (d : Delay) : Bool :=
  reaches mn d.minimum || reaches mx d.maximum || reaches av (some d.average)

/-- Immediate reports are due as soon as measured, periodic ones when the measurement period
has passed since the last report, event triggered ones when a threshold is reached. -/
def due (c : Control) (sinceLast : Nat) (d : Delay) : Bool :=
  c.immediate ||
    match c.mode with
    | some (.periodic period) => decide (period ≤ sinceLast)
    | some (.eventTriggered mn mx av _) => exceeds mn mx av d
    | none => false

/-- A measurement report that the UPF sends to the SMF. -/
structure ReportToSmf where
  report : Report
  deriving Repr

/-- The report of a measurement result towards a measurement endpoint, for the SMF. -/
def toSmf (c : Control) (endpoint : Nat) (d : Delay) : ReportToSmf :=
  ⟨report c endpoint (.inl d)⟩

/-- The UPF sends a measurement report to the SMF as soon as it has performed the measurements
for immediate reporting, at every measurement period for periodic reporting, and when a
threshold is reached for event triggered reporting. -/
@[req "REQ-29244-5.33.8.3-004" "REQ-29244-5.33.8.3-005" "REQ-29244-5.33.8.3-006"]
def reportDue (c : Control) (endpoint sinceLast : Nat) (d : Delay) : Option ReportToSmf :=
  if due c sinceLast d then some (toSmf c endpoint d) else none

/-- Held back during the waiting time: the most recent result is sent when it
ends, and reporting goes on. -/
structure Wait where
  until_ : Nat := 0
  pending : Option Delay := none
  deriving DecidableEq, Repr

/-- A measurement of an event triggered control that reaches a threshold is sent, unless the
minimum wait time is running: it is then kept as the latest one. -/
def onMeasurement (c : Control) (now : Nat) (w : Wait) (d : Delay) : Wait × Option Delay :=
  match c.mode with
  | some (.eventTriggered mn mx av minWait) =>
    if !exceeds mn mx av d then (w, none)
    else if w.until_ ≤ now then (⟨now + minWait, none⟩, some d)
    else ({ w with pending := some d }, none)
  | _ => (w, none)

/-- At the end of the wait the latest pending measurement is sent. -/
def onWaitEnd (now wait : Nat) (w : Wait) : Wait × Option Delay :=
  match w.pending with
  | some d => if w.until_ ≤ now then (⟨now + wait, none⟩, some d) else (w, none)
  | none => (w, none)

/-- After each waiting time the UPF goes on sending the SMF a report of every measurement that
reaches a reporting threshold. -/
@[req "REQ-29244-5.33.8.3-009"]
def reportOnMeasurement (c : Control) (endpoint now : Nat) (w : Wait) (d : Delay) :
    Wait × Option ReportToSmf :=
  let r := onMeasurement c now w d
  (r.1, r.2.map (toSmf c endpoint))

/-- A measurement that reaches a threshold during the minimum wait time is reported to the SMF
as soon as the waiting time is over. -/
@[req "REQ-29244-5.33.8.3-008"]
theorem reported_after_wait (c : Control) (endpoint now minWait : Nat) (w : Wait) (d : Delay)
    (mn mx av : Option Nat) (hm : c.mode = some (.eventTriggered mn mx av minWait))
    (he : exceeds mn mx av d = true) (hw : now < w.until_) :
    (onWaitEnd w.until_ minWait (reportOnMeasurement c endpoint now w d).1).2.map
        (toSmf c endpoint) = some (toSmf c endpoint d) := by
  simp [reportOnMeasurement, onMeasurement, onWaitEnd, hm, he, Nat.not_le.2 hw]

/-- After a failure the UPF retries with a growing period until told to stop;
success reports again. -/
def nextRetry (period : Nat) (success : Bool) : Nat := if success then 1 else 2 * period

/-! ## Reporting type and minimum wait time -/

/-- The Measurement Reporting Type value of a control information: PER, EVT and IRE. -/
def Control.reportingTypeValue (c : Control) : Ie.Env :=
  [some (.num (match c.mode with
    | some (.periodic _) => 1 + 4 * c.immediate.toNat
    | some (.eventTriggered _ _ _ _) => 2 + 4 * c.immediate.toNat
    | none => 4 * c.immediate.toNat))]

/-- The Measurement Reporting Type that the SMF provisions indicates periodic, event triggered
or immediate reporting, as the control information asks. -/
@[req "REQ-29244-5.33.8.2-007"]
theorem reportingType_indicates (c : Control) (h : c.valid = true) :
    Ie.measurementReportingType.wf c.reportingTypeValue = true ∧
      c.reportingTypeValue = [some (.num
        ((c.mode.any fun m => match m with | .periodic _ => true | _ => false).toNat +
          2 * (c.mode.any fun m => match m with | .eventTriggered .. => true | _ => false).toNat +
          4 * c.immediate.toNat))] := by
  have hv : c.mode.isSome || c.immediate = true := by
    simp only [Control.valid, Bool.and_eq_true] at h
    exact h.2
  unfold Control.reportingTypeValue
  rcases hm : c.mode with _ | ⟨p⟩ | ⟨mn, mx, av, w⟩ <;> cases hi : c.immediate <;>
    simp [hm, hi] at hv ⊢ <;> decide

/-- After a report of an event triggered control, no other report is sent for the endpoint
before the minimum wait time is over, neither on a new measurement nor from the pending one. -/
@[req "REQ-29244-5.33.8.2-010"]
theorem reportOnMeasurement_minWait (c : Control) (endpoint sent minWait : Nat) (w : Wait)
    (d : Delay) (mn mx av : Option Nat)
    (hm : c.mode = some (.eventTriggered mn mx av minWait))
    (he : exceeds mn mx av d = true) (hw : w.until_ ≤ sent) :
    (reportOnMeasurement c endpoint sent w d).2.isSome = true ∧
      ∀ now, now < sent + minWait → ∀ d',
        (reportOnMeasurement c endpoint now (reportOnMeasurement c endpoint sent w d).1 d').2 =
          none ∧
        (onWaitEnd now minWait
          (reportOnMeasurement c endpoint now
            (reportOnMeasurement c endpoint sent w d).1 d').1).2 = none := by
  have h1 : (reportOnMeasurement c endpoint sent w d).1 = ⟨sent + minWait, none⟩ := by
    simp [reportOnMeasurement, onMeasurement, hm, he, hw]
  refine ⟨by simp [reportOnMeasurement, onMeasurement, hm, he, hw], fun now hn d' => ?_⟩
  rw [h1]
  have hlt : ¬sent + minWait ≤ now := Nat.not_le.2 hn
  cases hx : exceeds mn mx av d' <;>
    simp [reportOnMeasurement, onMeasurement, onWaitEnd, hm, hx, hlt]

end FiveGLean.TS29244.EdgeComputing
