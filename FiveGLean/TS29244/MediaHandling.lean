/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.38: media related features

ECN marking for L4S, QoS monitoring, PDU set handling, N6 jitter and periodicity,
end of data burst, dynamic traffic characteristics, multiplexed media and on-path
N6 signalling.
-/

namespace FiveGLean.TS29244.MediaHandling

/-- UP function features of this clause. -/
structure Features where
  eml4s : Bool := false
  pdusm : Bool := false
  psitlm : Bool := false
  n6jedb : Bool := false
  dyntr : Bool := false
  muxmf : Bool := false
  moq : Bool := false
  conudp : Bool := false
  udpopt : Bool := false
  deriving DecidableEq, Repr

/-- All features are optional and used only when the UPF indicated them. -/
def enable (advertised requested : Bool) : Bool := advertised && requested

/-! ## ECN marking for L4S (5.38.1) -/

/-- Direction. -/
inductive Direction where
  | uplink
  | downlink
  deriving DecidableEq, Repr

/-- The ECN marking instruction of one QoS flow. -/
structure Ecn where
  enabled : List (Nat × Direction) := []
  deriving DecidableEq, Repr

/-- Enabled per flow and direction, for GBR and non GBR flows, with EML4S. -/
@[req "REQ-29244-5.38.1-002"]
def enableEcn (f : Features) (s : Ecn) (qfi : Nat) (d : Direction) : Ecn :=
  if f.eml4s then ⟨(qfi, d) :: s.enabled⟩ else s

/-- Stop marking for a flow. -/
@[req "REQ-29244-5.38.1-009"]
def stopEcn (s : Ecn) (qfi : Nat) : Ecn := ⟨s.enabled.filter (·.1 != qfi)⟩

theorem stopEcn_stops (s : Ecn) (q : Nat) (d : Direction) : (q, d) ∉ (stopEcn s q).enabled := by
  simp [stopEcn]

/-- The UPF marks the reported congestion percentage of the flow's packets. -/
@[req "REQ-29244-5.38.1-006"]
def markCount (s : Ecn) (qfi : Nat) (d : Direction) (percent packets : Nat) : Nat :=
  if s.enabled.contains (qfi, d) then packets * min percent 100 / 100 else 0

theorem markCount_le (s : Ecn) (q : Nat) (d : Direction) (p n : Nat) : markCount s q d p n ≤ n := by
  unfold markCount
  split
  · apply Nat.div_le_of_le_mul
    calc n * min p 100 ≤ n * 100 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
      _ = 100 * n := Nat.mul_comm _ _
  · exact Nat.zero_le _

/-- The SMF starts or stops the marking according to the NG-RAN reporting status
at establishment and handover. -/
def keepMarking (ngRanSupportsReporting marking : Bool) : Bool := marking && ngRanSupportsReporting

/-! ## QoS monitoring (5.38.2) -/

/-- What may be monitored. -/
inductive Monitored where
  | congestion
  | dataRate
  | roundTripDelay
  | availableBitrate
  deriving DecidableEq, Repr

/-- Available bitrate is monitored too. -/
def clauseOf : Monitored → String
  | .congestion => "5.39.3.3"
  | .dataRate => "5.39.3.4"
  | .roundTripDelay => "5.39.3.2"
  | .availableBitrate => "5.39.3.5"

/-! ## PDU set handling (5.38.3) -/

/-- The PDU set information put in the GTP-U header. -/
structure PduSetInfo where
  qfi : Nat
  setSequence : Nat
  sequenceInSet : Nat
  endPdu : Bool
  importance : Option Nat
  setSize : Nat
  endOfDataBurst : Bool := false
  deriving DecidableEq, Repr

/-- The PDU set information of a downlink PDU: the end indicator, the size in bytes of all the
PDUs of the set, and the importance of the set; for a PDU that belongs to no PDU set, the
importance for N6-unmarked PDUs when the SMF gave it. -/
@[req "REQ-29244-5.38.3-013" "REQ-29244-5.38.3-014" "REQ-29244-5.38.3-017"]
def pduSetInfo (qfi pssn psn : Nat) (pduSizes : List Nat) (setImportance unmarked : Option Nat) :
    PduSetInfo :=
  { qfi := qfi, setSequence := pssn, sequenceInSet := psn
    endPdu := decide (psn + 1 = pduSizes.length)
    importance := match setImportance with
      | some i => some i
      | none => unmarked
    setSize := pduSizes.sum }

theorem pduSetInfo_end (q s n : Nat) (l : List Nat) (i u : Option Nat) (h : l.length = n + 1) :
    (pduSetInfo q s n l i u).endPdu = true := by simp [pduSetInfo, h]

/-- PDU set marking per QoS flow, in the downlink direction only, with PDUSM and RAN
support. -/
@[req "REQ-29244-5.38.3-002"]
def startMarking (f : Features) (ranSupports : Bool) (marked : List Nat) (qfi : Nat)
    (d : Direction) : List Nat :=
  if f.pdusm && ranSupports && d == .downlink then qfi :: marked else marked

/-- Handover between NG-RAN nodes: stop where unsupported, start where newly
supported. -/
def onHandover (sourceSupports targetSupports : Bool) (marked flows : List Nat) : List Nat :=
  if targetSupports then (if sourceSupports then marked else flows) else []

theorem onHandover_unsupported (s : Bool) (m f : List Nat) : onHandover s false m f = [] := rfl

/-- For a QoS flow with PDU Set based Handling, a UPF with PSITLM may be asked to mark the
transport level packet by the PDU Set Importance. -/
@[req "REQ-29244-5.38.3-016"]
def transportMark (f : Features) (marked : List Nat) (requested : Bool) (qfi importance : Nat) :
    Option Nat :=
  if f.psitlm && marked.contains qfi && requested then some importance else none

/-! ## N6 jitter, periodicity and end of data burst (5.38.4) -/

/-- The jitter and periodicity measurement request. -/
structure JitterRequest where
  dlPeriodicity : Option Nat
  measureJitter : Bool
  measurePeriodicity : Bool
  endOfBurst : Bool
  deriving DecidableEq, Repr

/-- With N6JEDB; the known periodicity is given and missing ones are measured. -/
@[req "REQ-29244-5.38.4.2-003"]
def jitterRequest (f : Features) (known : Option Nat) (edb : Bool) : Option JitterRequest :=
  if f.n6jedb then some ⟨known, true, known.isNone, edb⟩ else none

/-- What the Traffic Parameter Measurement Indication asks the UPF to measure. -/
structure JitterIndication where
  n6Jitter : Bool
  dlPeriodicity : Bool
  ulPeriodicity : Bool
  deriving DecidableEq, Repr

/-- The SMF asks for the N6 jitter, and for the DL or UL periodicity when it does not receive
it from the PCF. -/
@[req "REQ-29244-5.38.4.2-004"]
def jitterMeasurementIndication (dlFromPcf ulFromPcf : Option Nat) : JitterIndication :=
  ⟨true, dlFromPcf.isNone, ulFromPcf.isNone⟩

/-- The N6 jitter request of a PFCP Session Establishment or Modification Request. -/
structure N6Request where
  indication : JitterIndication
  endOfDataBurst : Bool
  deriving DecidableEq, Repr

/-- With N6JEDB the SMF may request the N6 jitter measurement, the DL and UL periodicities
that it does not know, and the End of Data Burst indication. -/
@[req "REQ-29244-5.38.4.1-002"]
def n6Request (f : Features) (wanted : Bool) (dlFromPcf ulFromPcf : Option Nat) (edb : Bool) :
    Option N6Request :=
  if f.n6jedb && wanted then some ⟨jitterMeasurementIndication dlFromPcf ulFromPcf, edb⟩
  else none

/-- The UPF measures periodicity only when not given. -/
def periodicity (r : JitterRequest) (measured : Nat) : Nat := r.dlPeriodicity.getD measured

/-- QER indications of the media features. -/
structure QerIndications where
  edbmi : Bool := false
  dbsmi : Bool := false
  tnbmi : Bool := false
  rqi : Bool := false
  deriving DecidableEq, Repr

/-- The End of Data Burst is marked on the last PDU of a burst with EDBMI. -/
def marksEndOfBurst (q : QerIndications) (lastOfBurst : Bool) : Bool := q.edbmi && lastOfBurst

/-- When the SMF asked for it, the UPF marks the End of Data Burst in the PDU Set Information of
the packet that conveys the last PDU of a burst. -/
@[req "REQ-29244-5.38.4.4-001"]
def markEndOfBurst (q : QerIndications) (lastOfBurst : Bool) (i : PduSetInfo) : PduSetInfo :=
  { i with endOfDataBurst := marksEndOfBurst q lastOfBurst }

/-- The Protocol Description may tell the UPF how to find the last PDU, the burst
size, the next burst time or an expedited indication. -/
structure ProtocolDescription where
  protocol : Nat
  payloadType : Option Nat
  deriving DecidableEq, Repr

/-! ## Dynamic traffic characteristics (5.38.5) -/

/-- The DYNTR feature. -/
def dynamicTraffic (f : Features) : Bool := f.dyntr

/-- The burst size marked in the first DL packets of a burst. -/
def burstSizeMark (q : QerIndications) (firstPackets : Bool) (size : Nat) : Option Nat :=
  if q.dbsmi && firstPackets then some size else none

/-- The time to the next burst marked in DL packets. -/
def nextBurstMark (q : QerIndications) (time : Option Nat) : Option Nat :=
  if q.tnbmi then time else none

/-- The SMF asks for the burst size and next burst time markings only with DYNTR. -/
def burstIndications (f : Features) (wantSize wantNext : Bool) : QerIndications :=
  { dbsmi := f.dyntr && wantSize, tnbmi := f.dyntr && wantNext }

/-- Two PDRs for expedited transfer: one for marked and one for unmarked packets,
the marked one with RQI. -/
@[req "REQ-29244-5.38.5.4-002" "REQ-29244-5.38.5.4-003"]
def expeditedPdrs (rqiBoth : Bool) : List (Bool × QerIndications) :=
  [(true, { rqi := true }), (false, { rqi := rqiBoth })]

theorem expeditedPdrs_marked_rqi (b : Bool) :
    ∀ p ∈ expeditedPdrs b, p.1 = true → p.2.rqi = true := by
  cases b <;> decide

/-- The indication comes from the protocol description or from media related
information. -/
def expedited (fromDescription fromMediaInfo : Bool) : Bool := fromDescription || fromMediaInfo

/-! ## Multiplexed media (5.38.6) -/

/-- SDF filters with multiplexed media identification differentiate flows of one
RTP stream, with MUXMF. -/
@[req "REQ-29244-5.38.6-001"]
def mediaFlow (f : Features) (filters : List (Nat × Nat)) (identifier : Nat) : Option Nat :=
  if f.muxmf then (filters.find? (·.1 == identifier)).map (·.2) else none

/-! ## On-path N6 signalling (5.38.7) -/

/-- The signalling methods. -/
inductive Method where
  | moq
  | connectUdp
  | udpOptions
  deriving DecidableEq, Repr

/-- Whether the UPF advertised a method. -/
def Features.supports (f : Features) : Method → Bool
  | .moq => f.moq
  | .connectUdp => f.conudp
  | .udpOptions => f.udpopt

/-- The MoQ Control Information. -/
structure MoqControl where
  mqrei : Bool
  mqrai : Bool
  deriving DecidableEq, Repr

/-- The MoQ relay is enabled with MQREI; MQRAI asks for the relay address. -/
@[req "REQ-29244-5.38.7.2-005"]
def moqControl (f : Features) (wantAddress : Bool) : Option MoqControl :=
  if f.moq then some ⟨true, wantAddress⟩ else none

/-- The SMF may enable the relay, and asks for its address with MQRAI. -/
@[req "REQ-29244-5.38.7.2-003"]
def enableMoq (f : Features) (enable wantAddress : Bool) : Option MoqControl :=
  if enable then moqControl f wantAddress else none

/-- What a PFCP Session Establishment or Modification Response carries for the relay. -/
structure MoqResponse where
  relayAddress : Option Nat
  deriving DecidableEq, Repr

/-- The response includes the MoQ Relay IP Address when the CP function asked for it. -/
@[req "REQ-29244-5.38.7.2-009"]
def moqResponse (c : MoqControl) (relay : Nat) : MoqResponse :=
  ⟨if c.mqrai then some relay else none⟩

/-- What the UPF does with a packet of a session with the MoQ relay. -/
inductive MoqTraffic where
  | relayFunctionality
  | forwardingRules
  deriving DecidableEq, Repr

/-- The instructed UPF identifies the uplink traffic by the MoQ Relay IP Address and handles
it as the MoQ relay. -/
@[req "REQ-29244-5.38.7.2-008"]
def moqTraffic (c : MoqControl) (uplink : Bool) (relay dst : Nat) : MoqTraffic :=
  if c.mqrei && uplink && relay == dst then .relayFunctionality else .forwardingRules

/-- The QoS related marking of the QER of a downlink PDR. -/
inductive QosMarking where
  | pduSet
  | indications (q : QerIndications)
  deriving DecidableEq, Repr

/-- An uplink PDR detecting a UDP traffic flow, with the On-path N6 Connection Information of its
FAR. -/
structure ProxyUlPdr where
  flow : Nat
  farConnection : Method
  deriving DecidableEq, Repr

/-- A downlink PDR detecting a UDP traffic flow, with the marking of its QER, and whether its
Protocol Description says that media related information is carried in a UDP option. -/
structure ProxyDlPdr where
  flow : Nat
  qerMarking : QosMarking
  mediaInUdpOption : Bool
  deriving DecidableEq, Repr

/-- The rules for connect-UDP or UDP options. -/
structure ProxyRules where
  ulPdrs : List ProxyUlPdr
  dlPdrs : List ProxyDlPdr
  deriving DecidableEq, Repr

/-- With CONUDP the SMF may instruct the connection to the AS proxy: uplink PDRs whose FAR asks
for it with connect-UDP, and downlink PDRs with QoS marking. -/
@[req "REQ-29244-5.38.7.3-002" "REQ-29244-5.38.7.3-003" "REQ-29244-5.38.7.3-004"]
def connectUdpRules (f : Features) (wanted : Bool) (flows : List Nat) (marking : QosMarking) :
    Option ProxyRules :=
  if f.conudp && wanted then
    some ⟨flows.map (⟨·, .connectUdp⟩), flows.map (⟨·, marking, false⟩)⟩
  else none

/-- With UDPOPT the SMF may instruct the connection with connect-UDP and the reception of media
related information in a UDP option, which the downlink Protocol Description says. -/
@[req "REQ-29244-5.38.7.4-002" "REQ-29244-5.38.7.4-003" "REQ-29244-5.38.7.4-004"]
def udpOptionRules (f : Features) (wanted : Bool) (flows : List Nat) (marking : QosMarking) :
    Option ProxyRules :=
  if f.udpopt && wanted then
    some ⟨flows.map (⟨·, .connectUdp⟩), flows.map (⟨·, marking, true⟩)⟩
  else none

/-- The UPF is an HTTP/3 client of the proxy and keeps the mapping of N6 traffic
to PDU sessions. -/
def proxyMapping (table : List (Nat × Nat)) (flow : Nat) : Option Nat :=
  (table.find? (·.1 == flow)).map (·.2)

/-! ## Features not indicated by the UPF (5.38.0) -/

/-- Without the corresponding feature of the UPF, no procedure of the clause is triggered. -/
@[req "REQ-29244-5.38.0-001"]
theorem nothing_without_feature (f : Features) :
    (f.eml4s = false → ∀ s q d, enableEcn f s q d = s) ∧
    (f.pdusm = false → ∀ r m q d, startMarking f r m q d = m) ∧
    (f.psitlm = false → ∀ m r q i, transportMark f m r q i = none) ∧
    (f.n6jedb = false → ∀ w d u e, n6Request f w d u e = none) ∧
    (f.dyntr = false → ∀ s n, burstIndications f s n = {}) ∧
    (f.muxmf = false → ∀ l i, mediaFlow f l i = none) ∧
    (f.moq = false → ∀ e a, enableMoq f e a = none) ∧
    (f.conudp = false → ∀ w l m, connectUdpRules f w l m = none) ∧
    (f.udpopt = false → ∀ w l m, udpOptionRules f w l m = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h
  all_goals intros
  all_goals simp [enableEcn, startMarking, transportMark, n6Request, burstIndications, mediaFlow,
    enableMoq, moqControl, connectUdpRules, udpOptionRules, h]

end FiveGLean.TS29244.MediaHandling
