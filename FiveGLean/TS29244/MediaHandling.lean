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
@[req "REQ-29244-5.38.0-001"]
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
@[req "REQ-29244-5.38.1-001" "REQ-29244-5.38.1-002" "REQ-29244-5.38.1-003"]
def enableEcn (f : Features) (s : Ecn) (qfi : Nat) (d : Direction) : Ecn :=
  if f.eml4s then ⟨(qfi, d) :: s.enabled⟩ else s

/-- Stop marking for a flow. -/
@[req "REQ-29244-5.38.1-009"]
def stopEcn (s : Ecn) (qfi : Nat) : Ecn := ⟨s.enabled.filter (·.1 != qfi)⟩

theorem stopEcn_stops (s : Ecn) (q : Nat) (d : Direction) : (q, d) ∉ (stopEcn s q).enabled := by
  simp [stopEcn]

/-- The UPF marks the reported congestion percentage of the flow's packets. -/
@[req "REQ-29244-5.38.1-004" "REQ-29244-5.38.1-005" "REQ-29244-5.38.1-006"]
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
@[req "REQ-29244-5.38.1-007" "REQ-29244-5.38.1-008"]
def keepMarking (ngRanSupportsReporting marking : Bool) : Bool := marking && ngRanSupportsReporting

/-! ## QoS monitoring (5.38.2) -/

/-- What may be monitored. -/
@[req "REQ-29244-5.38.2-001" "REQ-29244-5.38.2-002" "REQ-29244-5.38.2-003"
  "REQ-29244-5.38.2-004"]
inductive Monitored where
  | congestion
  | dataRate
  | roundTripDelay
  | availableBitrate
  deriving DecidableEq, Repr

/-- Available bitrate is monitored too. -/
@[req "REQ-29244-5.38.2-005"]
def clauseOf : Monitored → String
  | .congestion => "5.39.3.3"
  | .dataRate => "5.39.3.4"
  | .roundTripDelay => "5.39.3.2"
  | .availableBitrate => "5.39.3.5"

/-! ## PDU set handling (5.38.3) -/

/-- The PDU set information put in the GTP-U header. -/
@[req "REQ-29244-5.38.3-009" "REQ-29244-5.38.3-010" "REQ-29244-5.38.3-011"
  "REQ-29244-5.38.3-012"]
structure PduSetInfo where
  qfi : Nat
  setSequence : Nat
  sequenceInSet : Nat
  endPdu : Bool
  importance : Nat
  deriving DecidableEq, Repr

/-- The end indicator and the importance: the set importance of the rule for
N6-unmarked PDUs. -/
@[req "REQ-29244-5.38.3-013" "REQ-29244-5.38.3-014" "REQ-29244-5.38.3-004"]
def pduSetInfo (qfi pssn psn size : Nat) (importance : Option Nat) (unmarked : Nat) :
    PduSetInfo :=
  ⟨qfi, pssn, psn, decide (psn + 1 = size), importance.getD unmarked⟩

/-- The PDU Set Size in bytes: the total size of all the PDUs of the PDU Set. -/
@[req "REQ-29244-5.38.3-017"]
def pduSetSizeBytes (pduSizes : List Nat) : Nat := pduSizes.sum

theorem pduSetInfo_end (q s n u : Nat) (i : Option Nat) :
    (pduSetInfo q s n (n + 1) i u).endPdu = true := by simp [pduSetInfo]

/-- PDU set marking per QoS flow in downlink, with PDUSM and RAN support. -/
@[req "REQ-29244-5.38.3-001" "REQ-29244-5.38.3-002" "REQ-29244-5.38.3-003"
  "REQ-29244-5.38.3-007"]
def startMarking (f : Features) (ranSupports : Bool) (marked : List Nat) (qfi : Nat) : List Nat :=
  if f.pdusm && ranSupports then qfi :: marked else marked

/-- Handover between NG-RAN nodes: stop where unsupported, start where newly
supported. -/
@[req "REQ-29244-5.38.3-005" "REQ-29244-5.38.3-006" "REQ-29244-5.38.3-015"]
def onHandover (sourceSupports targetSupports : Bool) (marked flows : List Nat) : List Nat :=
  if targetSupports then (if sourceSupports then marked else flows) else []

theorem onHandover_unsupported (s : Bool) (m f : List Nat) : onHandover s false m f = [] := rfl

/-- Identification by protocol description or implementation specific means; with
PSITLM the importance may mark the transport level packet. -/
@[req "REQ-29244-5.38.3-008" "REQ-29244-5.38.3-016"]
def transportMark (f : Features) (importance : Nat) : Option Nat :=
  if f.psitlm then some importance else none

/-! ## N6 jitter, periodicity and end of data burst (5.38.4) -/

/-- The jitter and periodicity measurement request. -/
structure JitterRequest where
  dlPeriodicity : Option Nat
  measureJitter : Bool
  measurePeriodicity : Bool
  endOfBurst : Bool
  deriving DecidableEq, Repr

/-- With N6JEDB; the known periodicity is given and missing ones are measured. -/
@[req "REQ-29244-5.38.4.1-001" "REQ-29244-5.38.4.1-002" "REQ-29244-5.38.4.2-001"
  "REQ-29244-5.38.4.2-002"]
def jitterRequest (f : Features) (known : Option Nat) (edb : Bool) : Option JitterRequest :=
  if f.n6jedb then some ⟨known, true, known.isNone, edb⟩ else none

/-- The UPF measures periodicity only when not given. -/
@[req "REQ-29244-5.38.4.2-003" "REQ-29244-5.38.4.2-004" "REQ-29244-5.38.4.3-001"]
def periodicity (r : JitterRequest) (measured : Nat) : Nat := r.dlPeriodicity.getD measured

/-- QER indications of the media features. -/
structure QerIndications where
  edbmi : Bool := false
  dbsmi : Bool := false
  tnbmi : Bool := false
  rqi : Bool := false
  deriving DecidableEq, Repr

/-- The End of Data Burst is marked on the last PDU of a burst with EDBMI. -/
@[req "REQ-29244-5.38.4.4-001" "REQ-29244-5.38.4.4-002" "REQ-29244-5.38.4.4-004"]
def marksEndOfBurst (q : QerIndications) (lastOfBurst : Bool) : Bool := q.edbmi && lastOfBurst

/-- The Protocol Description may tell the UPF how to find the last PDU, the burst
size, the next burst time or an expedited indication. -/
@[req "REQ-29244-5.38.4.4-003" "REQ-29244-5.38.5.2-002" "REQ-29244-5.38.5.3-002"]
structure ProtocolDescription where
  protocol : Nat
  payloadType : Option Nat
  deriving DecidableEq, Repr

/-! ## Dynamic traffic characteristics (5.38.5) -/

/-- The DYNTR feature. -/
@[req "REQ-29244-5.38.5.1-001" "REQ-29244-5.38.5.1-002"]
def dynamicTraffic (f : Features) : Bool := f.dyntr

/-- The burst size marked in the first DL packets of a burst. -/
@[req "REQ-29244-5.38.5.2-001" "REQ-29244-5.38.5.2-003"]
def burstSizeMark (q : QerIndications) (firstPackets : Bool) (size : Nat) : Option Nat :=
  if q.dbsmi && firstPackets then some size else none

/-- The time to the next burst marked in DL packets. -/
@[req "REQ-29244-5.38.5.3-001" "REQ-29244-5.38.5.3-003"]
def nextBurstMark (q : QerIndications) (time : Option Nat) : Option Nat :=
  if q.tnbmi then time else none

/-- Two PDRs for expedited transfer: one for marked and one for unmarked packets,
the marked one with RQI. -/
@[req "REQ-29244-5.38.5.4-001" "REQ-29244-5.38.5.4-002" "REQ-29244-5.38.5.4-003"
  "REQ-29244-5.38.5.4-005"]
def expeditedPdrs (rqiBoth : Bool) : List (Bool × QerIndications) :=
  [(true, { rqi := true }), (false, { rqi := rqiBoth })]

theorem expeditedPdrs_marked_rqi (b : Bool) :
    ∀ p ∈ expeditedPdrs b, p.1 = true → p.2.rqi = true := by
  cases b <;> decide

/-- The indication comes from the protocol description or from media related
information. -/
@[req "REQ-29244-5.38.5.4-004"]
def expedited (fromDescription fromMediaInfo : Bool) : Bool := fromDescription || fromMediaInfo

/-! ## Multiplexed media (5.38.6) -/

/-- SDF filters with multiplexed media identification differentiate flows of one
RTP stream, with MUXMF. -/
@[req "REQ-29244-5.38.6-001" "REQ-29244-5.38.6-002" "REQ-29244-5.38.6-003"]
def mediaFlow (f : Features) (filters : List (Nat × Nat)) (identifier : Nat) : Option Nat :=
  if f.muxmf then (filters.find? (·.1 == identifier)).map (·.2) else none

/-! ## On-path N6 signalling (5.38.7) -/

/-- The signalling methods. -/
@[req "REQ-29244-5.38.7.1-001" "REQ-29244-5.38.7.1-002" "REQ-29244-5.38.7.1-003"
  "REQ-29244-5.38.7.1-004"]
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
@[req "REQ-29244-5.38.7.2-001" "REQ-29244-5.38.7.2-002" "REQ-29244-5.38.7.2-003"
  "REQ-29244-5.38.7.2-005"]
def moqControl (f : Features) (wantAddress : Bool) : Option MoqControl :=
  if f.moq then some ⟨true, wantAddress⟩ else none

/-- The session establishment or modification response carries the relay address when the CP
function asked for it. -/
@[req "REQ-29244-5.38.7.2-009"]
def relayAddressInResponse (c : MoqControl) (relay : Nat) : Option Nat :=
  if c.mqrai then some relay else none

/-- The relay marks PDU sets from MoQ metadata and takes the uplink addressed to
the relay. -/
@[req "REQ-29244-5.38.7.2-004" "REQ-29244-5.38.7.2-006" "REQ-29244-5.38.7.2-007"
  "REQ-29244-5.38.7.2-008"]
def relayHandles (c : MoqControl) (relay dst : Nat) : Bool := c.mqrei && relay == dst

/-- The rules for connect-UDP or UDP options: UL PDRs with a FAR asking for the
connection, DL PDRs with QoS marking. -/
structure ProxyRules where
  method : Method
  ulRequestsConnection : Bool
  dlMarking : Bool
  udpOptionDescription : Bool
  deriving DecidableEq, Repr

/-- Connect-UDP needs CONUDP. -/
@[req "REQ-29244-5.38.7.3-001" "REQ-29244-5.38.7.3-002" "REQ-29244-5.38.7.3-003"
  "REQ-29244-5.38.7.3-004"]
def connectUdpRules (f : Features) : Option ProxyRules :=
  if f.conudp then some ⟨.connectUdp, true, true, false⟩ else none

/-- UDP options need UDPOPT and say so in the DL Protocol Description. -/
@[req "REQ-29244-5.38.7.4-001" "REQ-29244-5.38.7.4-002" "REQ-29244-5.38.7.4-003"
  "REQ-29244-5.38.7.4-004"]
def udpOptionRules (f : Features) : Option ProxyRules :=
  if f.udpopt then some ⟨.udpOptions, true, true, true⟩ else none

/-- The UPF is an HTTP/3 client of the proxy and keeps the mapping of N6 traffic
to PDU sessions. -/
@[req "REQ-29244-5.38.7.3-005" "REQ-29244-5.38.7.3-006" "REQ-29244-5.38.7.4-005"
  "REQ-29244-5.38.7.4-006"]
def proxyMapping (table : List (Nat × Nat)) (flow : Nat) : Option Nat :=
  (table.find? (·.1 == flow)).map (·.2)

end FiveGLean.TS29244.MediaHandling
