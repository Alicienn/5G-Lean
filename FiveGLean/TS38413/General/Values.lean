/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Semantics

/-!
# Value semantics of IEs (TS 38.413 clauses 9.2 and 9.3)

The meaning of the values of IEs whose semantics description is more than a presence rule:
bitmaps, enumerations with an interpretation, units and ranges, COUNT values, forwarding of
transparent information. Sentences that recommend ("should") are formalized as the predicate
that says when the recommendation is followed.
-/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1 FiveGLean.Spec

/-! ## Interfaces to trace (9.3.1.14) -/

/-- The NG-RAN node interfaces of the *Interfaces to Trace* bitmap, in bit order. -/
inductive TraceIf where
  | ngC | xnC | uu | f1C | e1
  deriving DecidableEq, Repr

/-- Position of the interface in the BIT STRING (SIZE(8)): first bit = NG-C, second = Xn-C,
third = Uu, fourth = F1-C, fifth = E1; the other bits are reserved. -/
def TraceIf.pos : TraceIf → Nat
  | .ngC => 0 | .xnC => 1 | .uu => 2 | .f1C => 3 | .e1 => 4

/-- Value '1' indicates "should be traced", value '0' "should not be traced". -/
@[req "REQ-38413-9.3.1.14-001" "REQ-38413-9.3.1.14-002"]
def shouldTrace (bits : List Bool) (i : TraceIf) : Bool := bits.getD i.pos false

theorem shouldTrace_one (bits : List Bool) (i : TraceIf) (h : bits[i.pos]? = some true) :
    shouldTrace bits i = true := by
  simp [shouldTrace, List.getD_eq_getElem?_getD, h]

theorem shouldTrace_zero (bits : List Bool) (i : TraceIf) (h : bits[i.pos]? = some false) :
    shouldTrace bits i = false := by
  simp [shouldTrace, List.getD_eq_getElem?_getD, h]

/-! ## Allocation and retention priority (9.3.1.19) -/

/-- `Pre-emptionCapability`: index 0 "shall not trigger pre-emption", 1 "may trigger pre-emption":
the QoS flow shall not, respectively may, pre-empt other QoS flows. -/
@[req "REQ-38413-9.3.1.19-001" "REQ-38413-9.3.1.19-002"]
def mayPreempt (capability : Nat) : Bool := capability == 1

/-- `Pre-emptionVulnerability`: index 0 "not pre-emptable", 1 "pre-emptable": the QoS flow shall
not, respectively may, be pre-empted by other QoS flows. -/
@[req "REQ-38413-9.3.1.19-003"]
def mayBePreempted (vulnerability : Nat) : Bool := vulnerability == 1

/-- A new flow with capability `cap` may pre-empt an existing flow with vulnerability `vul`. -/
def preempts (cap vul : Nat) : Bool := mayPreempt cap && mayBePreempted vul

theorem preempts_requires_capability (cap vul : Nat) (h : preempts cap vul = true) :
    cap = 1 := by
  simp [preempts, mayPreempt] at h
  exact h.1

theorem preempts_requires_vulnerability (cap vul : Nat) (h : preempts cap vul = true) :
    vul = 1 := by
  simp [preempts, mayBePreempted] at h
  exact h.2

/-! ## Security indication (9.3.1.27) -/

/-- What a protection indication demands of the user plane. -/
inductive Apply where
  | shall | should | shallNot
  deriving DecidableEq, Repr

/-- `required` (0) means the protection shall apply, `preferred` (1) should apply, `not needed`
(2) shall not apply. -/
def protectionApply : Nat → Option Apply
  | 0 => some .shall
  | 1 => some .should
  | 2 => some .shallNot
  | _ => none

/-- *Integrity Protection Indication*: whether UP integrity protection shall, should or shall
not apply to the PDU session. -/
@[req "REQ-38413-9.3.1.27-001"]
def upIntegrityApply (indication : Nat) : Option Apply := protectionApply indication

/-- *Confidentiality Protection Indication*: whether UP ciphering shall, should or shall not
apply to the PDU session. -/
@[req "REQ-38413-9.3.1.27-002"]
def upCipheringApply (indication : Nat) : Option Apply := protectionApply indication

/-! ## Packet delay budget (9.3.1.80, 9.3.1.135) -/

/-- Range of the *Packet Delay Budget* (`INTEGER (0..1023, ...)`, root). -/
def pdbInRange (n : Nat) : Bool := decide (n ≤ 1023)

/-- The delay upper bound expressed in unit of 0.5 ms, in microseconds. -/
@[req "REQ-38413-9.3.1.80-001"]
def pdbMicroseconds (n : Nat) : Nat := n * 500

/-- Range of the *Extended Packet Delay Budget* (`INTEGER (1..65535, ..., 65536..109999)`). -/
def extPdbInRange (n : Nat) : Bool := decide (1 ≤ n ∧ n ≤ 109999)

/-- The delay upper bound expressed in unit of 0.01 ms, in microseconds. -/
@[req "REQ-38413-9.3.1.135-001"]
def extPdbMicroseconds (n : Nat) : Nat := n * 10

theorem extPdb_finer (n : Nat) : extPdbMicroseconds n * 50 = pdbMicroseconds n * 1 := by
  simp [extPdbMicroseconds, pdbMicroseconds]; omega

/-! ## COUNT values (9.3.1.108, 9.3.1.190) -/

/-- A PDCP COUNT value with a sequence number of `snBits` bits (12 or 18) and a hyper frame
number of `32 - snBits` bits. -/
structure PdcpCount (snBits : Nat) where
  sn : Nat
  hfn : Nat
  deriving DecidableEq, Repr

/-- The value is within the ASN.1 ranges (`0..4095` and `0..1048575`, or `0..262143` and
`0..16383`). -/
def PdcpCount.valid {n : Nat} (c : PdcpCount n) : Bool :=
  decide (c.sn < 2 ^ n ∧ c.hfn < 2 ^ (32 - n))

/-- The 32-bit COUNT: HFN followed by SN. -/
def PdcpCount.count {n : Nat} (c : PdcpCount n) : Nat := c.hfn * 2 ^ n + c.sn

theorem PdcpCount.count_lt {n : Nat} (hn : n ≤ 32) (c : PdcpCount n) (h : c.valid = true) :
    c.count < 2 ^ 32 := by
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold count
  have : 2 ^ 32 = 2 ^ (32 - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  rw [this]
  have h3 : c.hfn * 2 ^ n + c.sn < (c.hfn + 1) * 2 ^ n := by rw [Nat.add_mul]; omega
  have h4 : (c.hfn + 1) * 2 ^ n ≤ 2 ^ (32 - n) * 2 ^ n := Nat.mul_le_mul_right _ h2
  omega

/-- The COUNT that the target NG-RAN node should assign to the next downlink PDCP SDU not
having a sequence number yet (*DL COUNT Value* of the DRB status transfer). -/
def targetNextDlCount {n : Nat} (dl : PdcpCount n) : Nat := dl.count

/-- The receiving NG-RAN node should discard the forwarded DL SDUs associated with COUNT values
lower than the *DISCARD DL COUNT Value*. -/
@[req "REQ-38413-9.3.1.190-001" "REQ-38413-9.3.1.190-002"]
def shouldDiscardForwarded {n : Nat} (discard : PdcpCount n) (sduCount : Nat) : Bool :=
  decide (sduCount < discard.count)

theorem discard_monotone {n : Nat} (d : PdcpCount n) (a b : Nat) (hab : a ≤ b)
    (h : shouldDiscardForwarded d b = true) : shouldDiscardForwarded d a = true := by
  simp only [shouldDiscardForwarded, decide_eq_true_eq] at *
  omega

/-! ## Expected UE behaviour (9.3.1.144) -/

/-- The *Time of Day End* should be bigger than the *Time of Day Start* when both are given. -/
@[req "REQ-38413-9.3.1.144-001"]
def scheduledTimeFollowed (start stop : Option Nat) : Bool :=
  match start, stop with
  | some s, some e => decide (s < e)
  | _, _ => true

/-- The recommendation read on the value of a `ScheduledCommunicationTime`. -/
def scheduledCommunicationFollowed (v : Val) : Bool :=
  scheduledTimeFollowed
    ((lScheduledCommunicationTime.get v "timeofDayStart").bind fun | .int i => some i.toNat | _ => none)
    ((lScheduledCommunicationTime.get v "timeofDayEnd").bind fun | .int i => some i.toNat | _ => none)

/-! ## Beam measurements (9.3.1.171) and GW context release (9.3.1.274) -/

/-- The UE should include beam level measurements when the *Include Beam Measurements Indication*
is present (it is `ENUMERATED (true, ...)`, so its presence means "true"). -/
@[req "REQ-38413-9.3.1.171-001"]
def ueShouldIncludeBeamMeasurements (m1 : Val) : Bool :=
  lM1Configuration.enumIn m1 "IncludeBeamMeasurementsIndication" [0]

/-- The gNB sets the *GW Context Release Indication* (`ENUMERATED (true, ...)`) to tell the AMF
that it may release any resources related to the signalled NG UE context. -/
@[req "REQ-38413-9.3.1.274-001"]
def amfMayReleaseNgUeContext (indication : Option Val) : Bool :=
  match indication with
  | some (.enum 0) => true
  | _ => false

/-! ## Extended connected time (9.3.3.31) -/

/-- Range of the *Extended Connected Time* (seconds). -/
def extConnectedTimeValid (n : Nat) : Bool := decide (n ≤ 255)

/-- The RAN should keep the UE in RRC_CONNECTED state for at least `extended` seconds regardless of
inactivity: `elapsed` seconds after the activity, it should still keep it. -/
@[req "REQ-38413-9.3.3.31-001" "REQ-38413-9.3.3.31-002"]
def ranShouldKeepConnected (extended elapsed : Nat) : Bool := decide (elapsed < extended)

theorem keepConnected_antitone (e a b : Nat) (hab : a ≤ b)
    (h : ranShouldKeepConnected e b = true) : ranShouldKeepConnected e a = true := by
  simp only [ranShouldKeepConnected, decide_eq_true_eq] at *
  omega

/-! ## CAG list for MDT (9.3.3.65) -/

/-- For logged MDT the list of PNI-NPNs (pairs of PLMN identity and CAG ID) has at most 144
entries with at most 12 different PLMN identities; a PLMN identity may be repeated. -/
@[req "REQ-38413-9.3.3.65-001"]
def loggedCagListOk (loggedMdt : Bool) (l : List (Nat × Nat)) : Bool :=
  !loggedMdt ||
    decide (l.length ≤ 144) && decide ((l.map (·.1)).eraseDups.length ≤ 12)

/-! ## Transport layer address (9.3.2.4) and forwarding lists -/

/-- The Radio Network Layer does not interpret the address: it passes the bits unchanged to
the Transport Layer. -/
def rnlToTransport (address : List Bool) : List Bool := address

/-- `BIT STRING (SIZE(1..160, ...))` root range. -/
def tlaInRoot (a : List Bool) : Bool := decide (1 ≤ a.length ∧ a.length ≤ 160)

/-- The *Data Forwarding Response E-RAB List*: 1 to `maxnoofE-RABs` = 256 items, each an E-RAB ID
and a DL forwarding UP TNL information (here its bit string); the same TNL information may be
given for several E-RABs. -/
def dataForwardingResponseOk (items : List (Nat × List Bool)) : Bool :=
  decide (1 ≤ items.length ∧ items.length ≤ 256) && (items.map (·.1)).Nodup

/-- The same DL Forwarding UP TNL Information may appear for several E-RABs of the list. -/
@[req "REQ-38413-9.3.1.121-001"]
theorem same_forwarding_tnl_for_several_erabs (a b : Nat) (tnl : List Bool) (h : a ≠ b) :
    dataForwardingResponseOk [(a, tnl), (b, tnl)] = true := by
  simp [dataForwardingResponseOk, h]

theorem shared_tnl_allowed (a b : Nat) (_hab : a ≠ b) (t : List Bool) :
    ((a, t) :: [(b, t)]).map (·.1) = [a, b] := rfl

/-! ## Transparent forwarding (9.3.1.86, 9.3.3.27) -/

/-- The UE security capabilities received from NAS signalling are forwarded to NG-RAN nodes
without modification or truncation. -/
def forwardSecurityCapabilities (received : Val) : Val := received

/-- The four bitmaps of the capabilities are present with 16 bits each. -/
def securityCapabilitiesComplete (v : Val) : Bool :=
  (lUESecurityCapabilities.rootNames.take 4).all fun n =>
    match lUESecurityCapabilities.get v n with
    | some (.bits b) => b.length == 16
    | _ => false

theorem forwardSecurityCapabilities_complete (v : Val) (h : securityCapabilitiesComplete v = true) :
    securityCapabilitiesComplete (forwardSecurityCapabilities v) = true := h

/-- The NSSAI information of the source core network node is transmitted transparently to the
target core network node. -/
def forwardNssaiInfo (v : Val) : Val := v

theorem configuredNssai_transparent (v : Val) :
    lSourceToTarget_AMFInformationReroute.get (forwardNssaiInfo v) "configuredNSSAI" =
      lSourceToTarget_AMFInformationReroute.get v "configuredNSSAI" := rfl

theorem rejectedNssaiInPlmn_transparent (v : Val) :
    lSourceToTarget_AMFInformationReroute.get (forwardNssaiInfo v) "rejectedNSSAIinPLMN" =
      lSourceToTarget_AMFInformationReroute.get v "rejectedNSSAIinPLMN" := rfl

theorem rejectedNssaiInTa_transparent (v : Val) :
    lSourceToTarget_AMFInformationReroute.get (forwardNssaiInfo v) "rejectedNSSAIinTA" =
      lSourceToTarget_AMFInformationReroute.get v "rejectedNSSAIinTA" := rfl

/-! ## Identity verification (9.2.6.1) -/

/-- The AMF may use the *Global RAN Node ID* of an NG SETUP REQUEST to verify the identity of the
gNB (TS 33.545); the verification is a parameter. `none` when the message carries no such IE. -/
@[req "REQ-38413-9.2.6.1-001"]
def verifyGnbIdentity (verify : Val → Bool) (m : NgMsg) : Option Bool :=
  if m.ep = .ngSetup ∧ m.kind = .initiating then (m.find? 27).map verify else none

/-! ## Conditions read from an enclosing value (9.3.1.119, 9.3.1.151) -/

/-- The receiver ignores the *Expected UE Behaviour* of the CN assisted RAN parameters tuning
(IE 165) when the message also includes *Core Network Assistance Information for RRC INACTIVE*
(IE 18). -/
@[req "REQ-38413-9.3.1.119-001"]
def expectedUeBehaviourIgnored (m : NgMsg) : Bool :=
  (m.find? 18).isSome &&
    (m.find? 165).any fun t => lCNAssistedRANTuning.has t "expectedUEBehaviour"

/-- The receiver ignores the *Maximum Data Burst Volume* of an alternative QoS parameter set
unless the *Delay Critical* IE of the dynamic 5QI descriptor of the same QoS flow has the value
"delay critical" (index 0). `qos` is the *QoS Flow Level QoS Parameters* of that flow. -/
@[req "REQ-38413-9.3.1.151-001"]
def altMdbvIgnored (qos item : Val) : Bool :=
  !(dynamicDescriptor qos).any (fun d => lDynamic5QIDescriptor.enumIn d "delayCritical" [0]) &&
    lAlternativeQoSParaSetItem.has item "MaximumDataBurstVolume"

end FiveGLean.TS38413.General
