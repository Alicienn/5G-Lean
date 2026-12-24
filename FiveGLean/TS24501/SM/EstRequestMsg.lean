/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstRequest

/-!
# TS 24.501 clause 6.4.1.2: what the built PDU SESSION ESTABLISHMENT REQUEST carries

`EstRequest` computes the IEs one by one. The theorems here state the rules on the message that
`buildRequest` returns.
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.IE.Mm2
  FiveGLean.TS24501.IE.Common2

/-- The IEs of a built request are the ones computed from the choices of the UE. -/
theorem buildRequest_ies {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    r.sessionType = sessionType i p ∧ r.sscMode = sscMode i p ∧
      r.capability = some (capability i p ((sessionType i p).getD p.chosenType)) ∧
      r.maxPf = maxPf p ((sessionType i p).getD p.chosenType) ∧ r.mbs = mbsContainer i p := by
  unfold buildRequest at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp at h
  · simp at h

/-! ## Emergency PDU sessions -/

/-- Before an emergency PDU session or PDN connection is transferred from non-3GPP to 3GPP access,
the support of emergency services in the cell is checked: without it no request is built, with it
the request is not refused for this reason. -/
@[req "REQ-24501-6.4.1.2-008"]
theorem buildRequest_emergencyCell {e : Env} {i : Intent} {p : Params}
    (he : i.emergency = true) (ht : i.toThreeGpp = true) :
    (e.emergencyInCell = false → buildRequest e i p = none) ∧
      (e.emergencyInCell = true → .emergencyNotSupportedInCell ∉ refusals e i) := by
  constructor
  · intro hc
    exact buildRequest_refused (r := .emergencyNotSupportedInCell)
      (by rw [mem_refusals]; simp [conds, he, ht, hc])
  · intro hc
    rw [mem_refusals]; simp [conds, hc]

/-- The request for a new emergency PDU session carries the PDU session type IE with the IP version
capability of the UE. -/
@[req "REQ-24501-6.4.1.2-009"]
theorem buildRequest_emergencyType {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (he : i.emergency = true) (hk : i.kind.isExisting = false) :
    r.sessionType = some (Gen.requestType p.ipCapability p.emergencyIpPolicy) := by
  rw [(buildRequest_ies h).1]
  simp [sessionType, hk, he]

/-! ## SSC mode -/

/-- A new non-emergency PDU session: the requested SSC mode is in the request, when the PDU session
type allows it. -/
@[req "REQ-24501-6.4.1.2-011"]
theorem buildRequest_sscRequested {e : Env} {i : Intent} {p : Params} {r : Request} {m : SscMode}
    (h : buildRequest e i p = some r) (he : i.emergency = false) (hk : i.kind.isExisting = false)
    (hs : p.sscRequest = some m)
    (hm : m = .mode3 → p.chosenType ≠ .ethernet ∧ p.chosenType ≠ .unstructured) :
    r.sscMode = some m := by
  rw [(buildRequest_ies h).2.1]
  obtain ⟨kind, _, _⟩ := i
  cases kind <;> simp [Kind.isExisting] at hk <;> cases m <;> cases ht : p.chosenType <;>
    simp_all [sscMode, Kind.isExisting]

/-- A new non-emergency PDU session of an IP type omits the SSC mode IE or carries the requested
mode 1, 2 or 3 (the values of `SscMode`); of type Ethernet or Unstructured it never carries
"SSC mode 3". -/
@[req "REQ-24501-6.4.1.2-012" "REQ-24501-6.4.1.2-013"]
theorem buildRequest_sscByType {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (he : i.emergency = false) (hk : i.kind.isExisting = false) :
    ((p.chosenType = .ipv4 ∨ p.chosenType = .ipv6 ∨ p.chosenType = .ipv4v6) →
        r.sscMode = p.sscRequest) ∧
      ((p.chosenType = .ethernet ∨ p.chosenType = .unstructured) → r.sscMode ≠ some .mode3) := by
  rw [(buildRequest_ies h).2.1]
  obtain ⟨kind, _, _⟩ := i
  cases kind <;> simp [Kind.isExisting] at hk <;> cases hs : p.sscRequest with
    | none => simp_all [sscMode, Kind.isExisting]
    | some m => cases m <;> cases ht : p.chosenType <;> simp_all [sscMode, Kind.isExisting]

/-- "SSC mode 1" for an emergency PDU session and for the transfer of a PDN connection of the EPS
or of an untrusted non-3GPP access connected to the EPC. -/
@[req "REQ-24501-6.4.1.2-014" "REQ-24501-6.4.1.2-015"]
theorem buildRequest_ssc1 {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    (i.emergency = true → r.sscMode = some .mode1) ∧
      ((i.kind = .epsTransfer ∨ i.kind = .untrustedTransfer ∨ i.kind = .maEpsTransfer) →
        r.sscMode = some .mode1) := by
  rw [(buildRequest_ies h).2.1]
  constructor
  · intro he; simp [sscMode, he]
  · rintro (hk | hk | hk) <;> simp [sscMode, hk]

/-! ## Requested MBS container -/

/-- The service area of a local MBS service as the UE knows it. -/
structure MbsArea where
  tais : List Nat
  cgis : List Nat

/-- Neither the current TAI nor the CGI of the current cell is part of the known service area
(`none`: no local MBS service, or no valid information of the area). -/
def outsideMbsArea (area : Option MbsArea) (tai cgi : Nat) : Bool :=
  match area with
  | some a => !a.tais.contains tai && !a.cgis.contains cgi
  | none => false

/-- Every session of the Requested MBS container of the request is one that the UE intends to join,
with the operation "Join multicast MBS session" and its own session ID and ID type; every session
that the UE is not outside of is included. -/
@[req "REQ-24501-6.4.1.2-019"]
theorem buildRequest_mbsJoin {e : Env} {i : Intent} {p : Params} {r : Request}
    {c : RequestedMbsContainer} (h : buildRequest e i p = some r) (hc : r.mbs = some c) :
    ∃ c0, p.mbs = some c0 ∧ (∀ s ∈ c.sessions, ∃ s0 ∈ c0.sessions, s = { s0 with op := .join }) ∧
      (∀ s0 ∈ c0.sessions, p.mbsOutsideArea s0 = false → { s0 with op := .join } ∈ c.sessions) := by
  rw [(buildRequest_ies h).2.2.2.2] at hc
  unfold mbsContainer at hc
  split at hc
  · simp at hc
  · simp at hc
  · rename_i c0 _ hp
    dsimp only at hc
    split at hc
    · simp at hc
    · simp only [Option.some.injEq] at hc
      subst hc
      refine ⟨c0, hp, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_map, List.mem_filter] at hs
        obtain ⟨s0, ⟨h0, _⟩, rfl⟩ := hs
        exact ⟨s0, h0, rfl⟩
      · intro s0 h0 hout
        simp only [List.mem_map, List.mem_filter]
        exact ⟨s0, ⟨h0, by simp [hout]⟩, rfl⟩

/-- A multicast MBS session for a local MBS service is not requested when the UE knows the service
area and neither the current TAI nor the current CGI is part of it. -/
@[req "REQ-24501-6.4.1.2-023"]
theorem buildRequest_mbsArea {e : Env} {i : Intent} {p : Params} {r : Request}
    {c : RequestedMbsContainer} (area : MbsRequest → Option MbsArea) (tai cgi : Nat)
    (hp : ∀ s, p.mbsOutsideArea s = outsideMbsArea (area s) tai cgi)
    (h : buildRequest e i p = some r) (hc : r.mbs = some c) :
    ∃ c0, p.mbs = some c0 ∧ ∀ s ∈ c.sessions, ∃ s0 ∈ c0.sessions, s = { s0 with op := .join } ∧
      ∀ a, area s0 = some a → tai ∈ a.tais ∨ cgi ∈ a.cgis := by
  rw [(buildRequest_ies h).2.2.2.2] at hc
  unfold mbsContainer at hc
  split at hc
  · simp at hc
  · simp at hc
  · rename_i c0 _ hm
    dsimp only at hc
    split at hc
    · simp at hc
    · simp only [Option.some.injEq] at hc
      subst hc
      refine ⟨c0, hm, ?_⟩
      intro s hs
      simp only [List.mem_map, List.mem_filter] at hs
      obtain ⟨s0, ⟨h0, hin⟩, rfl⟩ := hs
      refine ⟨s0, h0, rfl, ?_⟩
      intro a ha
      rw [hp, ha] at hin
      by_cases ht : tai ∈ a.tais
      · exact Or.inl ht
      · by_cases hg : cgi ∈ a.cgis
        · exact Or.inr hg
        · simp [outsideMbsArea, ht, hg] at hin

/-! ## 5GSM capability and number of packet filters -/

/-- The RQoS bit of the request is set when the UE supports reflective QoS, has not determined not
to request it, and the PDU session type or PDN type is IPv4, IPv6, IPv4v6 or Ethernet (a new PDU
session, or a transfer whose PDN type is `chosenType`, "Non-IP" mapping to Ethernet). -/
@[req "REQ-24501-6.4.1.2-024" "REQ-24501-6.4.1.2-025" "REQ-24501-6.4.1.2-026"
  "REQ-24501-6.4.1.2-027"]
theorem buildRequest_rqos {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.supportsRqos = true) (hn : p.requestRqos = true)
    (ht : isIpOrEth (r.sessionType.getD p.chosenType) = true) :
    r.capability.map (·.rqos) = some true := by
  rw [(buildRequest_ies h).1] at ht
  rw [(buildRequest_ies h).2.2.1]
  simp [capability, hs, hn, ht]

/-- The E8PCPDEI bit of the request is set when the UE supports the component type and the PDU
session type or PDN type is Ethernet. -/
@[req "REQ-24501-6.4.1.2-032" "REQ-24501-6.4.1.2-033" "REQ-24501-6.4.1.2-034"]
theorem buildRequest_e8pcpdei {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.e8pcpdei = true)
    (ht : r.sessionType.getD p.chosenType = .ethernet) :
    ∃ c c4 c5 n, r.capability = some c ∧ c.ext = some (c4, some (c5, n)) ∧
      c5.e8pcpdei = true := by
  rw [(buildRequest_ies h).1] at ht
  rw [(buildRequest_ies h).2.2.1, ht]
  exact ⟨_, _, _, _, rfl, rfl, by simp [hs]⟩

/-- The MH6-PDU bit of the request is set when the UE supports multi-homed IPv6 PDU sessions and
the PDU session type or PDN type is IPv6 or IPv4v6. -/
@[req "REQ-24501-6.4.1.2-036" "REQ-24501-6.4.1.2-037" "REQ-24501-6.4.1.2-038"]
theorem buildRequest_mh6 {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.mh6 = true)
    (ht : r.sessionType.getD p.chosenType = .ipv6 ∨ r.sessionType.getD p.chosenType = .ipv4v6) :
    r.capability.map (·.mh6Pdu) = some true := by
  rw [(buildRequest_ies h).1] at ht
  rw [(buildRequest_ies h).2.2.1]
  rcases ht with ht | ht <;> simp [capability, hs, ht]

/-- The request indicates the number of packet filters (at most 1024) when the UE can support more
than 16 and the PDU session type or PDN type is IPv4, IPv6, IPv4v6 or Ethernet. -/
@[req "REQ-24501-6.4.1.2-028" "REQ-24501-6.4.1.2-029" "REQ-24501-6.4.1.2-030"
  "REQ-24501-6.4.1.2-031"]
theorem buildRequest_maxPf {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hm : 16 < p.maxPacketFilters)
    (ht : isIpOrEth (r.sessionType.getD p.chosenType) = true) :
    r.maxPf = some ⟨min p.maxPacketFilters 1024⟩ := by
  rw [(buildRequest_ies h).1] at ht
  rw [(buildRequest_ies h).2.2.2.1]
  simp [maxPf, ht, hm]

/-! ## Further contents of the 5GSM capability -/

/-- The EPT-S1 bit of the request is set when the UE supports "Ethernet" PDN type in S1 mode and
requests the "Ethernet" PDU session type. -/
@[req "REQ-24501-6.4.1.2-039"]
theorem buildRequest_eptS1 {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.eptS1 = true)
    (ht : r.sessionType.getD p.chosenType = .ethernet) :
    r.capability.map (·.eptS1) = some true := by
  rw [(buildRequest_ies h).1] at ht
  rw [(buildRequest_ies h).2.2.1]
  simp [capability, hs, ht]

/-- A request for a new MA PDU session, or for a PDU session that the network may upgrade, carries
in the 5GSM capability the ATSSS-ST bits and the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E
bits of the functionalities that the UE supports. -/
@[req "REQ-24501-6.4.1.2-061" "REQ-24501-6.4.1.2-062" "REQ-24501-6.4.1.2-063"]
theorem buildRequest_atsss {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hk : i.kind = .maNew ∨ i.kind = .maUpgrade) :
    ∃ c c4 c5 n, r.capability = some c ∧ c.ext = some (c4, some (c5, n)) ∧
      c.atsssSt = p.atsssSt ∧ c4.atsssLl = p.atsssLl ∧ c4.mptcp = p.mptcp ∧
      c4.mpquicUdp = p.mpquicUdp ∧ c4.mpquicIp = p.mpquicIp ∧ c5.mpquicE = p.mpquicE := by
  rw [(buildRequest_ies h).2.2.1]
  refine ⟨_, _, _, _, rfl, rfl, ?_⟩
  rcases hk with hk | hk <;> simp [capability, maCaps, Kind.isMa, hk]

/-- The TPMIC, SDNAEPC and APMQF bits of the request are the ones of the capabilities of the UE:
transfer of port management information containers, secondary DN authentication and authorization
over EPC, and access performance measurements per QoS flow (`apmqf`: the performance measurement
function of the UE can perform them). -/
@[req "REQ-24501-6.4.1.2-064" "REQ-24501-6.4.1.2-083" "REQ-24501-6.4.1.2-084"]
theorem buildRequest_capabilityBits {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    ∃ c c4 o, r.capability = some c ∧ c.ext = some (c4, o) ∧ c.tpmic = p.tpmic ∧
      c4.sdnaepc = p.sdnaepc ∧ c4.apmqf = p.apmqf := by
  rw [(buildRequest_ies h).2.2.1]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-! ## UL NAS TRANSPORT parameters and EPCO -/

/-- The parameters that go with the request, and its EPCO, are the computed ones. -/
theorem buildRequest_params {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    info e i p = some r.info ∧
      r.epco = epco i p ((sessionType i p).getD p.chosenType) := by
  unfold buildRequest at h
  split at h
  · split at h
    · rename_i _ _ _ hinf
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hinf, rfl⟩
    · simp at h
  · simp at h

/-- The parameters of a built request, field by field. -/
theorem buildRequest_info {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    ∃ n, (if i.kind.isExisting then p.storedId else allocId e) = some n ∧
      r.info.psi = some ⟨n.toUInt8⟩ ∧
      r.info.snssai = (if i.emergency || p.onboarding then none
        else if i.kind.isExisting then p.storedSnssai else p.chosenSnssai) ∧
      r.info.requestType = some (requestType i) ∧
      r.info.maInfo = (if i.kind == .maUpgrade then some .networkUpgradeAllowed else none) ∧
      r.info.dnn = (if i.emergency || p.onboarding then none
        else if i.kind.isExisting then p.storedDnn else p.chosenDnn) := by
  have hi := (buildRequest_params h).1
  unfold info at hi
  cases hn : (if i.kind.isExisting then p.storedId else allocId e) with
  | none => simp [hn] at hi
  | some n =>
    simp only [hn, Option.map_some, Option.some.injEq] at hi
    refine ⟨n, rfl, ?_⟩
    rw [← hi]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- For an existing PDU session or PDN connection (handover, transfer, user-plane resources over
the other access of an MA PDU session) the PDU session ID of the message and of the UL NAS
TRANSPORT message is the stored one. -/
@[req "REQ-24501-6.4.1.2-044" "REQ-24501-6.4.1.2-059"]
theorem buildRequest_storedId {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hk : i.kind.isExisting = true) :
    ∃ n, p.storedId = some n ∧ r.info.psi = some ⟨n.toUInt8⟩ := by
  obtain ⟨n, hn, hp, _⟩ := buildRequest_info h
  rw [hk] at hn
  exact ⟨n, hn, hp⟩

/-- For an existing non-emergency PDU session the S-NSSAI of the UL NAS TRANSPORT message is the
stored one (no S-NSSAI is sent when registered for onboarding services). -/
@[req "REQ-24501-6.4.1.2-045" "REQ-24501-6.4.1.2-060"]
theorem buildRequest_storedSnssai {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hk : i.kind.isExisting = true)
    (he : i.emergency = false) (ho : p.onboarding = false) :
    r.info.snssai = p.storedSnssai := by
  obtain ⟨_, _, _, hs, _⟩ := buildRequest_info h
  simp [hs, hk, he, ho]

/-- A PDU session that the network may upgrade to an MA PDU session: "MA PDU session network
upgrade is allowed" and the request type "initial request". -/
@[req "REQ-24501-6.4.1.2-050"]
theorem buildRequest_maUpgrade {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hk : i.kind = .maUpgrade) :
    r.info.maInfo = some .networkUpgradeAllowed ∧ r.info.requestType = some .initialRequest := by
  obtain ⟨_, _, _, _, ht, hm, _⟩ := buildRequest_info h
  obtain ⟨kind, em, _⟩ := i
  subst hk
  cases em <;> simp_all [requestType]

/-- A new MA PDU session, and user-plane resources of an MA PDU session, are requested with the
request type "MA PDU request". -/
@[req "REQ-24501-6.4.1.2-053" "REQ-24501-6.4.1.2-058"]
theorem buildRequest_maRequest {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r)
    (hk : i.kind = .maNew ∨ i.kind = .maOtherAccess ∨ i.kind = .maEpsTransfer) :
    r.info.requestType = some .maPduRequest := by
  obtain ⟨_, _, _, _, ht, _⟩ := buildRequest_info h
  obtain ⟨kind, em, _⟩ := i
  rcases hk with hk | hk | hk <;> subst hk <;> cases em <;> simp_all [requestType]

/-- A new MA PDU session of a UE that supports a PDN connection as user-plane resource: the EPCO
carries the ATSSS request parameter. -/
@[req "REQ-24501-6.4.1.2-075"]
theorem buildRequest_atsssRequest {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hk : i.kind = .maNew) (hs : p.supportsPdnAsMaUp = true) :
    .atsssRequest ∈ r.epco := by
  rw [(buildRequest_params h).2]
  simp [epco, hk, hs]

/-- A UE supporting 3GPP PS data off reports its status in the EPCO, except when it transfers a
PDU session from non-3GPP to 3GPP access and when it establishes user-plane resources over the
other access of an MA PDU session. -/
@[req "REQ-24501-6.4.1.2-077"]
theorem buildRequest_psDataOff {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.psDataOffSupported = true)
    (hm : i.kind ≠ .maOtherAccess) (ht : ¬(i.kind = .handover ∧ i.access = .threeGpp)) :
    .psDataOffStatus p.psDataOffActivated ∈ r.epco := by
  rw [(buildRequest_params h).2]
  obtain ⟨kind, _, access⟩ := i
  cases kind <;> cases access <;> simp_all [epco]

/-- A UE supporting Reliable Data Service, or DNS over (D)TLS, includes the indicator in the EPCO
(with the DNS server security protocol support if it chooses to give it). -/
@[req "REQ-24501-6.4.1.2-078" "REQ-24501-6.4.1.2-079"]
theorem buildRequest_rdsDnsTls {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    (p.rds = true → .rdsRequest ∈ r.epco) ∧
      (p.dnsTls = true → .dnsSecurityInfoIndicator p.dnsTlsProtocols ∈ r.epco) := by
  rw [(buildRequest_params h).2]
  constructor <;> intro hs <;> simp [epco, hs]

/-! ## Further refusals -/

/-- No request for another emergency PDU session; the transfer of the existing one is not refused
for this reason. -/
@[req "REQ-24501-6.4.1.2-041"]
theorem buildRequest_secondEmergency {e : Env} {i : Intent} {p : Params}
    (he : i.emergency = true) (h : e.hasEmergencyPdu = true) :
    (i.kind.isExisting = false → buildRequest e i p = none) ∧
      (i.kind.isExisting = true → .secondEmergency ∉ refusals e i) := by
  constructor
  · intro hk
    exact buildRequest_refused (r := .secondEmergency)
      (by rw [mem_refusals]; simp [conds, he, h, hk])
  · intro hk
    rw [mem_refusals]; simp [conds, hk]

/-- No handover of a non-emergency PDU session to an access whose allowed NSSAI does not include
its S-NSSAI (for 3GPP access, an S-NSSAI of the partially allowed NSSAI is a separate case). -/
@[req "REQ-24501-6.4.1.2-046" "REQ-24501-6.4.1.2-047"]
theorem buildRequest_snssaiNotAllowed {e : Env} {i : Intent} {p : Params}
    (hk : i.kind = .handover) (he : i.emergency = false)
    (ha : e.snssaiAllowed i.access = false)
    (hpa : i.access = .threeGpp → e.snssaiPartial3gpp = false) : buildRequest e i p = none := by
  refine buildRequest_refused (r := .snssaiNotAllowedForTarget) ?_
  rw [mem_refusals]
  obtain ⟨kind, em, access⟩ := i
  cases access <;> simp_all [conds]

/-- In a network that does not support ATSSS the UE requests no new MA PDU session, no upgrade of
a PDU session to one and no user-plane resources of one. -/
@[req "REQ-24501-6.4.1.2-051" "REQ-24501-6.4.1.2-054" "REQ-24501-6.4.1.2-076"]
theorem buildRequest_noAtsss {e : Env} {i : Intent} {p : Params}
    (hk : i.kind.isMa = true) (h : e.atsssSupported = false) : buildRequest e i p = none :=
  buildRequest_refused (ma_refused hk h)

/-- A new MA PDU session of a UE registered over both accesses in the same PLMN: the S-NSSAI of the
UL NAS TRANSPORT message is in the allowed NSSAIs of both accesses. -/
@[req "REQ-24501-6.4.1.2-055"]
theorem buildRequest_maSnssai {e : Env} {i : Intent} {p : Params} {r : Request}
    (bothAccesses : Bool) (allowed3gpp allowedNon3gpp : List SNssai)
    (hm : e.maSnssaiNotInBoth = (bothAccesses &&
      p.chosenSnssai.any fun s => !(allowed3gpp.contains s && allowedNon3gpp.contains s)))
    (h : buildRequest e i p = some r) (hk : i.kind = .maNew) (hb : bothAccesses = true)
    {s : SNssai} (hs : r.info.snssai = some s) :
    s ∈ allowed3gpp ∧ s ∈ allowedNon3gpp := by
  have hc : p.chosenSnssai = some s := by
    obtain ⟨_, _, _, hsn, _⟩ := buildRequest_info h
    rw [hsn, hk] at hs
    simp only [Kind.isExisting, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · simp at hs
    · exact hs
  have hn : e.maSnssaiNotInBoth = false := by
    cases hv : e.maSnssaiNotInBoth with
    | false => rfl
    | true =>
      have : buildRequest e i p = none :=
        buildRequest_refused (r := .maSnssaiNotInBoth)
          (by rw [mem_refusals]; simp [conds, hk, hv])
      rw [this] at h
      simp at h
  rw [hn, hb, hc] at hm
  simpa using hm

/-! ## The PDU session ID, the DNN and the remaining indicators -/

/-- Every built request transports the PDU session ID of the PDU session: the stored one for a
handover, a transfer or the other access of an MA PDU session, otherwise the allocated one. -/
@[req "REQ-24501-6.4.1.2-106"]
theorem buildRequest_psi {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    ∃ n, (if i.kind.isExisting then p.storedId else allocId e) = some n ∧
      r.info.psi = some ⟨n.toUInt8⟩ := by
  obtain ⟨n, hn, hp, _⟩ := buildRequest_info h
  exact ⟨n, hn, hp⟩

/-- The DNN transported with a request for a new non-emergency PDU session of a UE that is not
registered for onboarding services, when the DNN to provide is chosen by `chooseDnn`. -/
theorem buildRequest_dnn {e : Env} {i : Intent} {p : Params} {r : Request} {c : DnnCtx}
    (h : buildRequest e i p = some r) (hp : p.chosenDnn = chooseDnn c)
    (hk : i.kind.isExisting = false) (he : i.emergency = false) (ho : p.onboarding = false) :
    r.info.dnn = chooseDnn c := by
  obtain ⟨_, _, _, _, _, _, hd⟩ := buildRequest_info h
  simp [hd, hk, he, ho, hp]

/-- No DNN is provided when the matching non-default URSP rule has none, or when, without such a
rule, neither the local configuration nor the application nor the default URSP rule gives one
(with or without PAP/CHAP). -/
@[req "REQ-24501-6.4.1.2-110" "REQ-24501-6.4.1.2-114" "REQ-24501-6.4.1.2-115"]
theorem buildRequest_noDnn {e : Env} {i : Intent} {p : Params} {r : Request} {c : DnnCtx}
    (h : buildRequest e i p = some r) (hp : p.chosenDnn = chooseDnn c)
    (hk : i.kind.isExisting = false) (he : i.emergency = false) (ho : p.onboarding = false)
    (hc : c.matchingNonDefault = some none ∨ (c.matchingNonDefault = none ∧
      c.configuredDnn = none ∧ c.appDnn = none ∧ c.defaultUrspDnn = none)) :
    r.info.dnn = none := by
  rw [buildRequest_dnn h hp hk he ho]
  rcases hc with hc | ⟨hm, h1, h2, h3⟩
  · exact chooseDnn_matching c none hc
  · exact chooseDnn_none c hm h1 h2 h3

/-- Without a matching non-default URSP rule, the DNN configured for the S-NSSAI is provided
(PAP/CHAP case), and otherwise the DNN of the application (with or without PAP/CHAP). -/
@[req "REQ-24501-6.4.1.2-111" "REQ-24501-6.4.1.2-112" "REQ-24501-6.4.1.2-113"]
theorem buildRequest_suchDnn {e : Env} {i : Intent} {p : Params} {r : Request} {c : DnnCtx}
    {d : Dnn} (h : buildRequest e i p = some r) (hp : p.chosenDnn = chooseDnn c)
    (hk : i.kind.isExisting = false) (he : i.emergency = false) (ho : p.onboarding = false)
    (hm : c.matchingNonDefault = none) :
    (c.needsPapChap = true → c.configuredDnn = some d → r.info.dnn = some d) ∧
      (c.configuredDnn = none → c.appDnn = some d → r.info.dnn = some d) := by
  rw [buildRequest_dnn h hp hk he ho]
  constructor
  · intro _ h1; simp [chooseDnn, hm, h1]
  · intro h1 h2; simp [chooseDnn, hm, h1, h2]

/-- The RTPMMII bit of the request is set when the UE supports (S)RTP multiplexed media
identification information. -/
@[req "REQ-24501-6.4.1.2-085"]
theorem buildRequest_rtpmmii {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.rtpmmii = true) :
    ∃ c c4 o, r.capability = some c ∧ c.ext = some (c4, o) ∧ c4.rtpmmii = true := by
  rw [(buildRequest_ies h).2.2.1]
  exact ⟨_, _, _, rfl, rfl, hs⟩

/-- In S1 mode, the support of two-octet QoS rules or QoS flow descriptions is indicated in the
EPCO, and so is the support of URSP provisioning in EPS. -/
@[req "REQ-24501-6.4.1.2-086" "REQ-24501-6.4.1.2-087"]
theorem buildRequest_epsIndicators {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    (p.supportsS1 = true → p.qos2Octets = true → .qosRules2Octets ∈ r.epco) ∧
      (p.supportsS1 = true → p.flowDesc2Octets = true → .qosFlowDescriptions2Octets ∈ r.epco) ∧
      (p.urspInEps = true → .urspProvisioningInEps ∈ r.epco) := by
  rw [(buildRequest_params h).2]
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2; simp [epco, h1, h2]
  · intro h1 h2; simp [epco, h1, h2]
  · intro h1; simp [epco, h1]

/-- A UE in single-registration mode that supports a local IP address in TFTs in S1 mode says so in
the EPCO, unless the PDU session type requested is "Unstructured". -/
@[req "REQ-24501-6.4.1.2-088"]
theorem buildRequest_localAddressTft {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.singleReg = true) (hl : p.localAddrTft = true)
    (ht : r.sessionType.getD p.chosenType ≠ .unstructured) : .localAddressInTft ∈ r.epco := by
  rw [(buildRequest_ies h).1] at ht
  rw [(buildRequest_params h).2]
  simp [epco, hs, hl, ht]

/-- The EPCO carries the indicator of each of these supported features: ECS configuration
provisioning, EAS rediscovery, EDC, and the MAC address range packet filter components. -/
@[req "REQ-24501-6.4.1.2-090" "REQ-24501-6.4.1.2-097" "REQ-24501-6.4.1.2-101"
  "REQ-24501-6.4.1.2-102"]
theorem buildRequest_featureIndicators {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) :
    (p.ecsConfig = true → .ecsConfigSupport ∈ r.epco) ∧
      (p.easRediscovery = true → .easRediscovery ∈ r.epco) ∧
      (p.edc = true → .edcSupport ∈ r.epco) ∧
      (p.macRange = true → .macAddressRangeSupport ∈ r.epco) := by
  rw [(buildRequest_params h).2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hs <;> simp [epco, hs]

/-- A UE that can receive DNS server addresses requests the IPv4 one for an "IPv4" or "IPv4v6" PDU
session and the IPv6 one for an "IPv6" or "IPv4v6" PDU session, in the EPCO. -/
@[req "REQ-24501-6.4.1.2-091" "REQ-24501-6.4.1.2-092" "REQ-24501-6.4.1.2-093"]
theorem buildRequest_dnsServers {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.dnsAddresses = true) :
    ((r.sessionType.getD p.chosenType = .ipv4 ∨ r.sessionType.getD p.chosenType = .ipv4v6) →
        .dnsIpv4Request ∈ r.epco) ∧
      ((r.sessionType.getD p.chosenType = .ipv6 ∨ r.sessionType.getD p.chosenType = .ipv4v6) →
        .dnsIpv6Request ∈ r.epco) := by
  rw [(buildRequest_ies h).1, (buildRequest_params h).2]
  constructor <;> rintro (ht | ht) <;> simp [epco, hs, ht]

/-- A UE that needs PVS information and is not registered for onboarding services requests it in
the EPCO. -/
@[req "REQ-24501-6.4.1.2-100"]
theorem buildRequest_pvs {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) (hs : p.needsPvs = true) (ho : p.onboarding = false) :
    .pvsInformationRequest ∈ r.epco := by
  rw [(buildRequest_params h).2]
  simp [epco, hs, ho]

/-- No request for a DNN (or no DNN) and S-NSSAI (or no S-NSSAI) for which a service-level
authentication and authorization procedure is ongoing. -/
@[req "REQ-24501-6.4.1.2-132"]
theorem buildRequest_slaaOngoing {e : Env} {i : Intent} {p : Params}
    (ongoing : List (Option Dnn × Option SNssai))
    (hm : e.slaaOngoingSame = ongoing.contains (p.chosenDnn, p.chosenSnssai))
    (h : (p.chosenDnn, p.chosenSnssai) ∈ ongoing) : buildRequest e i p = none := by
  refine buildRequest_refused (r := .slaaOngoing) ?_
  have hs : e.slaaOngoingSame = true := by simpa [hm] using h
  rw [mem_refusals]; simp [conds, hs]

end FiveGLean.TS24501.SM.Est
