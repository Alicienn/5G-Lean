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

end FiveGLean.TS24501.SM.Est
