/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.StaAvps

/-!
# TS 29.273 clause 6: the SWd reference point

The 3GPP AAA Proxy between the visited and the home network forwards the commands of STa, SWm,
SWa and S6b as a stateful Diameter proxy, with the exceptions of this clause.
-/

namespace FiveGLean.TS29273.Swd

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Sta

/-! ## Procedures supported -/

/-- A reference point used in combination with SWd. -/
inductive Via where
  | sta
  | swm
  | swa
  | s6b
  | nswo
  deriving DecidableEq, Repr

/-- A procedure SWd supports. -/
inductive Procedure where
  | authentication
  | authorization
  | accessInitiatedTermination
  | hssDetach
  | authorizationUpdate
  | reauthentication
  deriving DecidableEq, Repr

/-- The procedures of each combination. -/
def procedures : Via → List Procedure
  | .sta => [.authentication, .authorization, .hssDetach, .authorizationUpdate,
      .accessInitiatedTermination]
  | .swm => [.authentication, .authorization, .accessInitiatedTermination, .hssDetach,
      .authorizationUpdate]
  | .swa => [.authentication, .authorization, .hssDetach, .accessInitiatedTermination,
      .reauthentication]
  | .s6b => [.authentication, .authorization, .accessInitiatedTermination, .hssDetach,
      .authorizationUpdate]
  | .nswo => [.authentication, .authorization]

/-! ## The stateful proxy -/

/-- What the proxy knows and may decide. -/
structure ProxyPolicy where
  roamingAllowed : Bool
  ownNetwork : String
  overwriteVisited : Bool
  maxQos : Nat
  trustedFromVisited : Option Bool
  erpServer : Bool
  chaining : Bool
  sgws : List String
  deriving Repr

/-- The request as forwarded to the AAA Server. -/
structure Forwarded where
  visitedNetwork : String
  trustIndicator : Option Bool
  erpWilling : Bool
  deriving DecidableEq, Repr

/-- Reject a request of users who may not roam here, insert or overwrite the visited network
identifier, and add the trust indicator and the willingness to act as ER server. -/
def forwardRequest (p : ProxyPolicy) (visited : Option String) : Except Result Forwarded :=
  if !p.roamingAllowed then .error .roamingNotAllowed
  else .ok
    { visitedNetwork := match visited with
        | none => p.ownNetwork
        | some v => if p.overwriteVisited then p.ownNetwork else v
      trustIndicator := p.trustedFromVisited
      erpWilling := p.erpServer }

/-- The answer: QoS limited to the maximum of the visitors, and the Serving GW added when
chaining. -/
def forwardAnswer (p : ProxyPolicy) (requestedQos : Nat) : Nat × Option String :=
  (min requestedQos p.maxQos, if p.chaining then p.sgws.head? else none)

/-- STa goes through SWd with the procedure of clause 5.1.2.1, as a stateful proxy. -/
@[req "REQ-29273-6.1.2.1.1-001" "REQ-29273-6.1.2.1.1-002"]
theorem sta_authentication : .authentication ∈ procedures .sta ∧
    ∀ s sid, (ProxyState.record s sid "authenticated" .success).lookup sid =
      some "authenticated" :=
  ⟨by decide, fun s sid => record_lookup s sid "authenticated"⟩

/-- A request of users who may not roam is rejected; the visited network identifier is inserted
when missing and may be overwritten. -/
@[req "REQ-29273-6.1.2.1.1-003" "REQ-29273-6.1.2.1.1-004" "REQ-29273-6.1.2.1.1-005"]
theorem forward_checks (p : ProxyPolicy) (v : Option String) :
    (p.roamingAllowed = false → forwardRequest p v = .error .roamingNotAllowed) ∧
      (p.roamingAllowed = true → v = none →
        ∀ f, forwardRequest p v = .ok f → f.visitedNetwork = p.ownNetwork) := by
  refine ⟨fun h => by simp [forwardRequest, h], fun h hv f hf => ?_⟩
  simp [forwardRequest, h, hv] at hf
  subst hf
  rfl

/-- The proxy may enforce the static QoS limits on the answer. -/
@[req "REQ-29273-6.1.2.1.1-006"]
theorem qos_limited (p : ProxyPolicy) (q : Nat) : (forwardAnswer p q).1 ≤ p.maxQos :=
  Nat.min_le_right q p.maxQos

/-- It may add a trust relationship indicator, and its willingness to be ER server, to the first
request. -/
@[req "REQ-29273-6.1.2.1.1-007" "REQ-29273-6.1.2.1.1-008"]
theorem trust_and_erp (p : ProxyPolicy) (v : Option String) (f : Forwarded)
    (h : forwardRequest p v = .ok f) : f.trustIndicator = p.trustedFromVisited ∧
      f.erpWilling = p.erpServer := by
  unfold forwardRequest at h
  split at h
  · exact absurd h (by simp)
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- With S2a-PMIP based S8 chaining the proxy selects a Serving GW and adds its address. -/
@[req "REQ-29273-6.1.2.1.1-009"]
theorem chaining_sgw (p : ProxyPolicy) (q : Nat) (h : p.chaining = true) :
    (forwardAnswer p q).2 = p.sgws.head? := by
  simp [forwardAnswer, h]

/-! ## The DER through SWd (table 6.1.2.1.1/1) -/

@[req "REQ-29273-6.1.2.1.1-010" "REQ-29273-6.1.2.1.1-011"
  "REQ-29273-6.1.2.1.1-012" "REQ-29273-6.1.2.1.1-013"]
theorem der_identity (c : AccessContext) : (buildDer c).userName = c.identity ∧
    (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

@[req "REQ-29273-6.1.2.1.1-014" "REQ-29273-6.1.2.1.1-015" "REQ-29273-6.1.2.1.1-016"]
theorem der_type_layer2 (c : AccessContext) : (buildDer c).authRequestType = 3 ∧
    (buildDer c).layer2 = c.layer2 := ⟨rfl, rfl⟩

@[req "REQ-29273-6.1.2.1.1-017" "REQ-29273-6.1.2.1.1-018" "REQ-29273-6.1.2.1.1-019"]
theorem der_capabilities (c : AccessContext) : (buildDer c).qos = c.supportsQos ∧
    (buildDer c).mip6 = c.supports := ⟨rfl, rfl⟩

@[req "REQ-29273-6.1.2.1.1-020" "REQ-29273-6.1.2.1.1-021" "REQ-29273-6.1.2.1.1-022"]
theorem der_mobility_flags (c : AccessContext) :
    (buildDer c).mip6.pmip6 = c.supports.pmip6 ∧ (buildDer c).mip6.gtpv2 = c.supports.gtpv2 ∧
      (buildDer c).mip6.mip4 = c.supports.mip4 := ⟨rfl, rfl, rfl⟩

/-- The access type, the access network identity, the visited network identifier and the names.
The names are only present for a network which is not the home one. -/
@[req "REQ-29273-6.1.2.1.1-023" "REQ-29273-6.1.2.1.1-024" "REQ-29273-6.1.2.1.1-025"]
theorem der_access (c : AccessContext) (h : c.isTwan = true) :
    (buildDer c).accessType = ratWlan ∧ (buildDer c).anid = c.anid ∧
      (buildDer c).visitedNetwork = c.visitedNetwork := by
  simp [buildDer, h]

@[req "REQ-29273-6.1.2.1.1-026" "REQ-29273-6.1.2.1.1-027" "REQ-29273-6.1.2.1.1-028"]
theorem der_full_name (c : AccessContext) (h : c.connectedToHomeNetwork = false) :
    (buildDer c).fullName = c.fullName := ((der_network_name c).2 h).1

@[req "REQ-29273-6.1.2.1.1-029" "REQ-29273-6.1.2.1.1-030" "REQ-29273-6.1.2.1.1-031"]
theorem der_short_name (c : AccessContext) (h : c.connectedToHomeNetwork = false) :
    (buildDer c).shortName = c.shortName := ((der_network_name c).2 h).2

/-- The APN and the terminal information, with the 3GPP2-MEID for HRPD. -/
@[req "REQ-29273-6.1.2.1.1-032" "REQ-29273-6.1.2.1.1-033" "REQ-29273-6.1.2.1.1-034"]
theorem der_terminal (c : AccessContext) (h : c.isHrpd = true) :
    (buildDer c).apn = c.apn ∧ (buildDer c).terminal = c.terminal ∧
      (buildDer c).meid = c.meid := by
  simp [buildDer, h]

/-- The trust relationship indicator of the VPLMN says TRUSTED when present. -/
@[req "REQ-29273-6.1.2.1.1-035" "REQ-29273-6.1.2.1.1-036"]
theorem visited_trust_value (p : ProxyPolicy) (v : Option String) (f : Forwarded)
    (h : p.trustedFromVisited = some true) (hf : forwardRequest p v = .ok f) :
    f.trustIndicator = some true := by
  rw [(trust_and_erp p v f hf).1, h]

@[req "REQ-29273-6.1.2.1.1-037" "REQ-29273-6.1.2.1.1-038"]
theorem der_wlan_transport (c : AccessContext) : (buildDer c).selectedWlan = c.selectedWlan ∧
    (buildDer c).transportType = c.transportType := ⟨rfl, rfl⟩

@[req "REQ-29273-6.1.2.1.1-039" "REQ-29273-6.1.2.1.1-040"]
theorem der_modes (c : AccessContext) (h : c.isTwan = true) :
    (buildDer c).twanModes = c.modes := Sta.der_modes c h

@[req "REQ-29273-6.1.2.1.1-041" "REQ-29273-6.1.2.1.1-042" "REQ-29273-6.1.2.1.1-043"]
theorem der_connectivity (c : AccessContext) (o : S2aOutcome) (h : c.scmAuthorised = true)
    (ho : c.s2a = some o) : (buildDer c).s2a = some o := by
  simp [buildDer, h, ho]

@[req "REQ-29273-6.1.2.1.1-044" "REQ-29273-6.1.2.1.1-045" "REQ-29273-6.1.2.1.1-046"]
theorem der_twag_erp (c : AccessContext) (h : c.isTwan = true) (hm : .mc ∈ c.modes) :
    (buildDer c).controlPlane = c.controlPlane ∧ (buildDer c).erpRealm = c.erpRealm :=
  ⟨der_twag_control c h hm, rfl⟩

@[req "REQ-29273-6.1.2.1.1-047" "REQ-29273-6.1.2.1.1-048" "REQ-29273-6.1.2.1.1-049"]
theorem der_priority_granted (c : AccessContext) (g : Granted) (h : c.accessPriority = true)
    (h2 : c.operatorAllowsPriority = true) :
    (buildDer c).highPriority = true ∧ (S2aOutcome.granted g) = .granted g := by
  simp [buildDer, h, h2]

@[req "REQ-29273-6.1.2.1.1-050" "REQ-29273-6.1.2.1.1-051"
  "REQ-29273-6.1.2.1.1-052" "REQ-29273-6.1.2.1.1-053"]
theorem granted_parameters (apn v4 iid mac : String) (t : Nat) (pco : Option (List UInt8)) :
    ((grantedReport apn t v4 iid pco mac).ipv4 ≠ none ↔ t = 0 ∨ t = 2) ∧
      ((grantedReport apn t v4 iid pco mac).ipv6InterfaceId ≠ none ↔ t = 1 ∨ t = 2) :=
  ⟨(granted_addresses apn v4 iid mac t pco).1, (granted_addresses apn v4 iid mac t pco).2.1⟩

@[req "REQ-29273-6.1.2.1.1-054"]
theorem refused_cause (c : AccessContext) (r : Refused) (h : c.scmAuthorised = true)
    (hr : c.s2a = some (.refused r)) : (buildDer c).s2a = some (.refused r) :=
  der_s2a_refused c r h hr

/-! ## Detach, update and termination of a trusted access -/

/-- The HSS initiated detach passes the proxy as a stateful proxy. -/
@[req "REQ-29273-6.1.2.1.2-001" "REQ-29273-6.1.2.1.2-002"]
theorem sta_detach (n e : Bool) : .hssDetach ∈ procedures .sta ∧
    strExpected (asrAuthSessionState n e) = n := ⟨by decide, strExpected_asr n e⟩

/-- The authorization update passes the proxy with the same checks. -/
@[req "REQ-29273-6.1.2.1.3-001" "REQ-29273-6.1.2.1.3-002"
  "REQ-29273-6.1.2.1.3-003" "REQ-29273-6.1.2.1.3-004"]
theorem sta_update (p : ProxyPolicy) (v : Option String) (h : p.roamingAllowed = true) :
    .authorizationUpdate ∈ procedures .sta ∧ ∃ f, forwardRequest p v = .ok f := by
  refine ⟨by decide, ?_⟩
  simp [forwardRequest, h]

@[req "REQ-29273-6.1.2.1.3-005" "REQ-29273-6.1.2.1.3-006" "REQ-29273-6.1.2.1.3-007"]
theorem sta_update_answer (p : ProxyPolicy) (q : Nat) (u h : String) (s : Nat)
    (t : ReauthType) : (forwardAnswer p q).1 ≤ p.maxQos ∧ (buildRar u s t h).userName = u :=
  ⟨Nat.min_le_right q p.maxQos, rfl⟩

/-- The authorization request states the request type, the visited network and the server name of
the Origin-Host of an earlier message. -/
@[req "REQ-29273-6.1.2.1.3-008" "REQ-29273-6.1.2.1.3-009"
  "REQ-29273-6.1.2.1.3-010" "REQ-29273-6.1.2.1.3-011"]
theorem update_request (c : ReauthContext) (h : c.optimizedIdle = true) :
    (buildReauthRequest c).requestType = 2 ∧ (buildReauthRequest c).destination = c.originHost ∧
      (buildReauthRequest c).mobility = some (true, true) := by
  simp [buildReauthRequest, h]

@[req "REQ-29273-6.1.2.1.3-012" "REQ-29273-6.1.2.1.3-013"]
theorem update_routing (c : ReauthContext) (p : ProxyPolicy) (q : Nat) :
    (buildReauthRequest c).destination = c.originHost ∧ (forwardAnswer p q).1 ≤ p.maxQos :=
  ⟨rfl, Nat.min_le_right q p.maxQos⟩

@[req "REQ-29273-6.1.2.1.4-001" "REQ-29273-6.1.2.1.4-002"]
theorem sta_termination (s : ProxyState) (sid : Nat) :
    .accessInitiatedTermination ∈ procedures .sta ∧ (s.release sid .success).lookup sid = none :=
  ⟨by decide, release_success s sid⟩

/-! ## The ePDG, SWa and PDN GW related procedures -/

@[req "REQ-29273-6.1.2.2-001" "REQ-29273-6.1.2.2-002"
  "REQ-29273-6.1.2.2-003" "REQ-29273-6.1.2.2-004"]
theorem swm_procedures_1 : .authentication ∈ procedures .swm ∧
    .authorization ∈ procedures .swm ∧ .accessInitiatedTermination ∈ procedures .swm := by
  decide

@[req "REQ-29273-6.1.2.2-005" "REQ-29273-6.1.2.2-006"
  "REQ-29273-6.1.2.2-007" "REQ-29273-6.1.2.2-008"]
theorem swm_procedures_2 (p : ProxyPolicy) (v : Option String) (h : p.roamingAllowed = false) :
    .hssDetach ∈ procedures .swm ∧ .authorizationUpdate ∈ procedures .swm ∧
      forwardRequest p v = .error .roamingNotAllowed := by
  refine ⟨by decide, by decide, by simp [forwardRequest, h]⟩

/-- The proxy may limit the QoS in the answer to the ePDG and adds a Serving GW for chaining. -/
@[req "REQ-29273-6.1.2.2-009" "REQ-29273-6.1.2.2-010"]
theorem swm_answer (p : ProxyPolicy) (q : Nat) (h : p.chaining = true) :
    (forwardAnswer p q).1 ≤ p.maxQos ∧ (forwardAnswer p q).2 = p.sgws.head? :=
  ⟨Nat.min_le_right q p.maxQos, chaining_sgw p q h⟩

@[req "REQ-29273-6.1.2.2-011" "REQ-29273-6.1.2.2-012"
  "REQ-29273-6.1.2.2-013" "REQ-29273-6.1.2.2-014"]
theorem swa_procedures_1 : .authentication ∈ procedures .swa ∧ .hssDetach ∈ procedures .swa ∧
    .accessInitiatedTermination ∈ procedures .swa := by
  decide

/-- For SWa the proxy inserts the visited network identifier. -/
@[req "REQ-29273-6.1.2.2-015" "REQ-29273-6.1.2.2-016"
  "REQ-29273-6.1.2.2-017" "REQ-29273-6.1.2.2-018"]
theorem swa_procedures_2 (n : String) (r : Option String) :
    .reauthentication ∈ procedures .swa ∧ (Swa.proxyForward n r).1 = n ∧
      (Swa.proxyForward n r).2 = false := ⟨by decide, rfl, rfl⟩

@[req "REQ-29273-6.1.2.3-001" "REQ-29273-6.1.2.3-002"
  "REQ-29273-6.1.2.3-003" "REQ-29273-6.1.2.3-004"]
theorem s6b_procedures_1 : .authentication ∈ procedures .s6b ∧
    .authorization ∈ procedures .s6b ∧ .accessInitiatedTermination ∈ procedures .s6b := by
  decide

@[req "REQ-29273-6.1.2.3-005" "REQ-29273-6.1.2.3-006"
  "REQ-29273-6.1.2.3-007" "REQ-29273-6.1.2.3-008"]
theorem s6b_procedures_2 (p : ProxyPolicy) (v : Option String) (h : p.roamingAllowed = false) :
    .hssDetach ∈ procedures .s6b ∧ .authorizationUpdate ∈ procedures .s6b ∧
      forwardRequest p v = .error .roamingNotAllowed := by
  refine ⟨by decide, by decide, by simp [forwardRequest, h]⟩

@[req "REQ-29273-6.1.2.3-009"]
theorem s6b_qos (p : ProxyPolicy) (q : Nat) : (forwardAnswer p q).1 ≤ p.maxQos :=
  Nat.min_le_right q p.maxQos

/-- SWd' for NSWO supports the procedures of SWa', and the proxy inserts the visited network
identifier. -/
@[req "REQ-29273-6.1.2.4-001" "REQ-29273-6.1.2.4-002"
  "REQ-29273-6.1.2.4-003" "REQ-29273-6.1.2.4-004"]
theorem nswo_procedures (n : String) (r : Option String) : .authentication ∈ procedures .nswo ∧
    .reauthentication ∉ procedures .nswo ∧ (Swa.proxyForward n r).1 = n := by
  refine ⟨by decide, by decide, rfl⟩

/-! ## AVPs (clause 6.2) -/

/-- SWd uses the AVP table of STa in NBM mode, with bit 0 the least significant. -/
@[req "REQ-29273-6.2.3.1-001" "REQ-29273-6.2.3.1-002" "REQ-29273-6.2.3.1-003"]
theorem swd_avps (m : Nat) : (staAvpCodes.map (·.2)).Nodup ∧
    hasBit m 0 = (m &&& 0x00000001 == 1) := ⟨sta_codes_distinct, bit_zero m⟩

end FiveGLean.TS29273.Swd
