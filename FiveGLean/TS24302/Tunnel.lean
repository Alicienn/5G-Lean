/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Access

/-!
# TS 24.302 clauses 7.2.2 to 7.2.2D, 7.2.5 and 7.2.6: the UE establishes the IPsec tunnel

The content of the IKE_AUTH request (identities, configuration payload, attach type, PDU
session ID), liveness, rekeying and NAT keep alive, emergency sessions and the equipment
identity. IKEv2 itself (RFC 7296) and the authentication of TS 33.402 are not modelled.
-/

namespace FiveGLean.TS24302.Tunnel

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Access

/-! ## The IKE_AUTH request -/

/-- The home address information previously allocated to the UE. -/
structure HomeAddress where
  ipv4 : Option UInt32
  ipv6Prefix : Option UInt64
  deriving DecidableEq, Repr

/-- An INTERNAL_IP4_ADDRESS or INTERNAL_IP6_ADDRESS attribute: `none` is an attribute with
length zero. -/
structure CfgRequest where
  ip4 : Option (Option UInt32)
  ip6 : Option (Option UInt64)
  dns4 : Bool
  dns6 : Bool
  pcscf4 : Bool
  pcscf6 : Bool
  homeAgent : Bool
  livenessSupport : Bool
  deriving DecidableEq, Repr

/-- What the UE wants from the connection. -/
structure Request where
  apn : Option String
  emergency : Bool
  wantsIp4 : Bool
  wantsIp6 : Bool
  /-- `some` for a handover with the previously allocated home address. -/
  handover : Option HomeAddress
  /-- IP address preservation for NBM. -/
  preservation : Bool
  /-- A transfer of an existing PDU session from 5GS. -/
  from5gs : Bool
  wantsDns : Bool
  wantsPcscf : Bool
  dsmipv6 : Bool
  livenessSupport : Bool
  nai : String
  rootCertificate : Bool
  /-- The USIM says the UE is configured for high priority access. -/
  highPriority : Bool
  mobike : Bool
  deriving DecidableEq, Repr

/-- The attach type indication is by the presence of the home address: handover only when the
UE supports address preservation or the transfer is from 5GS. -/
@[req "REQ-24302-7.2.2.1-030" "REQ-24302-7.2.2.1-034" "REQ-24302-7.2.2.1-035"
  "REQ-24302-7.2.2.1-036"]
def indicatesHandover (r : Request) : Bool := r.handover.isSome && (r.preservation || r.from5gs)

/-- The identity of the peer: the APN, "EMERGENCY" for an emergency session, nothing to ask
for the default APN. -/
@[req "REQ-24302-7.2.2.1-006" "REQ-24302-7.2.2.1-007" "REQ-24302-7.2.2.1-009"]
def idr (r : Request) : Option String :=
  if r.emergency then some "EMERGENCY" else r.apn

/-- The ID Type of an IDr payload is ID_FQDN. -/
def idrType : Nat := 2

/-- The IKE_AUTH request. -/
structure AuthRequest where
  idr : Option (Nat × String)
  idi : String
  certReq : Bool
  cfg : CfgRequest
  /-- HPA_INFO with MPS_PRI and AC_PRI set. -/
  hpaInfo : Bool
  mobikeSupported : Bool
  deriving DecidableEq, Repr

/-- The address attributes: of zero length on initial attach, the previous address on
handover. -/
def addresses (r : Request) : Option (Option UInt32) × Option (Option UInt64) :=
  match r.handover with
  | some h =>
    if indicatesHandover r then (h.ipv4.map some, h.ipv6Prefix.map some)
    else (if r.wantsIp4 then some none else none, if r.wantsIp6 then some none else none)
  | none => (if r.wantsIp4 then some none else none, if r.wantsIp6 then some none else none)

/-- The request (7.2.2.1). -/
@[req "REQ-24302-7.2.2.1-003" "REQ-24302-7.2.2.1-004" "REQ-24302-7.2.2.1-010"
  "REQ-24302-7.2.2.1-011"]
def authRequest (r : Request) : AuthRequest :=
  { idr := (idr r).map (idrType, ·)
    idi := r.nai
    certReq := r.rootCertificate
    cfg := ⟨(addresses r).1, (addresses r).2, r.wantsDns && r.wantsIp4, r.wantsDns && r.wantsIp6,
      r.wantsPcscf && r.wantsIp4, r.wantsPcscf && r.wantsIp6, r.dsmipv6, r.livenessSupport⟩
    hpaInfo := r.highPriority
    mobikeSupported := r.mobike }

/-- IDr has ID type ID_FQDN, and is omitted to request the default APN. -/
@[req "REQ-24302-7.2.2.1-008"]
theorem idr_fqdn (r : Request) (t : Nat) (s : String) (h : (authRequest r).idr = some (t, s)) :
    t = idrType := by
  simp [authRequest] at h
  obtain ⟨_, _, rfl, _⟩ := h
  rfl

theorem default_apn_omits_idr (r : Request) (he : r.emergency = false) (ha : r.apn = none) :
    (authRequest r).idr = none := by simp [authRequest, idr, he, ha]

/-- Two address attributes when both versions are requested, of length zero on initial
attach. -/
@[req "REQ-24302-7.2.2.1-005" "REQ-24302-7.2.2.1-031" "REQ-24302-7.2.2.1-032"
  "REQ-24302-7.2.2.1-033"]
theorem initial_two_empty_attributes (r : Request) (h : r.handover = none) (a : r.wantsIp4 = true)
    (b : r.wantsIp6 = true) :
    (authRequest r).cfg.ip4 = some none ∧ (authRequest r).cfg.ip6 = some none := by
  simp [authRequest, addresses, h, a, b]

/-- On handover the previously allocated address goes in the request, exactly in the versions
it has. -/
@[req "REQ-24302-7.2.2.1-037" "REQ-24302-7.2.2.1-038" "REQ-24302-7.2.2.1-039"
  "REQ-24302-7.2.2.1-040"]
theorem handover_carries_address (r : Request) (h : HomeAddress) (hh : r.handover = some h)
    (hi : indicatesHandover r = true) :
    (authRequest r).cfg.ip4 = h.ipv4.map some ∧
      (authRequest r).cfg.ip6 = h.ipv6Prefix.map some := by
  simp [authRequest, addresses, hh, hi]

/-- An IPv6 prefix only address yields only the IPv6 attribute. -/
@[req "REQ-24302-7.2.2.1-041"]
theorem ipv6_only_handover (r : Request) (p : UInt64) (hh : r.handover = some ⟨none, some p⟩)
    (hi : indicatesHandover r = true) :
    (authRequest r).cfg.ip4 = none ∧ (authRequest r).cfg.ip6 = some (some p) := by
  simp [authRequest, addresses, hh, hi]

/-- Without address preservation a handover is indicated as initial attach: the address
attributes are empty. -/
theorem no_preservation_looks_initial (r : Request) (h : r.preservation = false)
    (g : r.from5gs = false) : addresses r = addresses { r with handover := none } := by
  unfold addresses indicatesHandover
  cases r.handover <;> simp [h, g]

/-- DNS and P-CSCF addresses are requested for the IP versions the UE asks for, the home agent
address by a DSMIPv6 UE, and the liveness timeout when the UE supports it. -/
@[req "REQ-24302-7.2.2.1-014" "REQ-24302-7.2.2.1-016" "REQ-24302-7.2.2.1-020"
  "REQ-24302-7.2.2.1-051"]
theorem optional_attributes (r : Request) :
    (authRequest r).cfg.homeAgent = r.dsmipv6 ∧
      (authRequest r).cfg.livenessSupport = r.livenessSupport ∧
      ((authRequest r).cfg.dns4 = true → r.wantsDns = true ∧ r.wantsIp4 = true) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  simpa [authRequest] using h

/-- The UE configured for high priority access sends HPA_INFO, and MOBIKE support may be
indicated. -/
@[req "REQ-24302-7.2.2.1-013" "REQ-24302-7.2.2.1-018"]
theorem priority_and_mobike (r : Request) :
    (authRequest r).hpaInfo = r.highPriority ∧ (authRequest r).mobikeSupported = r.mobike :=
  ⟨rfl, rfl⟩

/-! ## PDU session ID and the N1 mode -/

/-- A UE's N1 mode. -/
structure N1 where
  supported : Bool
  enabled : Bool
  /-- The PDU session IDs in use over 3GPP and non-3GPP access. -/
  used : List (Fin 16)
  deriving Repr, DecidableEq

/-- The relation of the new PDN connection with an existing session. -/
inductive Origin where
  | fresh
  | fromPduSession (id : Fin 16) (nssai : Option (Nat × String)) (emergency : Bool)
  | fromPdn (id : Option (Fin 16)) (nssai : Option (Nat × String)) (emergency : Bool)
  deriving DecidableEq, Repr

/-- A PDU session ID between 1 and 15 that is not in use. -/
def allocate (used : List (Fin 16)) : Option (Fin 16) :=
  (List.finRange 16).find? fun i => i != 0 && !used.contains i

theorem allocate_fresh (used : List (Fin 16)) (i : Fin 16) (h : allocate used = some i) :
    i ∉ used ∧ i ≠ 0 := by
  have := List.find?_some h
  simp at this
  exact ⟨this.2, this.1⟩

/-- The N1_MODE_CAPABILITY Notify payload and the association made with the PDN
connection. -/
structure N1Indication where
  pduSessionId : Fin 16
  nssai : Option (Nat × String)
  deriving DecidableEq, Repr

/-- Whether the UE indicates a PDU session ID: always with N1 mode enabled for initial attach
(it may with N1 mode disabled, `choice`), always for transfer or handover of a session that
has one, never for one without. -/
@[req "REQ-24302-7.2.2.1-022" "REQ-24302-7.2.2.1-023" "REQ-24302-7.2.2.1-024"
  "REQ-24302-7.2.2.1-025"]
def pduSessionIndication (n : N1) (o : Origin) (choice : Bool) : Option N1Indication :=
  if !n.supported then none else
  match o with
  | .fresh => if n.enabled || choice then (allocate n.used).map (⟨·, none⟩) else none
  | .fromPduSession i s e => some ⟨i, if e then none else s⟩
  | .fromPdn i s e => i.map fun i => ⟨i, if e then none else s⟩

theorem no_session_id_not_indicated (n : N1) (s : Option (Nat × String)) (e c : Bool) :
    pduSessionIndication n (.fromPdn none s e) c = none := by
  simp [pduSessionIndication]

theorem handover_of_session_indicated (n : N1) (i : Fin 16) (s : Option (Nat × String))
    (e c : Bool) (h : n.supported = true) :
    (pduSessionIndication n (.fromPdn (some i) s e) c).map (·.pduSessionId) = some i := by
  simp [pduSessionIndication, h]

/-- The S-NSSAI and PLMN of a non-emergency session are associated with the connection, those
of an emergency one not. -/
@[req "REQ-24302-7.2.2.1-026" "REQ-24302-7.2.2.1-027" "REQ-24302-7.2.2.1-028"]
theorem nssai_associated (n : N1) (i : Fin 16) (s : Option (Nat × String)) (c : Bool)
    (h : n.supported = true) :
    (pduSessionIndication n (.fromPduSession i s false) c).map (·.nssai) = some s ∧
      (pduSessionIndication n (.fromPduSession i s true) c).map (·.nssai) = some none := by
  simp [pduSessionIndication, h]

/-- The N1_MODE_INFORMATION and N1_MODE_S_NSSAI_PLMN_ID Notify payloads of the response
replace the association. -/
structure Association where
  snssai : Option String
  plmn : Option String
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.2.1-056"]
def reassociate (old : Association) (snssai plmn : Option String) : Association :=
  ⟨snssai.or old.snssai, plmn.or old.plmn⟩

theorem reassociate_replaces (o : Association) (s p : String) :
    reassociate o (some s) (some p) = ⟨some s, some p⟩ := rfl

/-! ## The exchange -/

/-- The UE's progress. -/
inductive Phase where
  | selecting | saInitSent | authSent | established | released
  deriving DecidableEq, Repr

inductive Event where
  | selected | saInitResponse | authChallenge | authSuccess | release
  deriving DecidableEq, Repr

/-- What the UE sends on an event. -/
inductive Send where
  | ikeSaInit | ikeAuth | ikeAuthEapResponse | informationalDelete
  deriving DecidableEq, Repr

/-- IKE_SA_INIT to the selected ePDG, IKE_AUTH on its response, a new IKE_AUTH with the
EAP-Response/AKA-Challenge after the challenge has been verified. -/
@[req "REQ-24302-7.2.2.1-001" "REQ-24302-7.2.2.1-002" "REQ-24302-7.2.2.1-053"]
def step : Phase → Event → Option (Phase × Option Send)
  | .selecting, .selected => some (.saInitSent, some .ikeSaInit)
  | .saInitSent, .saInitResponse => some (.authSent, some .ikeAuth)
  | .authSent, .authChallenge => some (.authSent, some .ikeAuthEapResponse)
  | .authSent, .authSuccess => some (.established, none)
  | .established, .release => some (.released, some .informationalDelete)
  | _, _ => none

/-- Nothing is sent but IKE_SA_INIT before the response to it. -/
theorem first_message (e : Event) (p' : Phase)
    (h : step .selecting e = some (p', some .ikeSaInit)) : e = .selected ∧ p' = .saInitSent := by
  cases e <;> simp [step] at h ⊢
  exact h.symm

/-- The IKE_AUTH response carries the mobile device identity request, answered when the UE has
one; the UE indicates P-CSCF restoration support and DNS over (D)TLS when supported. -/
structure Extras where
  pcscfRestoration : Bool
  dnsSrvSecInfoInd : Option (List Nat)
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.2.1-055" "REQ-24302-7.2.2.1-057" "REQ-24302-7.2.2.1-058"]
def extras (pcscf dnsOverTls : Bool) (protocols : List Nat) : Extras :=
  ⟨pcscf, if dnsOverTls then some protocols else none⟩

theorem extras_dns (p d : Bool) (l : List Nat) : (extras p d l).dnsSrvSecInfoInd.isSome = d := by
  cases d <;> rfl

/-- The DNS server security information of the response goes to the upper layers only when the
UE indicated support. -/
def toUpperLayer (e : Extras) (received : Option (List UInt8)) : Option (List UInt8) :=
  if e.dnsSrvSecInfoInd.isSome then received else none

theorem toUpperLayer_needs_ind (p : Bool) (l : List Nat) (r : Option (List UInt8)) :
    toUpperLayer (extras p false l) r = none := rfl

/-- The UE configures a new home address when its local address differs from the one of the
CFG_REPLY. -/
@[req "REQ-24302-7.2.2.1-046"]
def configureHome (current assigned : UInt32) : Option UInt32 :=
  if current != assigned then some assigned else none

/-- The certificate of a CERT payload is checked before the connection is used. -/
@[req "REQ-24302-7.2.2.1-059" "REQ-24302-7.2.2.1-042"]
def accept (certPresent certValid : Bool) : Bool := !certPresent || certValid

theorem accept_invalid_cert : accept true false = false := rfl

/-! ## Multiple authentication (external AAA) -/

/-- What the UE does when it needs an external AAA server. -/
inductive ExternalAuth where
  | announce | disconnect
  deriving DecidableEq, Repr

/-- With NBM: if IKE_SA_INIT response has MULTIPLE_AUTH_SUPPORTED the UE announces it,
otherwise it disconnects. -/
@[req "REQ-24302-7.2.2.1-043" "REQ-24302-7.2.2.1-044" "REQ-24302-7.2.2.1-045"]
def externalAuth (ePdgSupports : Bool) : ExternalAuth :=
  if ePdgSupports then .announce else .disconnect

theorem unsupported_disconnects : externalAuth false = .disconnect := rfl

/-! ## PDN type restrictions from the network -/

/-- A network restriction to one PDN type on an APN. -/
structure TypeLimit where
  apn : String
  ipv6Only : Bool
  deriving DecidableEq, Repr

/-- After PDN_TYPE_IPv4_ONLY_ALLOWED or IPv6 the UE does not ask for the other type to the same
APN until switch off, USIM removal or a network deactivation of that APN. -/
@[req "REQ-24302-7.2.2.1-047" "REQ-24302-7.2.2.1-048" "REQ-24302-7.2.2.1-049"
  "REQ-24302-7.2.2.1-050"]
def allowedType (limits : List TypeLimit) (apn : String) (ipv6 : Bool) : Bool :=
  limits.all fun l => l.apn != apn || l.ipv6Only == ipv6

inductive Reset where
  | switchOff | uiccRemoval | networkDeactivation (apn : String)
  deriving DecidableEq, Repr

def resetLimits (limits : List TypeLimit) : Reset → List TypeLimit
  | .switchOff | .uiccRemoval => []
  | .networkDeactivation a => limits.filter (·.apn != a)

theorem other_type_refused (a : String) (b : Bool) : allowedType [⟨a, b⟩] a (!b) = false := by
  simp [allowedType]

theorem reset_allows (limits : List TypeLimit) (a : String) (b : Bool) :
    allowedType (resetLimits limits (.networkDeactivation a)) a b = true := by
  simp only [allowedType, resetLimits, List.all_eq_true, List.mem_filter]
  rintro l ⟨_, h⟩
  have : (l.apn != a) = true := h
  simp [this]

/-! ## Liveness (7.2.2A) -/

/-- The timeout: the value of the CFG_REPLY attribute, else the LivenessCheckPeriod node, else
a pre-configured value. -/
@[req "REQ-24302-7.2.2A-001" "REQ-24302-7.2.2A-002" "REQ-24302-7.2.2A-003"]
def timeout (reply node : Option Nat) (preconfigured : Nat) : Nat :=
  reply.getD (node.getD preconfigured)

theorem timeout_reply (v : Nat) (n : Option Nat) (p : Nat) : timeout (some v) n p = v := rfl

/-- What a tick of the liveness monitor does. -/
inductive Liveness where
  | ok | probe | failed
  deriving DecidableEq, Repr

structure Monitor where
  lastReceived : Nat
  probeSent : Bool
  deriving DecidableEq, Repr

/-- Silence for the whole period sends an empty INFORMATIONAL request; without a response the
IKE SA has failed. -/
@[req "REQ-24302-7.2.2A-004" "REQ-24302-7.2.2A-005"]
def tick (period : Nat) (now : Nat) (m : Monitor) : Liveness × Monitor :=
  if now < m.lastReceived + period then (.ok, m)
  else if m.probeSent then (.failed, m)
  else (.probe, { m with probeSent := true })

def received (now : Nat) (_m : Monitor) : Monitor := ⟨now, false⟩

theorem received_alive (p now later : Nat) (m : Monitor) (h : later < now + p) :
    (tick p later (received now m)).1 = .ok := by
  simp [tick, received, h]

/-- A second timeout after a probe without traffic discards the SA. -/
theorem silent_fails (p now later : Nat) (m : Monitor) (h : now + p ≤ later)
    (hm : m.lastReceived = now) (hn : m.probeSent = false) :
    (tick p later (tick p later m).2).1 = .failed := by
  have h1 : ¬ later < m.lastReceived + p := by omega
  simp [tick, h1, hn]

/-! ## Rekeying (7.2.2C) and NAT keep alive (7.2.2D) -/

/-- The rekeying time: the configured RekeyingTime, else implementation specific (for
example 18 hours). -/
@[req "REQ-24302-7.2.2C-001" "REQ-24302-7.2.2C-002"]
def rekeyingTime (configured : Option Nat) (implementation : Nat) : Nat :=
  configured.getD implementation

@[req "REQ-24302-7.2.2D-001" "REQ-24302-7.2.2D-002"]
def keepAliveInterval (natKeepAliveTime : Option Nat) (implementation : Nat) : Nat :=
  natKeepAliveTime.getD implementation

theorem configured_wins (c i : Nat) :
    rekeyingTime (some c) i = c ∧ keepAliveInterval (some c) i = c := ⟨rfl, rfl⟩

/-! ## NBIFOM (7.2.2B) -/

/-- The NBIFOM container is included when NBIFOM triggers the establishment. -/
@[req "REQ-24302-7.2.2B-001" "REQ-24302-7.2.2B-002"]
def nbifomContainer (triggered : Bool) (content : List UInt8) : Option (List UInt8) :=
  if triggered then some content else none

end FiveGLean.TS24302.Tunnel
