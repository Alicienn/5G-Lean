/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Features
import FiveGLean.TS24501.MM.RegReject

/-!
# TS 33.501 clauses 14 to 18: security services, management, network slicing,
signalling monitoring and the forwarded mode of media related information

AES-CCM and the TLS exporter are abstract. The model covers the outputs of the
AUSF services and of the NRF access token service, the protection of the management
and monitoring interfaces, the slice specific authentication rules and, for the forwarded
mode, the packet transform, the key exporter input, the nonce and replay protection.
-/

namespace FiveGLean.TS33501

/-! ## Services (clause 14) -/

/-- Nausf_SoRProtection: the XMAC the UE will return (annex A.18), computed when the
acknowledgement is requested. -/
@[req "REQ-33501-14.1.3-001" "REQ-33501-14.1.3-002"]
def sorXmac (kausf counter : List UInt8) (ackRequested : Bool) : Option (List UInt8) :=
  if ackRequested then some (Crypto.Kdf.sorMacIUe kausf counter) else none

/-- Nausf_UPUProtection: the XMAC is computed (annex A.20) when the ACK Indication input
is present. -/
@[req "REQ-33501-14.1.4-001" "REQ-33501-14.1.4-002"]
def upuXmac (kausf counter : List UInt8) (ackIndication : Option Bool) : Option (List UInt8) :=
  ackIndication.map fun _ => Crypto.Kdf.upuMacIUe kausf counter

/-- The claims of an issued token: the NRF, the consumer, the producer type and
instances, the service names, the expiry and, when known, both PLMN IDs. -/
theorem access_token_claims (nrf : String) (now lifetime : Nat) (a : TokenRequest → Bool)
    (c : NfCertificate) (q : TokenRequest) (t : AccessToken)
    (h : nrfGrant nrf now lifetime a c q = some t) :
    t.issuer = nrf ∧ t.subject = q.consumerId ∧ t.audienceType = q.producerType ∧
      t.audienceIds = q.producerIds ∧ t.scope = q.scope ∧ t.expiry = now + lifetime := by
  unfold nrfGrant at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp at h

@[req "REQ-33501-14.3.2-002"]
theorem access_token_plmn_ids (nrf consumer producer : String) (now lifetime : Nat)
    (a : TokenRequest → Bool) (c : NfCertificate) (q : TokenRequest) (t : AccessToken)
    (hc : q.consumerPlmn = some consumer) (hp : q.producerPlmn = some producer)
    (h : nrfGrant nrf now lifetime a c q = some t) :
    t.consumerPlmn = some consumer ∧ t.producerPlmn = some producer := by
  unfold nrfGrant at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨hc, hp⟩
  · simp at h

/-! ## Management and monitoring interfaces (clauses 15 and 17) -/

/-- A management or monitoring connection: the security protocol, whether both ends
authenticated each other (certificates or pre-shared keys), and the identity in the peer's
end entity certificate. -/
structure ManagementConnection where
  outsideTrustDomain : Bool
  mechanism : Option Mechanism
  mutualAuth : Bool
  certIdentity : String
  deriving DecidableEq, Repr

/-- Mutually authenticated use of `m` with a peer whose certificate identity is known. -/
def securedWith (m : Mechanism) (known : String → Bool) (c : ManagementConnection) : Bool :=
  c.mechanism == some m && c.mutualAuth && known c.certIdentity

/-- A consumer outside the trust domain is accepted over mutually authenticated TLS only. -/
def managementAccepts (known : String → Bool) (c : ManagementConnection) : Bool :=
  !c.outsideTrustDomain || securedWith .tls known c

@[req "REQ-33501-15.2-001"]
theorem management_outside_uses_tls (known : String → Bool) (c : ManagementConnection)
    (ho : c.outsideTrustDomain = true) (h : managementAccepts known c = true) :
    c.mechanism = some .tls ∧ c.mutualAuth = true ∧ known c.certIdentity = true ∧
      Mechanism.tls.gives = .full := by
  simp [managementAccepts, securedWith, ho] at h
  exact ⟨h.1.1, h.1.2, h.2, rfl⟩

/-- From outside the trust domain of the operator, the management interface is accepted only with
TLS, mutual authentication, and TLS gives integrity, replay and confidentiality protection. -/
@[req "REQ-33501-15.3-001"]
theorem management_outside_tls_gives_all_protections (known : String → Bool)
    (c : ManagementConnection) (outside : c.outsideTrustDomain = true)
    (accepted : managementAccepts known c = true) :
    c.mechanism = some .tls ∧ c.mutualAuth = true ∧ Mechanism.tls.gives.integrity = true ∧
      Mechanism.tls.gives.antiReplay = true ∧ Mechanism.tls.gives.confidentiality = true := by
  obtain ⟨tls, mutualAuth, _, _⟩ := management_outside_uses_tls known c outside accepted
  exact ⟨tls, mutualAuth, rfl, rfl, rfl⟩

/-- The identity in the peer's end entity certificate is what authentication accepts and what
the policy check is applied to. -/
@[req "REQ-33501-15.2-003" "REQ-33501-15.3-003" "REQ-33501-17.2-003" "REQ-33501-17.3-004"]
def certIdentityPasses (known policy : String → Bool) (c : ManagementConnection) : Bool :=
  known c.certIdentity && policy c.certIdentity

inductive ManagementAuthorization where
  | oauth
  | localPolicy
  deriving DecidableEq, Repr

/-- After authentication the producer authorizes by OAuth or by its local policy, which is
applied to the identity in the certificate. -/
@[req "REQ-33501-15.4-001"]
def managementAllows (option : ManagementAuthorization) (known policy : String → Bool)
    (tokenOk : Bool) (c : ManagementConnection) : Bool :=
  managementAccepts known c &&
    match option with
    | .oauth => tokenOk
    | .localPolicy => policy c.certIdentity

/-- A configuration or enabling request on the STM management interface is accepted over
mutually authenticated TLS only. -/
def stmAccepts (known : String → Bool) (c : ManagementConnection) : Bool :=
  securedWith .tls known c

/-- What an accepted STM management connection gives: a mechanism with integrity,
confidentiality and replay protection. -/
@[req "REQ-33501-5.9.4.1-003"]
theorem stm_management_protected (known : String → Bool) (c : ManagementConnection)
    (h : stmAccepts known c = true) : ∃ m, c.mechanism = some m ∧ m.gives = .full := by
  simp [stmAccepts, securedWith] at h
  exact ⟨.tls, h.1.1, rfl⟩

/-- A STM Management Consumer is authorized when its connection is accepted and the policy allows
the identity of its certificate. -/
def stmAuthorizes (known policy : String → Bool) (c : ManagementConnection) : Bool :=
  stmAccepts known c && policy c.certIdentity

/-- A request of a STM Management Consumer is carried out only when the consumer is
authorized. -/
@[req "REQ-33501-5.9.4.1-002"]
def stmHandle {α : Type} (known policy : String → Bool) (c : ManagementConnection)
    (request : α) : Option α :=
  if stmAuthorizes known policy c then some request else none

/-- What an accepted STM management connection gives. -/
theorem stm_management_tls (known : String → Bool) (c : ManagementConnection)
    (h : securedWith .tls known c = true) :
    c.mutualAuth = true ∧ known c.certIdentity = true ∧ Mechanism.tls.gives = .full := by
  simp [securedWith] at h
  exact ⟨h.1.2, h.2, rfl⟩

inductive StmTransport where
  | udp
  | tcp
  deriving DecidableEq, Repr

/-- The mechanism of the streaming of signalling monitoring data follows its transport. -/
def stmStreamMechanism : StmTransport → Mechanism
  | .udp => .dtls
  | .tcp => .tls

/-- A stream of monitoring data is accepted over mutually authenticated DTLS when the
transport is UDP, and over mutually authenticated TLS when it is TCP. -/
def stmStreamAccepts (t : StmTransport) (known : String → Bool) (c : ManagementConnection) :
    Bool :=
  securedWith (stmStreamMechanism t) known c

/-- The connection of a stream of monitoring data: it is mutually authenticated when each of
the STM Data Producer and Consumer accepts the certificate of the other. -/
def stmStreamConnection (t : StmTransport) (producerAllows consumerAllows : List String)
    (producerCert consumerCert : PeerCheck) : ManagementConnection :=
  { outsideTrustDomain := true, mechanism := some (stmStreamMechanism t),
    mutualAuth := mutualAuthentication producerAllows consumerAllows producerCert consumerCert,
    certIdentity := consumerCert.certificateIdentity }

/-- A stream is accepted only when the producer and the consumer authenticated each other. -/
@[req "REQ-33501-5.9.4.2-001"]
theorem stm_stream_mutual (t : StmTransport) (known : String → Bool)
    (producerAllows consumerAllows : List String) (producerCert consumerCert : PeerCheck)
    (h : stmStreamAccepts t known
      (stmStreamConnection t producerAllows consumerAllows producerCert consumerCert) = true) :
    acceptPeer producerAllows consumerCert = true ∧
      acceptPeer consumerAllows producerCert = true := by
  simp only [stmStreamAccepts, securedWith, stmStreamConnection, mutualAuthentication,
    Bool.and_eq_true] at h
  exact ⟨h.1.2.2, h.1.2.1⟩

theorem stm_stream_secured (t : StmTransport) (known : String → Bool) (c : ManagementConnection)
    (h : securedWith (stmStreamMechanism t) known c = true) :
    c.mechanism = some (if t = .udp then .dtls else .tls) ∧ c.mutualAuth = true ∧
      known c.certIdentity = true ∧ (stmStreamMechanism t).gives = .full := by
  simp [securedWith] at h
  refine ⟨?_, h.1.2, h.2, by cases t <;> rfl⟩
  cases t <;> simpa [stmStreamMechanism] using h.1.1

/-! ## Network slice access (clause 16) -/

/-- State of one S-NSSAI subject to slice specific authentication. -/
inductive NssaaStatus where
  | notRequired
  | pending
  | succeeded
  | failed
  deriving DecidableEq, Repr

/-- Allowed S-NSSAIs are granted only after primary authentication; those
pending or failed are left out. -/
@[req "REQ-33501-16.2-001" "REQ-33501-16.2-002"]
def allowedNssai (primaryDone : Bool) (slices : List (Nat × NssaaStatus)) : List Nat :=
  if primaryDone then
    (slices.filter fun s => s.2 == .notRequired || s.2 == .succeeded).map (·.1)
  else []

theorem nothing_before_primary (s : List (Nat × NssaaStatus)) : allowedNssai false s = [] := rfl

/-- The S-NSSAIs the UE puts in its Registration Request: not those whose NSSAA is
ongoing, on any access. -/
def ueRequestedNssai (wanted : List Nat) (ongoing : Nat → Bool) : List Nat :=
  wanted.filter fun s => !ongoing s

@[req "REQ-33501-16.2-003"]
theorem ongoing_not_requested (wanted : List Nat) (ongoing : Nat → Bool) (s : Nat)
    (h : ongoing s = true) : s ∉ ueRequestedNssai wanted ongoing := by
  simp [ueRequestedNssai, h]

/-- Initial registration authenticates; a later one may reuse a valid context. -/
def primaryNeeded (initial authenticatedWithContext : Bool) : Bool :=
  initial || !authenticatedWithContext

@[req "REQ-33501-16.2-004"]
theorem primary_authentication_at_initial_registration (authenticatedWithContext : Bool) :
    primaryNeeded (initial := true) (authenticatedWithContext := authenticatedWithContext) =
      true := rfl

theorem subsequent_registration_may_skip : primaryNeeded false true = false := rfl

/-- At a subsequent registration the AMF may skip primary authentication (`amfSkips`) when the
UE was authenticated and the AMF has a valid security context. -/
@[req "REQ-33501-16.2-005"]
def primaryAuthSkipped (initial authenticated validContext amfSkips : Bool) : Bool :=
  !initial && authenticated && validContext && amfSkips

#guard primaryAuthSkipped false true true true
#guard !primaryAuthSkipped false true true false
#guard !primaryAuthSkipped true true true true

/-- The AMF may omit NSSAA for an S-NSSAI (`amfOmits`) when the subscription does not require
it, an earlier success is still valid, or the procedure is already ongoing. -/
@[req "REQ-33501-16.2-007"]
def nssaaMayBeOmitted (subscriptionRequires stillValidSuccess ongoing amfOmits : Bool) : Bool :=
  amfOmits && (!subscriptionRequires || stillValidSuccess || ongoing)

/-- Whether the AMF runs NSSAA for an S-NSSAI, from the subscription, an earlier success
that is still valid and an ongoing procedure. -/
@[req "REQ-33501-16.2-006"]
def nssaaRequired (subscriptionRequires stillValidSuccess ongoing : Bool) : Bool :=
  subscriptionRequires && !stillValidSuccess && !ongoing

/-- What makes the AMF consider NSSAA for an S-NSSAI. -/
inductive NssaaTrigger where
  | registration
  | subscriptionChange
  | aaaServer
  deriving DecidableEq, Repr

/-- A subscription change or the AAA-S triggers NSSAA again; at a registration, a result
obtained on another access may let the AMF skip it by policy. -/
def amfRunsNssaa (t : NssaaTrigger) (status : NssaaStatus) (skipByPolicy : Bool) : Bool :=
  match status, t with
  | .notRequired, _ => false
  | .pending, _ => true
  | _, .registration => !skipByPolicy
  | _, _ => true

@[req "REQ-33501-16.3-007"]
theorem second_access_registration_may_skip_by_policy (previousResult : NssaaStatus)
    (successOrFailure : previousResult = .succeeded ∨ previousResult = .failed) :
    amfRunsNssaa .registration previousResult (skipByPolicy := true) = false ∧
      amfRunsNssaa .registration previousResult (skipByPolicy := false) = true := by
  rcases successOrFailure with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- For an S-NSSAI that needs NSSAA, a subscription change or the AAA-S lets the AMF start the
procedure, if it decides to (`amfStarts`). -/
@[req "REQ-33501-16.3-005"]
def amfTriggersNssaa (t : NssaaTrigger) (status : NssaaStatus) (amfStarts : Bool) : Bool :=
  (t == .subscriptionChange || t == .aaaServer) && status != .notRequired && amfStarts

#guard amfTriggersNssaa .aaaServer .succeeded true
#guard !amfTriggersNssaa .aaaServer .succeeded false

/-- From the UE context kept since a registration on a first access, the S-NSSAIs among those
asked for on which the UE has already been authenticated, with a success or a failure. -/
@[req "REQ-33501-16.3-006"]
def authenticatedOnFirstAccess (firstAccess : List (Nat × NssaaStatus)) (snssais : List Nat) :
    List Nat :=
  snssais.filter fun s =>
    firstAccess.lookup s == some .succeeded || firstAccess.lookup s == some .failed

inductive NssaaNode where
  | ue
  | amf
  | nssaaf
  | aaaProxy
  | aaaServer
  deriving DecidableEq, Repr

/-- The path of the EAP messages: the AMF is the authenticator and reaches the AAA-S
through the NSSAAF, and through a AAA-P when the server belongs to a third party. -/
def nssaaPath (aaaProxy : Bool) : List NssaaNode :=
  if aaaProxy then [.ue, .amf, .nssaaf, .aaaProxy, .aaaServer]
  else [.ue, .amf, .nssaaf, .aaaServer]

theorem nssaa_through_amf_and_nssaaf (p : Bool) :
    (nssaaPath p).take 3 = [.ue, .amf, .nssaaf] ∧ (nssaaPath p).getLast? = some .aaaServer := by
  cases p <;> decide

/-- The roles in an NSSAA run: which node is the EAP authenticator, and the nodes that it goes
through to reach the AAA-S. -/
structure NssaaRoles where
  eapAuthenticator : NssaaNode
  towardsServer : List NssaaNode
  deriving DecidableEq, Repr

/-- The AMF is the EAP authenticator and communicates with the AAA-S through the NSSAAF, and
through a AAA-P when the server belongs to a third party. -/
def nssaaRoles (aaaProxy : Bool) : NssaaRoles :=
  ⟨.amf, if aaaProxy then [.nssaaf, .aaaProxy, .aaaServer] else [.nssaaf, .aaaServer]⟩

/-- A NAS MM Transport message of NSSAA, which names the S-NSSAI. -/
structure NssaaTransport where
  snssai : Nat
  eapIdentityRequest : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-16.3-008"]
def eapIdentityRequestTransport (snssai : Nat) : NssaaTransport :=
  { snssai := snssai, eapIdentityRequest := true }

/-- The path of a re-authentication request from the AAA-S. -/
def reauthRoute (aaaProxy : Bool) : List NssaaNode :=
  if aaaProxy then [.aaaServer, .aaaProxy, .nssaaf] else [.aaaServer, .nssaaf]

@[req "REQ-33501-16.4-001"]
theorem reauth_request_goes_to_aaa_proxy_when_used :
    (reauthRoute (aaaProxy := true))[1]? = some .aaaProxy ∧
      (reauthRoute (aaaProxy := false))[1]? = some .nssaaf := by
  decide

/-- On a re-authentication request for an S-NSSAI that is not in the Mapping Of Allowed
NSSAI, the AMF drops its status so that NSSAA runs at the next request. -/
@[req "REQ-33501-16.4-003"]
def onReauthRequest (snssai : Nat) (registered : Bool) (allowed : List Nat)
    (status : List (Nat × NssaaStatus)) : List (Nat × NssaaStatus) :=
  if registered && !allowed.contains snssai then status.filter (·.1 != snssai) else status

/-- The slice context of one access. -/
structure SliceContext where
  allowed : List Nat
  rejected : List Nat
  status : List (Nat × NssaaStatus)
  deriving DecidableEq, Repr

inductive RevocationAction where
  | configurationUpdate (allowed rejected : List Nat)
  | deregistration (rejected : List Nat)
  deriving DecidableEq, Repr

/-- Revocation: the status and the slice are removed and the slice is rejected; with no
allowed S-NSSAI left, the Default NSSAI is offered if it needs no NSSAA or did not fail
one, else the UE is deregistered with the rejected list. -/
def amfRevoke (s : Nat) (ctx : SliceContext) (default : Option Nat)
    (needsNssaa failedBefore : Nat → Bool) : SliceContext × RevocationAction :=
  let rest := ctx.allowed.filter (· != s)
  let status := ctx.status.filter (·.1 != s)
  let rejected := s :: ctx.rejected
  let usable := default.filter fun d => d != s && !(needsNssaa d && failedBefore d)
  match rest, usable with
  | [], none => (⟨[], rejected, status⟩, .deregistration rejected)
  | [], some d => (⟨[d], rejected, status⟩, .configurationUpdate [d] rejected)
  | l, _ => (⟨l, rejected, status⟩, .configurationUpdate l rejected)

theorem revoked_removed (s : Nat) (ctx : SliceContext) (d : Option Nat) (n f : Nat → Bool) :
    s ∉ (amfRevoke s ctx d n f).1.allowed ∧ s ∈ (amfRevoke s ctx d n f).1.rejected ∧
      ∀ x ∈ (amfRevoke s ctx d n f).1.status, x.1 ≠ s := by
  have hstatus : ∀ x ∈ ctx.status.filter (·.1 != s), x.1 ≠ s := fun x hx => by
    simpa using (List.mem_filter.mp hx).2
  have hrest : s ∉ ctx.allowed.filter (· != s) := by simp
  unfold amfRevoke
  simp only
  split
  · exact ⟨by simp, List.mem_cons_self, hstatus⟩
  · rename_i d' _ hu
    have : d' ≠ s := by
      have := (Option.filter_eq_some_iff.mp hu).2
      simp only [Bool.and_eq_true, bne_iff_ne] at this
      exact this.1
    exact ⟨by simpa using this.symm, List.mem_cons_self, hstatus⟩
  · exact ⟨hrest, List.mem_cons_self, hstatus⟩

theorem default_offered (s d : Nat) (ctx : SliceContext) (n f : Nat → Bool)
    (hrest : ctx.allowed.filter (· != s) = []) (hd : d ≠ s) (hu : n d = false ∨ f d = false) :
    (amfRevoke s ctx (some d) n f).1.allowed = [d] := by
  have : (n d && f d) = false := by rcases hu with h | h <;> simp [h]
  simp [amfRevoke, hrest, Option.filter, hd, this]

theorem deregistered_without_default (s : Nat) (ctx : SliceContext) (d : Option Nat)
    (n f : Nat → Bool) (hrest : ctx.allowed.filter (· != s) = [])
    (hd : d = none ∨ ∃ x, d = some x ∧ n x = true ∧ f x = true) :
    (amfRevoke s ctx d n f).2 = .deregistration (s :: ctx.rejected) := by
  rcases hd with rfl | ⟨x, rfl, hn, hf⟩ <;> simp [amfRevoke, Option.filter, *]

/-- The revocation on every access: where NSSAA had been run successfully on the S-NSSAI, the
AMF removes its status and the slice and sends what `amfRevoke` yields (a UE Configuration
Update, or a deregistration). Other accesses are left as they are. -/
def revokeOnAllAccesses (s : Nat) (accesses : List SliceContext) (default : Option Nat)
    (needsNssaa failedBefore : Nat → Bool) : List (SliceContext × Option RevocationAction) :=
  accesses.map fun ctx =>
    if ctx.status.lookup s == some .succeeded then
      let r := amfRevoke s ctx default needsNssaa failedBefore
      (r.1, some r.2)
    else (ctx, none)

/-- With no S-NSSAI left on an access, the AMF may give (`amfOffers`) a new Allowed NSSAI with
the Default NSSAI, if that needs no NSSAA or did not fail one on this access. -/
@[req "REQ-33501-16.5-003"]
def newAllowedNssaiWithDefault (amfOffers : Bool) (restAllowed : List Nat) (default : Option Nat)
    (needsNssaa failedBefore : Nat → Bool) : Option (List Nat) :=
  if amfOffers && restAllowed.isEmpty then
    (default.filter fun d => !needsNssaa d || !failedBefore d).map fun d => [d]
  else none

/-- With no S-NSSAI left on an access and no Default NSSAI to give, or a failed NSSAA for it,
the AMF deregisters the UE: the De-Registration Request lists the rejected S-NSSAIs, each with
its cause, the revoked one with the cause "failed or revoked NSSAA". -/
@[req "REQ-33501-16.5-004"]
def deregistrationAfterRevocation (revoked : Nat) (restAllowed : List Nat) (default : Option Nat)
    (failedBefore : Nat → Bool) (earlier : List (Nat × TS24501.MM.Reg.Reject.NssaiCause)) :
    Option (List (Nat × TS24501.MM.Reg.Reject.NssaiCause)) :=
  if restAllowed.isEmpty && default.all failedBefore then
    some ((revoked, .nssaaFailedOrRevoked) :: earlier)
  else none

#guard deregistrationAfterRevocation 1 [] none (fun _ => false) [] =
  some [(1, .nssaaFailedOrRevoked)]
#guard newAllowedNssaiWithDefault true [] (some 2) (fun _ => true) (fun _ => false) = some [2]
#guard newAllowedNssaiWithDefault false [] (some 2) (fun _ => true) (fun _ => false) = none

/-- The event filter of a slice status subscription: an S-NSSAI inside the operator domain,
an AF service identifier for an AF outside it. -/
inductive SliceEventFilter where
  | snssai (n : Nat)
  | afService (id : String)
  deriving DecidableEq, Repr

/-- NEF to NSACF: the filter of an external AF is mapped to the S-NSSAI. -/
def nefToNsacf (mapping : List (Nat × String)) (external : Bool) :
    SliceEventFilter → Option SliceEventFilter
  | .afService id =>
    if external then (mapping.find? (·.2 == id)).map (fun e => .snssai e.1) else none
  | .snssai n => if external then none else some (.snssai n)

/-- A discovery query to the NRF for the NSACF of an S-NSSAI. -/
structure NsacfQuery where
  snssai : Nat
  deriving DecidableEq, Repr

/-- For an authorised AF outside the operator domain, the NEF may query the NRF (`nefQueries`)
for the NSACF of the S-NSSAI, which it first maps from the AF-Service-Identifier. -/
def nefNsacfQuery (authorised nefQueries : Bool) (mapping : List (Nat × String)) (id : String) :
    Option NsacfQuery :=
  if authorised && nefQueries then (mapping.find? (·.2 == id)).map fun e => ⟨e.1⟩ else none

#guard nefNsacfQuery true true [(7, "svc")] "svc" = some ⟨7⟩
#guard nefNsacfQuery false true [(7, "svc")] "svc" = none

/-- NEF to AF: in notifications the S-NSSAI of an external AF is mapped back. -/
def nefToAf (mapping : List (Nat × String)) (external : Bool) (snssai : Nat) :
    Option SliceEventFilter :=
  if external then (mapping.find? (·.1 == snssai)).map (fun e => .afService e.2)
  else some (.snssai snssai)

theorem external_af_filter_mapped (m : List (Nat × String)) (f g : SliceEventFilter)
    (h : nefToNsacf m true f = some g) :
    ∃ id n, f = .afService id ∧ g = .snssai n ∧ (n, id) ∈ m := by
  cases f with
  | snssai n => simp [nefToNsacf] at h
  | afService id =>
    simp only [nefToNsacf, ite_true, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    have hid : e.2 = id := by simpa using List.find?_some he
    exact ⟨id, e.1, rfl, rfl, hid ▸ List.mem_of_find?_eq_some he⟩

/-- An AF outside the operator domain gives an AF-Service-Identifier as Event Filter, and the NSACF
gets the S-NSSAI mapped from it. -/
@[req "REQ-33501-16.6.3-001" "REQ-33501-16.6.3-003"]
theorem outside_af_event_filter_is_service_id_then_mapped_snssai (mapping : List (Nat × String))
    (fromAf toNsacf : SliceEventFilter)
    (forwarded : nefToNsacf mapping (external := true) fromAf = some toNsacf) :
    ∃ afServiceId snssai, fromAf = .afService afServiceId ∧ toNsacf = .snssai snssai ∧
      (snssai, afServiceId) ∈ mapping :=
  external_af_filter_mapped mapping fromAf toNsacf forwarded

theorem external_af_notification_mapped (m : List (Nat × String)) (n : Nat) (g : SliceEventFilter)
    (h : nefToAf m true n = some g) : ∃ id, g = .afService id ∧ (n, id) ∈ m := by
  simp only [nefToAf, ite_true, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hn : e.1 = n := by simpa using List.find?_some he
  exact ⟨e.2, rfl, hn ▸ List.mem_of_find?_eq_some he⟩

/-- The notification to an AF outside the operator domain carries the AF-Service-Identifier mapped
from the S-NSSAI. -/
@[req "REQ-33501-16.6.3-004"]
theorem outside_af_notification_carries_mapped_service_id (mapping : List (Nat × String))
    (snssai : Nat) (toAf : SliceEventFilter)
    (notified : nefToAf mapping (external := true) snssai = some toAf) :
    ∃ afServiceId, toAf = .afService afServiceId ∧ (snssai, afServiceId) ∈ mapping :=
  external_af_notification_mapped mapping snssai toAf notified

/-! ## Media related information in forwarded mode (clause 18) -/

/-- Whether the certificate identifier matches the host, a wildcard standing for the whole
left-most label (RFC 9525). -/
def hostMatches (certId host : String) : Bool :=
  match certId.toLower.splitOn ".", host.toLower.splitOn "." with
  | "*" :: rest, _ :: hostRest => rest == hostRest && !rest.isEmpty
  | a, b => a == b

/-- The UPF accepts the AS proxy after a TLS 1.3 handshake of the profile whose certificate
identifies the host of the connect address. -/
@[req "REQ-33501-18.2.2-003"]
def upfAcceptsProxy (tls13Profile : Bool) (urlHost : String) (certIds : List String) : Bool :=
  tls13Profile && certIds.any (hostMatches · urlHost)

#guard upfAcceptsProxy true "as.example.com" ["AS.example.com"]
#guard upfAcceptsProxy true "as.example.com" ["*.example.com"]
#guard !upfAcceptsProxy true "as.example.com" ["*.com.example", "example.com"]

/-- A forwarded packet: the end to end payload and the appended fields. -/
structure ForwardedPacket where
  payload : List UInt8
  mediaInfoLength : Nat
  counter : Option (BitVec 64)
  protectedInfo : List UInt8
  deriving DecidableEq, Repr

/-- The AS encrypts the media related information and appends it; without any, the length
is 0 and no other field is present. -/
def asTransform (encrypt : BitVec 64 → List UInt8 → List UInt8) (counter : BitVec 64)
    (payload : List UInt8) : Option (List UInt8) → ForwardedPacket
  | some i => ⟨payload, (encrypt counter i).length, some counter, encrypt counter i⟩
  | none => ⟨payload, 0, none, []⟩

/-- The UPF decrypts and consumes the information and forwards the end to end packet. -/
def upfProcess (decrypt : BitVec 64 → List UInt8 → Option (List UInt8)) (p : ForwardedPacket) :
    List UInt8 × Option (List UInt8) :=
  (p.payload, p.counter.bind (decrypt · p.protectedInfo))

@[req "REQ-33501-18.2.3-001"]
theorem upf_recovers_and_strips (enc : BitVec 64 → List UInt8 → List UInt8)
    (dec : BitVec 64 → List UInt8 → Option (List UInt8))
    (h : ∀ c i, dec c (enc c i) = some i) (c : BitVec 64) (payload i : List UInt8) :
    upfProcess dec (asTransform enc c payload (some i)) = (payload, some i) := by
  simp [asTransform, upfProcess, h]

theorem no_info_no_fields (enc : BitVec 64 → List UInt8 → List UInt8) (c : BitVec 64)
    (payload : List UInt8) : asTransform enc c payload none = ⟨payload, 0, none, []⟩ := rfl

/-- Without media related information the length field is zero, and neither the Nonce Counter field
nor the protected field is inserted. -/
@[req "REQ-33501-18.2.3-002"]
theorem no_media_information_zero_length_and_no_other_field
    (enc : BitVec 64 → List UInt8 → List UInt8) (c : BitVec 64) (payload : List UInt8) :
    let packet := asTransform enc c payload none
    packet.mediaInfoLength = 0 ∧ packet.counter = none ∧ packet.protectedInfo = [] :=
  ⟨rfl, rfl, rfl⟩

/-- The input of the TLS exporter: VCID followed by the 40 most significant bits of the
counter. -/
def mriKeyContext (vcid : List UInt8) (counter : BitVec 64) : List UInt8 :=
  vcid ++ Crypto.Kdf.natBE 5 (counter.toNat / 2 ^ 24)

/-- The AES-128 key: `exporter label context length` is the TLS 1.3 exporter of the QUIC
connection. -/
@[req "REQ-33501-18.2.5-001" "REQ-33501-18.2.5-002"]
def mriKey (exporter : String → List UInt8 → Nat → List UInt8) (vcid : List UInt8)
    (counter : BitVec 64) : List UInt8 :=
  exporter "EXPORTER_3GPP_MRI_AESCCM_8" (mriKeyContext vcid counter) 16

/-- A key covers the counters that share their 40 most significant bits, so a new one is
exported every 2^24 invocations. -/
theorem mriKey_same_epoch (e : String → List UInt8 → Nat → List UInt8) (vcid : List UInt8)
    (c c' : BitVec 64) (h : c.toNat / 2 ^ 24 = c'.toNat / 2 ^ 24) :
    mriKey e vcid c = mriKey e vcid c' := by
  simp [mriKey, mriKeyContext, h]

#guard mriKeyContext [1] (BitVec.ofNat 64 (2 ^ 24 - 1)) = mriKeyContext [1] 0#64
#guard mriKeyContext [1] (BitVec.ofNat 64 (2 ^ 24)) ≠ mriKeyContext [1] 0#64

/-- The 96-bit nonce: the low 32 bits of the VCID followed by the counter. -/
@[req "REQ-33501-18.2.6-001"]
def forwardedNonce {n : Nat} (vcid : BitVec n) (counter : BitVec 64) : BitVec 96 :=
  (vcid.setWidth 32 : BitVec 32) ++ counter

theorem forwardedNonce_injective {n : Nat} (v v' : BitVec n) (c c' : BitVec 64)
    (h : forwardedNonce v c = forwardedNonce v' c') :
    v.setWidth 32 = v'.setWidth 32 ∧ c = c' := by
  unfold forwardedNonce at h
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have := congrArg (fun x : BitVec 96 => x.getLsbD (64 + i)) h
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append] at this
    have h64 : ¬ 64 + i < 64 := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp only [h64, ite_false, hsub] at this
    rwa [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi] at this
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have := congrArg (fun x : BitVec 96 => x.getLsbD i) h
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append] at this
    simp only [hi, ite_true] at this
    rwa [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi] at this

/-- Each counter is accepted once; a repeated one discards the packet. -/
@[req "REQ-33501-18.2.6-002"]
def acceptCounter (seen : List (BitVec 64)) (c : BitVec 64) : Option (List (BitVec 64)) :=
  if seen.contains c then none else some (c :: seen)

/-- What the receiver does with the end to end packet of a transformed packet. -/
inductive E2ePacketFate where
  | forwarded (seenCounters : List (BitVec 64))
  | discarded
  deriving DecidableEq, Repr

def receiveE2ePacket (seenCounters : List (BitVec 64)) (counter : BitVec 64) : E2ePacketFate :=
  match acceptCounter seenCounters counter with
  | some seen => .forwarded seen
  | none => .discarded

/-- An end to end packet whose counter was already used is discarded. -/
@[req "REQ-33501-18.2.6-003"]
theorem reused_counter_discards_e2e_packet (seenCounters : List (BitVec 64))
    (counter : BitVec 64) (reused : counter ∈ seenCounters) :
    receiveE2ePacket seenCounters counter = .discarded := by
  simp [receiveE2ePacket, acceptCounter, reused]

theorem counter_once (seen seen' : List (BitVec 64)) (c : BitVec 64)
    (h : acceptCounter seen c = some seen') : acceptCounter seen' c = none := by
  unfold acceptCounter at h ⊢
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp

/-- A VCID is never reused on a QUIC connection. -/
@[req "REQ-33501-18.2.7-001"]
def registerVcid (used : List (BitVec 32)) (v : BitVec 32) : Option (List (BitVec 32)) :=
  if used.contains v then none else some (v :: used)

/-- The AMF has the role of EAP authenticator, and its way to the AAA-S starts at the
NSSAAF. -/
@[req "REQ-33501-16.3-003"]
theorem amf_eap_authenticator_via_nssaaf (aaaProxy : Bool) :
    (nssaaRoles aaaProxy).eapAuthenticator = NssaaNode.amf ∧
      (nssaaRoles aaaProxy).towardsServer.head? = some NssaaNode.nssaaf ∧
      NssaaNode.aaaServer ∈ (nssaaRoles aaaProxy).towardsServer := by
  cases aaaProxy <;> simp [nssaaRoles]

/-- On an access where NSSAA had been run successfully on the S-NSSAI, the AMF removes the
status kept for it and the S-NSSAI from the Allowed NSSAI and, while S-NSSAIs are left, sends a
UE Configuration Update with the new Allowed NSSAI. -/
@[req "REQ-33501-16.5-002"]
theorem revocation_removes_status_and_updates_ue (s : Nat) (accesses : List SliceContext)
    (default : Option Nat) (needsNssaa failedBefore : Nat → Bool) (ctx : SliceContext)
    (hc : ctx ∈ accesses) (hs : ctx.status.lookup s = some .succeeded) :
    ∃ after action,
      (after, some action) ∈
          revokeOnAllAccesses s accesses default needsNssaa failedBefore ∧
        (∀ kept ∈ after.status, kept.1 ≠ s) ∧ s ∉ after.allowed ∧
        (after.allowed ≠ [] →
          action = .configurationUpdate after.allowed after.rejected) := by
  refine ⟨(amfRevoke s ctx default needsNssaa failedBefore).1,
    (amfRevoke s ctx default needsNssaa failedBefore).2, ?_,
    (revoked_removed s ctx default needsNssaa failedBefore).2.2,
    (revoked_removed s ctx default needsNssaa failedBefore).1, ?_⟩
  · exact List.mem_map.mpr ⟨ctx, hc, by simp [hs]⟩
  · unfold amfRevoke
    simp only
    split <;> simp

/-- The NEF queries the NRF for an NSACF only for an authorised AF, and the S-NSSAI of the query
is the one mapped to the AF-Service-Identifier. -/
@[req "REQ-33501-16.6.3-002"]
theorem nef_nrf_query_for_nsacf_of_mapped_snssai (authorised nefQueries : Bool)
    (mapping : List (Nat × String)) (afServiceIdentifier : String) (nrfQuery : NsacfQuery)
    (h : nefNsacfQuery authorised nefQueries mapping afServiceIdentifier = some nrfQuery) :
    authorised = true ∧ (nrfQuery.snssai, afServiceIdentifier) ∈ mapping := by
  unfold nefNsacfQuery at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨entry, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hf
    have hp : entry.2 = afServiceIdentifier := by simpa using List.find?_some hf
    exact ⟨hc.1, hp ▸ hm⟩
  · simp at h

/-- An accepted STM management connection is TLS with mutual authentication, and TLS gives
integrity, replay and confidentiality protection. -/
@[req "REQ-33501-17.2-001"]
theorem stm_management_tls_protections (known : String → Bool) (c : ManagementConnection)
    (h : stmAccepts known c = true) :
    c.mechanism = some .tls ∧ c.mutualAuth = true ∧ Mechanism.tls.gives.integrity = true ∧
      Mechanism.tls.gives.antiReplay = true ∧ Mechanism.tls.gives.confidentiality = true := by
  simp [stmAccepts, securedWith] at h
  exact ⟨h.1.1, h.1.2, rfl, rfl, rfl⟩

/-- Over UDP an accepted stream is DTLS with mutual authentication, and DTLS gives integrity,
replay and confidentiality protection. -/
@[req "REQ-33501-17.3-001"]
theorem stm_udp_stream_uses_dtls (known : String → Bool) (c : ManagementConnection)
    (h : stmStreamAccepts .udp known c = true) :
    c.mechanism = some .dtls ∧ c.mutualAuth = true ∧ Mechanism.dtls.gives.integrity = true ∧
      Mechanism.dtls.gives.antiReplay = true ∧
      Mechanism.dtls.gives.confidentiality = true := by
  simp [stmStreamAccepts, stmStreamMechanism, securedWith] at h
  exact ⟨h.1.1, h.1.2, rfl, rfl, rfl⟩

/-- Over TCP an accepted stream is TLS with mutual authentication, and TLS gives integrity,
replay and confidentiality protection. -/
@[req "REQ-33501-17.3-002"]
theorem stm_tcp_stream_uses_tls (known : String → Bool) (c : ManagementConnection)
    (h : stmStreamAccepts .tcp known c = true) :
    c.mechanism = some .tls ∧ c.mutualAuth = true ∧ Mechanism.tls.gives.integrity = true ∧
      Mechanism.tls.gives.antiReplay = true ∧ Mechanism.tls.gives.confidentiality = true := by
  simp [stmStreamAccepts, stmStreamMechanism, securedWith] at h
  exact ⟨h.1.1, h.1.2, rfl, rfl, rfl⟩

/-- The exporter context, and so the exported key, stays the same for the invocations of one
period of 2^24 and changes from one period to another. -/
@[req "REQ-33501-18.2.5-003"]
theorem mri_new_key_every_2_pow_24 (vcid : List UInt8) (counter other : BitVec 64) :
    mriKeyContext vcid counter = mriKeyContext vcid other ↔
      counter.toNat / 2 ^ 24 = other.toNat / 2 ^ 24 := by
  constructor
  · intro h
    have digits := List.append_cancel_left (as := vcid) h
    simp only [Crypto.Kdf.natBE, List.range_succ, List.range_zero,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq,
      and_true] at digits
    obtain ⟨d0, d1, d2, d3, d4⟩ := digits
    replace d0 := congrArg UInt8.toNat d0
    replace d1 := congrArg UInt8.toNat d1
    replace d2 := congrArg UInt8.toNat d2
    replace d3 := congrArg UInt8.toNat d3
    replace d4 := congrArg UInt8.toNat d4
    simp only [UInt8.toNat_ofNat'] at d0 d1 d2 d3 d4
    have := counter.isLt
    have := other.isLt
    omega
  · intro h
    unfold mriKeyContext
    rw [h]

end FiveGLean.TS33501
