/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeReauth

/-!
# TS 24.229 clauses 5.1.1.6 and 5.1.1.7: deregistration

Deregistration initiated by the UE (a REGISTER with an expiration of zero) and by the network
(a reg event NOTIFY with terminated states).
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- What the UE removes with a deregistration. -/
inductive DeregScope where
  /-- The binding of a contact address. -/
  | contact
  /-- One registration flow of a contact address (multiple registrations). -/
  | flow (regId : Nat)
  /-- Every contact address bound to the identity. -/
  | all
  deriving DecidableEq, Repr

/-- A dialog of the UE. -/
structure UeDialog where
  id : Nat
  impu : String
  contact : String
  /-- The dialog of the reg event subscription. -/
  regSubscription : Bool
  deriving DecidableEq, Repr

/-- The dialogs released before deregistering `impus` (the identity and its implicitly
registered ones) on `contact`. The reg event dialog stays when it is the only remaining one. -/
@[req "REQ-24229-5.1.1.6.1-003" "REQ-24229-5.1.1.6.1-004"]
def dialogsToRelease (ds : List UeDialog) (impus : List String) (contact : String)
    (onlyRegDialog : Bool) : List Nat :=
  (ds.filter fun d => d.contact == contact && impus.contains d.impu &&
    !(d.regSubscription && onlyRegDialog)).map (·.id)

/-- The Contact header fields of a deregistration. With GRUU, multiple registrations, an IMEI
or a MEID the instance ID is present; a flow is identified by "reg-id", otherwise "reg-id" is
absent. -/
@[req "REQ-24229-5.1.1.6.1-009" "REQ-24229-F.2.1.2.6-003" "REQ-24229-K.2.1.2.6.1-003"]
def deregContact (c : UeConfig) (s : DeregScope) : Header :=
  match s with
  | .all => hdr "Contact" "*"
  | .contact =>
    { name := "Contact", value := contactUri c,
      params := if needsInstance c then
        [pv "+sip.instance" ((instanceId c.imei c.meid false).getD "")] else [] }
  | .flow r =>
    { name := "Contact", value := contactUri c,
      params := [pv "+sip.instance" ((instanceId c.imei c.meid false).getD ""),
        pv "reg-id" (toString r)] }

/-- The deregistration REGISTER request: expiration zero, identity in From and To. -/
@[req "REQ-24229-5.1.1.6.1-005" "REQ-24229-5.1.1.6.1-010" "REQ-24229-5.1.1.6.1-011"
  "REQ-24229-5.1.1.6.1-014"]
def buildDeregister (c : UeConfig) (ids : Identities) (impu : String) (s : DeregScope)
    (protectedSession : Bool) : Msg :=
  { start := .request "REGISTER" ("sip:" ++ ids.homeDomain)
    headers :=
      [hdr "From" (aorUri c impu), hdr "To" (aorUri c impu), deregContact c s, viaHeader c,
        hdr "Expires" "0"] ++
      (match c.accessInfo with
        | some a => if protectedSession then [hdr "P-Access-Network-Info" a] else []
        | none => []) ++
      securityClientMedia c ++ ginHeaders c }

/-- A deregistration of several contacts or flows is a single REGISTER with a list of Contact
header fields. -/
@[req "REQ-24229-5.1.1.6.1-012" "REQ-24229-5.1.1.6.1-013"]
def buildDeregisterMany (c : UeConfig) (ids : Identities) (impu : String)
    (scopes : List DeregScope) (protectedSession : Bool) : Msg :=
  let m := buildDeregister c ids impu .contact protectedSession
  (m.remove "Contact").add (scopes.map (deregContact c))

/-- The identities used and the protection of the request. -/
@[req "REQ-24229-5.1.1.6.1-001"]
def deregisterRoute (contactSession : Option Nat) : RegisterRoute := registerRoute contactSession

/-- The "*" Contact of a full deregistration has no "+sip.instance" or "reg-id". -/
@[req "REQ-24229-5.1.1.6.1-015"]
theorem deregister_all_no_params (c : UeConfig) : (deregContact c .all).params = [] := rfl

def deregisterChallenge (s : SecurityScheme) : Option ChallengeClause := challengeClause s

/-- What the UE holds about its registrations. -/
structure RegStore where
  bindings : List Binding
  /-- Security associations and TLS sessions towards the IM CN subsystem. -/
  sessions : List Nat
  mediaSecurity : List (Nat × String) := []
  regSubscribed : Bool := true
  deriving DecidableEq, Repr

/-- The 200 (OK) to a deregistration: remove the binding; when nothing remains for the
contact, drop its media security and sessions; when nothing at all remains, the reg event
subscription is cancelled. -/
@[req "REQ-24229-5.1.1.6.1-018" "REQ-24229-5.1.1.6.1-020" "REQ-24229-5.1.1.6.1-021"]
def onDeregisterOk (st : RegStore) (impu contact : String) : RegStore :=
  let kept := st.bindings.filter fun b => !(b.impu == impu && b.contact == contact)
  let dead := (st.bindings.filter (·.contact == contact)).map (·.session)
  let dead := if kept.any (·.contact == contact) then [] else dead
  let sessions := st.sessions.filter (!dead.contains ·)
  { bindings := kept, sessions := sessions,
    mediaSecurity := st.mediaSecurity.filter (!dead.contains ·.1),
    regSubscribed := st.regSubscribed && !(kept.isEmpty && sessions.isEmpty) }

/-- The media security announcement of the 200 (OK) is stored. -/
@[req "REQ-24229-5.1.1.6.1-019"]
def mediaSecurityOfDeregisterOk (resp : Msg) : List String := storedMediaSecurity resp

/-! ## Security mechanism specific header fields (clauses 5.1.1.6.2 to 5.1.1.6.6) -/

/-- IMS AKA: Authorization from the last challenge, Security-Client and Security-Verify, and the
protected server port in Contact and Via. -/
@[req "REQ-24229-5.1.1.6.2-002" "REQ-24229-5.1.1.6.2-003" "REQ-24229-5.1.1.6.2-004"]
def akaDeregisterSecurity (ids : Identities) (m : ChallengeMemory) : List Header :=
  [akaAuthorization ids m] ++ securityClientSignalling .imsAka ++ securityVerify m

@[req "REQ-24229-5.1.1.6.2-007" "REQ-24229-5.1.1.6.2-008"]
def akaDeregisterPorts (protectedServer : Nat) : Ports := ⟨protectedServer, protectedServer⟩

/-- The Authorization header field repeats the last nonce and response. -/
@[req "REQ-24229-5.1.1.6.2-005" "REQ-24229-5.1.1.6.2-006"]
theorem akaDeregister_nonce (ids : Identities) (m : ChallengeMemory) :
    (akaAuthorization ids m).paramValue? "nonce" = some m.nonce ∧
      (akaAuthorization ids m).paramValue? "response" = some m.response := ⟨rfl, rfl⟩

/-- SIP digest: empty nonce and response. -/
@[req "REQ-24229-5.1.1.6.3-002" "REQ-24229-5.1.1.6.3-003" "REQ-24229-5.1.1.6.3-004"]
def digestDeregisterAuth (ids : Identities) : Header := emptyAuthorization ids

@[req "REQ-24229-5.1.1.6.3-007"]
def digestDeregisterPorts (unprotected : Nat) : Ports := ⟨unprotected, unprotected⟩

@[req "REQ-24229-5.1.1.6.3-005" "REQ-24229-5.1.1.6.3-006"]
theorem digestDeregister_empty (ids : Identities) :
    (digestDeregisterAuth ids).paramValue? "nonce" = some "" ∧
      (digestDeregisterAuth ids).paramValue? "response" = some "" := ⟨rfl, rfl⟩

@[req "REQ-24229-5.1.1.6.4-001" "REQ-24229-5.1.1.6.4-002" "REQ-24229-5.1.1.6.4-003"
  "REQ-24229-5.1.1.6.4-004"]
def tlsDeregisterSecurity (ids : Identities) (m : ChallengeMemory) : List Header :=
  [digestDeregisterAuth ids] ++ securityClientSignalling .sipDigestTls ++ securityVerify m

@[req "REQ-24229-5.1.1.6.5-001" "REQ-24229-5.1.1.6.5-002" "REQ-24229-5.1.1.6.6-002"]
def bundledDeregisterSecurity (s : SecurityScheme) (ids : Identities) : List Header :=
  bundledReregisterAuthorization s ids

/-- GPRS-IMS-Bundled: no signalling plane security; the temporary identity is deregistered. -/
@[req "REQ-24229-5.1.1.6.6-004" "REQ-24229-5.1.1.6.6-005"]
def gprsDeregister (c : UeConfig) (ids : Identities) (temporary : String)
    (s : DeregScope) : Msg :=
  buildDeregister { c with scheme := .gprsBundled } ids temporary s false

/-! ## Network-initiated deregistration (clause 5.1.1.7) -/

/-- A registration element of a reg event NOTIFY with the contacts that belong to this UE. -/
structure RegElement where
  aor : String
  active : Bool
  /-- State and event of each contact element of this UE. -/
  contacts : List (Bool × String × String)
  deriving DecidableEq, Repr

/-- The events that remove a binding. -/
def removalEvents : List String := ["unregistered", "rejected", "deactivated"]

/-- The contacts of this UE that the element removes. -/
def removedContacts (e : RegElement) : List String :=
  (e.contacts.filter fun c => !c.1 && removalEvents.contains c.2.1).map (·.2.2)

/-- The identities whose whole registration is removed: a terminated element whose contacts are
all terminated by a removal event. -/
@[req "REQ-24229-5.1.1.7-001"]
def removesIdentity (e : RegElement) : Bool :=
  !e.active && e.contacts.all fun c => !c.1 && removalEvents.contains c.2.1

/-- Bindings left after processing a NOTIFY. -/
@[req "REQ-24229-5.1.1.7-002"]
def afterNotify (bs : List Binding) (es : List RegElement) : List Binding :=
  bs.filter fun b => es.all fun e =>
    e.aor != b.impu || (!removesIdentity e && !(e.active && (removedContacts e).contains b.contact))

/-- The identity is deregistered when no binding of it remains. -/
@[req "REQ-24229-5.1.1.7-003"]
def deregisteredAfter (bs : List Binding) (impu : String) : Bool := bs.all (·.impu != impu)

/-- "deactivated" starts a new initial registration, "rejected" releases the dialogs. -/
@[req "REQ-24229-5.1.1.7-004" "REQ-24229-5.1.1.7-005"]
def notifyActions (e : RegElement) (ds : List UeDialog) : Bool × List Nat :=
  (e.contacts.any (·.2.1 == "deactivated"),
   if e.contacts.any (·.2.1 == "rejected") then
     (ds.filter (·.impu == e.aor)).map (·.id)
   else [])

/-- The UE deletes all security associations or TLS sessions when everything it registered is
terminated. -/
@[req "REQ-24229-5.1.1.7-006"]
def deletesAllSessions (es : List RegElement) (subscriptionTerminated : Bool) : Bool :=
  (es.all (fun e => !e.active) && subscriptionTerminated) ||
    es.all (fun e => !e.active || e.contacts.all (!·.1))

/-- With a single P-CSCF, the sessions go once every identity is deregistered and the NOTIFY
transaction has ended. -/
@[req "REQ-24229-5.1.1.7-007"]
def mayDeleteSinglePcscf (allDeregistered notifyDone : Bool) : Bool :=
  allDeregistered && notifyDone

/-- A deregistration never leaves a binding of the removed contact and identity. -/
theorem onDeregisterOk_removes (st : RegStore) (impu contact : String) :
    ∀ b ∈ (onDeregisterOk st impu contact).bindings,
      ¬ (b.impu = impu ∧ b.contact = contact) := by
  intro b hb
  simp only [onDeregisterOk, List.mem_filter] at hb
  rintro ⟨h1, h2⟩
  simp [h1, h2] at hb

/-- The deregistration request asks for an expiration of zero. -/
theorem buildDeregister_expires (c : UeConfig) (ids : Identities) (impu : String)
    (s : DeregScope) (p : Bool) :
    (buildDeregister c ids impu s p).hasValue "Expires" "0" = true := by
  simp only [Msg.hasValue, Msg.values, Msg.all, List.contains_iff_mem, List.mem_map,
    List.mem_filter]
  exact ⟨hdr "Expires" "0", ⟨by simp [buildDeregister, hdr], rfl⟩, rfl⟩

/-- From and To of a deregistration name the same identity. -/
theorem deregister_from_to (c : UeConfig) (ids : Identities) (impu : String) (s : DeregScope)
    (p : Bool) :
    ((buildDeregister c ids impu s p).header? "From").map (·.value) =
      ((buildDeregister c ids impu s p).header? "To").map (·.value) := rfl

/-- An untouched identity keeps its bindings. -/
theorem afterNotify_other (bs : List Binding) (es : List RegElement) (b : Binding)
    (h : b ∈ bs) (ho : ∀ e ∈ es, e.aor ≠ b.impu) : b ∈ afterNotify bs es := by
  simp only [afterNotify, List.mem_filter, List.all_eq_true]
  exact ⟨h, fun e he => by simp [ho e he]⟩

#guard (onDeregisterOk ⟨[⟨"a", "c", 1⟩], [1], [], true⟩ "a" "c") = ⟨[], [], [], false⟩
#guard dialogsToRelease [⟨1, "a", "c", false⟩, ⟨2, "a", "c", true⟩] ["a"] "c" true = [1]

/-! ## Header fields of the deregistration -/

@[req "REQ-24229-5.1.1.6.1-022" "REQ-24229-5.1.1.6.1-023" "REQ-24229-5.1.1.6.1-024"]
theorem deregister_via_expires (c : UeConfig) (ids : Identities) (impu : String)
    (s : DeregScope) (p : Bool) :
    viaHeader c ∈ (buildDeregister c ids impu s p).headers ∧
      hdr "Expires" "0" ∈ (buildDeregister c ids impu s p).headers ∧
      (buildDeregister c ids impu s p).start =
        .request "REGISTER" ("sip:" ++ ids.homeDomain) := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [buildDeregister]

/-- The media plane mechanisms are still announced. -/
@[req "REQ-24229-5.1.1.6.1-025"]
theorem deregister_media_security (c : UeConfig) (ids : Identities) (impu : String)
    (s : DeregScope) (p : Bool) :
    ∀ h ∈ securityClientMedia c, h ∈ (buildDeregister c ids impu s p).headers := by
  intro h hh
  simp only [buildDeregister, List.mem_append]
  exact .inl (.inr hh)

@[req "REQ-24229-5.1.1.6.2-010"]
theorem deregister_aka_security (ids : Identities) (m : ChallengeMemory) :
    hdr "Security-Client" "ipsec-3gpp" ∈ akaDeregisterSecurity ids m ∧
      securityVerify m <:+ akaDeregisterSecurity ids m := by
  refine ⟨?_, List.suffix_append _ _⟩
  simp [akaDeregisterSecurity, securityClientSignalling, signallingMechanism]

/-- The To header field names the identity to deregister. -/
@[req "REQ-24229-5.1.1.6.1-007"]
theorem buildDeregister_to (c : UeConfig) (ids : Identities) (impu : String) (s : DeregScope)
    (p : Bool) : hdr "To" (aorUri c impu) ∈ (buildDeregister c ids impu s p).headers := by
  simp [buildDeregister]

/-- The From header field of the deregistration names the identity being deregistered, or the
main URI for an external attached network. -/
@[req "REQ-24229-5.1.1.6.1-006"]
theorem buildDeregister_from (c : UeConfig) (ids : Identities) (impu : String) (s : DeregScope)
    (p : Bool) : hdr "From" (aorUri c impu) ∈ (buildDeregister c ids impu s p).headers := by
  simp [buildDeregister]

/-- With GPRS-IMS-Bundled authentication the Contact and Via ports of a deregistration are the
unprotected port too. -/
@[req "REQ-24229-5.1.1.6.6-006"]
def bundledDeregisterPorts (unprotected : Nat) : Ports := digestDeregisterPorts unprotected

end FiveGLean.TS24229
