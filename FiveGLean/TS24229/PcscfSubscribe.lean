/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfRegister
import FiveGLean.TS24229.UeSubscribe

/-!
# TS 24.229 clauses 5.2.3 to 5.2.5: registration state at the P-CSCF

Subscription to the reg event package, the bindings updated from NOTIFY requests (multiple
public user identities), and user-initiated and network-initiated deregistration.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Subscription (clause 5.2.3) -/

/-- A subscription is made on the first initial registration of a private user identity. -/
@[req "REQ-24229-5.2.3-001"]
def mustSubscribe (alreadyKnown : List String) (privateId : String) : Bool :=
  !alreadyKnown.contains privateId

/-- What the SUBSCRIBE request is built from. -/
structure SubscribeContext where
  defaultIdentity : String
  pcscfUri : String
  /-- The URI inserted into Path during the registration. -/
  pathUri : String
  registrationExpires : Nat
  thigPath : Option String := none
  visited : Bool := false
  icid : String
  network : String
  serviceRoute : List String := []
  /-- Local policy: keep the saved service route as Route. -/
  useServiceRoute : Bool := false
  trafficLeg : Bool := false
  roaming : Bool := false
  iotlPolicy : Bool := false
  deriving DecidableEq, Repr

/-- The identity asserted by the P-CSCF: the THIG path value in a visited network, else the
Path URI. -/
def assertedIdentity (c : SubscribeContext) : String :=
  match c.thigPath with
  | some t => if c.visited then t else c.pathUri
  | none => c.pathUri

/-- The Request-URI, with "iotl" for a roaming UE when the P-CSCF is visited. -/
def subscribeUri (c : SubscribeContext) : String :=
  if c.trafficLeg && c.roaming && c.visited && c.iotlPolicy then
    c.defaultIdentity ++ ";iotl=visitedA-homeA"
  else c.defaultIdentity

/-- The reg event SUBSCRIBE request. -/
@[req "REQ-24229-5.2.3-002" "REQ-24229-5.2.3-003" "REQ-24229-5.2.3-004"
  "REQ-24229-5.2.3-005"]
def buildPcscfSubscribe (c : SubscribeContext) : Msg :=
  { start := .request "SUBSCRIBE" (subscribeUri c),
    headers :=
      [hdr "From" c.pcscfUri, hdr "To" c.defaultIdentity, hdr "Event" "reg",
       hdr "Expires" (toString (c.registrationExpires + 1)),
       hdr "P-Asserted-Identity" (assertedIdentity c),
       { name := "P-Charging-Vector", value := "",
         params := [pv "icid-value" c.icid, pv "orig-ioi" c.network] }] ++
      (if c.useServiceRoute then c.serviceRoute.map (hdr "Route") else []) }

/-- The requested expiry is longer than the registration. -/
@[req "REQ-24229-5.2.3-006" "REQ-24229-5.2.3-007" "REQ-24229-5.2.3-008"]
theorem subscribe_outlives_registration (c : SubscribeContext) :
    (buildPcscfSubscribe c).header? "Expires" =
        some (hdr "Expires" (toString (c.registrationExpires + 1))) ∧
      c.registrationExpires < c.registrationExpires + 1 :=
  ⟨rfl, Nat.lt_succ_self _⟩

/-- The charging vector names the sending network and carries no "term-ioi". -/
@[req "REQ-24229-5.2.3-009" "REQ-24229-5.2.3-010"]
theorem subscribe_no_term_ioi (c : SubscribeContext) :
    ((buildPcscfSubscribe c).header? "P-Charging-Vector").all
      (fun h => h.paramValue? "orig-ioi" == some c.network && !h.hasParam "term-ioi") = true := by
  simp [buildPcscfSubscribe, Msg.header?, hdr, pv, Header.paramValue?, Header.hasParam,
    Header.param?]

/-- Where the SUBSCRIBE request goes: an IBCF or the entry point from a visited network, an
I-CSCF in the home network. -/
@[req "REQ-24229-5.2.3-011" "REQ-24229-5.2.3-012"]
def subscribeNextHop (visited ibcfRequired : Bool) : NextHopKind :=
  nextHopKind visited ibcfRequired

/-- The dialog established by the first NOTIFY. -/
structure PcscfRegSubscription where
  established : Bool := false
  expiresAt : Nat := 0
  icid : Option String := none
  origIoi : Option String := none
  mpsForMessaging : Bool := false
  deriving DecidableEq, Repr

/-- A NOTIFY stores the dialog, its expiry (Subscription-State, else the 2xx Expires), the
charging data and the MPS for Messaging mark. -/
@[req "REQ-24229-5.2.3-013" "REQ-24229-5.2.3-014" "REQ-24229-5.2.3-015"
  "REQ-24229-5.2.3-016"]
def pcscfOnNotify (s : PcscfRegSubscription) (now : Nat) (stateExpires okExpires : Option Nat)
    (icid origIoi : Option String) (mps : Bool) : PcscfRegSubscription :=
  { established := true,
    expiresAt := now + (stateExpires.or okExpires).getD 0,
    icid := icid.or s.icid, origIoi := origIoi.or s.origIoi, mpsForMessaging := mps }

/-- The MPS for Messaging indication of the latest NOTIFY replaces the earlier mark. -/
@[req "REQ-24229-5.2.3-017" "REQ-24229-5.2.3-020" "REQ-24229-5.2.3-021"]
theorem pcscfOnNotify_mps (s : PcscfRegSubscription) (n : Nat) (a b : Option Nat) (i o : Option String)
    (m : Bool) : (pcscfOnNotify s n a b i o m).mpsForMessaging = m := rfl

/-- The charging vector of the response to a NOTIFY. -/
@[req "REQ-24229-5.2.3-018" "REQ-24229-5.2.3-019"]
def notifyResponseVector (origIoi : Option String) (network icid : String) : Header :=
  { name := "P-Charging-Vector", value := "",
    params := (origIoi.map (pv "orig-ioi")).toList ++
      [pv "term-ioi" network, pv "icid-value" icid] }

/-- When to refresh: 600 s before expiry for long subscriptions, else at half time. -/
@[req "REQ-24229-5.2.3-022"]
def pcscfRefreshAfter (initial : Nat) : Nat := refreshAfter initial

/-- A failed refresh other than 481 keeps the subscription until it expires; a 481 makes it
invalid and a new initial subscription is started. -/
@[req "REQ-24229-5.2.3-023" "REQ-24229-5.2.3-024"]
def onPcscfRefreshFailure (code : Nat) (s : PcscfRegSubscription) : PcscfRegSubscription × Bool :=
  if code = 481 then ({ s with established := false, expiresAt := 0 }, true) else (s, false)

/-! ## Bindings of public user identities (clause 5.2.4) -/

/-- A contact of a registration element. -/
structure NotifyContact where
  uri : String
  terminated : Bool
  event : String
  deriving DecidableEq, Repr

/-- A registration element of the reg event document. -/
structure NotifyRegistration where
  aor : String
  wildcard : Option String := none
  terminated : Bool
  contacts : List NotifyContact
  policy : Option String := none
  deriving DecidableEq, Repr

/-- The public user identity: the wildcarded sub element when present, else "aor". -/
@[req "REQ-24229-5.2.4-004"]
def NotifyRegistration.identity (r : NotifyRegistration) : String := r.wildcard.getD r.aor

/-- A registered public user identity at a contact address, maybe on a flow. -/
structure UserBinding where
  impu : String
  contact : String
  regId : Option Nat := none
  policy : Option String := none
  deriving DecidableEq, Repr

/-- The events that end a binding. -/
def endingEvents : List String :=
  ["deactivated", "expired", "probation", "unregistered", "rejected"]

/-- A contact that registers. -/
@[req "REQ-24229-5.2.4-005" "REQ-24229-5.2.4-006"]
def activates (c : NotifyContact) : Bool :=
  !c.terminated && (c.event == "registered" || c.event == "created")

/-- Binding one identity to one contact: it replaces the previous binding of the pair. -/
@[req "REQ-24229-5.2.4-007" "REQ-24229-5.2.4-008" "REQ-24229-5.2.4-009"]
def bindContact (bs : List UserBinding) (impu contact : String) (policy : Option String) :
    List UserBinding :=
  { impu := impu, contact := contact, policy := policy } ::
    bs.filter fun b => !(b.impu == impu && b.contact == contact)

/-- Apply one registration element for the contact `ue`. An active identity binds its
activated contacts and drops terminated ones; a terminated identity drops every binding. -/
@[req "REQ-24229-5.2.4-010" "REQ-24229-5.2.4-011"]
def applyRegistration (ue : String) (bs : List UserBinding) (r : NotifyRegistration) :
    List UserBinding :=
  if r.terminated then bs.filter (·.impu != r.identity)
  else
    r.contacts.foldl (fun acc c =>
      if c.uri != ue then acc
      else if activates c then bindContact acc r.identity c.uri r.policy
      else if c.terminated && endingEvents.contains c.event then
        acc.filter fun b => !(b.impu == r.identity && b.contact == c.uri)
      else acc) bs

/-- Apply a whole NOTIFY. -/
@[req "REQ-24229-5.2.4-001" "REQ-24229-5.2.4-002" "REQ-24229-5.2.4-003"
  "REQ-24229-5.2.5.2-001"]
def applyNotify (ue : String) (bs : List UserBinding) (rs : List NotifyRegistration) :
    List UserBinding :=
  rs.foldl (applyRegistration ue) bs

/-- A terminated identity has no binding left. -/
theorem applyRegistration_terminated (ue : String) (bs : List UserBinding)
    (r : NotifyRegistration) (h : r.terminated = true) :
    ∀ b ∈ applyRegistration ue bs r, b.impu ≠ r.identity := by
  intro b hb
  simp only [applyRegistration, h, ite_true, List.mem_filter] at hb
  exact bne_iff_ne.mp hb.2

/-- The P-Charging-Vector "orig-ioi" of a NOTIFY is stored and echoed. -/
@[req "REQ-24229-5.2.4-012" "REQ-24229-5.2.4-013" "REQ-24229-5.2.4-014"
  "REQ-24229-5.2.5.2-003"]
def storeNotifyCharging (s : PcscfRegSubscription) (origIoi : Option String) : PcscfRegSubscription :=
  { s with origIoi := origIoi.or s.origIoi }

@[req "REQ-24229-5.2.5.2-004" "REQ-24229-5.2.5.2-005"]
def dialogResponseVector (s : PcscfRegSubscription) (network : String) : Header :=
  notifyResponseVector s.origIoi network (s.icid.getD "")

/-- What becomes of the subscription when the P-CSCF learns the bindings are gone. -/
inductive SubscriptionEnd where
  /-- Keep it: something is still registered. -/
  | keep
  /-- Already closed by "terminated". -/
  | closed
  /-- Unsubscribe or let it expire. -/
  | release
  deriving DecidableEq, Repr

@[req "REQ-24229-5.2.4-015" "REQ-24229-5.2.4-016" "REQ-24229-5.2.4-017"]
def subscriptionAfter (bs : List UserBinding) (stateTerminated : Bool) : SubscriptionEnd :=
  if stateTerminated then .closed else if bs.isEmpty then .release else .keep

/-! ## Deregistration (clause 5.2.5) -/

/-- A Contact of the 200 (OK) to a REGISTER. -/
structure OkContact where
  uri : String
  expires : Nat
  regId : Option Nat := none
  deriving DecidableEq, Repr

/-- A contact deregistered via this P-CSCF has expiry zero; without "reg-id" every binding of
the identity (and the implicit ones) at the contact goes, with it only the flow's. -/
@[req "REQ-24229-5.2.5.1-001" "REQ-24229-5.2.5.1-002"]
def deregister (bs : List UserBinding) (implicitSet : List String) (c : OkContact) :
    List UserBinding :=
  if c.expires ≠ 0 then bs
  else bs.filter fun b =>
    !(implicitSet.contains b.impu && b.contact == c.uri &&
      (c.regId.isNone || b.regId == c.regId))

/-- The associations to delete once the deregistration transaction has ended: all of them
when nothing is registered, those of a flow when nothing is bound to it. -/
@[req "REQ-24229-5.2.5.1-003" "REQ-24229-5.2.5.1-004"]
def releasable (bs : List UserBinding) (flow : Option Nat) : Bool :=
  match flow with
  | none => bs.isEmpty
  | some f => bs.all (·.regId != some f)

/-- With nothing left, the P-CSCF shortens the associations towards the UE. -/
@[req "REQ-24229-5.2.5.2-002"]
def shortensAssociations (bs : List UserBinding) (allTerminated stateTerminated : Bool) : Bool :=
  (allTerminated && stateTerminated) || bs.isEmpty

/-- A nonzero expiry deregisters nothing. -/
theorem deregister_nonzero (bs : List UserBinding) (s : List String) (c : OkContact)
    (h : c.expires ≠ 0) : deregister bs s c = bs := by
  simp [deregister, h]

private def exampleContext : SubscribeContext :=
  { defaultIdentity := "sip:a@h"
    pcscfUri := "p"
    pathUri := "t"
    registrationExpires := 10
    icid := "i"
    network := "n" }

private def exampleElement (terminated : Bool) : NotifyRegistration :=
  { aor := "sip:a"
    terminated := terminated
    contacts := [{ uri := "c", terminated := false, event := "registered" }] }

private def exampleBinding : UserBinding := { impu := "sip:a", contact := "c" }

#guard subscribeUri exampleContext = "sip:a@h"
#guard applyNotify "c" [] [exampleElement false] = [exampleBinding]
#guard applyNotify "c" [exampleBinding] [exampleElement true] = []
#guard deregister [exampleBinding] ["sip:a"] { uri := "c", expires := 0 } = []

/-! ## What one contact of a NOTIFY does -/

/-- A "registered" or "created" contact of the UE in an active registration is bound. -/
@[req "REQ-24229-5.2.4-018"]
theorem applyRegistration_activates (ue aor : String) (bs : List UserBinding)
    (c : NotifyContact) (hu : c.uri = ue) (h : activates c = true) :
    applyRegistration ue bs { aor := aor, terminated := false, contacts := [c] } =
      bindContact bs aor ue none := by
  simp [applyRegistration, NotifyRegistration.identity, h, hu]

/-- A terminated contact of the UE with an ending event removes that binding, and only
that one. -/
@[req "REQ-24229-5.2.4-019" "REQ-24229-5.2.4-020" "REQ-24229-5.2.4-021"]
theorem applyRegistration_ends (ue aor : String) (bs : List UserBinding) (c : NotifyContact)
    (hu : c.uri = ue) (ht : c.terminated = true) (he : c.event ∈ endingEvents) :
    ∀ b, b ∈ applyRegistration ue bs { aor := aor, terminated := false, contacts := [c] } ↔
      b ∈ bs ∧ ¬(b.impu = aor ∧ b.contact = ue) := by
  intro b
  have ha : activates c = false := by simp [activates, ht]
  simp [applyRegistration, NotifyRegistration.identity, ha, ht, hu, he]
  exact fun _ => Decidable.imp_iff_not_or.symm

end FiveGLean.TS24229
