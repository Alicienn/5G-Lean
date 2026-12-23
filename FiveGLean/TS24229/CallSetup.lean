/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.EndToEnd

/-!
# TS 24.229: an initial request from one registered user to another

The checks an initial INVITE meets, in order: the originating P-CSCF (Service-Route and
asserted identity, clause 5.2.6), the originating S-CSCF (served user, clause 5.4.3.2) and the
terminating S-CSCF (served user and registered contacts, clause 5.4.3.3). The I-CSCF between
them and the application servers are not part of this model.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- What becomes of an initial request. -/
inductive CallResult where
  | rejected (code : Nat)
  /-- Forwarded to a contact of the called user along its Path. -/
  | delivered (asserted : List String) (route : List String) (contact : String)
  deriving DecidableEq, Repr

/-- The contacts bound to a public user identity. -/
def targetsOf (bindings : List ScscfBinding) (callee : String) : List Target :=
  (bindings.filter (·.impu == callee)).map fun b => { contact := b.contact, path := b.path }

/-- The terminating S-CSCF: barred identity 404, no registered contact 480. -/
def terminate (bindings : List ScscfBinding) (callee : String) (barred : String → Bool)
    (asserted : List String) : CallResult :=
  match terminatingServedUser none callee barred with
  | .inl code => .rejected code
  | .inr user =>
    match (targetsOf bindings user).head? with
    | none => .rejected 480
    | some t => .delivered asserted (routeToTarget false t) t.contact

/-- An initial request of an ordinary (not privileged) UE. `registered` and `serviceRoute` are
what the P-CSCF stored at registration, `own` its URI in the Route of the request. -/
def callSetup (registered : Registered) (serviceRoute : List String) (own : String)
    (route : List String) (preferred : List PreferredUri) (barred : String → Bool)
    (bindings : List ScscfBinding) (callee : String) (request : Msg) : CallResult :=
  match initialRoute false "" own serviceRoute route false with
  | .reject400 => .rejected 400
  | .reject403 => .rejected 403
  | .forward _ =>
    let parties := identifyOrdinary registered preferred
    let sent := assertIdentities false parties none request
    match servedUser none (sent.values "P-Asserted-Identity") barred with
    | .inl code => .rejected code
    | .inr _ => terminate bindings callee barred (sent.values "P-Asserted-Identity")

/-- What an ordinary UE wrote in P-Asserted-Identity is gone: the asserted identities are the
ones the P-CSCF chose. -/
theorem assertIdentities_values (parties : Parties) (m : Msg) :
    (assertIdentities false parties none m).values "P-Asserted-Identity" =
      parties.originator :: parties.alternative.toList := by
  simp only [assertIdentities, Bool.false_eq_true, ite_false, Msg.values, Msg.all, Msg.add,
    Msg.remove, List.filter_append, List.filter_filter, List.filter_cons, hdr, beq_self_eq_true,
    ite_true, List.map_append, List.map_cons]
  have gone : ∀ l : List Header, l.filter (fun a =>
      (a.name == "P-Asserted-Identity") && ((a.name != "P-Asserted-Identity") &&
        (a.name != "P-Preferred-Identity"))) = [] := by
    intro l
    rw [List.filter_eq_nil_iff]
    intro a _
    by_cases ha : a.name = "P-Asserted-Identity" <;> simp [ha]
  rw [gone]
  cases parties.alternative <;> rfl

/-- The P-Asserted-Identity that leaves the P-CSCF is a registered identity of the sender,
whatever the request claimed (spoofing is impossible). -/
theorem asserted_is_registered (r : Registered) (preferred : List PreferredUri) (m : Msg) :
    (assertIdentities false (identifyOrdinary r preferred) none m).values
      "P-Asserted-Identity" ≠ [] ∧
    ((identifyOrdinary r preferred).originator = r.defaultIdentity ∨
      r.has (identifyOrdinary r preferred).originator = true) := by
  constructor
  · rw [assertIdentities_values]
    simp
  · unfold identifyOrdinary
    split
    · exact .inl rfl
    · rename_i p rest hp
      have : p ∈ (preferred.map comparisonForm).filter r.has := by rw [hp]; exact List.mem_cons_self
      exact .inr (List.mem_filter.mp this).2

/-- A request whose Route differs from the stored Service-Route never leaves the P-CSCF. -/
theorem wrong_route_rejected (r : Registered) (serviceRoute route : List String)
    (own : String) (preferred : List PreferredUri) (barred : String → Bool)
    (bindings : List ScscfBinding) (callee : String) (m : Msg)
    (h : (if route.head? = some own then route.tail else route) ≠ serviceRoute) :
    callSetup r serviceRoute own route preferred barred bindings callee m = .rejected 400 := by
  simp [callSetup, initialRoute, verifyRoute, h]

/-- A call is delivered only to a contact that is bound to the called identity, along the Path
stored with that binding, and with the identities the P-CSCF asserted. -/
theorem delivered_only_to_registered (r : Registered) (serviceRoute route : List String)
    (own : String) (preferred : List PreferredUri) (barred : String → Bool)
    (bindings : List ScscfBinding) (callee : String) (m : Msg) (ids path : List String)
    (contact : String)
    (h : callSetup r serviceRoute own route preferred barred bindings callee m =
      .delivered ids path contact) :
    (∃ b ∈ bindings, b.impu = callee ∧ b.contact = contact ∧ b.path = path) ∧
      ids = (identifyOrdinary r preferred).originator ::
        (identifyOrdinary r preferred).alternative.toList := by
  unfold callSetup at h
  split at h
  · cases h
  · cases h
  · simp only [assertIdentities_values] at h
    split at h
    · cases h
    · unfold terminate at h
      split at h
      · cases h
      · rename_i user hu
        have huser : user = callee := by
          unfold terminatingServedUser at hu
          dsimp only at hu
          split at hu
          · cases hu
          · cases hu
            rfl
        split at h
        · cases h
        · rename_i t ht
          have hm : t ∈ targetsOf bindings user := List.mem_of_head? ht
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
          have hb' := List.mem_filter.mp hb
          cases h
          refine ⟨⟨b, hb'.1, huser ▸ eq_of_beq hb'.2, rfl, ?_⟩, rfl⟩
          simp [routeToTarget]

/-- A called identity with no binding gets 480, once the caller passed the originating
checks. -/
theorem unregistered_callee_480 (r : Registered) (serviceRoute : List String) (own : String)
    (preferred : List PreferredUri) (barred : String → Bool) (bindings : List ScscfBinding)
    (callee : String) (m : Msg) (hroute : serviceRoute.head? ≠ some own)
    (hcaller : barred (identifyOrdinary r preferred).originator = false)
    (hcallee : barred callee = false) (hnone : ∀ b ∈ bindings, b.impu ≠ callee) :
    callSetup r serviceRoute own serviceRoute preferred barred bindings callee m =
      .rejected 480 := by
  have ht : targetsOf bindings callee = [] := by
    simp only [targetsOf, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro b hb
    simpa using hnone b hb
  simp [callSetup, initialRoute, hroute, verifyRoute, assertIdentities_values, servedUser,
    hcaller, terminate, terminatingServedUser, hcallee, ht]

/-- A call between two registered users reaches the called user's contact, along its Path,
with the caller's identity asserted. -/
theorem call_reaches_registered_callee (r : Registered) (serviceRoute : List String)
    (own : String) (barred : String → Bool) (b : ScscfBinding) (m : Msg)
    (hroute : serviceRoute.head? ≠ some own) (hcaller : barred r.defaultIdentity = false)
    (hcallee : barred b.impu = false) :
    callSetup r serviceRoute own serviceRoute [] barred [b] b.impu m =
      .delivered [r.defaultIdentity] b.path b.contact := by
  have hp : identifyOrdinary r [] = ⟨r.defaultIdentity, r.defaultIdentity, none⟩ := rfl
  simp [callSetup, initialRoute, hroute, verifyRoute, assertIdentities_values, hp, servedUser,
    hcaller, terminate, terminatingServedUser, hcallee, targetsOf, routeToTarget]

/-- From registration to call, for two users of the same S-CSCF: any call delivered to a
contact was to an identity whose private identity answered its challenge over a security
association at the P-CSCF. -/
theorem delivered_callee_was_authenticated (c : RegistrarConfig)
    (ms : List (Nat × Reception × Msg)) (r : Registered) (serviceRoute route : List String)
    (own : String) (preferred : List PreferredUri) (barred : String → Bool) (callee : String)
    (m : Msg) (ids path : List String) (contact : String)
    (h : callSetup r serviceRoute own route preferred barred
      (run c {} (ms.map fun x => (x.1, markIntegrity x.2.1 x.2.2))).bindings callee m =
        .delivered ids path contact) :
    ∃ privateId, ∃ x ∈ ms, akaIntegrity x.2.1 = "yes" ∧
      Authenticates c (markIntegrity x.2.1 x.2.2) privateId := by
  obtain ⟨⟨b, hb, -, -, -⟩, -⟩ :=
    delivered_only_to_registered r serviceRoute route own preferred barred _ callee m ids path
      contact h
  exact ⟨b.privateId, binding_needs_security_association c ms b hb⟩

end FiveGLean.TS24229
