/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfRegister
import FiveGLean.TS24229.ScscfRegisterAuth
import FiveGLean.TS24229.ScscfDeregister

/-!
# TS 24.229 clauses 5.2.2 and 5.4.1: the registrar with IMS AKA as one state machine

The clause-by-clause functions of the P-CSCF and S-CSCF modules are composed here into one
S-CSCF step function on REGISTER requests, `register`, and the P-CSCF step that marks the
integrity protection, `markIntegrity`. The theorems are safety properties over every message
sequence, including sequences an attacker chooses.

Scope: IMS AKA only. The vectors and XRES come from a function standing for the HSS
(TS 29.228), one flow per contact (no "reg-id"), and no implicit registration set.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## The P-CSCF marks how the request arrived -/

/-- Set the "integrity-protected" parameter of every Authorization header field to the value
that the reception warrants; whatever the UE wrote is dropped first. -/
def setIntegrity (value : String) (h : Header) : Header :=
  if h.name = "Authorization" then
    { h with params := h.params.filter (·.name != "integrity-protected") ++
        [pv "integrity-protected" value] }
  else h

/-- The request as the P-CSCF sends it on. -/
@[req "REQ-24229-5.2.2.2-002"]
def markIntegrity (r : Reception) (m : Msg) : Msg :=
  { m with headers := m.headers.map (setIntegrity (akaIntegrity r)) }

theorem paramValue_setIntegrity (value : String) (h : Header)
    (hn : h.name = "Authorization") :
    (setIntegrity value h).paramValue? "integrity-protected" = some value := by
  have gone : (h.params.filter (·.name != "integrity-protected")).find?
      (·.name == "integrity-protected") = none := by
    rw [List.find?_eq_none]
    intro p hp
    simpa using (List.mem_filter.mp hp).2
  simp [setIntegrity, hn, Header.paramValue?, Header.param?, List.find?_append, gone, pv]

/-- After the P-CSCF, the parameter says how the request arrived, whatever the UE put there. -/
theorem markIntegrity_authoritative (r : Reception) (m : Msg) :
    ∀ h ∈ (markIntegrity r m).headers, h.name = "Authorization" →
      h.paramValue? "integrity-protected" = some (akaIntegrity r) := by
  intro h hm hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  by_cases hx : x.name = "Authorization"
  · exact paramValue_setIntegrity _ x hx
  · have : setIntegrity (akaIntegrity r) x = x := by simp [setIntegrity, hx]
    rw [this] at hn
    exact absurd hn hx

/-- The first header field called `n` of the marked request is the marked first one. -/
theorem header?_markIntegrity (r : Reception) (m : Msg) :
    (markIntegrity r m).header? "Authorization" =
      (m.header? "Authorization").map (setIntegrity (akaIntegrity r)) := by
  have hn : ∀ x : Header, (setIntegrity (akaIntegrity r) x).name = x.name := by
    intro x
    unfold setIntegrity
    split <;> rfl
  have hp : ((fun h : Header => h.name == "Authorization") ∘ setIntegrity (akaIntegrity r)) =
      fun h => h.name == "Authorization" := by
    funext x
    simp [hn x]
  simp [markIntegrity, Msg.header?, List.find?_map, hp]

/-! ## The S-CSCF as registrar -/

/-- The configuration of the S-CSCF, with the HSS answers as functions. -/
structure RegistrarConfig where
  /-- The name of the S-CSCF, used as "realm". -/
  realm : String
  scscfUri : String
  network : String
  minExpires : Nat
  maxExpires : Nat
  algorithm : String := "AKAv1-MD5"
  /-- The S-CSCF chooses to authenticate a reregistration again. -/
  reauthenticate : Bool := false
  /-- The authentication vector of a private user identity. -/
  vector : String → AkaVector
  /-- The expected response for a vector. -/
  xres : AkaVector → String

/-- What the registrar reads in a REGISTER request. -/
structure RegisterData where
  impu : String
  privateId : String
  callId : String
  contact : String
  integrity : Option String
  response : Option String
  auts : Option String
  expires : Nat
  path : List String
  deriving DecidableEq, Repr

/-- The fields of a REGISTER that carries an Authorization header field. -/
def readRegister (m : Msg) : Option RegisterData :=
  (m.header? "Authorization").map fun a =>
    { impu := ((m.header? "To").map (·.value)).getD ""
      privateId := (a.paramValue? "username").getD ""
      callId := ((m.header? "Call-ID").map (·.value)).getD ""
      contact := ((m.header? "Contact").map (·.value)).getD ""
      integrity := a.paramValue? "integrity-protected"
      response := a.paramValue? "response"
      auts := a.paramValue? "auts"
      expires := ((m.header? "Expires").bind (·.value.toNat?)).getD 0
      path := preloadedRoutes m }

/-- An authentication in progress: the timer reg-await-auth runs. -/
structure PendingAuth where
  impu : String
  privateId : String
  callId : String
  expected : String
  deriving DecidableEq, Repr

structure Registrar where
  pending : List PendingAuth := []
  bindings : List ScscfBinding := []
  deriving DecidableEq, Repr

def errorResponse (code : Nat) : Msg := { start := .response code }

/-- Challenge: a new vector, the pending authentication of this identity replaced, and a 401
with the IMS AKA header field. -/
@[req "REQ-24229-5.4.1.2.3-011" "REQ-24229-5.4.1.2.3-013"]
def challenge (c : RegistrarConfig) (st : Registrar) (d : RegisterData) : Registrar × Msg :=
  let v := c.vector d.privateId
  ({ st with pending := ⟨d.impu, d.privateId, d.callId, c.xres v⟩ ::
      st.pending.filter (fun p => !(p.impu == d.impu && p.privateId == d.privateId)) },
    { challengeResponse false [akaChallengeHeader c.realm c.algorithm true v] with
      headers := [akaChallengeHeader c.realm c.algorithm true v, hdr "Call-ID" d.callId] })

/-- The 200 (OK) listing the Path, the identity and the Service-Route. -/
@[req "REQ-24229-5.4.1.2.2-029"]
def registrationOk (c : RegistrarConfig) (d : RegisterData) : Msg :=
  successResponse
    { path := d.path.map (hdr "Path"), identities := [{ uri := d.impu }],
      chargingAddresses := [], sameNetwork := false, origIoi := none, icid := d.callId,
      network := c.network, contacts := [hdr "Contact" d.contact] }
    (serviceRoute c.scscfUri 0 none none false)

/-- An accepted REGISTER: deregistration on zero expiry, else the binding with the granted
lifetime replaces the ones with other contacts, or 423. -/
def accept (c : RegistrarConfig) (now : Nat) (st : Registrar) (d : RegisterData) :
    Registrar × Msg :=
  if d.expires = 0 then
    ({ st with bindings :=
        removeBindings st.bindings d.privateId [d.impu] [d.contact] false none },
      registrationOk c d)
  else
    match grantLifetime c.minExpires c.maxExpires d.expires with
    | .inl code => (st, errorResponse code)
    | .inr lifetime =>
      let new : ScscfBinding :=
        { impu := d.impu, privateId := d.privateId, contact := d.contact, path := d.path,
          expiresAt := now + lifetime }
      ({ st with bindings := new :: st.bindings.filter fun b =>
          !(b.impu == d.impu && b.privateId == d.privateId) }, registrationOk c d)

/-- The granted duration comes from the requested expiration interval, capped by the local
maximum, and is bound to the contact address of the request. -/
@[req "REQ-24229-5.4.1.2.2-026" "REQ-24229-5.4.1.2.2A-033" "REQ-24229-L.3.3.2.2-028"]
theorem accept_binds_lifetime (c : RegistrarConfig) (now : Nat) (st : Registrar)
    (d : RegisterData) (h0 : d.expires ≠ 0) (hmin : c.minExpires ≤ d.expires) :
    (accept c now st d).1.bindings.head? =
      some { impu := d.impu, privateId := d.privateId, contact := d.contact, path := d.path,
             expiresAt := now + min d.expires c.maxExpires } := by
  simp [accept, grantLifetime, h0, Nat.not_lt.mpr hmin]

def Registrar.removePending (st : Registrar) (d : RegisterData) : Registrar :=
  { st with pending :=
      st.pending.filter fun p => !(p.impu == d.impu && p.privateId == d.privateId) }

/-- A REGISTER that the P-CSCF marked "yes": the answer to a running challenge, or a later
registration over the same security association. -/
def protectedRegister (c : RegistrarConfig) (now : Nat) (st : Registrar) (d : RegisterData) :
    Registrar × Msg :=
  match st.pending.find? (fun p => p.impu == d.impu && p.privateId == d.privateId) with
  | some p =>
    if d.callId = p.callId then
      if d.auts.isSome then challenge c st d
      else if d.response = some p.expected then accept c now (st.removePending d) d
      else (st.removePending d, errorResponse 403)
    else (st.removePending d, errorResponse 403)
  | none =>
    if st.bindings.any (fun b => b.privateId == d.privateId) then
      if c.reauthenticate then challenge c st d
      else if st.bindings.any (fun b => b.privateId == d.privateId && b.contact == d.contact)
      then accept c now st d
      else (st, errorResponse 403)
    else (st, errorResponse 500)

/-- One REGISTER request at the S-CSCF: unprotected ones are challenged, protected ones are
checked. A REGISTER outside IMS AKA is refused. -/
@[req "REQ-24229-5.4.1.2.2-005"]
def register (c : RegistrarConfig) (now : Nat) (st : Registrar) (m : Msg) : Registrar × Msg :=
  match readRegister m with
  | none => (st, errorResponse 403)
  | some d =>
    match d.integrity with
    | some "no" => challenge c st d
    | some "yes" => protectedRegister c now st d
    | _ => (st, errorResponse 403)

/-! ## Safety: nothing is bound without the right answer -/

/-- A pending authentication expects the XRES of a vector of its private identity. -/
def Registrar.Sound (c : RegistrarConfig) (st : Registrar) : Prop :=
  ∀ p ∈ st.pending, p.expected = c.xres (c.vector p.privateId)

theorem Registrar.sound_removePending {c : RegistrarConfig} {st : Registrar}
    (h : st.Sound c) (d : RegisterData) : (st.removePending d).Sound c :=
  fun p hp => h p (List.mem_filter.mp hp).1

theorem challenge_sound {c : RegistrarConfig} {st : Registrar} (h : st.Sound c)
    (d : RegisterData) : (challenge c st d).1.Sound c := by
  intro p hp
  simp only [challenge, List.mem_cons] at hp
  rcases hp with rfl | hp
  · rfl
  · exact h p (List.mem_filter.mp hp).1

theorem challenge_bindings (c : RegistrarConfig) (st : Registrar) (d : RegisterData) :
    (challenge c st d).1.bindings = st.bindings := rfl

theorem accept_sound {c : RegistrarConfig} {st : Registrar} (h : st.Sound c) (now : Nat)
    (d : RegisterData) : (accept c now st d).1.Sound c := by
  unfold accept
  split
  · exact h
  · split <;> exact h

/-- What `accept` binds is for the private identity of the request. -/
theorem accept_bindings (c : RegistrarConfig) (now : Nat) (st : Registrar) (d : RegisterData)
    (b : ScscfBinding) (h : b ∈ (accept c now st d).1.bindings) :
    b ∈ st.bindings ∨ b.privateId = d.privateId := by
  unfold accept at h
  split at h
  · exact .inl (List.mem_filter.mp h).1
  · split at h
    · exact .inl h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (List.mem_filter.mp h).1

theorem protectedRegister_sound {c : RegistrarConfig} {st : Registrar} (h : st.Sound c)
    (now : Nat) (d : RegisterData) : (protectedRegister c now st d).1.Sound c := by
  unfold protectedRegister
  split
  · split
    · split
      · exact challenge_sound h d
      · split
        · exact accept_sound (st.sound_removePending h d) now d
        · exact st.sound_removePending h d
    · exact st.sound_removePending h d
  · split
    · split
      · exact challenge_sound h d
      · split
        · exact accept_sound h now d
        · exact h
    · exact h

theorem register_sound {c : RegistrarConfig} {st : Registrar} (h : st.Sound c) (now : Nat)
    (m : Msg) : (register c now st m).1.Sound c := by
  unfold register
  split
  · exact h
  · split
    · exact challenge_sound h _
    · exact protectedRegister_sound h now _
    · exact h

/-- The request answers, over a security association, the challenge made to `privateId`. -/
def Authenticates (c : RegistrarConfig) (m : Msg) (privateId : String) : Prop :=
  ∃ d, readRegister m = some d ∧ d.integrity = some "yes" ∧ d.privateId = privateId ∧
    d.response = some (c.xres (c.vector privateId))

/-- A binding after one request was there before, is for an identity that already had one, or
this request authenticated that identity. -/
theorem register_binding_origin {c : RegistrarConfig} {st : Registrar} (h : st.Sound c)
    (now : Nat) (m : Msg) (b : ScscfBinding)
    (hb : b ∈ (register c now st m).1.bindings) :
    (∃ b' ∈ st.bindings, b'.privateId = b.privateId) ∨ Authenticates c m b.privateId := by
  have old : b ∈ st.bindings → ∃ b' ∈ st.bindings, b'.privateId = b.privateId :=
    fun hb => ⟨b, hb, rfl⟩
  unfold register at hb
  split at hb
  · exact .inl (old hb)
  · rename_i d hd
    split at hb
    · exact .inl (old hb)
    · rename_i hi
      unfold protectedRegister at hb
      split at hb
      · rename_i p hp
        have hmem := List.mem_of_find?_eq_some hp
        have hpred := List.find?_some hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        split at hb
        · split at hb
          · exact .inl (old hb)
          · split at hb
            · rename_i hr
              rcases accept_bindings c now _ d b hb with hb | hb
              · exact .inl (old hb)
              · refine .inr ⟨d, hd, hi, hb.symm, ?_⟩
                rw [hr, h p hmem, hpred.2, hb]
            · exact .inl (old hb)
        · exact .inl (old hb)
      · split at hb
        · rename_i hreg
          split at hb
          · exact .inl (old hb)
          · split at hb
            · rcases accept_bindings c now st d b hb with hb | hb
              · exact .inl (old hb)
              · obtain ⟨b', hb', he⟩ := List.any_eq_true.mp hreg
                exact .inl ⟨b', hb', (eq_of_beq he).trans hb.symm⟩
            · exact .inl (old hb)
        · exact .inl (old hb)
    · exact .inl (old hb)

/-- The S-CSCF after a sequence of REGISTER requests, each at its own time. -/
def run (c : RegistrarConfig) (st : Registrar) : List (Nat × Msg) → Registrar
  | [] => st
  | (now, m) :: rest => run c (register c now st m).1 rest

/-- Over every sequence of requests, a binding exists only for a private identity whose
challenge some request of the sequence answered over a security association (or that was
already bound at the start). -/
theorem run_binding_origin (c : RegistrarConfig) (ms : List (Nat × Msg)) :
    ∀ (st : Registrar), st.Sound c → ∀ b ∈ (run c st ms).bindings,
      (∃ b' ∈ st.bindings, b'.privateId = b.privateId) ∨
        ∃ x ∈ ms, Authenticates c x.2 b.privateId := by
  induction ms with
  | nil => exact fun st _ b hb => .inl ⟨b, hb, rfl⟩
  | cons x rest ih =>
    intro st h b hb
    rcases ih _ (register_sound h x.1 x.2) b hb with ⟨b', hb', he⟩ | ⟨y, hy, ha⟩
    · rcases register_binding_origin h x.1 x.2 b' hb' with ⟨b'', hb'', he'⟩ | ha
      · exact .inl ⟨b'', hb'', he'.trans he⟩
      · exact .inr ⟨x, List.mem_cons_self, he ▸ ha⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, ha⟩

/-- A request received without protection never authenticates, whatever the UE wrote. -/
theorem unprotected_never_authenticates (c : RegistrarConfig) (r : Reception) (m : Msg)
    (p : String) (hr : akaIntegrity r = "no") : ¬Authenticates c (markIntegrity r m) p := by
  rintro ⟨d, hd, hi, -, -⟩
  unfold readRegister at hd
  rw [header?_markIntegrity] at hd
  cases ha : m.header? "Authorization" with
  | none => simp [ha] at hd
  | some a =>
    have hn : a.name = "Authorization" := by
      have := List.find?_some ha
      exact eq_of_beq this
    simp only [ha, Option.map_some, Option.some.injEq] at hd
    subst hd
    simp [paramValue_setIntegrity _ a hn, hr] at hi

/-- End to end: with every request passing through the P-CSCF, a binding in an initially empty
S-CSCF implies that the P-CSCF received, on a security association, a request answering the
challenge of that private identity. -/
theorem binding_needs_security_association (c : RegistrarConfig)
    (ms : List (Nat × Reception × Msg)) :
    ∀ b ∈ (run c {} (ms.map fun x => (x.1, markIntegrity x.2.1 x.2.2))).bindings,
      ∃ x ∈ ms, akaIntegrity x.2.1 = "yes" ∧
        Authenticates c (markIntegrity x.2.1 x.2.2) b.privateId := by
  intro b hb
  have hs : ({} : Registrar).Sound c := fun _ h => (List.not_mem_nil h).elim
  rcases run_binding_origin c _ {} hs b hb with ⟨_, h, -⟩ | ⟨y, hy, ha⟩
  · exact (List.not_mem_nil h).elim
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    refine ⟨x, hx, ?_, ha⟩
    cases hr : x.2.1 with
    | temporaryWithResponse => rfl
    | established => rfl
    | temporaryWithoutResponse =>
      exact absurd ha (unprotected_never_authenticates c _ _ _ (by rw [hr]; rfl))
    | unprotected =>
      exact absurd ha (unprotected_never_authenticates c _ _ _ (by rw [hr]; rfl))

/-- The preloaded Route entries of the Path header field are kept in order and bound to the
registered contact. -/
@[req "REQ-24229-L.3.3.2.2-014" "REQ-24229-L.3.3.2.2-027" "REQ-24229-5.4.1.2.2E-012"]
theorem accept_binds_path (c : RegistrarConfig) (now : Nat) (st : Registrar)
    (d : RegisterData) (h0 : d.expires ≠ 0) (hmin : c.minExpires ≤ d.expires) :
    (accept c now st d).1.bindings.head?.map (fun b => (b.contact, b.path)) =
      some (d.contact, d.path) := by
  rw [accept_binds_lifetime c now st d h0 hmin]
  rfl

/-- The preloaded routes built from Path are kept in order and bound to the contact address. -/
@[req "REQ-24229-5.4.1.2.1E-012" "REQ-24229-5.4.1.2.2-023" "REQ-24229-5.4.1.2.2A-018"]
theorem accept_preserves_path (c : RegistrarConfig) (now : Nat) (st : Registrar)
    (d : RegisterData) (h0 : d.expires ≠ 0) (hmin : c.minExpires ≤ d.expires) :
    (accept c now st d).1.bindings.head?.map (fun b => (b.contact, b.path)) =
      some (d.contact, d.path) :=
  accept_binds_path c now st d h0 hmin

/-- By local policy the S-CSCF reduces the registration duration, or answers 423 with the
minimum allowed time when the requested one is too short. -/
@[req "REQ-24229-5.4.1.2.1E-013" "REQ-24229-5.4.1.2.2-024" "REQ-24229-5.4.1.2.2A-019"
  "REQ-24229-5.4.1.2.2E-013"]
def registrationPeriodAnswer (minimum maximum requested : Nat) : Nat ⊕ Option Msg :=
  if requested < minimum ∧ requested ≠ 0 then .inr (intervalTooBrief minimum requested)
  else .inl (min requested maximum)

/-- The same choice for an RLOS registration. -/
@[req "REQ-24229-L.3.3.2.2-029"]
def rlosRegistrationPeriod (minimum maximum requested : Nat) : Nat ⊕ Option Msg :=
  registrationPeriodAnswer minimum maximum requested

end FiveGLean.TS24229
