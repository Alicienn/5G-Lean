/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.Common
import FiveGLean.TS29562.Types

/-!
# TS 29.562 clause 5.2: Nhss_imsUEContextManagement

The HSS holds, per IMS Public User Identity, the S-CSCF registration, the IMS AS
registrations and the S-CSCF restoration information. Each service operation is
a function on that state that answers with a `Reply`; the notifications the HSS
sends are recorded in the state.
-/

namespace FiveGLean.TS29562.Uecm

open FiveGLean.Spec FiveGLean.TS29562

/-! ## Identities and requests -/

/-- An IMS Public User Identity used as `imsUeId`. -/
structure ImpuId where
  val : Impu
  deriving DecidableEq, Repr

/-- The `imsUeId` of an operation that accepts either kind of identity. -/
inductive ImsUeId where
  | impu (val : Impu)
  | impi (val : Impi)
  deriving DecidableEq, Repr

/-- `ImsRegistrationType`, clause 6.1.6.3.5. -/
inductive RegType where
  | initialRegistration
  | reRegistration
  | timeoutDeregistration
  | userDeregistration
  | administrativeDeregistration
  | authenticationFailure
  | authenticationTimeout
  | unregisteredUser
  deriving DecidableEq, Repr

/-- S-CSCF registration data stored by the HSS. -/
structure ScscfReg where
  serverName : String
  impi : Option Impi := none
  /-- `deregCallbackUri`. -/
  callback : String
  /-- The registration belongs to a multiple registration (TS 23.380 clause 4.2.3). -/
  multipleReg : Bool := false
  deriving DecidableEq, Repr

/-- IMS AS registration data stored by the HSS. -/
structure AsReg where
  instanceId : String
  asType : AsType
  /-- `deregCallbackUri`. -/
  callback : String
  /-- `asReassignmentCallbackUri`. -/
  reassignUri : Option String := none
  deriving DecidableEq, Repr

/-- What the HSS holds for one public identity. -/
structure User where
  impu : Impu
  impi : Impi
  /-- Implicit Registration Set the identity belongs to. -/
  irs : Nat
  scscf : Option ScscfReg := none
  /-- S-CSCF reassignment pending flag. -/
  reassignPending : Bool := false
  /-- The IMS subscription data the operation needs is present. -/
  subscribed : Bool := true
  asRegs : List AsReg := []
  restoration : Option String := none
  deriving DecidableEq, Repr

/-- `DeregistrationReasonCode`, clause 6.1.6.3.7. -/
inductive DeregReason where
  | permanentTermination
  | newServerAssigned
  | serverChange
  | removeScscf
  deriving DecidableEq, Repr

/-- A notification the HSS sends, with `POST` to the URI given at registration. -/
inductive Note where
  | scscfDereg (uri : String) (impus : List Impu) (reason : DeregReason)
  | asDereg (uri : String) (impu : Impu) (instanceId : String)
  | asReassign (uri : String) (impu : Impu) (newInstanceId : String)
  deriving DecidableEq, Repr

def Note.method : Note → String
  | .scscfDereg .. => "post"
  | .asDereg .. => "post"
  | .asReassign .. => "post"

def Note.uri : Note → String
  | .scscfDereg u .. => u
  | .asDereg u .. => u
  | .asReassign u .. => u

/-- State of the HSS for the UE context management service. -/
structure Hss where
  users : List User
  /-- Another HSS instance serves the request. -/
  elsewhere : Option String := none
  notes : List Note := []

def Hss.find (h : Hss) (u : Impu) : Option User := h.users.find? (·.impu == u)

def Hss.set (h : Hss) (u : Impu) (f : User → User) : Hss :=
  { h with users := h.users.map (fun x => if x.impu == u then f x else x) }

def Hss.notify (h : Hss) (n : List Note) : Hss := { h with notes := h.notes ++ n }

/-- Updating one identity keeps the others. -/
theorem Hss.find_set (h : Hss) (u : Impu) (f : User → User) (hf : ∀ x, (f x).impu = x.impu) :
    (h.set u f).find u = (h.find u).map f := by
  unfold Hss.find Hss.set
  exact find?_update h.users (·.impu == u) f (fun a => by simp [hf])

theorem Hss.find_notify (h : Hss) (n : List Note) (u : Impu) : (h.notify n).find u = h.find u := rfl

/-! ## S-CSCF registration (clause 5.2.2.2.2) -/

/-- Content of the `PUT` of an S-CSCF registration: the identity is an IMPU. -/
@[req "REQ-29562-5.2.2.2.2-001"]
structure ScscfRegRequest where
  imsUeId : ImpuId
  registration : ScscfReg
  regType : RegType
  reselectionIndicator : Bool := false
  deriving DecidableEq, Repr

/-- The URI of the S-CSCF registration resource. -/
def scscfRegUri (u : Impu) : String := u ++ "/scscf-registration"

/-- The HSS side of the S-CSCF registration. An unknown identity is answered 404,
identities that do not match 403, a new registration 201, an update by the
registered S-CSCF or a reselection 200, another S-CSCF without reselection 403. -/
@[req "REQ-29562-5.2.2.2.2-007" "REQ-29562-5.2.2.2.2-008"]
def registerScscf (h : Hss) (r : ScscfRegRequest) : Hss × Reply ScscfReg :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      if r.registration.impi.any (· != u.impi) then (h, .fail 403 "IDENTITIES_DO_NOT_MATCH")
      else
        let h' := h.set r.imsUeId.val (fun x => { x with scscf := some r.registration })
        match u.scscf with
        | none => (h', .created (scscfRegUri r.imsUeId.val) r.registration)
        | some old =>
          if old.serverName == r.registration.serverName then (h', .ok r.registration)
          else if r.reselectionIndicator then
            (h'.notify [.scscfDereg old.callback [r.imsUeId.val] .newServerAssigned], .ok r.registration)
          else (h, .fail 403 "IDENTITY_ALREADY_REGISTERED")

/-- Failures carry error information and redirections a `Location` that names
another HSS; a redirection changes nothing. -/
@[req "REQ-29562-5.2.2.2.2-009" "REQ-29562-5.2.2.2.2-010"]
theorem registerScscf_answers (h : Hss) (r : ScscfRegRequest) :
    Answers h.elsewhere h (registerScscf h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _
    | exact Reply.wf_ok _

/-- A rejected registration leaves the state alone. -/
theorem registerScscf_rejected (h : Hss) (r : ScscfRegRequest)
    (hf : 300 ≤ (registerScscf h r).2.status) : (registerScscf h r).1 = h := by
  unfold registerScscf serve at hf ⊢
  repeat' split
  all_goals simp_all [Reply.created, Reply.ok]

/-- After a successful registration the HSS holds the registration of the
requesting S-CSCF. -/
theorem registerScscf_stored (h : Hss) (r : ScscfRegRequest)
    (hok : (registerScscf h r).2.status < 300) :
    ((registerScscf h r).1.find r.imsUeId.val).map (·.scscf) = some (some r.registration) := by
  unfold registerScscf serve at hok ⊢
  repeat' split
  all_goals simp_all [Reply.fail, Reply.redirect, Hss.find_notify, Hss.find_set]

/-- A reselected S-CSCF makes the HSS send the deregistration notification with
reason `NEW_SERVER_ASSIGNED` to the old one, at the callback URI it gave. -/
@[req "REQ-29562-5.2.2.2.2-005"]
theorem registerScscf_reselection (h : Hss) (r : ScscfRegRequest) (u : User) (old : ScscfReg)
    (he : h.elsewhere = none) (hu : h.find r.imsUeId.val = some u) (ho : u.scscf = some old)
    (hm : r.registration.impi.any (· != u.impi) = false)
    (hn : (old.serverName == r.registration.serverName) = false) (hr : r.reselectionIndicator = true) :
    (registerScscf h r).1.notes =
        h.notes ++ [.scscfDereg old.callback [r.imsUeId.val] .newServerAssigned] ∧
      (registerScscf h r).2.status = 200 := by
  unfold registerScscf serve
  simp [he, hu, ho, hm, hn, hr, Hss.notify, Hss.set, Reply.ok]

/-! ### The S-CSCF as consumer -/

/-- What the S-CSCF reads in the SIP `REGISTER` it handles. -/
structure SipRegister where
  /-- `reg-id` parameter of the `Contact` header. -/
  regId : Option String
  /-- S-CSCF reselection indicator received from the I-CSCF. -/
  reselectionFromIcscf : Bool

/-- The S-CSCF indicates a multiple registration when `Contact` has a `reg-id`,
and passes on a reselection indicator of the I-CSCF. -/
@[req "REQ-29562-5.2.2.2.2-002" "REQ-29562-5.2.2.2.2-003" "REQ-29562-5.2.2.2.2-004"]
def scscfRequest (sip : SipRegister) (u : ImpuId) (reg : ScscfReg) (t : RegType) : ScscfRegRequest :=
  { imsUeId := u, registration := { reg with multipleReg := sip.regId.isSome }, regType := t,
    reselectionIndicator := sip.reselectionFromIcscf }

/-- Operations the S-CSCF runs after a registration. -/
inductive Step where
  | restorationGet
  | restorationUpdate
  | profileGet
  deriving DecidableEq, Repr

/-- On 200 with a multiple registration, the S-CSCF retrieves and updates the
restoration information. -/
@[req "REQ-29562-5.2.2.2.2-006"]
def afterRegistration (status : Nat) (multiple : Bool) : List Step :=
  if status == 200 && multiple then [.restorationGet, .restorationUpdate] else []

/-! ### Extending registration timers on overload -/

/-- The `3gpp-Sbi-Oci` header parameters that concern registration timers. -/
structure OciHeader where
  extendRegistrationTimer : Bool
  periodOfValidity : Nat
  deriving DecidableEq, Repr

/-- End of the period during which registration timers are extended. -/
structure Abatement where
  endsAt : Option Nat := none

def Abatement.receive (now : Nat) (h : OciHeader) : Abatement :=
  if h.extendRegistrationTimer then ⟨some (now + h.periodOfValidity)⟩ else ⟨none⟩

def Abatement.active (a : Abatement) (t : Nat) : Bool := a.endsAt.any (t < ·)

/-- The registration timer given to a UE. -/
def registrationTimer (a : Abatement) (t base extra : Nat) : Nat :=
  if a.active t then base + extra else base

/-- The S-CSCF extends the registration timers during the period of validity of a
header with the parameter `true`, and stops at once on `false`. -/
@[req "REQ-29562-5.2.2.2.2-011"]
theorem scscf_abates (now t base extra p : Nat) (ht : t < now + p) :
    registrationTimer (Abatement.receive now ⟨true, p⟩) t base extra = base + extra ∧
      registrationTimer (Abatement.receive now ⟨false, p⟩) t base extra = base := by
  simp [registrationTimer, Abatement.receive, Abatement.active, ht]

/-- The I-CSCF does the same with the header of the authorization answer, and the
period ends by itself. -/
@[req "REQ-29562-5.2.2.5.2-006"]
theorem icscf_abates (now p t base extra : Nat) :
    registrationTimer (Abatement.receive now ⟨true, p⟩) t base extra =
        (if t < now + p then base + extra else base) ∧
      registrationTimer (Abatement.receive now ⟨false, p⟩) t base extra = base := by
  by_cases h : t < now + p <;> simp [registrationTimer, Abatement.receive, Abatement.active, h]

/-! ## IMS AS registration (clause 5.2.2.2.3) -/

/-- Content of the `PUT` of an IMS AS registration: the identity is an IMPU. -/
@[req "REQ-29562-5.2.2.2.3-001"]
structure AsRegRequest where
  imsUeId : ImpuId
  registration : AsReg
  regType : RegType
  /-- "IMS AS reassignment for new sessions" (`reassignmentInd`). -/
  reassignment : Bool := false
  deriving DecidableEq, Repr

/-- Other instances of the same IMS AS type. -/
def sameType (u : User) (a : AsReg) : List AsReg :=
  u.asRegs.filter (fun x => x.asType == a.asType && x.instanceId != a.instanceId)

/-- Registrations after storing `a`: the same instance is replaced; instances of
the same type are kept only with the reassignment indication. -/
def storedAs (u : User) (a : AsReg) (reassignment : Bool) : List AsReg :=
  a :: u.asRegs.filter (fun x =>
    x.instanceId != a.instanceId && (reassignment || x.asType != a.asType))

/-- Notifications sent to the other instances of the same type. -/
def asNotes (u : User) (a : AsReg) (reassignment : Bool) : List Note :=
  if reassignment then
    (sameType u a).filterMap (fun old => old.reassignUri.map (fun uri => .asReassign uri u.impu a.instanceId))
  else (sameType u a).map (fun old => .asDereg old.callback u.impu old.instanceId)

/-- The HSS side of the IMS AS registration: 404 for an unknown identity, 200
when the instance was already registered, 201 otherwise. -/
def registerAs (h : Hss) (r : AsRegRequest) : Hss × Reply AsReg :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      let h' := (h.set r.imsUeId.val
        (fun x => { x with asRegs := storedAs x r.registration r.reassignment })).notify
        (asNotes u r.registration r.reassignment)
      if u.asRegs.any (·.instanceId == r.registration.instanceId) then (h', .ok r.registration)
      else (h', .created (r.imsUeId.val ++ "/imsas-registrations/" ++ r.registration.instanceId)
        r.registration)

/-- An unknown identity is answered 404. -/
@[req "REQ-29562-5.2.2.2.3-002"]
theorem registerAs_unknown (h : Hss) (r : AsRegRequest) (he : h.elsewhere = none)
    (hu : h.find r.imsUeId.val = none) :
    (registerAs h r).2.status = 404 ∧ (registerAs h r).2.cause = some "USER_NOT_FOUND" := by
  simp [registerAs, serve, he, hu, Reply.fail, Reply.cause]

@[req "REQ-29562-5.2.2.2.3-003" "REQ-29562-5.2.2.2.3-004"]
theorem registerAs_answers (h : Hss) (r : AsRegRequest) :
    Answers h.elsewhere h (registerAs h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _
    | exact Reply.wf_ok _

/-- Without the reassignment indication, the registered instance is the only one
of its type that remains. -/
theorem storedAs_single (u : User) (a : AsReg) :
    (storedAs u a false).filter (fun x => x.asType == a.asType) = [a] := by
  unfold storedAs
  rw [List.filter_cons_of_pos (by simp), List.filter_filter]
  congr 1
  apply List.filter_eq_nil_iff.mpr
  intro x _
  cases hx : x.asType == a.asType <;> simp_all

/-- With the indication, the other instances stay and are told of the new one. -/
theorem storedAs_reassignment (u : User) (a : AsReg) (x : AsReg) (hx : x ∈ sameType u a) :
    x ∈ storedAs u a true := by
  unfold sameType at hx
  unfold storedAs
  rw [List.mem_filter] at hx
  refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx.1, ?_⟩)
  have := hx.2
  simp only [Bool.and_eq_true] at this
  simp [this.2]

/-! ## HSS initiated deregistration (clause 5.2.2.3) -/

/-- A public identity with the private identity it was registered with. -/
structure Pair where
  impi : Impi
  impu : Impu
  deriving DecidableEq, Repr

/-- `DeregistrationData`. -/
structure DeregData where
  reason : DeregReason
  /-- Public identities to be deregistered. -/
  impus : List Impu
  /-- Private identity of the public identity. -/
  impi : Impi
  /-- The other private identities, when several are deregistered. -/
  associatedImpis : List Impi := []

/-- The HSS builds the data: the reason, the identities, the private identity
and, when several private identities are concerned, the others. -/
@[req "REQ-29562-5.2.2.3.2-001" "REQ-29562-5.2.2.3.2-002"]
def deregistrationData (reason : DeregReason) (impus : List Impu) (impi : Impi) (impis : List Impi) :
    DeregData :=
  { reason, impus, impi, associatedImpis := impis.filter (· != impi) }

theorem deregistrationData_single (reason : DeregReason) (impus : List Impu) (impi : Impi) :
    (deregistrationData reason impus impi [impi]).associatedImpis = [] := by
  simp [deregistrationData]

/-- What the S-CSCF holds: the registrations and which of them are emergency ones. -/
structure ScscfState where
  registered : List (Pair × Bool)

/-- Result of the deregistration in the answer of the S-CSCF. -/
structure DeregResult where
  associatedImpis : List Impi := []
  emergency : List Pair := []

/-- Which registrations the notification concerns. -/
def concerned (d : DeregData) (p : Pair) : Bool :=
  d.impus.contains p.impu && (p.impi == d.impi || d.associatedImpis.contains p.impi)

/-- The S-CSCF removes the concerned registrations except emergency ones, which
it reports, and reports all the private identities it deregistered. -/
@[req "REQ-29562-5.2.2.3.2-005" "REQ-29562-5.2.2.3.2-006" "REQ-29562-6.1.6.3.7-001"]
def scscfDeregister (s : ScscfState) (d : DeregData) : ScscfState × DeregResult :=
  let gone := s.registered.filter (fun p => concerned d p.1 && !p.2)
  ({ registered := s.registered.filter (fun p => !concerned d p.1 || p.2) },
    { associatedImpis := (gone.map (·.1.impi)).eraseDups,
      emergency := (s.registered.filter (fun p => concerned d p.1 && p.2)).map (·.1) })

/-- What stays registered are the unconcerned identities and the emergency
registrations. -/
theorem scscfDeregister_remaining (s : ScscfState) (d : DeregData) (p : Pair × Bool)
    (hp : p ∈ (scscfDeregister s d).1.registered) : concerned d p.1 = false ∨ p.2 = true := by
  unfold scscfDeregister at hp
  simp only [List.mem_filter, Bool.or_eq_true, Bool.not_eq_true'] at hp
  exact hp.2

/-- The HSS repeats the request for each private identity of the subscription
that the answer of the S-CSCF did not name. -/
@[req "REQ-29562-6.1.6.3.7-002"]
def repeatFor (known : List Impi) (d : DeregData) (answered : List Impi) : List DeregData :=
  if d.reason == .serverChange then
    (known.filter (fun i => !answered.contains i)).map (fun i => { d with impi := i, associatedImpis := [] })
  else []

/-- On `SERVER_CHANGE` the S-CSCF deregisters all the registrations of the IMS
subscription and asks the user to register again. -/
@[req "REQ-29562-6.1.6.3.7-003"]
def networkDeregister (reason : DeregReason) (subscription : List Pair) : List Pair :=
  if reason == .serverChange then subscription else []

/-! ## IMS AS deregistration notification (clause 5.2.2.3.3) -/

/-- What an IMS AS keeps about public identities. -/
structure AsState where
  info : List (Impu × String) := []
  subscriptions : List (Impu × String) := []

/-- The IMS AS removes all it holds for the identity, its subscriptions to IMS
events included. -/
@[req "REQ-29562-5.2.2.3.3-001"]
def asDeregister (s : AsState) (impu : Impu) : AsState :=
  { info := s.info.filter (·.1 != impu), subscriptions := s.subscriptions.filter (·.1 != impu) }

theorem asDeregister_clean (s : AsState) (impu : Impu) :
    (asDeregister s impu).info.all (·.1 != impu) ∧
      (asDeregister s impu).subscriptions.all (·.1 != impu) := by
  simp [asDeregister, List.all_filter]

/-! ## Answers to the deregistration notifications -/

@[req "REQ-29562-5.2.2.3.2-003" "REQ-29562-5.2.2.3.2-004" "REQ-29562-5.2.2.3.3-002" "REQ-29562-5.2.2.3.3-003"]
theorem deregistration_answer (a : CallbackAnswer) (h : ∀ s c, a = .failure s c → 400 ≤ s) :
    (callbackReply a).WellFormed := callbackReply_wf a h

/-! ## S-CSCF deregistration (clause 5.2.2.4.2) -/

/-- Content of the `PUT` of a deregistration: an IMPI or an IMPU. -/
@[req "REQ-29562-5.2.2.4.2-001"]
structure ScscfDeregRequest where
  imsUeId : ImsUeId
  serverName : String
  deriving DecidableEq, Repr

/-- The identities concerned: all the public identities of an IMPI, or an IMPU with
the other identities of its implicit registration set for the same private
identity. -/
@[req "REQ-29562-5.2.2.4.2-004" "REQ-29562-5.2.2.4.2-005"]
def targets (users : List User) : ImsUeId → List User
  | .impi i => users.filter (·.impi == i)
  | .impu p =>
    match users.find? (·.impu == p) with
    | none => []
    | some u => users.filter (fun x => x.irs == u.irs && x.impi == u.impi)

/-- The S-CSCF name is checked against the stored one, and a different name is
accepted only with the reassignment pending flag. -/
@[req "REQ-29562-5.2.2.4.2-002" "REQ-29562-5.2.2.4.2-003"]
def mayDeregister (u : User) (serverName : String) : Bool :=
  match u.scscf with
  | none => false
  | some r => r.serverName == serverName || u.reassignPending

/-- Deregister the targets of the request: 404 when the identity is unknown, 403
when the S-CSCF may not, 204 otherwise. -/
@[req "REQ-29562-5.2.2.4.2-006"]
def deregisterScscf (h : Hss) (r : ScscfDeregRequest) : Hss × Reply Unit :=
  serve h.elsewhere h <|
    let t := targets h.users r.imsUeId
    if t.isEmpty then (h, .fail 404 "USER_NOT_FOUND")
    else if t.all (fun u => mayDeregister u r.serverName) then
      ({ h with users := h.users.map (fun x =>
          if t.contains x then { x with scscf := none } else x) }, .noContent)
    else (h, .fail 403 "IDENTITY_ALREADY_REGISTERED")

@[req "REQ-29562-5.2.2.4.2-007" "REQ-29562-5.2.2.4.2-008"]
theorem deregisterScscf_answers (h : Hss) (r : ScscfDeregRequest) :
    Answers h.elsewhere h (deregisterScscf h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

/-- After a successful deregistration no target has an S-CSCF. -/
theorem deregisterScscf_cleared (h : Hss) (r : ScscfDeregRequest)
    (hok : (deregisterScscf h r).2.status = 204) (x : User) (hx : x ∈ targets h.users r.imsUeId) :
    { x with scscf := none } ∈ (deregisterScscf h r).1.users := by
  have hxu : x ∈ h.users := by
    cases hr : r.imsUeId with
    | impi i => rw [hr] at hx; exact (List.mem_filter.mp hx).1
    | impu p =>
      rw [hr] at hx
      simp only [targets] at hx
      split at hx
      · simp at hx
      · exact (List.mem_filter.mp hx).1
  unfold deregisterScscf serve at hok ⊢
  dsimp only at hok ⊢
  repeat' split
  all_goals simp_all [Reply.fail, Reply.redirect]
  exact ⟨x, hxu, by simp [hx]⟩

/-! ## IMS AS deregistration (clause 5.2.2.4.3) -/

/-- Content of the `DELETE` of an IMS AS registration: the identity is an IMPU. -/
@[req "REQ-29562-5.2.2.4.3-001"]
structure AsDeregRequest where
  imsUeId : ImpuId
  instanceId : String
  deriving DecidableEq, Repr

/-- Remove the registration of an instance: 404 when the identity or the instance
is unknown. -/
@[req "REQ-29562-5.2.2.4.3-002"]
def deregisterAs (h : Hss) (r : AsDeregRequest) : Hss × Reply Unit :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      if u.asRegs.any (·.instanceId == r.instanceId) then
        (h.set r.imsUeId.val (fun x =>
          { x with asRegs := x.asRegs.filter (·.instanceId != r.instanceId) }), .noContent)
      else (h, .fail 404 "DATA_NOT_FOUND")

@[req "REQ-29562-5.2.2.4.3-003" "REQ-29562-5.2.2.4.3-004"]
theorem deregisterAs_answers (h : Hss) (r : AsDeregRequest) :
    Answers h.elsewhere h (deregisterAs h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

/-! ## Authorization (clause 5.2.2.5) -/

/-- Content of the `POST` of the `authorize` custom operation: an IMPU. -/
@[req "REQ-29562-5.2.2.5.2-001"]
structure AuthorizationRequest where
  imsUeId : ImpuId
  type : AuthorizationType := .registration
  visitedNetwork : Option String := none
  impi : Option Impi := none
  deriving DecidableEq, Repr

/-- Authorize: 404 for an unknown identity, 403 without the required subscription
data, else 200 with the serving S-CSCF if there is one. -/
def authorize (h : Hss) (r : AuthorizationRequest) : Hss × Reply (Option String) :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      if u.subscribed then (h, .ok (u.scscf.map (·.serverName)))
      else (h, .fail 403 "AUTHORIZATION_REJECTED")

@[req "REQ-29562-5.2.2.5.2-002"]
theorem authorize_rejected (h : Hss) (r : AuthorizationRequest) (u : User) (he : h.elsewhere = none)
    (hu : h.find r.imsUeId.val = some u) (hs : u.subscribed = false) :
    (authorize h r).2.status = 403 ∧ (authorize h r).2.problem.isSome := by
  simp [authorize, serve, he, hu, hs, Reply.fail]

@[req "REQ-29562-5.2.2.5.2-003"]
theorem authorize_ok (h : Hss) (r : AuthorizationRequest) (u : User) (he : h.elsewhere = none)
    (hu : h.find r.imsUeId.val = some u) (hs : u.subscribed = true) :
    (authorize h r).2.status = 200 ∧ (authorize h r).2.body = some (u.scscf.map (·.serverName)) := by
  simp [authorize, serve, he, hu, hs, Reply.ok]

@[req "REQ-29562-5.2.2.5.2-004" "REQ-29562-5.2.2.5.2-005"]
theorem authorize_answers (h : Hss) (r : AuthorizationRequest) :
    Answers h.elsewhere h (authorize h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_ok _

/-! ## S-CSCF restoration information (clauses 5.2.2.6 to 5.2.2.8) -/

/-- Content of the `GET`: an IMPU. -/
@[req "REQ-29562-5.2.2.6.2-001"]
structure RestorationGetRequest where
  imsUeId : ImpuId

/-- Content of the `PUT`: an IMPU and the restoration information of the S-CSCF. -/
@[req "REQ-29562-5.2.2.7.2-001"]
structure RestorationPutRequest where
  imsUeId : ImpuId
  serverName : String
  info : String

/-- Content of the `DELETE`: an IMPU. -/
@[req "REQ-29562-5.2.2.8.2-001"]
structure RestorationDeleteRequest where
  imsUeId : ImpuId
  serverName : String

/-- Only the registered S-CSCF may write or delete the restoration information. -/
def mayRestore (u : User) (serverName : String) : Bool := u.scscf.any (·.serverName == serverName)

def restorationGet (h : Hss) (r : RestorationGetRequest) : Hss × Reply String :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      match u.restoration with
      | none => (h, .fail 404 "DATA_NOT_FOUND")
      | some info => (h, .ok info)

@[req "REQ-29562-5.2.2.6.2-003"]
theorem restorationGet_none (h : Hss) (r : RestorationGetRequest) (u : User) (he : h.elsewhere = none)
    (hu : h.find r.imsUeId.val = some u) (hn : u.restoration = none) :
    (restorationGet h r).2.status = 404 ∧ (restorationGet h r).2.problem.isSome := by
  simp [restorationGet, serve, he, hu, hn, Reply.fail]

/-- After retrieving the restoration information the S-CSCF retrieves the IMS
profile. -/
@[req "REQ-29562-5.2.2.6.2-002"]
def afterRestorationGet (status : Nat) : List Step := if status == 200 then [.profileGet] else []

@[req "REQ-29562-5.2.2.6.2-004" "REQ-29562-5.2.2.6.2-005"]
theorem restorationGet_answers (h : Hss) (r : RestorationGetRequest) :
    Answers h.elsewhere h (restorationGet h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_ok _

/-- Create or update: 403 when not allowed, 201 when new, 200 otherwise. -/
def restorationPut (h : Hss) (r : RestorationPutRequest) : Hss × Reply String :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      if mayRestore u r.serverName then
        let h' := h.set r.imsUeId.val (fun x => { x with restoration := some r.info })
        match u.restoration with
        | none => (h', .created (r.imsUeId.val ++ "/scscf-registration/scscf-restoration-info") r.info)
        | some _ => (h', .ok r.info)
      else (h, .fail 403 "OPERATION_NOT_ALLOWED")

@[req "REQ-29562-5.2.2.7.2-002"]
theorem restorationPut_forbidden (h : Hss) (r : RestorationPutRequest) (u : User)
    (he : h.elsewhere = none) (hu : h.find r.imsUeId.val = some u)
    (hn : mayRestore u r.serverName = false) :
    (restorationPut h r).2.status = 403 ∧ (restorationPut h r).1 = h := by
  simp [restorationPut, serve, he, hu, hn, Reply.fail]

@[req "REQ-29562-5.2.2.7.2-003" "REQ-29562-5.2.2.7.2-004"]
theorem restorationPut_answers (h : Hss) (r : RestorationPutRequest) :
    Answers h.elsewhere h (restorationPut h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _
    | exact Reply.wf_ok _

def restorationDelete (h : Hss) (r : RestorationDeleteRequest) : Hss × Reply Unit :=
  serve h.elsewhere h <|
    match h.find r.imsUeId.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some u =>
      if mayRestore u r.serverName then
        match u.restoration with
        | none => (h, .fail 404 "DATA_NOT_FOUND")
        | some _ => (h.set r.imsUeId.val (fun x => { x with restoration := none }), .noContent)
      else (h, .fail 403 "OPERATION_NOT_ALLOWED")

@[req "REQ-29562-5.2.2.8.2-002" "REQ-29562-5.2.2.8.2-003"]
theorem restorationDelete_errors (h : Hss) (r : RestorationDeleteRequest) (u : User)
    (he : h.elsewhere = none) (hu : h.find r.imsUeId.val = some u) :
    (mayRestore u r.serverName = false → (restorationDelete h r).2.status = 403) ∧
      (mayRestore u r.serverName = true → u.restoration = none →
        (restorationDelete h r).2.status = 404) := by
  constructor <;> intro hm
  · simp [restorationDelete, serve, he, hu, hm, Reply.fail]
  · intro hr
    simp [restorationDelete, serve, he, hu, hm, hr, Reply.fail]

@[req "REQ-29562-5.2.2.8.2-004" "REQ-29562-5.2.2.8.2-005"]
theorem restorationDelete_answers (h : Hss) (r : RestorationDeleteRequest) :
    Answers h.elsewhere h (restorationDelete h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

/-! ## IMS AS information retrieval (clauses 5.2.2.9 and 5.2.2.10) -/

/-- All IMS AS registrations of an IMPU. -/
@[req "REQ-29562-5.2.2.9.2-001"]
def asInfoGet (h : Hss) (u : ImpuId) : Hss × Reply (List AsReg) :=
  serve h.elsewhere h <|
    match h.find u.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some d =>
      if d.asRegs.isEmpty then (h, .fail 404 "CONTEXT_NOT_FOUND") else (h, .ok d.asRegs)

@[req "REQ-29562-5.2.2.9.2-003"]
theorem asInfoGet_none (h : Hss) (u : ImpuId) (d : User) (he : h.elsewhere = none)
    (hu : h.find u.val = some d) (hn : d.asRegs = []) :
    (asInfoGet h u).2.status = 404 ∧ (asInfoGet h u).2.problem.isSome := by
  simp [asInfoGet, serve, he, hu, hn, Reply.fail]

@[req "REQ-29562-5.2.2.9.2-002" "REQ-29562-5.2.2.9.2-004"]
theorem asInfoGet_answers (h : Hss) (u : ImpuId) : Answers h.elsewhere h (asInfoGet h u) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_ok _

/-- One IMS AS registration, identified by the IMPU and the instance. -/
@[req "REQ-29562-5.2.2.10.2-001"]
def asInstanceGet (h : Hss) (u : ImpuId) (instanceId : String) : Hss × Reply AsReg :=
  serve h.elsewhere h <|
    match h.find u.val with
    | none => (h, .fail 404 "USER_NOT_FOUND")
    | some d =>
      match d.asRegs.find? (·.instanceId == instanceId) with
      | none => (h, .fail 404 "DATA_NOT_FOUND")
      | some a => (h, .ok a)

@[req "REQ-29562-5.2.2.10.2-002"]
theorem asInstanceGet_none (h : Hss) (u : ImpuId) (i : String) (d : User) (he : h.elsewhere = none)
    (hu : h.find u.val = some d) (hn : d.asRegs.find? (·.instanceId == i) = none) :
    (asInstanceGet h u i).2.status = 404 ∧ (asInstanceGet h u i).2.problem.isSome := by
  simp [asInstanceGet, serve, he, hu, hn, Reply.fail]

@[req "REQ-29562-5.2.2.10.2-003" "REQ-29562-5.2.2.10.2-004"]
theorem asInstanceGet_answers (h : Hss) (u : ImpuId) (i : String) :
    Answers h.elsewhere h (asInstanceGet h u i) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_ok _

/-! ## IMS AS reassignment notification (clause 5.2.2.11) -/

/-- The IMS AS answers the notification and leaves the HSS once it has no more
sessions for the UE: it then deregisters and clears its subscriptions. -/
def onReassignment (s : AsState) (impu : Impu) (ongoingSessions : Nat) : AsState × Bool :=
  if ongoingSessions == 0 then (asDeregister s impu, true) else (s, false)

/-- The answer to the notification: an empty success, or an error or redirection
with the codes of Table 6.1.5.4-3. -/
@[req "REQ-29562-5.2.2.11.2-001" "REQ-29562-5.2.2.11.2-002"]
theorem reassignment_answer (a : CallbackAnswer) (h : ∀ s c, a = .failure s c → 400 ≤ s) :
    (callbackReply a).WellFormed := callbackReply_wf a h

/-! ## Notifications of the service (clauses 6.1.5.2 to 6.1.5.4) -/

/-- Deregistration and reassignment notifications are sent with `POST`, to the
URI that the consumer gave when it registered. -/
@[req "REQ-29562-6.1.5.2-001" "REQ-29562-6.1.5.3-001" "REQ-29562-6.1.5.4-001"]
theorem note_post (n : Note) : n.method = "post" := by
  cases n <;> rfl

theorem asNotes_uris (u : User) (a : AsReg) :
    (asNotes u a false).map Note.uri = (sameType u a).map (·.callback) := by
  simp [asNotes, Note.uri, Function.comp_def]

/-- The authorization result informs the I-CSCF's choice of S-CSCF. -/
@[req "REQ-29562-6.1.6.1-001"]
def scscfChoice (stored : Option String) (capabilities : List String) : List String :=
  match stored with
  | some s => [s]
  | none => capabilities

end FiveGLean.TS29562.Uecm
