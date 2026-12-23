/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 4.4, 6.4.2 and 6.5.2: user identities

Which identity the UE puts in its NAI, how it answers an EAP-AKA identity request, how it keeps
pseudonyms and fast re-authentication identities, and how it checks the access network
identity. The NAI syntax itself is that of TS 23.003 (`FiveGLean.TS23003`).
-/

namespace FiveGLean.TS24302.Identity

open FiveGLean.Spec

/-! ## User identification (4.4.1) -/

/-- The form of the NAI that identifies the user towards the EPC. -/
inductive NaiForm where
  | root | decorated
  deriving DecidableEq, Repr

/-- The root NAI or the decorated NAI: decorated when the selected network is not the home
PLMN. -/
@[req "REQ-24302-4.4.1-001"]
def userNaiForm (selectedIsHome : Bool) : NaiForm := if selectedIsHome then .root else .decorated

/-- The credentials a UE has. -/
structure Credentials where
  imsi : Option String
  /-- The IMSI has been authenticated. -/
  imsiAuthenticated : Bool
  imei : String
  deriving DecidableEq, Repr

/-- The user part of an emergency NAI. -/
inductive EmergencyUser where
  | imsi (s : String)
  /-- The IMEI, with the specific realm of TS 23.003. -/
  | imei (s : String)
  deriving DecidableEq, Repr

/-- The identification for emergency services: the IMSI if the UE has one, otherwise (a UE
without USIM) the IMEI. -/
@[req "REQ-24302-4.4.1-002" "REQ-24302-4.4.1-003"]
def emergencyUser (c : Credentials) : EmergencyUser :=
  match c.imsi with
  | some i => .imsi i
  | none => .imei c.imei

/-- Handover of an emergency session from E-UTRAN to a S2a based HRPD access: the IMEI also
when the IMSI is unauthenticated. -/
@[req "REQ-24302-4.4.1-004"]
def emergencyHandoverHrpdUser (c : Credentials) : EmergencyUser :=
  match c.imsi with
  | some i => if c.imsiAuthenticated then .imsi i else .imei c.imei
  | none => .imei c.imei

/-- The two procedures differ exactly for an unauthenticated IMSI. -/
theorem handover_differs_iff (c : Credentials) :
    emergencyHandoverHrpdUser c ≠ emergencyUser c ↔
      c.imsi.isSome = true ∧ c.imsiAuthenticated = false := by
  obtain ⟨i, a, m⟩ := c
  cases i <;> cases a <;> simp [emergencyHandoverHrpdUser, emergencyUser]

/-! ## HRPD and WiMAX identities (6.6, 6.7) -/

/-- The identity used for EPC access authentication in the HPLMN over HRPD or WiMAX. -/
inductive AccessIdentity where
  | rootNai | emergencyNai | fastReauthentication | pseudonym
  deriving DecidableEq, Repr

/-- The identities the UE and the network use in a HPLMN: the root NAI, and the fast
re-authentication NAI and pseudonym of clause 4.4. -/
@[req "REQ-24302-6.6.2.2-001" "REQ-24302-6.6.2.2-002" "REQ-24302-6.7.2.2-001"
  "REQ-24302-6.7.2.2-002"]
def hplmnIdentities : List AccessIdentity := [.rootNai, .fastReauthentication, .pseudonym]

/-- Emergency services over HRPD in the HPLMN: the root NAI with an authenticated IMSI, the
emergency NAI otherwise, and the temporary identities of clause 4.4.1. -/
@[req "REQ-24302-6.6.3.2-001" "REQ-24302-6.6.3.2-002" "REQ-24302-6.6.3.2-003"
  "REQ-24302-6.6.3.2-004"]
def hrpdEmergencyIdentities (c : Credentials) : List AccessIdentity :=
  let permanent : AccessIdentity :=
    if c.imsi.isSome && c.imsiAuthenticated then .rootNai else .emergencyNai
  [permanent, .fastReauthentication, .pseudonym]

theorem hrpdEmergency_root_iff (c : Credentials) :
    (hrpdEmergencyIdentities c).head? = some .rootNai ↔
      c.imsi.isSome = true ∧ c.imsiAuthenticated = true := by
  unfold hrpdEmergencyIdentities
  by_cases h : (c.imsi.isSome && c.imsiAuthenticated) = true <;> simp_all

/-! ## EAP-AKA identity requests (6.4.2.3) -/

/-- The identity request attribute of EAP-Request/AKA-Identity (or AKA'-Identity). -/
inductive IdRequest where
  | permanent | fullauth | any
  deriving DecidableEq, Repr

/-- The identities the UE holds besides its permanent identity. -/
structure Temporaries where
  fastReauth : Option String
  pseudonym : Option String
  deriving DecidableEq, Repr

/-- The AT_IDENTITY value of the response. -/
inductive Returned where
  | permanent
  | pseudonym (s : String)
  | fastReauth (s : String)
  deriving DecidableEq, Repr

/-- The identity the UE returns in AT_IDENTITY. -/
@[req "REQ-24302-6.4.2.3-004" "REQ-24302-6.4.2.3-005" "REQ-24302-6.4.2.3-006"
  "REQ-24302-6.4.2.3-007"]
def answer (t : Temporaries) : IdRequest → Returned
  | .permanent => .permanent
  | .fullauth => match t.pseudonym with
    | some p => .pseudonym p
    | none => .permanent
  | .any => match t.fastReauth with
    | some f => .fastReauth f
    | none => match t.pseudonym with
      | some p => .pseudonym p
      | none => .permanent

/-- A full authentication request never yields a fast re-authentication identity, and a request
for the permanent identity reveals only that. -/
@[req "REQ-24302-6.4.2.3-008"]
theorem answer_fullauth (t : Temporaries) :
    (∀ f, answer t .fullauth ≠ .fastReauth f) ∧ answer t .permanent = .permanent := by
  refine ⟨fun f => ?_, rfl⟩
  unfold answer
  cases t.pseudonym <;> simp

/-- AT_ANY_ID_REQ: fast re-authentication identity first, then the pseudonym. -/
@[req "REQ-24302-6.4.2.3-009" "REQ-24302-6.4.2.3-010"]
theorem answer_any_prefers (f p : String) :
    answer ⟨some f, some p⟩ .any = .fastReauth f ∧
      answer ⟨none, some p⟩ .any = .pseudonym p := ⟨rfl, rfl⟩

/-- The fast re-authentication identity is used only once: using it removes it. -/
@[req "REQ-24302-6.4.2.3-003"]
def afterUse (t : Temporaries) : Returned → Temporaries
  | .fastReauth _ => { t with fastReauth := none }
  | _ => t

theorem fastReauth_once (t : Temporaries) (q : IdRequest) (f : String)
    (h : answer t q = .fastReauth f) :
    (answer (afterUse t (answer t q)) .any ≠ .fastReauth f) := by
  rw [h]
  unfold afterUse answer
  cases t.pseudonym <;> simp

/-! ## Identity management towards the ePDG (6.5.2.2.2.1) -/

/-- The NAI the UE uses: fast re-authentication, else pseudonym, else permanent. -/
@[req "REQ-24302-6.5.2.2.2.1-001" "REQ-24302-6.5.2.2.2.1-002" "REQ-24302-6.5.2.2.2.1-003"]
def epdgNai (t : Temporaries) : Returned :=
  match t.fastReauth, t.pseudonym with
  | some f, _ => .fastReauth f
  | none, some p => .pseudonym p
  | none, none => .permanent

/-- The identity chosen towards the ePDG is the one `AT_ANY_ID_REQ` would obtain. -/
theorem epdgNai_eq_answer (t : Temporaries) : epdgNai t = answer t .any := by
  unfold epdgNai answer
  cases t.fastReauth <;> cases t.pseudonym <;> rfl

/-- The stored temporary identity fields; a USIM field holding the "deleted" value (username
`FF`) is invalid. -/
inductive Field where
  | valid (username : String)
  | deleted
  deriving DecidableEq, Repr

/-- A field that may be sent. -/
def Field.usable : Field → Option String
  | .valid u => some u
  | .deleted => none

/-- After a successful authentication, a temporary identity that was not renewed in
AT_ENCR_DATA becomes invalid; a renewed one is stored. -/
@[req "REQ-24302-6.5.2.2.2.1-007" "REQ-24302-6.5.2.2.2.1-008" "REQ-24302-6.5.2.2.2.1-009"]
def update (new : Option String) (_old : Field) : Field :=
  match new with
  | some u => .valid u
  | none => .deleted

theorem not_renewed_not_sent (old : Field) : (update none old).usable = none := rfl

theorem renewed_sent (u : String) (old : Field) : (update (some u) old).usable = some u := rfl

/-! ## The AAA side (6.4.3.1, 6.5.2.3.2.1) -/

/-- The mapping the 3GPP AAA server keeps between permanent and temporary identities. -/
structure Mapping where
  pseudonyms : List (String × String)
  reauth : List (String × String)
  deriving DecidableEq, Repr

/-- Records new temporary identities for a permanent identity; the previous ones of the same
user are dropped. -/
@[req "REQ-24302-6.4.3.1-001" "REQ-24302-6.5.2.3.2.1-001" "REQ-24302-6.5.2.3.2.1-002"]
def Mapping.issue (m : Mapping) (user pseudo fast : String) : Mapping :=
  ⟨(pseudo, user) :: m.pseudonyms.filter (·.2 != user),
    (fast, user) :: m.reauth.filter (·.2 != user)⟩

/-- The user a pseudonym belongs to. -/
def Mapping.ofPseudonym (m : Mapping) (p : String) : Option String := m.pseudonyms.lookup p

def Mapping.ofReauth (m : Mapping) (f : String) : Option String := m.reauth.lookup f

theorem Mapping.issue_resolves (m : Mapping) (u p f : String) :
    (m.issue u p f).ofPseudonym p = some u ∧ (m.issue u p f).ofReauth f = some u := by
  simp [Mapping.issue, Mapping.ofPseudonym, Mapping.ofReauth]

/-! ## Access network identity check (6.4.2.4) -/

/-- The outcome of the ANID check: `comparison` of RFC 5448 and the optional decision whether
the access network is authorized (`none` when not performed). -/
@[req "REQ-24302-6.4.2.4.3-004" "REQ-24302-6.4.2.4.4-004" "REQ-24302-6.4.2.4.5-004"
  "REQ-24302-6.4.2.4.6-004"]
def proceed (comparisonOk : Bool) (authorized : Option Bool) : Bool :=
  comparisonOk && authorized.getD true

theorem proceed_requires_comparison (a : Option Bool) : proceed false a = false := rfl

/-- The optional authorization decision: the ANID against preferred or barred lists. -/
@[req "REQ-24302-6.4.2.4.3-002" "REQ-24302-6.4.2.4.3-003" "REQ-24302-6.4.2.4.4-002"
  "REQ-24302-6.4.2.4.4-003"]
def authorizedBy (barred : List String) (anid : String) : Bool := !barred.contains anid

theorem barred_aborts (barred : List String) (anid : String) (h : anid ∈ barred) :
    proceed true (some (authorizedBy barred anid)) = false := by
  simp [proceed, authorizedBy, h]

end FiveGLean.TS24302.Identity
