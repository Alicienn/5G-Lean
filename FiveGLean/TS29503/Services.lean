/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.UeAuth
import FiveGLean.TS29503.OpsNiddau
import FiveGLean.TS29503.OpsMt
import FiveGLean.TS29503.OpsSsau

/-!
# TS 29.503 clauses 5.7 to 5.11: the smaller Nudm services

NIDD authorization, `Nudm_MT`, service specific authorization, SMS delivery
status report and UE identifier translation.
-/

namespace FiveGLean.TS29503.Services

open FiveGLean.Spec
open FiveGLean.TS29503.Ueau (Failure Reply ErrorBody errorBody)

def userNotFound : Failure := ⟨404, "USER_NOT_FOUND"⟩
def dataNotFound : Failure := ⟨404, "DATA_NOT_FOUND"⟩
/-- The `403` cause of a refused authorization: the slice, then the DNN, then the
service type, then the MTC provider or AF. -/
def refusal (snssaiKnown dnnKnown typeKnown : Bool) : Failure :=
  if !snssaiKnown then ⟨403, "SNSSAI_NOT_ALLOWED"⟩
  else if !dnnKnown then ⟨403, "DNN_NOT_ALLOWED"⟩
  else if !typeKnown then ⟨403, "SERVICE_TYPE_NOT_ALLOWED"⟩
  else ⟨403, "MTC_PROVIDER_NOT_ALLOWED"⟩
def authorizationNotFound : Failure := ⟨404, "AUTHORIZATION_NOT_FOUND"⟩

/-- The check on the MTC provider and the AF is made only when one is received. -/
def senderOk (mtc af : Option String) (allowed : Bool) : Bool :=
  if mtc.isSome || af.isSome then allowed else true

/-! ## NIDD authorization (clause 5.7) -/

structure NiddInfo where
  snssai : String
  dnn : String
  mtcProvider : Option String := none
  callback : String
  deriving DecidableEq, Repr

/-- The authorization data of a UE, held by the UDR. -/
structure NiddData where
  allowed : List (String × String)
  validity : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-29503-5.7.2.2.2-003"]
def grantedValidity (requested maximum : Option Nat) : Option Nat :=
  match maximum, requested with
  | none, r => r
  | some m, none => some m
  | some m, some r => some (min r m)

theorem grantedValidity_le (r : Option Nat) (m v : Nat) (h : grantedValidity r (some m) = some v) :
    v ≤ m := by
  cases r <;> simp only [grantedValidity, Option.some.injEq] at h <;> omega

@[req "REQ-29503-5.7.2.2.2-001" "REQ-29503-5.7.2.2.2-002" "REQ-29503-5.7.2.2.2-004"
  "REQ-29503-5.7.2.2.2-005"]
def niddAuthorize (data : Option NiddData) (senderAllowed : Bool) (i : NiddInfo)
    (requested : Option Nat) : Reply (Option Nat) :=
  match data with
  | none => .error userNotFound
  | some d =>
    if !d.allowed.contains (i.snssai, i.dnn) || !senderOk i.mtcProvider none senderAllowed then
      .error (refusal (d.allowed.any (·.1 == i.snssai)) (d.allowed.contains (i.snssai, i.dnn))
        true)
    else .ok (grantedValidity requested d.validity)

theorem niddAuthorize_ok (d : NiddData) (b : Bool) (i : NiddInfo) (r v : Option Nat)
    (h : niddAuthorize (some d) b i r = .ok v) : (i.snssai, i.dnn) ∈ d.allowed := by
  unfold niddAuthorize at h
  simp only at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  simpa using hc.1

/-- The notification of a change of authorization data goes to the stored callback. -/
@[req "REQ-29503-5.7.2.3.2-001" "REQ-29503-5.7.2.2.2-006"]
def failureBody : Failure → ErrorBody := errorBody

/-! ## `Nudm_MT` (clause 5.8) -/

structure UeInfo where
  supi : String
  data : Option String
  location : Option String
  deriving DecidableEq, Repr

@[req "REQ-29503-5.8.2.2.2-001"]
def provideUeInfo (subs : List UeInfo) (supi : String) : Reply String :=
  match (subs.find? (·.supi == supi)).bind (·.data) with
  | some d => .ok d
  | none => .error dataNotFound

@[req "REQ-29503-5.8.2.3.2-001"]
def provideLocation (subs : List UeInfo) (supi : String) : Reply String :=
  match (subs.find? (·.supi == supi)).bind (·.location) with
  | some l => .ok l
  | none => .error dataNotFound

theorem provide_unknown (supi : String) :
    provideUeInfo [] supi = .error dataNotFound ∧
      provideLocation [] supi = .error dataNotFound := ⟨rfl, rfl⟩

@[req "REQ-29503-5.8.2.2.2-002" "REQ-29503-5.8.2.3.2-002"]
def failureBodyMt := failureBody

/-! ## Service specific authorization (clause 5.9) -/

structure ServiceRequest where
  serviceType : String
  snssai : Option String := none
  dnn : Option String := none
  mtcProvider : Option String := none
  afId : Option String := none
  /-- The request targets a group of UEs, by external group identifier. -/
  group : Bool := false
  deriving DecidableEq, Repr

/-- The subscription of the UE, including the group data: each allowed
combination of S-NSSAI, DNN and service type. -/
structure ServiceData where
  supi : String
  internalGroupId : Option String := none
  allowed : List (Option String × Option String × String)
  deriving DecidableEq, Repr

structure Authorization where
  /-- The SUPI, or the internal group identifier mapped from the external one. -/
  target : String
  id : Nat
  deriving DecidableEq, Repr

@[req "REQ-29503-5.9.2.2.2-001" "REQ-29503-5.9.2.2.2-002" "REQ-29503-5.9.2.2.2-003"
  "REQ-29503-5.9.2.2.2-006"]
def serviceAuthorize (data : Option ServiceData) (senderAllowed : Bool) (q : ServiceRequest)
    (nextId : Nat) : Reply Authorization :=
  match data with
  | none => .error userNotFound
  | some d =>
    if !d.allowed.contains (q.snssai, q.dnn, q.serviceType) ||
        !senderOk q.mtcProvider q.afId senderAllowed then
      .error (refusal (d.allowed.any (·.1 == q.snssai)) (d.allowed.any (fun a => a.1 == q.snssai
        && a.2.1 == q.dnn)) (d.allowed.contains (q.snssai, q.dnn, q.serviceType)))
    else
      .ok { target := if q.group then d.internalGroupId.getD d.supi else d.supi, id := nextId }

/-- A successful authorization returns the identifier that a removal quotes. -/
@[req "REQ-29503-5.9.2.2.2-004" "REQ-29503-5.9.2.2.2-005" "REQ-29503-5.9.2.2.2-007"]
theorem serviceAuthorize_ok (d : ServiceData) (b : Bool) (q : ServiceRequest) (n : Nat)
    (a : Authorization) (h : serviceAuthorize (some d) b q n = .ok a) :
    (q.snssai, q.dnn, q.serviceType) ∈ d.allowed ∧ a.id = n := by
  unfold serviceAuthorize at h
  simp only at h
  split at h
  · cases h
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  injection h with h
  subst h
  exact ⟨by simpa using hc.1, rfl⟩

/-- The revocation or change of an authorization, with the reason and the sender. -/
structure AuthUpdate where
  callback : String
  cause : Option String := none
  mtcProvider : Option String := none
  afId : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29503-5.9.2.3.2-001" "REQ-29503-5.9.2.3.2-002"]
def revocationBody (u : AuthUpdate) : List (String × String) :=
  (u.cause.map fun c => ("cause", c)).toList ++
    (u.mtcProvider.map fun c => ("mtcProviderInformation", c)).toList ++
    (u.afId.map fun c => ("afId", c)).toList

/-- A removal quotes the identifier received at creation. -/
@[req "REQ-29503-5.9.2.3.2-004" "REQ-29503-5.9.2.3.2-005" "REQ-29503-5.9.2.3.2-006"]
def serviceRemove (auths : List Authorization) (id : Nat) : Reply (List Authorization × Nat) :=
  if auths.any (·.id == id) then .ok (auths.filter (·.id != id), 204)
  else .error authorizationNotFound

theorem serviceRemove_status (auths r : List Authorization) (id n : Nat)
    (h : serviceRemove auths id = .ok (r, n)) : n = 204 := by
  unfold serviceRemove at h
  split at h
  · injection h with h
    exact (Prod.mk.inj h).2.symm
  · cases h

@[req "REQ-29503-5.9.2.2.2-008" "REQ-29503-5.9.2.3.2-003" "REQ-29503-5.9.2.3.2-007"]
def failureBodyService := failureBody

/-! ## SMS delivery status report (clause 5.10) -/

/-- The report names the UE by GPSI. -/
@[req "REQ-29503-5.10.2.2.2-001"]
def isGpsi (id : String) : Bool := id.startsWith "msisdn-" || id.startsWith "extid-"

#guard isGpsi "msisdn-33612345678"
#guard !isGpsi "imsi-208950000000001"

@[req "REQ-29503-5.10.2.2.2-002" "REQ-29503-5.10.2.2.2-003"]
def smsReportStatus (id : String) (known hasBody : Bool) : Reply Nat :=
  if !isGpsi id || !known then .error userNotFound
  else .ok (if hasBody then 200 else 204)

/-! ## UE identifier translation (clause 5.11) -/

structure Deconceal where
  suci : String
  deriving DecidableEq, Repr

/-- The response carries the SUPI de-concealed from the SUCI of the request. -/
@[req "REQ-29503-5.11.2.2-001" "REQ-29503-5.11.2.2-002" "REQ-29503-5.11.2.2-003"
  "REQ-29503-5.11.2.2-004"]
def deconceal (f : String → Option String) (q : Deconceal) : Reply (Nat × String) :=
  match f q.suci with
  | some supi => .ok (200, supi)
  | none => .error ⟨501, "UNSUPPORTED_PROTECTION_SCHEME"⟩

theorem deconceal_supi (f : String → Option String) (q : Deconceal) (n : Nat) (s : String)
    (h : deconceal f q = .ok (n, s)) : n = 200 ∧ f q.suci = some s := by
  unfold deconceal at h
  split at h
  · rename_i supi hf
    injection h with h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h2
    exact ⟨h1.symm, hf⟩
  · cases h

end FiveGLean.TS29503.Services
