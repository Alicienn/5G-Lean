/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.OpsUecm
import FiveGLean.TS29562.OpsSdm
import FiveGLean.TS29562.OpsGbaSdm
import FiveGLean.TS29562.OpsEe
import FiveGLean.TS29562.Sdm
import FiveGLean.TS29562.Uecm

/-!
# TS 29.562: request bodies, query parameters and Initial Filter Criteria

What the descriptions of the operation tables of clause 6 ask of a request, and
the meaning of an Initial Filter Criteria (clauses 6.2.6.1 and 6.2.6.2).
-/

namespace FiveGLean.TS29562

open FiveGLean.Spec FiveGLean.TS29518.Api FiveGLean.TS29562

/-! ## Empty request bodies -/

/-- These operations take no request body. -/
@[req "REQ-29562-6.1.3.3.3.3-003" "REQ-29562-6.1.3.4.3.2-003" "REQ-29562-6.2.3.7.3.1-003" "REQ-29562-6.2.3.9.3.1-003"]
theorem request_empty_0 :
    Uecm.c6_1_3_3_3_3.request = [] ∧ Uecm.c6_1_3_4_3_2.request = [] ∧ Sdm.c6_2_3_7_3_1.request = [] ∧ Sdm.c6_2_3_9_3_1.request = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- These operations take no request body. -/
@[req "REQ-29562-6.2.3.19.3.3-003" "REQ-29562-6.2.3.25.3.1-003" "REQ-29562-6.2.3.30.3.3-003" "REQ-29562-6.4.3.4.3.1-003"]
theorem request_empty_1 :
    Sdm.c6_2_3_19_3_3.request = [] ∧ Sdm.c6_2_3_25_3_1.request = [] ∧ Sdm.c6_2_3_30_3_3.request = [] ∧ GbaSdm.c6_4_3_4_3_1.request = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- These operations take no request body. -/
@[req "REQ-29562-6.6.3.3.3.1-003"]
theorem request_empty_2 :
    Ee.c6_6_3_3_3_1.request = [] :=
  rfl

/-! ## The private identity of a shared public identity -/

/-- A query on a public identity shared by several private identities carries the
`private-identity` query parameter. -/
def privateIdentityOk (shared : Bool) (privateIdentity : Option Impi) : Bool :=
  !shared || privateIdentity.isSome

theorem privateIdentityOk_shared (p : Option Impi) (h : privateIdentityOk true p = true) :
    p.isSome = true := by
  simpa [privateIdentityOk] using h

/-- The operation has the conditional `private-identity` query parameter and a
query of a shared identity without it is refused. -/
def AsksPrivateIdentity (o : Operation) : Prop :=
  o.query.contains ("private-identity", "C") = true ∧
    ∀ p : Option Impi, privateIdentityOk true p = true → p.isSome = true

theorem asksPrivateIdentity {o : Operation} (h : o.query.contains ("private-identity", "C") = true) :
    AsksPrivateIdentity o :=
  ⟨h, privateIdentityOk_shared⟩

@[req "REQ-29562-6.2.3.15.3.1-008" "REQ-29562-6.2.3.16.3.1-010" "REQ-29562-6.2.3.17.3.1-006" "REQ-29562-6.2.3.17.3.2-006"]
theorem privateIdentity_queries_0 :
    AsksPrivateIdentity Sdm.c6_2_3_15_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_16_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_17_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_17_3_2 :=
  ⟨asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl⟩

@[req "REQ-29562-6.2.3.21.3.1-006" "REQ-29562-6.2.3.23.3.1-006" "REQ-29562-6.2.3.24.3.1-006" "REQ-29562-6.2.3.25.3.1-006"]
theorem privateIdentity_queries_1 :
    AsksPrivateIdentity Sdm.c6_2_3_21_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_23_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_24_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_25_3_1 :=
  ⟨asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl⟩

@[req "REQ-29562-6.2.3.25.3.2-005" "REQ-29562-6.2.3.26.3.1-007" "REQ-29562-6.2.3.27.3.1-006" "REQ-29562-6.2.3.28.3.1-006"]
theorem privateIdentity_queries_2 :
    AsksPrivateIdentity Sdm.c6_2_3_25_3_2 ∧ AsksPrivateIdentity Sdm.c6_2_3_26_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_27_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_28_3_1 :=
  ⟨asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl⟩

@[req "REQ-29562-6.2.3.29.3.1-006" "REQ-29562-6.2.3.30.3.1-005" "REQ-29562-6.2.3.30.3.2-009" "REQ-29562-6.2.3.30.3.3-008"]
theorem privateIdentity_queries_3 :
    AsksPrivateIdentity Sdm.c6_2_3_29_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_30_3_1 ∧ AsksPrivateIdentity Sdm.c6_2_3_30_3_2 ∧ AsksPrivateIdentity Sdm.c6_2_3_30_3_3 :=
  ⟨asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl, asksPrivateIdentity rfl⟩

/-! ## The IMPI for the basic MSISDN -/

/-- A query for the basic MSISDN (C-MSISDN) on a public identity shared by several
private identities carries the IMPI (`private-id`). -/
@[req "REQ-29562-6.2.3.3.1-001" "REQ-29562-6.2.3.3.3.1-002"]
def msisdnQueryOk (shared basicRequested : Bool) (privateId : Option Impi) : Bool :=
  !(shared && basicRequested) || privateId.isSome

theorem msisdnQueryOk_shared (p : Option Impi) (h : msisdnQueryOk true true p = true) :
    p.isSome = true := by
  simpa [msisdnQueryOk] using h

theorem msisdn_has_privateId : Sdm.c6_2_3_3_3_1.query.contains ("private-id", "O") = true := rfl

/-! ## The IMS identity of the profile data -/

/-- In the profile data API the `imsUeId` is an IMS public identity. -/
@[req "REQ-29562-A.3-001"]
abbrev ProfileImsUeId := Uecm.ImpuId

/-! ## Initial Filter Criteria (clauses 6.2.6.1 and 6.2.6.2) -/

/-- The SIP request that the criteria are evaluated on. -/
structure SipRequest where
  method : String
  headers : List (String × String) := []
  sdp : List (String × String) := []
  requestUri : String := ""

/-- A Service Point Trigger. -/
inductive Spt where
  | method (name : String)
  | requestUri (uri : String)
  /-- A SIP header; without `content` it is its presence. -/
  | header (name : String) (content : Option String)
  /-- An SDP line; without `content` it is its presence. -/
  | sdpLine (name : String) (content : Option String)

/-- A trigger with its `conditionNegated` flag and group. -/
structure SptItem where
  spt : Spt
  negated : Bool := false
  group : Nat := 0

def Spt.matches (r : SipRequest) : Spt → Bool
  | .method m => r.method == m
  | .requestUri u => r.requestUri == u
  | .header n c => r.headers.any (fun h => h.1 == n && c.all (· == h.2))
  | .sdpLine n c => r.sdp.any (fun h => h.1 == n && c.all (· == h.2))

def SptItem.eval (r : SipRequest) (i : SptItem) : Bool := i.spt.matches r != i.negated

/-- A Trigger Point in conjunctive (`CNF`) or disjunctive (`DNF`) form over the
groups of its triggers. -/
structure TriggerPoint where
  cnf : Bool
  items : List SptItem

def TriggerPoint.groups (t : TriggerPoint) : List Nat := (t.items.map (·.group)).eraseDups

def TriggerPoint.eval (t : TriggerPoint) (r : SipRequest) : Bool :=
  if t.cnf then
    t.groups.all (fun g => t.items.any (fun i => i.group == g && i.eval r))
  else
    t.groups.any (fun g => t.items.all (fun i => i.group != g || i.eval r))

/-- An Initial Filter Criteria: conditions and the Application Server with its
data (default handling). -/
structure Ifc where
  priority : Nat
  /-- Absent: the server is contacted for every request. -/
  trigger : Option TriggerPoint := none
  appServer : String
  /-- Keep the dialog if the server cannot be reached. -/
  sessionContinue : Bool := false

@[req "REQ-29562-6.2.6.1-001" "REQ-29562-A.3-002" "REQ-29562-A.3-003"]
def Ifc.applies (i : Ifc) (r : SipRequest) : Bool := i.trigger.all (·.eval r)

/-- The Application Servers to contact, with their default handling. -/
@[req "REQ-29562-6.2.6.1-002" "REQ-29562-A.3-004"]
def contacted (ifcs : List Ifc) (r : SipRequest) : List (String × Bool) :=
  (ifcs.filter (·.applies r)).map (fun i => (i.appServer, i.sessionContinue))

theorem contacted_applies (ifcs : List Ifc) (r : SipRequest) (i : Ifc) (hi : i ∈ ifcs)
    (ha : i.applies r = true) : (i.appServer, i.sessionContinue) ∈ contacted ifcs r :=
  List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, ha⟩, rfl⟩

theorem contacted_none (r : SipRequest) : contacted [] r = [] := rfl

/-- A negated presence trigger is the absence of the header. -/
theorem negated_header_absent (r : SipRequest) (n : String) :
    SptItem.eval r ⟨.header n none, true, 0⟩ = !(r.headers.any (fun h => h.1 == n)) := by
  simp [SptItem.eval, Spt.matches, Option.all]

end FiveGLean.TS29562
