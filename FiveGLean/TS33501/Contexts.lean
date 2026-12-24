/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.KeyHierarchy
import FiveGLean.TS33501.HomeControl

/-!
# TS 33.501 clause 6.3: security contexts, distribution and multiple registrations

What may travel between SEAFs and serving networks, and the common NAS security
context of a UE registered over 3GPP and non-3GPP access.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security

/-- Security data that a SEAF/AMF may hold. -/
inductive SecurityData where
  | authenticationVector
  | currentContext
  | nonCurrentContext
  | subscriberIdentity
  deriving DecidableEq, Repr

/-- Where the data would go. -/
inductive Destination where
  | sameServingNetwork
  | otherFiveGServingNetwork
  | eps
  deriving DecidableEq, Repr

/-- An authentication vector never travels between SEAFs; non-current contexts
stay inside the serving network domain; no unmodified 5G context goes to EPS
(clause 6.3.1.4). -/
@[req "REQ-33501-6.3.1.2-001" "REQ-33501-6.3.1.3-001"]
def mayTransfer : SecurityData → Destination → Bool
  | .authenticationVector, _ => false
  | .nonCurrentContext, .sameServingNetwork => true
  | .nonCurrentContext, _ => false
  | .currentContext, .eps => false
  | _, _ => true

theorem no_vector_transfer (d : Destination) : mayTransfer .authenticationVector d = false := by
  cases d <;> rfl

/-- After the transfer to the new entity, the old one deletes the data. -/
@[req "REQ-33501-6.3.1.2-002"]
def transferTo (old new : List SecurityData) (x : SecurityData) (d : Destination) :
    List SecurityData × List SecurityData :=
  if mayTransfer x d = true ∧ x ∈ old then (old.filter (· != x), x :: new) else (old, new)

theorem transferred_data_deleted_at_old (old new : List SecurityData) (x : SecurityData)
    (d : Destination) (h : mayTransfer x d = true ∧ x ∈ old) :
    x ∉ (transferTo old new x d).1 ∧ x ∈ (transferTo old new x d).2 := by
  simp [transferTo, h.1, h.2]

/-- Unused vectors received from a legacy MME are dropped. -/
@[req "REQ-33501-6.3.1.4-001"]
def seafAcceptFromEps (received : List SecurityData) : List SecurityData :=
  received.filter (· != .authenticationVector)

theorem eps_vectors_dropped (l : List SecurityData) :
    .authenticationVector ∉ seafAcceptFromEps l := by
  simp [seafAcceptFromEps]

/-- One NAS security context shared by both accesses, with a single set of NAS keys and
algorithms, and a pair of NAS COUNTs for each access. -/
@[req "REQ-33501-6.3.2.2-007"]
structure CommonNasContext where
  ksi : Ksi
  kamf : Octets
  algs : Algs
  threeGpp : Tx × Rx
  nonThreeGpp : Tx × Rx
  deriving Repr

/-- The counters used on an access are the stored ones of that access. -/
@[req "REQ-33501-6.3.2.2-005"]
def CommonNasContext.counts (c : CommonNasContext) : Access → Tx × Rx
  | .threeGpp => c.threeGpp
  | .nonThreeGpp => c.nonThreeGpp

/-- Counting on one access leaves the other access's counters unchanged. -/
def CommonNasContext.setCounts (c : CommonNasContext) (a : Access) (n : Tx × Rx) :
    CommonNasContext :=
  match a with
  | .threeGpp => { c with threeGpp := n }
  | .nonThreeGpp => { c with nonThreeGpp := n }

theorem CommonNasContext.counts_independent (c : CommonNasContext) (n : Tx × Rx) :
    (c.setCounts .threeGpp n).counts .nonThreeGpp = c.counts .nonThreeGpp ∧
      (c.setCounts .nonThreeGpp n).counts .threeGpp = c.counts .threeGpp := ⟨rfl, rfl⟩

/-- The context of a registration over another access: the common one when there is one,
otherwise the fresh one of the first registration. -/
def registrationContext (common : Option CommonNasContext) (fresh : CommonNasContext) :
    CommonNasContext :=
  common.getD fresh

/-- The first registration over any access establishes the common context, and a later
registration, over either access, keeps it instead of establishing another one. -/
@[req "REQ-33501-6.3.2.2-006"]
theorem first_registration_establishes_common (first later : CommonNasContext) :
    registrationContext none first = first ∧
      registrationContext (some (registrationContext none first)) later = first := ⟨rfl, rfl⟩

/-- When a common context is available the UE takes it into use as it is. -/
@[req "REQ-33501-6.3.2.2-004"]
theorem registration_uses_common_context (c fresh : CommonNasContext) :
    registrationContext (some c) fresh = c := rfl

/-- What the AMF holds for a 5G-GUTI: a security context exists only once the UE has been
authenticated (`UePlmnContexts.establish` sets up none otherwise). -/
def amfContextForGuti (held : List (Nat × CommonNasContext)) (guti : Nat) :
    Option CommonNasContext :=
  (held.find? (·.1 == guti)).map (·.2)

/-- On a Registration Request the AMF looks for a context of the 5G-GUTI to check whether
the UE is authenticated, and may skip a new authentication run only when it holds one. -/
@[req "REQ-33501-6.3.2.2-002" "REQ-33501-6.3.2.2-003"]
def amfMaySkipAuthentication (held : List (Nat × CommonNasContext)) (guti : Nat) : Bool :=
  (amfContextForGuti held guti).isSome

/-- The 5G security contexts of a UE, one per PLMN serving network, each with the NAS
parameters of both access types. -/
@[req "REQ-33501-6.4.2.1-002"]
structure UePlmnContexts where
  contexts : List (String × CommonNasContext) := []
  deriving Repr

/-- A context (`result`) is kept per PLMN and leaves the other PLMNs untouched. -/
@[req "REQ-33501-6.3.2.1-001" "REQ-33501-6.4.2.1-001"]
def UePlmnContexts.establish (s : UePlmnContexts) (plmn : String)
    (result : Option CommonNasContext) : UePlmnContexts :=
  match result with
  | none => s
  | some c => ⟨(plmn, c) :: s.contexts.filter (·.1 != plmn)⟩

/-- One primary authentication run: the serving network it was run in, the PLMN whose home
network authenticated the UE, whether it succeeded, and the context it yields. -/
structure PrimaryAuthRun where
  servingPlmn : String
  authenticatingPlmn : String
  succeeded : Bool
  context : CommonNasContext
  deriving Repr

/-- The UE takes a context for a serving network only from a successful primary
authentication with its home PLMN, one run for each context. -/
@[req "REQ-33501-6.3.2.1-002" "REQ-33501-6.4.2.1-003"]
def UePlmnContexts.establishByAuthentication (s : UePlmnContexts) (homePlmn : String)
    (run : PrimaryAuthRun) : UePlmnContexts :=
  if run.succeeded && run.authenticatingPlmn == homePlmn then
    s.establish run.servingPlmn (some run.context)
  else s

def UePlmnContexts.get (s : UePlmnContexts) (plmn : String) : Option CommonNasContext :=
  (s.contexts.find? (·.1 == plmn)).map (·.2)

theorem UePlmnContexts.no_context_without_authentication (s : UePlmnContexts) (p : String) :
    s.establish p none = s := rfl

theorem UePlmnContexts.get_establish (s : UePlmnContexts) (p : String) (c : CommonNasContext) :
    (s.establish p (some c)).get p = some c := by
  simp [establish, get]

theorem UePlmnContexts.get_establish_other (s : UePlmnContexts) (p q : String)
    (r : Option CommonNasContext) (h : p ≠ q) : (s.establish p r).get q = s.get q := by
  cases r with
  | none => rfl
  | some c =>
    have h' : (p == q) = false := by simpa using h
    simp only [establish, get, List.find?_cons, h']
    congr 1
    rw [List.find?_filter]
    congr 1
    funext x
    by_cases e : x.1 == q
    · have : (x.1 != p) = true := by
        simp at e ⊢; rw [e]; exact fun hq => h hq.symm
      simp [e, this]
    · simp [e]

/-- The ME keeps the context of every PLMN on the USIM when it has the 5G parameters
storage, otherwise in the non-volatile memory of the ME. -/
@[req "REQ-33501-6.3.2.1-003" "REQ-33501-6.3.2.1-004"]
def UePlmnContexts.storedIn (usim5g : Bool) (s : UePlmnContexts) : List (String × Storage) :=
  s.contexts.map fun x => (x.1, keyStorage usim5g)

/-- What the home network keeps for a UE: the latest K_AUSF and the accesses over which the
UE is registered. -/
structure HomeUeState where
  kausf : Option Octets
  registered : List Access
  deriving DecidableEq, Repr

/-- Deregistration from one access. -/
def homeDeregister (a : Access) (s : HomeUeState) : HomeUeState :=
  { s with registered := s.registered.filter (· != a) }

/-- The home network keeps the latest K_AUSF when the UE is deregistered from one access
and still registered over another. -/
@[req "REQ-33501-6.3.2.1-006"]
theorem kausf_kept_after_deregistration (a : Access) (s : HomeUeState) :
    (homeDeregister a s).kausf = s.kausf := rfl

end FiveGLean.TS33501
