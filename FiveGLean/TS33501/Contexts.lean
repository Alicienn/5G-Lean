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
stay inside the serving network domain. -/
@[req "REQ-33501-6.3.1.2-001" "REQ-33501-6.3.1.3-001"]
def mayTransfer : SecurityData → Destination → Bool
  | .authenticationVector, _ => false
  | .nonCurrentContext, .sameServingNetwork => true
  | .nonCurrentContext, _ => false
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

/-- The 5G security context of a UE per serving network: independent contexts,
one per PLMN, each holding the 5G parameters of both access types. -/
@[req "REQ-33501-6.4.2.1-002"]
structure UePlmnContexts where
  contexts : List (String × SecCtx) := []
  deriving Repr

/-- Each PLMN's context is established by its own primary authentication;
setting one leaves the other PLMNs untouched. -/
@[req "REQ-33501-6.3.2.1-001" "REQ-33501-6.3.2.1-002" "REQ-33501-6.4.2.1-001" "REQ-33501-6.4.2.1-003"]
def UePlmnContexts.establish (s : UePlmnContexts) (plmn : String) (c : SecCtx) :
    UePlmnContexts :=
  ⟨(plmn, c) :: s.contexts.filter (·.1 != plmn)⟩

def UePlmnContexts.get (s : UePlmnContexts) (plmn : String) : Option SecCtx :=
  (s.contexts.find? (·.1 == plmn)).map (·.2)

theorem UePlmnContexts.get_establish (s : UePlmnContexts) (p : String) (c : SecCtx) :
    (s.establish p c).get p = some c := by
  simp [establish, get]

theorem UePlmnContexts.get_establish_other (s : UePlmnContexts) (p q : String) (c : SecCtx)
    (h : p ≠ q) : (s.establish p c).get q = s.get q := by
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

/-- One NAS security context shared by both accesses, with a pair of NAS COUNTs
per access. -/
structure CommonNasContext where
  ksi : Ksi
  kamf : Octets
  algs : Algs
  threeGpp : Tx × Rx
  nonThreeGpp : Tx × Rx
  deriving Repr

/-- The counters used on an access are the stored ones of that access. -/
@[req "REQ-33501-6.3.2.2-005" "REQ-33501-6.3.2.2-006" "REQ-33501-6.3.2.2-007"]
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

/-- A second registration over the other access may skip authentication when a
5G security context is available through the 5G-GUTI, and then uses it directly. -/
@[req "REQ-33501-6.3.2.2-001" "REQ-33501-6.3.2.2-002" "REQ-33501-6.3.2.2-003" "REQ-33501-6.3.2.2-004"]
def amfMaySkipAuthentication (ueAuthenticated contextViaGuti : Bool) : Bool :=
  ueAuthenticated && contextViaGuti

end FiveGLean.TS33501
