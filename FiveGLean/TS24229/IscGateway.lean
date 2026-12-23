/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.Ibcf
import FiveGLean.TS24229.IbcfFunctions

/-!
# TS 24.229 clause 5.13: the ISC gateway function

The border control function between the S-CSCF and an application server. Topology hiding,
IMS-ALG and screening reuse the IBCF definitions.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

@[req "REQ-24229-5.13.1-001" "REQ-24229-5.13.1-002" "REQ-24229-5.13.1-003"]
def iscRole (fromOtherNetwork : Bool) : IbcfRole := ibcfRole fromOtherNetwork

@[req "REQ-24229-5.13.1-004"]
def iscMustLog (policy : Bool) (m : Msg) : Bool := ibcfMustLog policy m

@[req "REQ-24229-5.13.2.2-001" "REQ-24229-5.13.2.2-002" "REQ-24229-5.13.3.2-001"
  "REQ-24229-5.13.3.2-002"]
def iscPriority (supported : Bool) (previous latest : Option Nat) : Nat :=
  ibcfPriority supported previous latest

/-- Towards the AS: the topmost Route entry is replaced by the AS URI and then the URI back to
the gateway, charging function addresses are removed, "fe-identifier" removed. -/
@[req "REQ-24229-5.13.2.3-001" "REQ-24229-5.13.2.3-002" "REQ-24229-5.13.2.3-003"]
def towardsAs (asUri back : String) (vectorPolicy : Bool) (m : Msg) : Msg :=
  let m := stripForExit vectorPolicy m
  let rest := m.headers.eraseP (·.name == "Route")
  { m with headers := hdr "Route" asUri :: hdr "Route" back :: rest }

@[req "REQ-24229-5.13.2.3-004" "REQ-24229-5.13.2.3-005" "REQ-24229-5.13.3.3-010"
  "REQ-24229-5.13.3.3-011"]
def iscSessionRefresh (needed : Bool) : Option String := ibcfSessionRefresh needed

/-- Responses from the AS: removed parameters are reinserted, a type 3 "term-ioi" added by
policy and the stored "fe-identifier" with an own "fe-addr". -/
@[req "REQ-24229-5.13.2.3-006" "REQ-24229-5.13.2.3-007" "REQ-24229-5.13.2.3-008"
  "REQ-24229-5.13.2.3-009"]
def asResponseThroughGateway (removed : List Param) (termIoi : Option String)
    (v : Header) : Header :=
  { v with params := v.params ++ removed ++
      (termIoi.map fun t => [pv "term-ioi" ("Type 3" ++ t)]).getD [] }

@[req "REQ-24229-5.13.2.3-010" "REQ-24229-5.13.2.3-011" "REQ-24229-5.13.2.3-012"]
def iscFeIdentifier (stored : Option String) (own : String) (v : Header) : Header :=
  exitResponseVector stored own v

@[req "REQ-24229-5.13.2.3-013" "REQ-24229-5.13.3.3-019"]
def iscRecurses (code : Nat) : Bool := ibcfRecurses code

@[req "REQ-24229-5.13.2.4-001" "REQ-24229-5.13.3.4-001" "REQ-24229-5.13.3.4-002"
  "REQ-24229-5.13.3.4-003"]
def iscSaveSubsequent (needed : Bool) (m : Msg) : List Header := saveSubsequent needed m

@[req "REQ-24229-5.13.3.4-004"]
def iscSubsequentFromOutside (trusted : Bool) (m : Msg) : Msg :=
  if trusted then m else m.remove "P-Charging-Vector"

@[req "REQ-24229-5.13.2.5-001" "REQ-24229-5.13.2.5-002" "REQ-24229-5.13.2.5-003"
  "REQ-24229-5.13.3.5-001"]
def iscRelease (terminating originating : String) : List Msg :=
  ibcfRelease terminating originating

@[req "REQ-24229-5.13.2.5-004" "REQ-24229-5.13.3.5-002" "REQ-24229-5.13.3.5-003"
  "REQ-24229-5.13.3.5-004"]
def iscReleaseComplete (answers : List Nat) : Bool := releaseComplete answers

/-! ## From the AS (clause 5.13.3) -/

/-- From an untrusted AS charging header fields go. -/
@[req "REQ-24229-5.13.3.3-001" "REQ-24229-5.13.3.3-002" "REQ-24229-5.13.3.3-003"]
def iscAdmit (trusted : Bool) (m : Msg) : Msg :=
  if trusted then m
  else (m.remove "P-Charging-Vector").remove "P-Charging-Function-Addresses"

@[req "REQ-24229-5.13.3.3-004" "REQ-24229-5.13.3.3-005" "REQ-24229-5.13.3.3-006"
  "REQ-24229-5.13.3.3-007"]
def iscPopAndCheck (allowed : Bool) (configured : Option String) (always : Bool) (m : Msg) :
    Msg :=
  let m := { m with headers := m.headers.eraseP (·.name == "Route") }
  privateIndication allowed configured always m

@[req "REQ-24229-5.13.3.3-008" "REQ-24229-5.13.3.3-009"]
def iscSavedForRelease (needed : Bool) (m : Msg) : List Header := savedForRelease needed m

/-- "fe-identifier" at the entry: own "fe-addr" replaces any received one. -/
@[req "REQ-24229-5.13.3.3-012" "REQ-24229-5.13.3.3-013" "REQ-24229-5.13.3.3-014"]
def iscEntryFe (own : String) (v : Header) : Header :=
  { v with params := v.params.filter (·.name != "fe-identifier") ++
      [pv "fe-identifier" ("fe-addr=" ++ own)] }

@[req "REQ-24229-5.13.3.3-015" "REQ-24229-5.13.3.3-016" "REQ-24229-5.13.3.3-017"
  "REQ-24229-5.13.3.3-018"]
def iscResponse (m : Msg) : List String × Msg := entryResponse m

/-! ## Hiding, gateway and screening (clauses 5.13.4 to 5.13.6) -/

/-- As the IBCF, without special treatment of REGISTER. -/
@[req "REQ-24229-5.13.4-001" "REQ-24229-5.13.4-002"]
def iscMustHide (required : Bool) (name : String) : Bool := mustHide required name

@[req "REQ-24229-5.13.5-001"]
def iscContact (required isGruu capabilityTag : Bool) (own contact : String) : String :=
  algContact required isGruu capabilityTag own contact

@[req "REQ-24229-5.13.6-001"]
def iscScreen (dropped : String → Bool) (m : Msg) : Msg := ibcfScreen dropped m

/-! ## Charging data of a request towards the AS -/

/-- What the gateway keeps of the charging header fields. -/
structure IscStored where
  addresses : List String := []
  feIdentifier : Option String := none
  deriving DecidableEq, Repr

/-- Store the charging function addresses and, where the operator applies "fe-identifier",
that parameter; remove it, the parameters the policy drops (or the whole vector) and the
charging function addresses. -/
def iscStripCharging (applyFe dropVector : Bool) (dropped : List String) (m : Msg) :
    IscStored × Msg :=
  let stored : IscStored :=
    { addresses := m.values "P-Charging-Function-Addresses",
      feIdentifier := if applyFe then
        (m.header? "P-Charging-Vector").bind (·.paramValue? "fe-identifier") else none }
  let strip (h : Header) : Header :=
    if h.name == "P-Charging-Vector" then
      { h with params := h.params.filter fun p =>
          !((applyFe && p.name == "fe-identifier") || dropped.contains p.name) }
    else h
  let headers := (m.headers.map strip).filter fun h =>
    !(h.name == "P-Charging-Function-Addresses" ||
      (dropVector && h.name == "P-Charging-Vector"))
  (stored, { m with headers := headers })

@[req "REQ-24229-5.13.2.3-014" "REQ-24229-5.13.2.3-015"]
theorem iscStripCharging_stores (d : Bool) (l : List String) (m : Msg) :
    (iscStripCharging true d l m).1.addresses = m.values "P-Charging-Function-Addresses" ∧
      (iscStripCharging true d l m).1.feIdentifier =
        (m.header? "P-Charging-Vector").bind (·.paramValue? "fe-identifier") := ⟨rfl, rfl⟩

@[req "REQ-24229-5.13.2.3-016" "REQ-24229-5.13.2.3-017"]
theorem iscStripCharging_vector (d : Bool) (l : List String) (m : Msg) :
    ∀ h ∈ (iscStripCharging true d l m).2.headers, h.name = "P-Charging-Vector" →
      d = false ∧ ∀ p ∈ h.params, p.name ≠ "fe-identifier" ∧ p.name ∉ l := by
  intro h hm hn
  simp only [iscStripCharging, List.mem_filter, List.mem_map] at hm
  obtain ⟨⟨a, _, rfl⟩, keep⟩ := hm
  by_cases ha : a.name = "P-Charging-Vector"
  · simp only [ha, beq_self_eq_true, ite_true] at keep ⊢
    refine ⟨by simpa using keep, fun p hp => ?_⟩
    simp only [List.mem_filter, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem,
      decide_eq_false_iff_not] at hp
    exact hp.2
  · rw [ite_eq_right_iff.mpr (fun e => absurd (by simpa using e) ha)] at hn
    exact absurd hn ha

@[req "REQ-24229-5.13.2.3-018"]
theorem iscStripCharging_addresses (a d : Bool) (l : List String) (m : Msg) :
    (iscStripCharging a d l m).2.has "P-Charging-Function-Addresses" = false := by
  simp only [iscStripCharging, Msg.has, List.any_eq_false, List.mem_filter]
  intro h hm e
  simp [e] at hm

end FiveGLean.TS24229
