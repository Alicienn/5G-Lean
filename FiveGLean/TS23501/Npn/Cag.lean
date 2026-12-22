/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Npn.Onboarding

/-!
# TS 23.501: Public Network Integrated NPNs and Closed Access Groups (clause 5.30.3)
-/

namespace FiveGLean.TS23501.Npn

open FiveGLean.Spec

/-- A PNI-NPN is reached with a PLMN subscription; CAG optionally controls access
since slicing does not; credentials may be provisioned remotely. -/
@[req "REQ-23501-5.30.3.1-001" "REQ-23501-5.30.3.1-002" "REQ-23501-5.30.3.1-003"]
def mayAccessPniNpn (plmnSubscription : Bool) : Bool := plmnSubscription

/-- A CAG cell, possibly with a readable name per identifier. -/
@[req "REQ-23501-5.30.3.2-001"]
structure Cell where
  cagCell : Bool
  cagIds : List Nat
  names : List (Nat × String) := []

/-- An entry of the Allowed CAG list with optional time periods. -/
structure AllowedCag where
  id : Nat
  periods : Option (List (Nat × Nat)) := none
  deriving DecidableEq, Repr

/-- The CAG information of one PLMN in the Mobility Restrictions. -/
@[req "REQ-23501-5.30.3.3-001" "REQ-23501-5.30.3.3-002" "REQ-23501-5.30.3.3-003"
  "REQ-23501-5.30.3.3-004"]
structure CagInfo where
  allowed : Option (List AllowedCag)
  cagOnly : Bool := false
  deriving DecidableEq, Repr

/-- Whether an entry is valid at time `t`. -/
def AllowedCag.validAt (e : AllowedCag) (t : Nat) : Bool :=
  e.periods.all (·.any fun p => p.1 ≤ t && t < p.2)

/-- The CAG identifiers currently allowed. -/
def CagInfo.allowedAt (i : CagInfo) (t : Nat) : List Nat :=
  ((i.allowed.getD []).filter (·.validAt t)).map (·.id)

/-- Access of a UE to a cell under its CAG information: a CAG cell needs one of
its identifiers in the valid Allowed CAG list; a non-CAG cell is excluded for
CAG-only UEs. -/
@[req "REQ-23501-5.30.3.4-003" "REQ-23501-5.30.3.4-005" "REQ-23501-5.30.3.4-006"
  "REQ-23501-5.30.3.4-008"]
def accessAllowed (i : CagInfo) (c : Cell) (t : Nat) : Bool :=
  if c.cagCell then c.cagIds.any (i.allowedAt t).contains else !i.cagOnly

/-- The broadcast of a CAG cell keeps out UEs without CAG support. -/
@[req "REQ-23501-5.30.3.4-001"]
def camps (ueSupportsCag : Bool) (c : Cell) : Bool := ueSupportsCag || !c.cagCell

/-- A CAG cell without any allowed identifier is not accessible. -/
theorem cagCell_needs_entry (i c t) (hc : c.cagCell = true) (h : i.allowedAt t = []) :
    accessAllowed i c t = false := by
  simp [accessAllowed, hc, h]

theorem accessAllowed_cag (i c t) (hc : c.cagCell = true) (h : accessAllowed i c t = true) :
    ∃ x ∈ c.cagIds, x ∈ i.allowedAt t := by
  simp only [accessAllowed, hc, ite_true, List.any_eq_true, List.contains_iff_mem] at h
  exact h

/-- The AMF decision on a NAS request: reject with the CAG information and
release the connection. -/
structure CagReject where
  info : CagInfo
  releaseAn : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.30.3.4-007" "REQ-23501-5.30.3.4-009"]
def amfCheck (i : CagInfo) (c : Cell) (t : Nat) : Option CagReject :=
  if accessAllowed i c t then none else some ⟨i, true⟩

/-- A change of the validity evaluation may trigger reselection, and the AMF
updates NG-RAN or releases the connection by operator policy. -/
@[req "REQ-23501-5.30.3.4-002" "REQ-23501-5.30.3.4-004"]
def onValidityChange (before after releasePolicy : Bool) : String :=
  if before == after then "none"
  else if before && releasePolicy then "release" else "update-allowed-cag"

/-- RRC Resume, handover source and target apply the same check against the
Mobility Restrictions; without a list a CAG cell is refused. -/
@[req "REQ-23501-5.30.3.4-010" "REQ-23501-5.30.3.4-011" "REQ-23501-5.30.3.4-012"
  "REQ-23501-5.30.3.4-013"]
def ranAllows (restrictions : Option CagInfo) (c : Cell) (t : Nat) : Bool :=
  match restrictions with
  | some i => accessAllowed i c t
  | none => !c.cagCell

@[req "REQ-23501-5.30.3.4-014" "REQ-23501-5.30.3.4-015"]
theorem no_list_no_cag_cell (c t) (h : c.cagCell = true) : ranAllows none c t = false := by
  simp [ranAllows, h]

/-- The AMF keeps the restrictions of UE and NG-RAN up to date. -/
@[req "REQ-23501-5.30.3.4-016" "REQ-23501-5.30.3.3-007"]
def updateRan (_ : CagInfo) (new : CagInfo) : CagInfo := new

/-- CAG information stored per PLMN: a roaming update touches the serving PLMN
only; the HPLMN at home may update all. -/
@[req "REQ-23501-5.30.3.3-006" "REQ-23501-5.30.3.3-009" "REQ-23501-5.30.3.3-010"
  "REQ-23501-5.30.3.3-011"]
def updateStore (roaming : Bool) (serving : Nat) (store : List (Nat × CagInfo))
    (received : List (Nat × CagInfo)) : List (Nat × CagInfo) :=
  let r := if roaming then received.filter (·.1 == serving) else received
  r ++ store.filter fun p => !(r.map (·.1)).contains p.1

theorem updateStore_roaming_keeps (serving store received plmn) (h : plmn ≠ serving)
    (v : CagInfo) (hm : (plmn, v) ∈ store) : (plmn, v) ∈ updateStore true serving store received := by
  unfold updateStore
  apply List.mem_append_right
  rw [List.mem_filter]
  refine ⟨hm, ?_⟩
  simp [h]

/-- How the UE is given the information: UE Configuration Update after
registration or in the accept, reject, deregistration or service reject. -/
@[req "REQ-23501-5.30.3.3-005" "REQ-23501-5.30.3.3-008"]
inductive CagCarrier where
  | ueConfigurationUpdate
  | registrationAccept
  | registrationReject
  | deregistrationRequest
  | serviceReject
  deriving DecidableEq, Repr

/-! ## Clause 5.30.3.5: limited service -/

/-- A UE may camp on an acceptable CAG cell in limited service state, and select
a PLMN of a CAG or other cell for emergency services. -/
@[req "REQ-23501-5.30.3.5-001" "REQ-23501-5.30.3.5-002"]
def limitedService (operatorAllows emergency : Bool) : Bool := operatorAllows || emergency

end FiveGLean.TS23501.Npn
