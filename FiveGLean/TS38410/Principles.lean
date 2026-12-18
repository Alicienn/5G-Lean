/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38411.Layer1
import FiveGLean.TS38412.Model
import FiveGLean.TS38414.Model
import FiveGLean.TS38413.Procedure
import FiveGLean.TS38413.ApId

/-!
# TS 38.410: NG general principles

* The NG-RAN node may have several NG access points towards the 5GC, with several NG-C
  and several NG-U logical interfaces; each access point independently fulfils the
  requirements of the NG specifications. `NgNode` is a list of `AccessPoint`s, each with
  its NG-C transport configuration (TS 38.412) and NG-U transport configuration
  (TS 38.414); `conforms` is a conjunction over access points
  (`conforms_cons`, `conforms_append`: no access point's conformance depends on another).
* NAS node selection function (clause 5.7): the AMF is selected from the UE's temporary
  identifier when valid; otherwise the node may use other information. The policy is a
  parameter.
* Clauses 5.9, 6.2 and 6.20 describe capabilities that are NGAP procedures (PWS Failure
  Indication, RRC Inactive Transition Report, UE Radio Capability Info Indication): the
  theorems check that those procedures exist in the NGAP procedure table with the class
  (class 2, initiated by the NG-RAN node) that makes them optional reports.
* `AccessPoint.conforms` is the conjunction of the TS 38.411 layer 1 check, the TS 38.412
  checker of every NG-C interface, the TS 38.414 checker of every NG-U interface and the
  TS 38.413 AP ID table consistency (`AccessPoint.conforms_iff`).
-/

namespace FiveGLean.TS38410

open FiveGLean.Spec

/-! ## NG access points -/

/-- One NG access point: its NG-C logical interfaces (each with its SCTP transport
configuration) and its NG-U logical interfaces (each with its GTP-U transport). -/
structure AccessPoint where
  /-- Layer 1 of the NG interface (TS 38.411). -/
  l1 : TS38411.L1Config := {}
  ngc : List TS38412.Config := []
  ngu : List TS38414.Config := []
  /-- The UE-associated logical connections of each NG-C interface instance as seen by the
  node (TS 38.413, clause 10.6): the NGAP state that the conformance predicate constrains. -/
  ngap : List (List TS38413.Conn) := []

/-- An NG-C interface instance fulfils TS 38.412: no `shall` violation. -/
def ngcOk (c : TS38412.Config) : Bool := (TS38412.shallViolations c).isEmpty

/-- An NG-U interface fulfils TS 38.414: its transport support requirements hold. -/
def nguOk (c : TS38414.Config) : Bool := (TS38414.checkCaps c).isEmpty

/-- Layer 1 fulfils TS 38.411: every O&M function is foreseen (the requirements of
TS 38.411 are `should` items, and conformance here is the strict reading). -/
def l1Ok (c : TS38411.L1Config) : Bool := (TS38411.checkLayer1 c).isEmpty

/-- Boolean form of `TS38413.Consistent`: a local AP ID identifies at most one connection. -/
def apTableOk (tbl : List TS38413.Conn) : Bool :=
  tbl.all fun c => tbl.all fun c' => !(c.loc.isSome && c.loc == c'.loc) || decide (c = c')

theorem apTableOk_consistent (tbl : List TS38413.Conn) (h : apTableOk tbl = true) :
    TS38413.Consistent tbl := by
  intro c hc c' hc' hs he
  simp only [apTableOk, List.all_eq_true] at h
  have := h c hc c' hc'
  rcases hb : c.loc with _ | n
  · simp [hb] at hs
  · simp only [hb, Option.isSome_some, Bool.true_and, ← he, beq_self_eq_true, Bool.not_true,
      Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- An access point fulfils the requirements on its own, whatever the other access
points: TS 38.411 (layer 1), TS 38.412 (each NG-C interface), TS 38.414 (each NG-U
interface) and TS 38.413 (consistent AP ID tables of each NG-C interface instance). Any
number of NG-C and NG-U interfaces is allowed. -/
@[req "REQ-38410-4.1-002" "REQ-38410-4.1-003" "REQ-38410-4.1-004"]
def AccessPoint.conforms (a : AccessPoint) : Bool :=
  l1Ok a.l1 && a.ngc.all ngcOk && a.ngu.all nguOk && a.ngap.all apTableOk

/-- The conjunction over all the specifications covered by an access point. -/
@[req "REQ-38410-4.1-002"]
theorem AccessPoint.conforms_iff (a : AccessPoint) :
    a.conforms = true ↔ l1Ok a.l1 = true ∧ (∀ c ∈ a.ngc, ngcOk c = true) ∧
      (∀ c ∈ a.ngu, nguOk c = true) ∧ (∀ t ∈ a.ngap, apTableOk t = true) := by
  simp [AccessPoint.conforms, and_assoc]

/-- An NG-RAN node: any number of NG access points. -/
@[req "REQ-38410-4.1-001"]
structure NgNode where
  aps : List AccessPoint := []

/-- The node conforms when each of its access points does. -/
@[req "REQ-38410-4.1-002"]
def NgNode.conforms (n : NgNode) : Bool := n.aps.all AccessPoint.conforms

@[req "REQ-38410-4.1-002"]
theorem conforms_cons (a : AccessPoint) (aps : List AccessPoint) :
    NgNode.conforms ⟨a :: aps⟩ = (a.conforms && NgNode.conforms ⟨aps⟩) := rfl

@[req "REQ-38410-4.1-001" "REQ-38410-4.1-002"]
theorem conforms_append (xs ys : List AccessPoint) :
    NgNode.conforms ⟨xs ++ ys⟩ = (NgNode.conforms ⟨xs⟩ && NgNode.conforms ⟨ys⟩) := by
  simp [NgNode.conforms, List.all_append]

/-- Adding NG-C or NG-U interfaces to a conforming access point, each conforming, keeps it
conforming: multiple logical interfaces are not a violation. -/
@[req "REQ-38410-4.1-003" "REQ-38410-4.1-004"]
theorem conforms_more_interfaces (a : AccessPoint) (c : TS38412.Config) (u : TS38414.Config)
    (ha : a.conforms = true) (hc : ngcOk c = true) (hu : nguOk u = true) :
    ({ a with ngc := c :: a.ngc, ngu := u :: a.ngu } : AccessPoint).conforms = true := by
  simp only [AccessPoint.conforms, Bool.and_eq_true, List.all_cons] at ha ⊢
  simp [hc, hu, ha]

/-- The physical layer technology of the interface is a free parameter (TS 38.411): the
verdict does not depend on it. -/
@[req "REQ-38410-8.1-001"]
theorem layer1_technology_free (c : TS38411.L1Config) (t : TS38411.L1Tech) :
    TS38411.checkLayer1 { c with tech := t } = TS38411.checkLayer1 c :=
  TS38411.checkLayer1_tech_irrel c t

/-! ## NAS node selection function (clause 5.7) -/

/-- Identifier of an AMF. -/
abbrev AmfId := Nat

/-- The AMF-selection policy of an NG-RAN node: the AMF identified by a valid temporary
identifier, and the choice from other information (slicing information, onboarding
indication, ...) when the temporary identifier is not assigned yet or no longer valid. -/
structure SelectPolicy (Temp Info : Type) where
  byTemp : Temp → Option AmfId
  byOther : Info → Option AmfId

/-- AMF selection: from the temporary identifier when it is assigned and valid, else (the
node may) from other information. -/
@[req "REQ-38410-5.7-001"]
def selectAmf {Temp Info : Type} (p : SelectPolicy Temp Info) (tmp : Option Temp) (info : Info) :
    Option AmfId :=
  match tmp.bind p.byTemp with
  | some a => some a
  | none => p.byOther info

/-- A valid temporary identifier determines the AMF; other information is not consulted. -/
@[req "REQ-38410-5.7-001"]
theorem selectAmf_temp {Temp Info : Type} (p : SelectPolicy Temp Info) (t : Temp) (info : Info)
    (a : AmfId) (h : p.byTemp t = some a) : selectAmf p (some t) info = some a := by
  simp [selectAmf, h]

/-- Without a valid temporary identifier the policy on other information decides. -/
@[req "REQ-38410-5.7-001"]
theorem selectAmf_other {Temp Info : Type} (p : SelectPolicy Temp Info) (tmp : Option Temp)
    (info : Info) (h : tmp.bind p.byTemp = none) : selectAmf p tmp info = p.byOther info := by
  simp [selectAmf, h]

/-! ## NG-RAN reports to the 5GC (clauses 5.9, 6.2, 6.20) -/

open FiveGLean.TS38413 in
/-- The PWS Failure Indication is an elementary procedure of class 2 (no response): the
NG-RAN node may inform the AMF that PWS operation failed or that areas may be reloaded. -/
@[req "REQ-38410-5.9-001"]
theorem pws_failure_class2 : EP.cls .pwsFailureIndication = .class2 := by decide

open FiveGLean.TS38413 in
/-- The RRC Inactive Transition Report is a class 2 procedure: UE context management may
report the RRC state transition. -/
@[req "REQ-38410-6.2-001"]
theorem rrc_state_report_class2 : EP.cls .rrcInactiveTransitionReport = .class2 := by decide

open FiveGLean.TS38413 in
/-- The Connection Establishment Indication (the AMF provides the UE Radio Capability) and
the UE Radio Capability Info Indication (the NG-RAN node provides it to the AMF) are
elementary procedures, both of class 2. -/
@[req "REQ-38410-6.20-001" "REQ-38410-6.20-002"]
theorem radio_capability_procs_class2 :
    EP.cls .connectionEstablishmentIndication = .class2 ∧
    EP.cls .ueRadioCapabilityInfoIndication = .class2 := by decide

open FiveGLean.TS38413 in
/-- The procedures of the clauses above are in the procedure table. -/
@[req "REQ-38410-5.9-001" "REQ-38410-6.2-001" "REQ-38410-6.20-001" "REQ-38410-6.20-002"]
theorem report_procs_listed :
    EP.pwsFailureIndication ∈ EP.all ∧ EP.rrcInactiveTransitionReport ∈ EP.all ∧
    EP.connectionEstablishmentIndication ∈ EP.all ∧
    EP.ueRadioCapabilityInfoIndication ∈ EP.all := by simp [EP.all]

/-- Reading of REQ-38410-6.20-002 (AMB-6505): what the NG-RAN node does when the Connection
Establishment Indication does not include the UE Radio Capability. -/
inductive RadioCapReading where
  /-- Default: the sentence is a `may`, so the NG-RAN node is free to request the capability
  or not; no behaviour is a violation. -/
  | optional
  /-- Every absent UE Radio Capability triggers the request from the UE (and the UE Radio
  Capability Info Indication to the AMF). -/
  | triggers
  deriving DecidableEq, Repr

/-- Is the behaviour of the NG-RAN node acceptable? `capIncluded`: the Connection
Establishment Indication carried the UE Radio Capability; `requested`: the node requested it
from the UE. -/
@[req "REQ-38410-6.20-001" "REQ-38410-6.20-002"]
def radioCapBehaviourOk (r : RadioCapReading) (capIncluded requested : Bool) : Bool :=
  match r with
  | .optional => true
  | .triggers => capIncluded || requested

/-- The stricter reading only removes behaviours of the permissive one, and a request is
acceptable under both readings whatever the Connection Establishment Indication contained. -/
@[req "REQ-38410-6.20-002"]
theorem radioCap_readings (c q : Bool) :
    (radioCapBehaviourOk .triggers c q = true → radioCapBehaviourOk .optional c q = true) ∧
    (∀ r, q = true → radioCapBehaviourOk r c q = true) := by
  refine ⟨fun _ => rfl, fun r hq => ?_⟩
  cases r <;> simp [radioCapBehaviourOk, hq]

/-! ## Tests -/

#guard radioCapBehaviourOk .optional false false
#guard !radioCapBehaviourOk .triggers false false
#guard radioCapBehaviourOk .triggers false true
#guard radioCapBehaviourOk .triggers true false

private def okNgc : TS38412.Config :=
  { assocs := [{ id := 1 }],
    reservations := [{ assoc := 1, stream := 0, kind := .nonUe },
                     { assoc := 1, stream := 1, kind := .ue },
                     { assoc := 1, stream := 2, kind := .ue }] }

#guard ngcOk okNgc
#guard !ngcOk { okNgc with caps := { sctp := false } }
#guard nguOk {}
#guard (NgNode.mk [{ ngc := [okNgc, okNgc], ngu := [{}, {}, {}] }, { ngc := [okNgc] }]).conforms
#guard !(NgNode.mk [{ ngc := [okNgc] }, { ngu := [{ caps := { gtpu := false } }] }]).conforms
-- layer 1 (TS 38.411) and NGAP (TS 38.413) are part of the conjunction
#guard !(NgNode.mk [{ l1 := { oam := [] } }]).conforms
#guard !(NgNode.mk [{ ngap := [[⟨some 1, some 5⟩, ⟨some 1, some 6⟩]] }]).conforms
#guard (NgNode.mk [{ ngap := [[⟨some 1, some 5⟩, ⟨some 2, some 6⟩]] }]).conforms

private def pol : SelectPolicy Nat String where
  byTemp t := if t < 10 then some t else none
  byOther s := if s == "slice-a" then some 99 else none

#guard selectAmf pol (some 3) "slice-a" == some 3
#guard selectAmf pol (some 30) "slice-a" == some 99
#guard selectAmf pol none "slice-a" == some 99
#guard selectAmf pol none "other" == none

end FiveGLean.TS38410
