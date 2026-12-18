/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37324.Config
import FiveGLean.Core.LTS

/-!
# TS 37.324 clauses 4 to 5: the SDAP entity

The SDAP entity of one PDU session (clause 4.2.2) is a `Machine`
(`Core/LTS.lean`): a computable function from a state and an input to a new
state and a list of outputs. Inputs are the requests of RRC (establishment,
release, configuration of the DRBs and of the QoS flow to DRB mapping rules,
DRB release), SDAP SDUs from the upper layer and SDAP data PDUs from the lower
layers. Outputs are SDAP PDUs for the lower layers, SDAP SDUs for the upper
layer and indications to NAS.

## Modelling choices

* The QoS flow to DRB mapping rules are a total function `QFI → Option DrbId`
  (`Rules`), so a QoS flow is mapped to at most one DRB by construction
  ("one QoS flow is mapped onto only one DRB at a time in the UL",
  clause 4.2.1). Many flows may share a DRB.
* A sidelink entity (clauses 5.2.3, 5.2.4, 5.5) is the same machine built with
  a sidelink `Mode`: the "PC5 QoS flow" is a `QFI` (PQFI), the SL-DRB is a
  `DrbId`, the SL SDAP data PDU header has the same bits as the UL header
  (`SlHeader.encode_eq`), the header presence of an SL-DRB is its `headerUL`
  flag, and there is no reflective mapping and no RQI.
* The entity ignores every input but `establish` before it is established, and
  inputs that refer to a DRB it does not know: the TS does not say what happens
  then (RRC never does it).
* When there is neither a stored rule nor a default DRB for a QoS flow, UE
  behaviour is undefined (NOTE 1 of clause 5.2.1); the machine reports it with
  the output `ulNoMapping` and sends nothing.
* An empty DL PDU on a DRB with a header cannot be parsed and is dropped.
-/

namespace FiveGLean.TS37324

open FiveGLean.Core FiveGLean.Core.Bytes

/-- The kind of entity: Uu, or NR sidelink with the cast type of its Destination Layer-2 ID. -/
inductive Mode where
  /-- An SDAP entity of a PDU session on Uu. -/
  | uu
  /-- NR sidelink, unicast. -/
  | slUnicast
  /-- NR sidelink, groupcast. -/
  | slGroupcast
  /-- NR sidelink, broadcast. -/
  | slBroadcast
  deriving DecidableEq, Repr

/-- The entity is an NR sidelink entity. -/
def Mode.sidelink : Mode → Bool
  | .uu => false
  | _ => true

/-- End-marker control PDUs are constructed on Uu (clause 5.3.1) and for unicast of NR sidelink
communication only (clause 5.5.1). -/
def Mode.endMarker : Mode → Bool
  | .uu | .slUnicast => true
  | .slGroupcast | .slBroadcast => false

/-- The stored UL QoS flow to DRB mapping rules (clause 5.3). -/
abbrev Rules := QFI → Option DrbId

/-- State of an SDAP entity. -/
structure State where
  /-- The entity exists (clause 5.1.1) and has not been released (5.1.2). -/
  established : Bool
  /-- The DRBs configured by RRC with their header presence. -/
  drbs : List DrbInfo
  /-- The default DRB, when one is configured. -/
  defaultDrb : Option DrbId
  /-- The stored UL QoS flow to DRB mapping rules. -/
  rules : Rules

/-- The state before establishment and after release. -/
def State.init : State := ⟨false, [], none, fun _ => none⟩

/-- The information about a DRB, if RRC configured it. -/
def State.findDrb (s : State) (d : DrbId) : Option DrbInfo := s.drbs.find? (·.drb == d)

/-- The DRB is configured with UL SDAP header (clause 5.2.1). -/
def State.ulHeader (s : State) (d : DrbId) : Bool :=
  match s.findDrb d with
  | some i => i.headerUL
  | none => false

/-- The DRB a UL SDU of a QoS flow is mapped to: the stored rule, else the
default DRB (clause 5.2.1). -/
def State.target (s : State) (q : QFI) : Option DrbId :=
  match s.rules q with
  | some d => some d
  | none => s.defaultDrb

/-- Inputs of the entity. -/
inductive Input where
  /-- RRC requests establishment (clause 5.1.1) with the configuration of the DRBs. -/
  | establish (cfgs : List SdapConfig)
  /-- RRC requests release (clause 5.1.2). -/
  | release
  /-- RRC configures a DRB: its flags, the default DRB, mapping rules to add or release
  (clause 5.3.1). -/
  | configure (cfg : SdapConfig)
  /-- RRC indicates that a DRB is released (clause 5.3.3). -/
  | releaseDrb (drb : DrbId)
  /-- An SDAP SDU of a QoS flow from the upper layer (clause 5.2.1). -/
  | ulSdu (qfi : QFI) (sdu : Bytes)
  /-- An SDAP data PDU from the lower layers, received on a DRB (clause 5.2.2). -/
  | dlPdu (drb : DrbId) (pdu : Bytes)
  /-- An SDAP data PDU received from an MRB (clause 5.2.2, first bullet). -/
  | dlPduMrb (pdu : Bytes)

/-- Outputs of the entity. -/
inductive Output where
  /-- An SDAP PDU submitted to the lower layers on a DRB. -/
  | ulPdu (drb : DrbId) (pdu : Bytes)
  /-- No stored rule and no default DRB: UE behaviour undefined (NOTE 1, clause 5.2.1). -/
  | ulNoMapping (qfi : QFI)
  /-- An SDAP SDU delivered to the upper layer, with the QFI when the header gave it. -/
  | dlSdu (qfi : Option QFI) (sdu : Bytes)
  /-- The NAS layer is informed of the RQI and QFI (clause 5.4). -/
  | nasRqi (qfi : QFI)
  deriving DecidableEq, Repr

/-- The output that submits an end-marker control PDU for `q` on DRB `d`. -/
def endMarkerOut (d : DrbId) (q : QFI) : Output := .ulPdu d (EndMarker.encode ⟨q⟩)

/-! ## Updating the state -/

/-- Store or replace the information of a DRB. -/
def State.setDrb (s : State) (i : DrbInfo) : State :=
  { s with drbs := i :: s.drbs.filter (·.drb != i.drb) }

/-- Remove the stored rule of a QoS flow. -/
def State.dropRule (s : State) (q : QFI) : State :=
  { s with rules := fun x => if x = q then none else s.rules x }

/-- Store the rule `q ↦ d`. -/
def State.putRule (s : State) (q : QFI) (d : DrbId) : State :=
  { s with rules := fun x => if x = q then some d else s.rules x }

/-- Remove every rule that points to DRB `d`. -/
def State.dropDrbRules (s : State) (d : DrbId) : State :=
  { s with rules := fun x => if s.rules x = some d then none else s.rules x }

/-- Clauses 5.3.1 and 5.3.2: the UL mapping rule of `q` becomes `d`. `est` tells
whether the entity had already been established (first bullet of 5.3.1; always
true for the reflective mapping of 5.3.2).
1. no stored rule, entity established and a default DRB configured:
   end-marker for `q` on the default DRB;
2. stored rule different from `d` and its DRB configured with UL header:
   end-marker for `q` on the DRB of the stored rule;
3. store the new rule. -/
-- see AMB-9401, AMB-9404
@[req "REQ-37324-5.3.1-002" "REQ-37324-5.3.1-003" "REQ-37324-5.3.1-004" "REQ-37324-5.3.1-005"
  "REQ-37324-5.3.1-006" "REQ-37324-5.3.1-007" "REQ-37324-5.3.1-008"
  "REQ-37324-5.3.2-003" "REQ-37324-5.3.2-004" "REQ-37324-5.3.2-005" "REQ-37324-5.3.2-006"
  "REQ-37324-5.3.2-007" "REQ-37324-5.3.2-008" "REQ-37324-5.3.2-009"
  "REQ-37324-5.5.1-002" "REQ-37324-5.5.1-003" "REQ-37324-5.5.1-004" "REQ-37324-5.5.1-005"
  "REQ-37324-5.5.1-006" "REQ-37324-5.5.1-007" "REQ-37324-5.5.1-008"]
def State.mapRule (s : State) (est : Bool) (q : QFI) (d : DrbId) : State × List Output :=
  let stored := s.rules q
  let o1 : List Output :=
    match stored, s.defaultDrb with
    | none, some dd => if est then [endMarkerOut dd q] else []
    | _, _ => []
  let o2 : List Output :=
    match stored with
    | some d' => if d' ≠ d ∧ s.ulHeader d' = true then [endMarkerOut d' q] else []
    | none => []
  (s.putRule q d, o1 ++ o2)

/-- `mapRule` where the end-marker control PDUs are constructed only if the mode allows them
(clause 5.5.1: "for unicast of NR sidelink communication"). -/
@[req "REQ-37324-5.5.1-002" "REQ-37324-5.5.1-003" "REQ-37324-5.5.1-004" "REQ-37324-5.5.1-005"
  "REQ-37324-5.5.1-006" "REQ-37324-5.5.1-007"]
def State.mapRuleM (m : Mode) (s : State) (est : Bool) (q : QFI) (d : DrbId) :
    State × List Output :=
  let r := s.mapRule est q d
  (r.1, if m.endMarker then r.2 else [])

theorem State.mapRuleM_fst (m : Mode) (s : State) (est : Bool) (q : QFI) (d : DrbId) :
    (s.mapRuleM m est q d).1 = (s.mapRule est q d).1 := rfl

/-- The default DRB after RRC configured DRB `c.drb` with the flag `defaultDRB` `c.defaultDRB`. -/
def State.updateDefault (s : State) (c : SdapConfig) : State :=
  if c.defaultDRB then { s with defaultDrb := some c.drb }
  else if s.defaultDrb = some c.drb then { s with defaultDrb := none }
  else s

/-- Clause 5.3.1: RRC configures a DRB: record it, update the default DRB, release then
add the mapping rules. -/
@[req "REQ-37324-5.3.1-001" "REQ-37324-5.3.1-009" "REQ-37324-5.3.1-010"
  "REQ-37324-5.5.1-001" "REQ-37324-5.5.1-009" "REQ-37324-5.5.1-010"]
def State.applyConfig (m : Mode) (s : State) (est : Bool) (c : SdapConfig) : State × List Output :=
  let s1 := s.setDrb c.info
  let s2 := s1.updateDefault c
  let s3 := c.mappedQoSFlowsToRelease.foldl State.dropRule s2
  c.mappedQoSFlowsToAdd.foldl
    (fun (p : State × List Output) q =>
      let r := p.1.mapRuleM m est q c.drb
      (r.1, p.2 ++ r.2)) (s3, [])

/-- Clause 5.3.3 (and 5.5.2): remove the DRB and all its mappings. -/
@[req "REQ-37324-5.3.3-001" "REQ-37324-5.3.3-002" "REQ-37324-5.5.2-001" "REQ-37324-5.5.2-002"]
def State.releaseDrb (s : State) (d : DrbId) : State :=
  let s1 := s.dropDrbRules d
  { s1 with drbs := s1.drbs.filter (·.drb != d),
            defaultDrb := if s1.defaultDrb = some d then none else s1.defaultDrb }

/-! ## Transmitting side (clause 5.2.1) -/

/-- Clause 5.2.1: the PDU for an SDU on DRB `d`: with the SDAP header (clause 6.2.2.3, or
6.2.2.4 for an SL-DRB) when the DRB is configured with it, else the SDU itself
(clause 6.2.2.1). -/
@[req "REQ-37324-5.2.1-004" "REQ-37324-5.2.1-005" "REQ-37324-5.2.3-004" "REQ-37324-5.2.3-005"]
def State.ulPduOf (s : State) (q : QFI) (d : DrbId) (sdu : Bytes) : Bytes :=
  if s.ulHeader d = true then UlHeader.encode ⟨q⟩ ++ sdu else sdu

/-- Clause 5.2.1: map the SDU to the DRB of the stored rule or else the default DRB,
construct the PDU and submit it. -/
-- see AMB-9403
@[req "REQ-37324-5.2.1-001" "REQ-37324-5.2.1-002" "REQ-37324-5.2.1-003" "REQ-37324-5.2.1-006"
  "REQ-37324-5.2.3-001" "REQ-37324-5.2.3-002" "REQ-37324-5.2.3-003" "REQ-37324-5.2.3-006"]
def State.stepUl (s : State) (q : QFI) (sdu : Bytes) : State × List Output :=
  match s.target q with
  | none => (s, [.ulNoMapping q])
  | some d => (s, [.ulPdu d (s.ulPduOf q d sdu)])

/-! ## Receiving side (clauses 5.2.2, 5.3.2, 5.4) -/

/-- Clause 5.2.2 and 5.2.4: handle an SDAP data PDU received on DRB `d`. -/
-- see AMB-9402, AMB-9403
@[req "REQ-37324-5.2.2-001" "REQ-37324-5.2.2-002" "REQ-37324-5.2.2-003" "REQ-37324-5.2.2-004"
  "REQ-37324-5.2.2-005" "REQ-37324-5.2.2-006" "REQ-37324-5.2.2-007"
  "REQ-37324-5.3.2-001" "REQ-37324-5.3.2-002" "REQ-37324-5.4-001" "REQ-37324-5.4-002"
  "REQ-37324-5.2.4-001" "REQ-37324-5.2.4-002" "REQ-37324-5.2.4-003" "REQ-37324-5.2.4-004"
  "REQ-37324-6.3.6-001" "REQ-37324-6.3.7-001"]
def State.stepDl (m : Mode) (s : State) (d : DrbId) (pdu : Bytes) : State × List Output :=
  match s.findDrb d with
  | none => (s, [])
  | some info =>
    if m.sidelink then
      if info.headerUL then
        match SlHeader.decode pdu with
        | .ok (h, sdu) => (s, [.dlSdu (some h.pqfi) sdu])
        | .error _ => (s, [])
      else (s, [.dlSdu none pdu])
    else if info.headerDL then
      match DlHeader.decode pdu with
      | .ok (h, sdu) =>
        let r := if h.rdi then s.mapRuleM m true h.qfi d else (s, [])
        let nas : List Output := if h.rqi then [.nasRqi h.qfi] else []
        (r.1, r.2 ++ nas ++ [.dlSdu (some h.qfi) sdu])
      | .error _ => (s, [])
    else (s, [.dlSdu none pdu])

/-! ## The entity as a machine -/

/-- One step of the entity (`m` selects Uu or the NR sidelink variant and its cast type). -/
-- see AMB-9401, AMB-9402, AMB-9403
@[req "REQ-37324-5.1.1-001" "REQ-37324-5.1.1-002" "REQ-37324-5.1.1-003"
  "REQ-37324-5.1.1-004" "REQ-37324-5.1.1-005" "REQ-37324-5.1.1-006"
  "REQ-37324-5.1.2-001" "REQ-37324-5.1.2-002" "REQ-37324-5.1.2-003" "REQ-37324-5.1.2-004"]
def step (m : Mode) (s : State) : Input → State × List Output
  | .establish cfgs =>
    let r := cfgs.foldl
      (fun (p : State × List Output) c =>
        let r := p.1.applyConfig m false c
        (r.1, p.2 ++ r.2)) ({ State.init with established := true }, [])
    r
  | .release => (State.init, [])
  | .configure c => if s.established then s.applyConfig m true c else (s, [])
  | .releaseDrb d => if s.established then (s.releaseDrb d, []) else (s, [])
  | .ulSdu q sdu => if s.established then s.stepUl q sdu else (s, [])
  | .dlPdu d pdu => if s.established then s.stepDl m d pdu else (s, [])
  | .dlPduMrb pdu => if s.established then (s, [.dlSdu none pdu]) else (s, [])

/-- The SDAP entity of a PDU session (or, with `sidelink`, of a Destination Layer-2 ID and
cast type). -/
def machine (m : Mode := .uu) : Machine State Input Output :=
  ⟨State.init, step m⟩

/-- The SL header and the UL header have the same bits. -/
theorem SlHeader.encode_eq (q : QFI) : SlHeader.encode ⟨q⟩ = UlHeader.encode ⟨q⟩ := rfl

/-- Clause 5.5.1: groupcast and broadcast entities never construct end-marker control PDUs
when a mapping rule is configured. -/
theorem mapRuleM_no_endMarker (m : Mode) (hm : m.endMarker = false) (s : State) (est : Bool)
    (q : QFI) (d : DrbId) : (s.mapRuleM m est q d).2 = [] := by
  simp [State.mapRuleM, hm]

/-! ## Several entities in a UE (clause 4.2.2) -/

/-- The SDAP entities of a UE, one per PDU session (or per Destination Layer-2 ID and cast
type), indexed by a session number. -/
abbrev UeState := Nat → State

/-- One entity gets each input; the others are untouched. -/
@[req "REQ-37324-4.2.2-001"]
def ueMachine (m : Mode := .uu) : Machine UeState (Nat × Input) (Nat × Output) where
  init := fun _ => State.init
  step u i :=
    let r := step m (u i.1) i.2
    (fun n => if n = i.1 then r.1 else u n, r.2.map (i.1, ·))

theorem ueMachine_other (sl : Mode) (u : UeState) (i : Nat × Input) (n : Nat) (h : n ≠ i.1) :
    ((ueMachine sl).step u i).1 n = u n := by
  simp [ueMachine, h]

theorem ueMachine_same (sl : Mode) (u : UeState) (i : Nat × Input) :
    ((ueMachine sl).step u i).1 i.1 = (step sl (u i.1) i.2).1 := by
  simp [ueMachine]

/-! ## Theorems -/

section Theorems

variable {sl : Mode} {s : State}

/-- Every UL SDU of an established entity produces exactly one output and leaves the
state unchanged. -/
theorem ulSdu_single_output (h : s.established = true) (q : QFI) (sdu : Bytes) :
    ∃ o, (step sl s (.ulSdu q sdu)).2 = [o] ∧ (step sl s (.ulSdu q sdu)).1 = s := by
  simp only [step, h, ite_true, State.stepUl]
  cases s.target q <;> simp

/-- Clause 5.2.1: the UL SDU of `q` goes to the DRB of the stored rule, else to the default
DRB, and to no other DRB. -/
theorem ulSdu_drb (h : s.established = true) (q : QFI) (sdu : Bytes) (d : DrbId) (pdu : Bytes)
    (ho : Output.ulPdu d pdu ∈ (step sl s (.ulSdu q sdu)).2) :
    s.rules q = some d ∨ (s.rules q = none ∧ s.defaultDrb = some d) := by
  simp only [step, h, ite_true, State.stepUl, State.target] at ho
  cases hr : s.rules q with
  | some d' => simp [hr] at ho; exact Or.inl (by rw [ho.1])
  | none =>
    cases hd : s.defaultDrb with
    | none => simp [hr, hd] at ho
    | some dd => simp [hr, hd] at ho; exact Or.inr ⟨rfl, by rw [ho.1]⟩

/-- A QoS flow has a target DRB unless it has no stored rule and there is no default DRB. -/
theorem target_eq_none_iff (s : State) (q : QFI) :
    s.target q = none ↔ s.rules q = none ∧ s.defaultDrb = none := by
  unfold State.target
  cases s.rules q <;> simp

/-- When the QoS flow has a target DRB the SDU is submitted on exactly that DRB. -/
theorem ulSdu_submitted (h : s.established = true) (q : QFI) (sdu : Bytes) (d : DrbId)
    (ht : s.target q = some d) :
    (step sl s (.ulSdu q sdu)).2 = [.ulPdu d (s.ulPduOf q d sdu)] := by
  simp [step, h, State.stepUl, ht]

/-- Without target the machine reports the undefined case of NOTE 1. -/
theorem ulSdu_undefined (h : s.established = true) (q : QFI) (sdu : Bytes)
    (ht : s.target q = none) : (step sl s (.ulSdu q sdu)).2 = [.ulNoMapping q] := by
  simp [step, h, State.stepUl, ht]

/-- The SDAP header is present exactly when the DRB is configured with UL header. -/
theorem ulPduOf_length_iff (s : State) (q : QFI) (d : DrbId) (sdu : Bytes) :
    (s.ulPduOf q d sdu).length = sdu.length + 1 ↔ s.ulHeader d = true := by
  unfold State.ulPduOf
  by_cases h : s.ulHeader d = true <;> simp [h, UlHeader.encode]

/-- With the header configured, the PDU decodes to the QFI and the SDU. -/
theorem ulPduOf_decode (s : State) (q : QFI) (d : DrbId) (sdu : Bytes)
    (h : s.ulHeader d = true) :
    UlHeader.decode (s.ulPduOf q d sdu) = .ok (⟨q⟩, sdu) := by
  simp only [State.ulPduOf, h, ite_true]
  exact UlHeader.roundTrip ⟨q⟩ sdu

/-- Without the header the PDU is the SDU (figure 6.2.2.1-1). -/
theorem ulPduOf_noHeader (s : State) (q : QFI) (d : DrbId) (sdu : Bytes)
    (h : s.ulHeader d = false) : s.ulPduOf q d sdu = sdu := by
  simp [State.ulPduOf, h]

/-- Header present iff configured, for a UL SDU of an established entity whose DRB is
configured: the submitted PDU has the header exactly when RRC configured it. -/
theorem ulSdu_header_iff (h : s.established = true) (q : QFI) (sdu : Bytes) (d : DrbId)
    (info : DrbInfo) (ht : s.target q = some d) (hi : s.findDrb d = some info) :
    ∃ pdu, (step sl s (.ulSdu q sdu)).2 = [.ulPdu d pdu] ∧
      (pdu.length = sdu.length + 1 ↔ info.headerUL = true) := by
  refine ⟨s.ulPduOf q d sdu, ulSdu_submitted h q sdu d ht, ?_⟩
  rw [ulPduOf_length_iff]
  simp [State.ulHeader, hi]

/-! ### Reflective mapping and end-marker -/

/-- The mapping rule update puts `q ↦ d`, and changes no other rule. -/
theorem mapRule_rules (s : State) (est : Bool) (q : QFI) (d : DrbId) :
    (s.mapRule est q d).1.rules q = some d ∧
    ∀ x, x ≠ q → (s.mapRule est q d).1.rules x = s.rules x := by
  refine ⟨?_, fun x hx => ?_⟩ <;> simp [State.mapRule, State.putRule, *]

/-- The mapping rule update does not change the DRBs, the default DRB or the flags. -/
theorem mapRule_frame (s : State) (est : Bool) (q : QFI) (d : DrbId) :
    (s.mapRule est q d).1.drbs = s.drbs ∧ (s.mapRule est q d).1.defaultDrb = s.defaultDrb ∧
    (s.mapRule est q d).1.established = s.established := by
  simp [State.mapRule, State.putRule]

/-- Clause 5.3.2, second bullet: if the stored rule maps `q` to another DRB `d'` that has the
UL header, an end-marker control PDU for `q` is submitted on `d'`. -/
theorem mapRule_endMarker_old (s : State) (est : Bool) (q : QFI) (d d' : DrbId)
    (hr : s.rules q = some d') (hne : d' ≠ d) (hh : s.ulHeader d' = true) :
    endMarkerOut d' q ∈ (s.mapRule est q d).2 := by
  simp [State.mapRule, hr, hne, hh]

/-- Clause 5.3.2, first bullet: with no stored rule and a default DRB (entity established),
an end-marker control PDU for `q` is submitted on the default DRB. -/
theorem mapRule_endMarker_default (s : State) (q : QFI) (d dd : DrbId)
    (hr : s.rules q = none) (hd : s.defaultDrb = some dd) :
    endMarkerOut dd q ∈ (s.mapRule true q d).2 := by
  simp [State.mapRule, hr, hd]

/-- No end-marker when the rule is unchanged and a rule is already stored. -/
theorem mapRule_unchanged (s : State) (est : Bool) (q : QFI) (d : DrbId)
    (hr : s.rules q = some d) : (s.mapRule est q d).2 = [] := by
  simp [State.mapRule, hr]

/-- An end-marker output is a control PDU for the flow (the D/C bit is 0). -/
theorem endMarkerOut_decode (d : DrbId) (q : QFI) (rest : Bytes) :
    ∃ pdu, endMarkerOut d q = .ulPdu d pdu ∧ EndMarker.decode (pdu ++ rest) = .ok (⟨q⟩, rest) :=
  ⟨_, rfl, EndMarker.roundTrip ⟨q⟩ rest⟩

/-- Reflective mapping correctness (clause 5.3.2, last bullet): a DL SDAP data PDU with
header, RDI = 1 and QFI `q` received on DRB `d` stores `q ↦ d` for the UL. -/
theorem dl_rdi_stores_rule (h : s.established = true) (d : DrbId) (info : DrbInfo)
    (hi : s.findDrb d = some info) (hh : info.headerDL = true) (pdu : Bytes) (hdr : DlHeader)
    (sdu : Bytes) (hd : DlHeader.decode pdu = .ok (hdr, sdu)) (hrdi : hdr.rdi = true) :
    (step .uu s (.dlPdu d pdu)).1.rules hdr.qfi = some d := by
  simp only [step, h, ite_true, State.stepDl, State.mapRuleM, Mode.sidelink, Mode.endMarker, hi, hh, hd, hrdi]
  simp [(mapRule_rules s true hdr.qfi d).1]

/-- The same, in terms of the target: right after such a PDU, every UL SDU of the flow is
mapped to `d`. -/
theorem dl_rdi_ul_follows (h : s.established = true) (d : DrbId) (info : DrbInfo)
    (hi : s.findDrb d = some info) (hh : info.headerDL = true) (pdu : Bytes) (hdr : DlHeader)
    (sdu : Bytes) (hd : DlHeader.decode pdu = .ok (hdr, sdu)) (hrdi : hdr.rdi = true) :
    ((step .uu s (.dlPdu d pdu)).1).target hdr.qfi = some d := by
  simp [State.target, dl_rdi_stores_rule h d info hi hh pdu hdr sdu hd hrdi]

/-- With RDI = 0 the rules are untouched. -/
theorem dl_no_rdi_keeps_rules (h : s.established = true) (d : DrbId) (info : DrbInfo)
    (hi : s.findDrb d = some info) (hh : info.headerDL = true) (pdu : Bytes) (hdr : DlHeader)
    (sdu : Bytes) (hd : DlHeader.decode pdu = .ok (hdr, sdu)) (hrdi : hdr.rdi = false) :
    (step .uu s (.dlPdu d pdu)).1 = s := by
  simp [step, h, State.stepDl, State.mapRuleM, Mode.sidelink, Mode.endMarker, hi, hh, hd, hrdi]

/-- Clause 5.4: RQI = 1 informs NAS of the RQI and QFI. -/
theorem dl_rqi_informs_nas (h : s.established = true) (d : DrbId) (info : DrbInfo)
    (hi : s.findDrb d = some info) (hh : info.headerDL = true) (pdu : Bytes) (hdr : DlHeader)
    (sdu : Bytes) (hd : DlHeader.decode pdu = .ok (hdr, sdu)) (hrqi : hdr.rqi = true) :
    Output.nasRqi hdr.qfi ∈ (step .uu s (.dlPdu d pdu)).2 := by
  simp only [step, h, ite_true, State.stepDl, State.mapRuleM, Mode.sidelink, hi, hh, hd, hrqi]
  cases hrdi : hdr.rdi <;> simp

/-- Clause 5.2.2: the SDU delivered to the upper layer is the rest of the PDU after the
header (always the last output). -/
theorem dl_delivers_sdu (h : s.established = true) (d : DrbId) (info : DrbInfo)
    (hi : s.findDrb d = some info) (hh : info.headerDL = true) (pdu : Bytes) (hdr : DlHeader)
    (sdu : Bytes) (hd : DlHeader.decode pdu = .ok (hdr, sdu)) :
    Output.dlSdu (some hdr.qfi) sdu ∈ (step .uu s (.dlPdu d pdu)).2 := by
  simp only [step, h, ite_true, State.stepDl, State.mapRuleM, Mode.sidelink, hi, hh, hd]
  cases hrdi : hdr.rdi <;> cases hrqi : hdr.rqi <;> simp

/-- Without DL header the whole PDU is the SDU. -/
theorem dl_noHeader_delivers (h : s.established = true) (d : DrbId) (info : DrbInfo)
    (hi : s.findDrb d = some info) (hh : info.headerDL = false) (pdu : Bytes) :
    (step .uu s (.dlPdu d pdu)) = (s, [.dlSdu none pdu]) := by
  simp [step, h, State.stepDl, Mode.sidelink, hi, hh]

/-- Clause 4.2.1: several QoS flows (or PC5 QoS flows) may be mapped onto one DRB (or SL-DRB). -/
@[req "REQ-37324-4.2.1-002" "REQ-37324-4.2.1-004"]
theorem many_flows_one_drb (s : State) (q₁ q₂ : QFI) (d : DrbId) :
    ((s.putRule q₁ d).putRule q₂ d).rules q₁ = some d ∧
    ((s.putRule q₁ d).putRule q₂ d).rules q₂ = some d := by
  by_cases h : q₁ = q₂ <;> simp [State.putRule, h]

/-! ### Invariants -/

/-- RRC configured DRB `d` in this entity. -/
def State.Cfgd (s : State) (d : DrbId) : Prop := ∃ i ∈ s.drbs, i.drb = d

/-- Well-formedness: every stored rule and the default DRB refer to a configured DRB. -/
def State.Wf (s : State) : Prop :=
  (∀ q d, s.rules q = some d → s.Cfgd d) ∧ (∀ d, s.defaultDrb = some d → s.Cfgd d)

theorem foldl_preserve {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) (b : β)
    (hb : P b) (hf : ∀ b a, P b → a ∈ l → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih (f b x) (hf b x hb (List.mem_cons_self ..))
      (fun b' a hb' ha => hf b' a hb' (List.mem_cons_of_mem _ ha))

theorem State.Wf.init : State.init.Wf := by
  constructor <;> intros <;> simp_all [State.init]

theorem State.cfgd_setDrb {s : State} {d : DrbId} (i : DrbInfo) (h : s.Cfgd d) :
    (s.setDrb i).Cfgd d := by
  obtain ⟨j, hj, hd⟩ := h
  by_cases e : i.drb = d
  · exact ⟨i, by simp [State.setDrb], e⟩
  · refine ⟨j, ?_, hd⟩
    simp only [State.setDrb, List.mem_cons, List.mem_filter]
    exact Or.inr ⟨hj, by simp only [bne_iff_ne, ne_eq]; rw [hd]; exact fun h => e h.symm⟩

theorem State.cfgd_setDrb_self (s : State) (i : DrbInfo) : (s.setDrb i).Cfgd i.drb :=
  ⟨i, by simp [State.setDrb], rfl⟩

theorem State.Wf.mapRule {s : State} (hw : s.Wf) {d : DrbId} (hd : s.Cfgd d) (est : Bool)
    (q : QFI) : (s.mapRule est q d).1.Wf := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨fun x e hx => ?_, fun e hx => ?_⟩
  · simp only [State.mapRule, State.putRule] at hx ⊢
    split at hx
    · cases hx; exact hd
    · exact h1 _ _ hx
  · exact h2 _ hx

theorem State.Wf.dropRule {s : State} (hw : s.Wf) (q : QFI) : (s.dropRule q).Wf := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨fun x e hx => ?_, h2⟩
  simp only [State.dropRule] at hx
  split at hx
  · cases hx
  · exact h1 _ _ hx

theorem State.updateDefault_frame (s : State) (c : SdapConfig) :
    (s.updateDefault c).drbs = s.drbs ∧ (s.updateDefault c).rules = s.rules ∧
    (s.updateDefault c).established = s.established := by
  unfold State.updateDefault; split <;> (try split) <;> simp

theorem foldl_dropRule_frame (l : List QFI) (b : State) :
    (l.foldl State.dropRule b).drbs = b.drbs ∧ (l.foldl State.dropRule b).established = b.established
    ∧ (l.foldl State.dropRule b).defaultDrb = b.defaultDrb := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [(ih _).1, (ih _).2.1, (ih _).2.2]; simp [State.dropRule]

theorem State.Wf.applyConfig {s : State} (hw : s.Wf) (m : Mode) (est : Bool) (c : SdapConfig) :
    (s.applyConfig m est c).1.Wf := by
  obtain ⟨h1, h2⟩ := hw
  have w1 : (s.setDrb c.info).Wf :=
    ⟨fun q d h => State.cfgd_setDrb _ (h1 q d h), fun d h => State.cfgd_setDrb _ (h2 d h)⟩
  have hc : (s.setDrb c.info).Cfgd c.drb := State.cfgd_setDrb_self s c.info
  obtain ⟨f1, f2, _⟩ := State.updateDefault_frame (s.setDrb c.info) c
  have w2 : ((s.setDrb c.info).updateDefault c).Wf := by
    refine ⟨fun q d h => ?_, fun d h => ?_⟩
    · rw [f2] at h; unfold State.Cfgd; rw [f1]; exact w1.1 q d h
    · unfold State.Cfgd; rw [f1]
      unfold State.updateDefault at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact hc
      · split at h
        · simp at h
        · exact w1.2 d h
  have hc2 : ((s.setDrb c.info).updateDefault c).Cfgd c.drb := by rw [State.Cfgd, f1]; exact hc
  have w3 := foldl_preserve (fun x => x.Wf) State.dropRule c.mappedQoSFlowsToRelease _ w2
    (fun b a hb _ => hb.dropRule a)
  have hc3 : (c.mappedQoSFlowsToRelease.foldl State.dropRule
      ((s.setDrb c.info).updateDefault c)).Cfgd c.drb := by
    unfold State.Cfgd; rw [(foldl_dropRule_frame _ _).1]; exact hc2
  unfold State.applyConfig
  exact (foldl_preserve (fun p : State × List Output => p.1.Wf ∧ p.1.Cfgd c.drb)
    (fun (p : State × List Output) q =>
      let r := p.1.mapRuleM m est q c.drb
      (r.1, p.2 ++ r.2)) c.mappedQoSFlowsToAdd _ ⟨w3, hc3⟩
    (fun b a hb _ => by
      refine ⟨(State.mapRuleM_fst m _ est a c.drb) ▸ hb.1.mapRule hb.2 est a, ?_⟩
      obtain ⟨i, hi, e⟩ := hb.2
      exact ⟨i, by rw [State.mapRuleM_fst, (mapRule_frame b.1 est a c.drb).1]; exact hi, e⟩)).1

theorem State.Wf.releaseDrb {s : State} (hw : s.Wf) (d : DrbId) : (s.releaseDrb d).Wf := by
  obtain ⟨h1, h2⟩ := hw
  have keep : ∀ d', d' ≠ d → s.Cfgd d' → (s.releaseDrb d).Cfgd d' := by
    intro d' hne ⟨i, hi, e⟩
    refine ⟨i, ?_, e⟩
    simp only [State.releaseDrb, State.dropDrbRules, List.mem_filter]
    exact ⟨hi, by simpa [e] using hne⟩
  refine ⟨fun q e hx => ?_, fun e hx => ?_⟩
  · simp only [State.releaseDrb, State.dropDrbRules] at hx
    split at hx
    · cases hx
    · rename_i hne
      exact keep e (fun h => hne (by rw [h] at hx; exact hx)) (h1 _ _ hx)
  · simp only [State.releaseDrb, State.dropDrbRules] at hx
    by_cases hc : s.defaultDrb = some d
    · simp [hc] at hx
    · simp only [hc, ite_false] at hx
      exact keep e (fun h => hc (by rw [h] at hx; exact hx)) (h2 _ hx)

/-- The machine preserves well-formedness: from the initial state, every stored rule and the
default DRB refer to a configured DRB. -/
theorem step_wf (s : State) (hw : s.Wf) (i : Input) : (step sl s i).1.Wf := by
  cases i with
  | establish cfgs =>
    exact (foldl_preserve (fun p : State × List Output => p.1.Wf)
      (fun (p : State × List Output) c =>
        let r := p.1.applyConfig sl false c
        (r.1, p.2 ++ r.2)) cfgs _ State.Wf.init
      (fun b a hb _ => hb.applyConfig sl false a))
  | release => exact State.Wf.init
  | configure c => simp only [step]; split; exact hw.applyConfig sl true c; exact hw
  | releaseDrb d => simp only [step]; split; exact hw.releaseDrb d; exact hw
  | ulSdu q sdu =>
    simp only [step]; split
    · unfold State.stepUl; cases s.target q <;> exact hw
    · exact hw
  | dlPdu d pdu =>
    simp only [step]; split
    · unfold State.stepDl
      cases hf : s.findDrb d with
      | none => exact hw
      | some info =>
        have hcf : s.Cfgd d := by
          have hj := List.mem_of_find?_eq_some hf
          have hjd := List.find?_some hf
          exact ⟨info, hj, by simpa using hjd⟩
        simp only
        split
        · split
          · split <;> exact hw
          · exact hw
        · split
          · split
            · simp only; split
              · rw [State.mapRuleM_fst]; exact hw.mapRule hcf true _
              · exact hw
            · exact hw
          · exact hw
    · exact hw
  | dlPduMrb pdu => simp only [step]; split <;> exact hw

/-- Well-formedness holds in every reachable state. -/
theorem machine_wf (sl : Mode) : (machine sl).Stable State.Wf := fun s i hw => step_wf s hw i

/-! ### Establishment and release -/

/-- Clause 5.1.1: after an establishment request the entity is established. -/
theorem establish_established (s : State) (cfgs : List SdapConfig) :
    (step sl s (.establish cfgs)).1.established = true := by
  simp only [step]
  refine foldl_preserve (fun p : State × List Output => p.1.established = true) _ cfgs _ rfl ?_
  intro b a hb _
  simp only
  unfold State.applyConfig
  simp only
  refine (foldl_preserve (fun p : State × List Output => p.1.established = true) _ a.mappedQoSFlowsToAdd _ ?_ ?_)
  · rw [(foldl_dropRule_frame _ _).2.1, (State.updateDefault_frame _ _).2.2]; exact hb
  · intro b' a' hb' _
    simp only
    rw [State.mapRuleM_fst, (mapRule_frame b'.1 _ a' _).2.2]; exact hb'

/-- Clause 5.1.2: release removes the entity and everything it stored. -/
theorem release_init (s : State) : (step sl s .release) = (State.init, []) := rfl

end Theorems

end FiveGLean.TS37324
