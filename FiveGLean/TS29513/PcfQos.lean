/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clause 7.3: QoS parameter mapping at the PCF

Tables 7.3.3-1 (per service data flow, N5) and 7.3.3-2 (combination per PCC rule or PDU
session). Table 7.3.2 (Rx) has the same structure with Rx AVP names; its differences are not
modelled separately. Bit rates are in bit/s. Operator, application and codec specific
algorithms are parameters.
-/

namespace FiveGLean.TS29513.PcfQos

open FiveGLean.Spec

/-- A pair of uplink and downlink values. -/
structure Rates where
  ul : Nat
  dl : Nat
  deriving DecidableEq, Repr

/-- The overrides that precede the generic derivation, in the order of the table. -/
structure Overrides (α : Type) where
  operatorPolicy : Option α := none
  application : Option α := none
  codec : Option α := none
  qosReference : Option α := none

/-- The first override that applies. -/
def Overrides.first {α : Type} (o : Overrides α) : Option α :=
  o.operatorPolicy <|> o.application <|> o.codec <|> o.qosReference

/-- The data of one media component entry. -/
structure Component where
  marBwUl : Option Nat := none
  marBwDl : Option Nat := none
  rsBw : Option Nat := none
  rrBw : Option Nat := none
  deriving Repr

/-- The data of one media subcomponent. -/
structure SubComponent where
  rtcp : Bool := false
  removed : Bool := false
  uplinkDescribed : Bool := true
  downlinkDescribed : Bool := true
  marBwUl : Option Nat := none
  marBwDl : Option Nat := none
  mirBwUl : Option Nat := none
  mirBwDl : Option Nat := none
  deriving Repr

/-- The RTCP rate when the subcomponent carries no maximum rate: RS plus RR, else the larger
of 5 % of the component maximum and the single value given, else the operator value. -/
def rtcpRate (rs rr componentMax : Option Nat) (operator : Nat) : Nat :=
  match rs, rr with
  | some s, some r => s + r
  | _, _ =>
    match componentMax with
    | some m => max (m * 5 / 100) ((rs <|> rr).getD 0)
    | none => operator

/-- One direction of Max_DR. -/
def maxRateDir (rtcp described : Bool) (sub comp rs rr : Option Nat) (operator : Nat) : Nat :=
  if !described then 0
  else match sub with
    | some v => v
    | none => if rtcp then rtcpRate rs rr comp operator else comp.getD operator

/-- Max_DR_UL and Max_DR_DL (table 7.3.3-1). `operator` is the operator set value. -/
def maxRate (o : Overrides Rates) (c : Component) (s : SubComponent) (operator : Rates) :
    Rates :=
  match o.first with
  | some r => r
  | none =>
    if s.removed then ⟨0, 0⟩
    else
      ⟨maxRateDir s.rtcp s.uplinkDescribed s.marBwUl c.marBwUl c.rsBw c.rrBw operator.ul,
       maxRateDir s.rtcp s.downlinkDescribed s.marBwDl c.marBwDl c.rsBw c.rrBw operator.dl⟩

/-- A removed flow gets no bandwidth, unless a special policy decides otherwise. -/
theorem maxRate_removed (c : Component) (s : SubComponent) (op : Rates) (h : s.removed = true) :
    maxRate {} c s op = ⟨0, 0⟩ := by
  have : ({} : Overrides Rates).first = none := rfl
  simp [maxRate, this, h]

/-- A direction without a flow description gets no bandwidth. -/
theorem maxRate_undescribed (c : Component) (s : SubComponent) (op : Rates)
    (h : s.uplinkDescribed = false) : (maxRate {} c s op).ul = 0 := by
  have : ({} : Overrides Rates).first = none := rfl
  simp only [maxRate, this]
  split <;> simp [maxRateDir, h]

/-- One direction of the guaranteed rate: the requested minimum, else the operator value, else
the maximum. -/
def guaRateDir (described : Bool) (mir operator : Option Nat) (maximum : Nat) : Nat :=
  if described then (mir <|> operator).getD maximum else 0

/-- Gua_DR_UL and Gua_DR_DL (table 7.3.3-1). `altGbr` is the "gbrUl"/"gbrDl" pair of requested
alternative QoS parameter sets. -/
def guaRate (o : Overrides Rates) (altGbr : Option Rates) (s : SubComponent)
    (operatorUl operatorDl : Option Nat) (maximum : Rates) : Rates :=
  match o.first <|> altGbr with
  | some r => r
  | none =>
    if s.removed then ⟨0, 0⟩
    else ⟨guaRateDir s.uplinkDescribed s.mirBwUl operatorUl maximum.ul,
          guaRateDir s.downlinkDescribed s.mirBwDl operatorDl maximum.dl⟩

/-- NOTE 6 of the table: no guaranteed rate for a non-GBR 5QI. -/
def guaFor (gbr5qi : Bool) (r : Rates) : Option Rates := if gbr5qi then some r else none

/-! ### 5QI and the parameters of alternative QoS sets -/

inductive MediaType where
  | audio | video | application | other
  deriving DecidableEq, Repr

/-- The sources of a 5QI, in the order of precedence of the table. -/
structure FiveQiSources where
  operatorPolicy : Option Nat := none
  mps : Option Nat := none
  mcs : Option Nat := none
  application : Option Nat := none
  flus : Option Nat := none
  codec : Option Nat := none
  qosReference : Option Nat := none
  mediaType : Option MediaType := none
  /-- The choice between 5QI 1 and 2 for "application" media. -/
  applicationVideo : Bool := false

/-- The example 5QI values of the table for the media types. -/
def mediaTypeFiveQi (video : Bool) : MediaType → Nat
  | .audio => 1
  | .video => 2
  | .application => if video then 2 else 1
  | .other => 9

def FiveQiSources.fiveQi (s : FiveQiSources) : Option Nat :=
  s.operatorPolicy <|> s.mps <|> s.mcs <|> s.application <|> s.flus <|> s.codec <|>
    s.qosReference <|> s.mediaType.map (mediaTypeFiveQi s.applicationVideo)

/-- An operator special policy overrides every other source. -/
theorem fiveQi_operator (s : FiveQiSources) (v : Nat) (h : s.operatorPolicy = some v) :
    s.fiveQi = some v := by
  simp [FiveQiSources.fiveQi, h]

/-- Packet delay budget or error rate of an alternative set: the configured value of the
referenced set, else the requested value. -/
def alternativeValue (configured requested : Option Nat) : Option Nat :=
  configured <|> requested

/-- PDU set delay budget, error rate and integrated handling, per direction. -/
def pduSetValue (operator configured requested : Option Nat) : Option Nat :=
  operator <|> configured <|> requested

/-! ### Combination per PCC rule or PDU session, table 7.3.3-2 -/

/-- The sum of the maximum (or guaranteed) rates of the service data flows. -/
def combineRates (l : List Rates) : Rates :=
  ⟨(l.map (·.ul)).sum, (l.map (·.dl)).sum⟩

/-- The 5QI is the one of the flow with the highest operator defined need. -/
def combineFiveQi (need : Nat → Nat) (l : List Nat) : Option Nat :=
  l.foldl (fun acc q => match acc with
    | none => some q
    | some a => some (if need a < need q then q else a)) none

theorem combineRates_append (a b : List Rates) :
    combineRates (a ++ b) =
      ⟨(combineRates a).ul + (combineRates b).ul, (combineRates a).dl + (combineRates b).dl⟩ := by
  simp [combineRates]

theorem combineFiveQi_go (need : Nat → Nat) (l : List Nat) (a : Nat) :
    ∃ r, l.foldl (fun acc q => match acc with
        | none => some q
        | some a => some (if need a < need q then q else a)) (some a) = some r ∧
      r ∈ a :: l ∧ ∀ q ∈ a :: l, need q ≤ need r := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, by simp, by simp⟩
  | cons x t ih =>
    obtain ⟨r, hr, hm, hle⟩ := ih (if need a < need x then x else a)
    refine ⟨r, hr, ?_, ?_⟩
    · rcases List.mem_cons.1 hm with h | h
      · rw [h]
        split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · intro q hq
      have hhead := hle _ List.mem_cons_self
      rcases List.mem_cons.1 hq with rfl | hq
      · refine Nat.le_trans ?_ hhead
        split <;> omega
      rcases List.mem_cons.1 hq with rfl | hq
      · refine Nat.le_trans ?_ hhead
        split <;> omega
      · exact hle q (List.mem_cons_of_mem _ hq)

/-- The combined 5QI is one of the inputs and dominates all of them. -/
theorem combineFiveQi_max (need : Nat → Nat) (a : Nat) (l : List Nat) :
    ∃ r, combineFiveQi need (a :: l) = some r ∧ r ∈ a :: l ∧ ∀ q ∈ a :: l, need q ≤ need r :=
  combineFiveQi_go need l a

/-- ARP sources, in the order of precedence of table 7.3.3-2. -/
structure ArpSources where
  operatorPolicy : Option Nat := none
  mps : Option Nat := none
  mcs : Option Nat := none
  mcptt : Option Nat := none
  mcVideo : Option Nat := none
  application : Option Nat := none
  resPrio : Option Nat := none
  qosReference : Option Nat := none

def ArpSources.arp (s : ArpSources) : Option Nat :=
  s.operatorPolicy <|> s.mps <|> s.mcs <|> s.mcptt <|> s.mcVideo <|> s.application <|>
    s.resPrio <|> s.qosReference

/-- Priority levels 1 to 8 are reserved for services authorized to receive prioritized
treatment. -/
def arpAllowed (prioritized : Bool) (level : Nat) : Bool := prioritized || 8 < level

/-! ### The clause requirements -/

/-- The PCF derives the authorized QoS of a new or modified session from the service
information received over Rx or N5. -/
@[req "REQ-29513-7.3.1-001"]
def authorizedQos (o : Overrides Rates) (c : Component) (subs : List SubComponent)
    (operator : Rates) : Rates :=
  combineRates (subs.map fun s => maxRate o c s operator)

/-- "GMEC": the requested QoS of UEs not identified by address is taken from the UDR. -/
@[req "REQ-29513-7.3.1-002" "REQ-29513-7.3.1-003"]
def gmecRequest {α : Type} (gmec : Bool) (fromAf fromUdr : Option α) : Option α :=
  if gmec then fromAf <|> fromUdr else fromAf

/-- Authorized QoS per flow as derived above, stored by the PCF per ongoing session. -/
@[req "REQ-29513-7.3.3-001" "REQ-29513-7.3.3-002" "REQ-29513-7.3.2-001"
  "REQ-29513-7.3.2-004"]
def sessionStore (flows : List (Nat × Rates)) : Nat → Option Rates := fun i => flows.lookup i

/-- With SIP forking each authorized parameter is the highest requested by an active
response. -/
@[req "REQ-29513-7.3.2-002" "REQ-29513-7.3.2-003"]
def forked (responses : List Rates) : Rates :=
  responses.foldl (fun a r => ⟨max a.ul r.ul, max a.dl r.dl⟩) ⟨0, 0⟩

theorem forked_go (l : List Rates) (a : Rates) :
    let res := l.foldl (fun a r => (⟨max a.ul r.ul, max a.dl r.dl⟩ : Rates)) a
    a.ul ≤ res.ul ∧ a.dl ≤ res.dl ∧ ∀ r ∈ l, r.ul ≤ res.ul ∧ r.dl ≤ res.dl := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    obtain ⟨h1, h2, h3⟩ := ih ⟨max a.ul x.ul, max a.dl x.dl⟩
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, Nat.le_trans (Nat.le_max_left _ _) h2, ?_⟩
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨Nat.le_trans (Nat.le_max_right _ _) h1, Nat.le_trans (Nat.le_max_right _ _) h2⟩
    · exact h3 r hr

theorem forked_dominates (l : List Rates) : ∀ r ∈ l, r.ul ≤ (forked l).ul ∧ r.dl ≤ (forked l).dl :=
  (forked_go l ⟨0, 0⟩).2.2

/-- Combination for a PCC rule and, for the default QoS flow, for the whole PDU session. -/
@[req "REQ-29513-7.3.3-003" "REQ-29513-7.3.3-004" "REQ-29513-7.3.2-005"
  "REQ-29513-7.3.2-006"]
def combinedFor (selected : Nat → Bool) (flows : List (Nat × Rates)) : Rates :=
  combineRates ((flows.filter fun f => selected f.1).map (·.2))

/-- The PCF may raise the authorized QoS for predefined rules without AF sessions. -/
@[req "REQ-29513-7.3.3-005" "REQ-29513-7.3.2-007"]
def withPredefined (dynamic predefined : Rates) : Rates :=
  ⟨dynamic.ul + predefined.ul, dynamic.dl + predefined.dl⟩

theorem le_withPredefined (d p : Rates) :
    d.ul ≤ (withPredefined d p).ul ∧ d.dl ≤ (withPredefined d p).dl :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-! ### Examples -/

#guard maxRate {} { marBwUl := some 41000 } {} ⟨1, 1⟩ == ⟨41000, 1⟩
#guard maxRate {} { marBwUl := some 40000, marBwDl := some 40000 } { rtcp := true } ⟨1, 1⟩
  == ⟨2000, 2000⟩
#guard rtcpRate (some 600) (some 2000) (some 40000) 0 == 2600
#guard rtcpRate (some 3000) none (some 40000) 0 == 3000

end FiveGLean.TS29513.PcfQos
