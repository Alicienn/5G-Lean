/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.401 clause 4.7: EPS bearers, TFTs and bearer level QoS

Computable model of the EPS bearer concept: traffic flow templates (clause
4.7.2), bearer level QoS parameters, ARP and aggregate maximum bit rates
(clause 4.7.3). Packet classification is parametric in the packet type: a
packet filter is any decidable predicate on packets.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Traffic flow templates (clause 4.7.2) -/

/-- A packet filter with its evaluation precedence (lower value is evaluated first). -/
structure PacketFilter (π : Type) where
  precedence : Nat
  matches_ : π → Bool

/-- Allocation and retention priority. Level 1 is the highest priority. -/
structure Arp where
  level : Nat
  preemptCap : Bool
  preemptVuln : Bool
  deriving DecidableEq, Repr

/-- Bearer level QoS parameters. `gbr`/`mbr` (kbit/s) exist for GBR bearers only. -/
structure BearerQos where
  qci : Nat
  arp : Arp
  gbr : Option Nat := none
  mbr : Option Nat := none
  deriving DecidableEq, Repr

/-- An EPS bearer of a PDN connection. An empty filter list means "no TFT assigned". -/
structure EpsBearer (π : Type) where
  ebi : Nat
  isDefault : Bool
  qos : BearerQos
  ulTft : List (PacketFilter π) := []
  dlTft : List (PacketFilter π) := []

variable {π : Type}

/-- A default bearer may also carry a TFT: assigning one is unrestricted. -/
@[req "REQ-23401-4.7.2.1-001"]
def assignTft (b : EpsBearer π) (ul dl : List (PacketFilter π)) : EpsBearer π :=
  { b with ulTft := ul, dlTft := dl }

/-- The filters of all bearers, each tagged with its bearer, in evaluation precedence order. -/
def orderedFilters (sel : EpsBearer π → List (PacketFilter π)) (bs : List (EpsBearer π)) :
    List (PacketFilter π × Nat) :=
  (bs.flatMap fun b => (sel b).map fun f => (f, b.ebi)).mergeSort
    fun a b => a.1.precedence ≤ b.1.precedence

/-- Result of packet classification. -/
inductive Classify where
  | onBearer (ebi : Nat)
  | discard
  deriving DecidableEq, Repr

/-- Evaluate filters in order until a match; otherwise use the first bearer without a
TFT, and discard when every bearer has one. -/
def classify (sel : EpsBearer π → List (PacketFilter π)) (bs : List (EpsBearer π)) (p : π) :
    Classify :=
  match (orderedFilters sel bs).find? fun f => f.1.matches_ p with
  | some f => .onBearer f.2
  | none =>
    match bs.find? fun b => (sel b).isEmpty with
    | some b => .onBearer b.ebi
    | none => .discard

/-- Uplink classification in the UE with the UL TFTs. -/
@[req "REQ-23401-4.7.2.1-004" "REQ-23401-4.7.2.1-005" "REQ-23401-4.7.2.1-006"]
def classifyUl (bs : List (EpsBearer π)) (p : π) : Classify := classify (·.ulTft) bs p

/-- Downlink classification in the PDN GW with the DL TFTs. -/
@[req "REQ-23401-4.7.2.2-001" "REQ-23401-4.7.2.2-002" "REQ-23401-4.7.2.2-003"]
def classifyDl (bs : List (EpsBearer π)) (p : π) : Classify := classify (·.dlTft) bs p

/-- A packet is discarded only if no filter matches and all bearers carry a TFT. -/
theorem classify_discard (sel : EpsBearer π → List (PacketFilter π)) (bs : List (EpsBearer π))
    (p : π) (h : classify sel bs p = .discard) : ∀ b ∈ bs, (sel b).isEmpty = false := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hn
      intro b hb
      simpa using List.find?_eq_none.mp hn b hb

/-- The UE binds each application traffic aggregate to the bearer selected by its TFTs. -/
@[req "REQ-23401-4.7.2.1-002"]
def ueBindApplication {App : Type} (flows : App → List π) (bs : List (EpsBearer π)) (a : App) :
    List Classify := (flows a).map (classifyUl bs)

/-- Content of a Create Dedicated Bearer / Update Bearer Request: every traffic flow
description held by the PDN GW for the bearer is carried. -/
structure FlowInfoMsg (π : Type) where
  ebi : Nat
  ul : List (PacketFilter π)
  dl : List (PacketFilter π)

/-- The PDN GW provides all available traffic flow information. -/
@[req "REQ-23401-4.7.2.1-003"]
def pgwFlowInfo (b : EpsBearer π) : FlowInfoMsg π := ⟨b.ebi, b.ulTft, b.dlTft⟩

/-! ## Default and dedicated bearers -/

/-- QCIs of the standardised Non-GBR resource type (clause 6.1.7.2 of TS 23.203). -/
def QosIsNonGbr (q : BearerQos) : Prop := q.gbr = none ∧ q.mbr = none

instance (q : BearerQos) : Decidable (QosIsNonGbr q) := by unfold QosIsNonGbr; infer_instance

/-- A bearer is well formed if a default bearer is Non-GBR. -/
@[req "REQ-23401-4.7.2.1-017"]
def BearerWf (b : EpsBearer π) : Prop := b.isDefault = true → QosIsNonGbr b.qos

/-- Build the default bearer of a PDN connection; GBR values cannot be attached. -/
def mkDefaultBearer (ebi qci : Nat) (arp : Arp) : EpsBearer π :=
  { ebi, isDefault := true, qos := { qci, arp } }

theorem mkDefaultBearer_wf (ebi qci : Nat) (arp : Arp) :
    BearerWf (mkDefaultBearer (π := π) ebi qci arp) := fun _ => ⟨rfl, rfl⟩

/-- What the access network (E-UTRAN) sees of a bearer. -/
structure RanBearer where
  ebi : Nat
  qos : BearerQos
  deriving DecidableEq, Repr

/-- The access network view does not reveal whether a bearer is default or dedicated. -/
@[req "REQ-23401-4.7.2.1-016"]
def ranView (b : EpsBearer π) : RanBearer := ⟨b.ebi, b.qos⟩

theorem ranView_transparent (b : EpsBearer π) (d : Bool) :
    ranView { b with isDefault := d } = ranView b := rfl

/-! ## QoS negotiation between MME, PCEF and roaming policy -/

/-- Decision of the PCEF on the QoS requested over S11/S5. -/
inductive PcefDecision where
  | accept (q : BearerQos)
  | reject
  deriving DecidableEq, Repr

/-- The PCEF applies the PCRF or local decision to the values received from the MME:
it may keep them, change them, or reject the bearer. -/
@[req "REQ-23401-4.7.2.1-007" "REQ-23401-4.7.2.1-011" "REQ-23401-4.7.2.1-012"]
def pcefApply (policy : BearerQos → PcefDecision) (fromMme : BearerQos) : PcefDecision :=
  policy fromMme

/-- The MME takes the values received on S11 unchanged, also when the PCEF changed them. -/
@[req "REQ-23401-4.7.2.1-008" "REQ-23401-4.7.2.1-013"]
def mmeAdoptS11 (_requested received : BearerQos) : BearerQos := received

/-- In roaming, the MME may apply locally configured ARP, APN-AMBR and QCI values to
those received from the HSS. `cfg` is the identity when nothing is configured. -/
@[req "REQ-23401-4.7.2.1-009"]
def mmeRoamingRemap (roaming : Bool) (cfg : BearerQos × Nat → BearerQos × Nat)
    (hss : BearerQos × Nat) : BearerQos × Nat :=
  if roaming then cfg hss else hss

theorem mmeRoamingRemap_home (cfg) (hss) : mmeRoamingRemap false cfg hss = hss := rfl

/-- The MME may reject values received over a GTP based S8 interface that break the
roaming agreement. -/
@[req "REQ-23401-4.7.2.1-014"]
def mmeCheckRoaming (overS8 : Bool) (complies : BearerQos → Bool) (q : BearerQos) : Bool :=
  !overS8 || complies q

/-- At inter-PLMN mobility the source MME hands the bearer QoS it uses to the target MME. -/
@[req "REQ-23401-4.7.2.1-010"]
def interPlmnContext (bs : List (EpsBearer π)) : List (Nat × BearerQos) :=
  bs.map fun b => (b.ebi, b.qos)

theorem interPlmnContext_complete (bs : List (EpsBearer π)) :
    (interPlmnContext bs).map (·.1) = bs.map (·.ebi) := by
  simp [interPlmnContext, Function.comp_def]

/-- At inter-RAT mobility the MME may map a QCI without standard mapping or unsupported
in the target RAT using local configuration. -/
@[req "REQ-23401-4.7.2.1-015"]
def interRatQci (supported : Nat → Bool) (localMap : Nat → Option Nat) (qci : Nat) : Nat :=
  if supported qci then qci else (localMap qci).getD qci

/-! ## Bearer level QoS parameters (clause 4.7.3) -/

/-- The QoS characteristics of a QCI. -/
structure QciChar where
  gbrType : Bool
  priority : Nat
  delayBudgetMs : Nat
  lossExp : Nat
  deriving DecidableEq, Repr

/-- Operator specific QCI values are mapped to characteristics by the operator;
standardised values take precedence. -/
@[req "REQ-23401-4.7.3-001"]
def qciChar (standard operator : Nat → Option QciChar) (qci : Nat) : Option QciChar :=
  (standard qci).orElse fun _ => operator qci

/-- A higher priority (lower level) request may drop an active bearer only if it has
the pre-emption capability and the victim is pre-emption vulnerable. -/
@[req "REQ-23401-4.7.3-002" "REQ-23401-4.7.3-003"]
def mayPreempt (newArp victim : Arp) : Bool :=
  newArp.preemptCap && victim.preemptVuln && newArp.level < victim.level

theorem mayPreempt_irrefl (a : Arp) : mayPreempt a a = false := by
  simp [mayPreempt]

/-- Parameters that determine user plane packet handling of an established bearer. -/
structure Handling where
  qci : Nat
  gbr : Option Nat
  mbr : Option Nat
  apnAmbr : Nat
  ueAmbr : Nat
  deriving DecidableEq, Repr

/-- Packet handling in eNodeB, S-GW and P-GW: QCI, GBR, MBR and AMBR only, not ARP. -/
@[req "REQ-23401-4.7.3-004"]
def handlingOf (q : BearerQos) (apnAmbr ueAmbr : Nat) : Handling :=
  ⟨q.qci, q.gbr, q.mbr, apnAmbr, ueAmbr⟩

theorem handlingOf_arp_irrelevant (q : BearerQos) (a : Arp) (x y : Nat) :
    handlingOf { q with arp := a } x y = handlingOf q x y := rfl

/-- Transport level packet marking (DSCP) may also use the ARP priority level. -/
@[req "REQ-23401-4.7.3-005"]
def dscp (useArp : Bool) (table : Nat → Option Nat → Nat) (q : BearerQos) : Nat :=
  table q.qci (if useArp then some q.arp.level else none)

/-- Rate shaping: traffic above the limit is discarded. -/
def shape (limit offered : Nat) : Nat := min limit offered

/-- The MBR bounds the rate of a GBR bearer. -/
@[req "REQ-23401-4.7.3-006"]
def gbrBearerRate (q : BearerQos) (offered : Nat) : Nat :=
  match q.mbr with
  | some m => shape m offered
  | none => offered

/-- The APN-AMBR bounds the aggregate of all Non-GBR bearers of one APN (all PDN
connections of that APN); `offered` lists the Non-GBR rates per bearer. -/
@[req "REQ-23401-4.7.3-007"]
def apnRate (apnAmbr : Nat) (offered : List Nat) : Nat := shape apnAmbr offered.sum

/-- The UE-AMBR set by the MME: sum of the APN-AMBRs of all active APNs, capped by the
subscribed UE-AMBR. -/
@[req "REQ-23401-4.7.3-008"]
def ueAmbr (subscribed : Nat) (activeApnAmbr : List Nat) : Nat :=
  min subscribed activeApnAmbr.sum

theorem ueAmbr_le (s : Nat) (l : List Nat) : ueAmbr s l ≤ s ∧ ueAmbr s l ≤ l.sum := by
  unfold ueAmbr; omega

/-- The UE-AMBR bounds the aggregate of all Non-GBR bearers of the UE. -/
@[req "REQ-23401-4.7.3-009"]
def ueRate (limit : Nat) (offered : List Nat) : Nat := shape limit offered.sum

/-- ARP of the default bearer: the subscribed priority level, with capability and
vulnerability set by MME operator policy. The policy should keep the default bearer
non vulnerable. -/
@[req "REQ-23401-4.7.3-010" "REQ-23401-4.7.3-012"]
def defaultArp (subscribedLevel : Nat) (mmeCap : Bool) (mmeVuln : Bool := false) : Arp :=
  ⟨subscribedLevel, mmeCap, mmeVuln⟩

/-- ARP priority level of a dedicated bearer: the subscribed level unless the P-GW
configuration or the PCRF requires another one. -/
@[req "REQ-23401-4.7.3-011"]
def dedicatedArpLevel (subscribedLevel : Nat) (override : Option Nat) : Nat :=
  override.getD subscribedLevel

/-- Test: two bearers, one dedicated video bearer selected by its filter. -/
def demoBearers : List (EpsBearer Nat) :=
  [ mkDefaultBearer 5 9 (defaultArp 8 false),
    { ebi := 6, isDefault := false, qos := { qci := 2, arp := ⟨4, false, true⟩ },
      ulTft := [⟨10, fun p => p == 554⟩], dlTft := [⟨10, fun p => p == 554⟩] } ]

#guard classifyUl demoBearers 554 = .onBearer 6
#guard classifyUl demoBearers 80 = .onBearer 5
#guard classifyDl (demoBearers.drop 1) 80 = .discard
#guard ueAmbr 100 [60, 70] = 100

end FiveGLean.TS23401
