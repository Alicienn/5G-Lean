/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RandomAccess

/-!
# TS 38.321 clause 5.1.1a: which prioritization applies, from configuration and upper layers

`RaPrioSources` holds prioritization entries that already passed the conditions of clause
5.1.1a. This module computes them from what RRC configures for the selected carrier
(`RaPrioEntries`) and what upper layers provide (an NSAG-ID and Access Identities), and states
the clause on that basis: "initiated for reconfiguration with sync or SCG activation" is
`raDedicatedInit`, "provided by upper layers with" is a test on the values provided.
-/

namespace FiveGLean.TS38321

/-- The `ra-Prioritization`-like entries that RRC configures for the selected carrier and RA
type (the `TwoStep` ones for 2-step RA). -/
structure RaPrioEntries where
  /-- `ra-Prioritization` in `beamFailureRecoveryConfig`. -/
  bfr : Option RaPrio := none
  /-- `ra-Prioritization` in `rach-ConfigDedicated`. -/
  dedicated : Option RaPrio := none
  /-- `ra-PrioritizationForSlicing`, by NSAG-ID. -/
  slicing : List (Nat × RaPrio) := []
  /-- `ra-Prioritization` of `ra-PrioritizationForAccessIdentity`. -/
  accessIdentity : Option RaPrio := none
  /-- The bits of `ra-PrioritizationForAI` for Access Identity 1 and Access Identity 2. -/
  forAi1 : Bool := false
  forAi2 : Bool := false
  /-- `enableRA-PrioritizationForSlicing`. -/
  enableSlicing : Bool := false
  deriving Repr, Inhabited

/-- Access Identity `i` is 1 or 2 and its bit in `ra-PrioritizationForAI` is set to one. -/
def aiBit (e : RaPrioEntries) (i : Nat) : Bool := (i == 1 && e.forAi1) || (i == 2 && e.forAi2)

/-- The entries that apply, given the NSAG-ID and the Access Identities that upper layers
provide. -/
def raPrioSources (e : RaPrioEntries) (nsagId : Option Nat) (accessIdentities : List Nat) :
    RaPrioSources :=
  { bfr := e.bfr
    dedicated := e.dedicated
    slicing := nsagId.bind fun n => e.slicing.lookup n
    accessIdentity := if accessIdentities.any (aiBit e) then e.accessIdentity else none
    enableSlicing := e.enableSlicing }

/-! ## 2-step RA -/

/-- 2-step RA initiated for reconfiguration with sync (not for recovery with an LTM candidate
configuration) or for SCG activation, with `msgA-TransMax` in `cfra-TwoStep`, applies it
(clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-025"]
theorem prio2_msgATransMax_cfra (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ltm : Bool) (m : Nat) (ht : v.raType = .twoStep)
    (hd : raDedicatedInit trig ltm = true) (hc : cfg.cfraTwoStep = some (some m)) :
    (initTypeVars cfg v trig sw bfrCfg (raDedicatedInit trig ltm)).msgATransMaxApplied =
      some m :=
  (initTypeVars_twoStep_msgATransMax cfg v trig sw bfrCfg _ ht).1 (some m) hd hc

/-- Otherwise (no such initiation, or no `cfra-TwoStep`), 2-step RA applies the `msgA-TransMax`
of `RACH-ConfigCommonTwoStepRA`, when included (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-026"]
theorem prio2_msgATransMax_common (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (sw bfrCfg ltm : Bool) (m : Nat) (ht : v.raType = .twoStep)
    (hd : raDedicatedInit trig ltm = false ∨ cfg.cfraTwoStep = none)
    (hm : cfg.msgATransMax = some m) :
    (initTypeVars cfg v trig sw bfrCfg (raDedicatedInit trig ltm)).msgATransMaxApplied =
      some m :=
  ((initTypeVars_twoStep_msgATransMax cfg v trig sw bfrCfg _ ht).2 hd).trans hm

/-- 2-step RA for reconfiguration with sync or SCG activation, when the beam failure recovery
case does not apply, takes `ra-PrioritizationTwoStep` of `rach-ConfigDedicated` (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-029" "REQ-38321-5.1.1-030"]
theorem prio2_dedicated (cfg : RaConfig) (e : RaPrioEntries) (n : Option Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : raDedicatedInit trig ltm = true) (hq : e.dedicated = some q) :
    let w := initTypeVars { cfg with prio2 := raPrioSources e n ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep = q.step.getD cfg.msgAPowerRampingStep ∧
      w.scalingFactorBi = q.scalingFactorBI.getD 100 :=
  initTypeVars_twoStep_dedicatedPrio { cfg with prio2 := raPrioSources e n ais } v trig sw bfrCfg
    _ q ht hb hd hq

/-- 2-step RA with both slicing and Access Identity prioritization, the upper layers providing
the NSAG-ID and an Access Identity 1 or 2 with its bit set, and
`enableRA-PrioritizationForSlicing` true, takes the slicing one (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-031" "REQ-38321-5.1.1-032"]
theorem prio2_bothSlicing (cfg : RaConfig) (e : RaPrioEntries) (n : Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (sl ai : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (hs : e.slicing.lookup n = some sl) (ha : e.accessIdentity = some ai)
    (hbit : ais.any (aiBit e) = true) (he : e.enableSlicing = true) :
    let w := initTypeVars { cfg with prio2 := raPrioSources e (some n) ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep = sl.step.getD cfg.msgAPowerRampingStep ∧
      w.scalingFactorBi = sl.scalingFactorBI.getD 100 :=
  initTypeVars_twoStep_bothSlicing { cfg with prio2 := raPrioSources e (some n) ais } v trig sw
    bfrCfg _ sl ai ht hb hd hs (by simp [raPrioSources, hbit, ha]) he

/-- As `prio2_bothSlicing`, with `enableRA-PrioritizationForSlicing` false: the Access Identity
one is taken (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-033" "REQ-38321-5.1.1-034"]
theorem prio2_bothAi (cfg : RaConfig) (e : RaPrioEntries) (n : Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (sl ai : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (hs : e.slicing.lookup n = some sl) (ha : e.accessIdentity = some ai)
    (hbit : ais.any (aiBit e) = true) (he : e.enableSlicing = false) :
    let w := initTypeVars { cfg with prio2 := raPrioSources e (some n) ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep = ai.step.getD cfg.msgAPowerRampingStep ∧
      w.scalingFactorBi = ai.scalingFactorBI.getD 100 :=
  initTypeVars_twoStep_bothAi { cfg with prio2 := raPrioSources e (some n) ais } v trig sw
    bfrCfg _ sl ai ht hb hd hs (by simp [raPrioSources, hbit, ha]) he

/-- 2-step RA with slicing prioritization for an NSAG-ID that upper layers provide, when the
slicing and Access Identity case does not apply, takes it (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-035" "REQ-38321-5.1.1-036"]
theorem prio2_slicing (cfg : RaConfig) (e : RaPrioEntries) (n : Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (hs : e.slicing.lookup n = some q)
    (hno : e.accessIdentity = none ∨ ais.any (aiBit e) = false) :
    let w := initTypeVars { cfg with prio2 := raPrioSources e (some n) ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep = q.step.getD cfg.msgAPowerRampingStep ∧
      w.scalingFactorBi = q.scalingFactorBI.getD 100 :=
  initTypeVars_twoStep_slicingPrio { cfg with prio2 := raPrioSources e (some n) ais } v trig sw
    bfrCfg _ q ht hb hd hs (by rcases hno with h | h <;> simp [raPrioSources, h])

/-- 2-step RA with Access Identity prioritization, an Access Identity 1 or 2 with its bit set
provided by upper layers, and no applicable slicing prioritization, takes it (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-037" "REQ-38321-5.1.1-038"]
theorem prio2_accessIdentity (cfg : RaConfig) (e : RaPrioEntries) (n : Option Nat)
    (ais : List Nat) (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (q : RaPrio)
    (ht : v.raType = .twoStep) (hb : ((trig == .spCellBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (ha : e.accessIdentity = some q) (hbit : ais.any (aiBit e) = true)
    (hno : (n.bind fun i => e.slicing.lookup i) = none) :
    let w := initTypeVars { cfg with prio2 := raPrioSources e n ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep = q.step.getD cfg.msgAPowerRampingStep ∧
      w.scalingFactorBi = q.scalingFactorBI.getD 100 :=
  initTypeVars_twoStep_accessIdentityPrio { cfg with prio2 := raPrioSources e n ais } v trig sw
    bfrCfg _ q ht hb hd (by simp [raPrioSources, hbit, ha]) hno

/-! ## 4-step RA -/

/-- 4-step RA for reconfiguration with sync or SCG activation, when the beam failure recovery
case does not apply, takes `ra-Prioritization` of `rach-ConfigDedicated` (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-047" "REQ-38321-5.1.1-048"]
theorem prio4_dedicated (cfg : RaConfig) (e : RaPrioEntries) (n : Option Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : raDedicatedInit trig ltm = true) (hq : e.dedicated = some q) :
    let w := initTypeVars { cfg with prio4 := raPrioSources e n ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      w.scalingFactorBi = q.scalingFactorBI.getD 100 :=
  initTypeVars_fourStep_dedicatedPrio { cfg with prio4 := raPrioSources e n ais } v trig sw
    bfrCfg _ q ht hb hd hq

/-- 4-step RA with both slicing and Access Identity prioritization, the upper layers providing
the NSAG-ID and an Access Identity 1 or 2 with its bit set, and
`enableRA-PrioritizationForSlicing` true, takes the slicing one (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-049" "REQ-38321-5.1.1-050"]
theorem prio4_bothSlicing (cfg : RaConfig) (e : RaPrioEntries) (n : Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (sl ai : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (hs : e.slicing.lookup n = some sl) (ha : e.accessIdentity = some ai)
    (hbit : ais.any (aiBit e) = true) (he : e.enableSlicing = true) :
    let w := initTypeVars { cfg with prio4 := raPrioSources e (some n) ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep =
        sl.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      w.scalingFactorBi = sl.scalingFactorBI.getD 100 :=
  initTypeVars_fourStep_bothSlicing { cfg with prio4 := raPrioSources e (some n) ais } v trig sw
    bfrCfg _ sl ai ht hb hd hs (by simp [raPrioSources, hbit, ha]) he

/-- As `prio4_bothSlicing`, with `enableRA-PrioritizationForSlicing` false: the Access Identity
one is taken (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-051" "REQ-38321-5.1.1-052"]
theorem prio4_bothAi (cfg : RaConfig) (e : RaPrioEntries) (n : Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (sl ai : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (hs : e.slicing.lookup n = some sl) (ha : e.accessIdentity = some ai)
    (hbit : ais.any (aiBit e) = true) (he : e.enableSlicing = false) :
    let w := initTypeVars { cfg with prio4 := raPrioSources e (some n) ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep =
        ai.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      w.scalingFactorBi = ai.scalingFactorBI.getD 100 :=
  initTypeVars_fourStep_bothAi { cfg with prio4 := raPrioSources e (some n) ais } v trig sw
    bfrCfg _ sl ai ht hb hd hs (by simp [raPrioSources, hbit, ha]) he

/-- 4-step RA with slicing prioritization for an NSAG-ID that upper layers provide, when the
slicing and Access Identity case does not apply, takes it (clause 5.1.1a). -/
@[req "REQ-38321-5.1.1-053" "REQ-38321-5.1.1-054"]
theorem prio4_slicing (cfg : RaConfig) (e : RaPrioEntries) (n : Nat) (ais : List Nat)
    (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (hs : e.slicing.lookup n = some q)
    (hno : e.accessIdentity = none ∨ ais.any (aiBit e) = false) :
    let w := initTypeVars { cfg with prio4 := raPrioSources e (some n) ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      w.scalingFactorBi = q.scalingFactorBI.getD 100 :=
  initTypeVars_fourStep_slicingPrio { cfg with prio4 := raPrioSources e (some n) ais } v trig sw
    bfrCfg _ q ht hb hd hs (by rcases hno with h | h <;> simp [raPrioSources, h])

/-- 4-step RA with Access Identity prioritization, an Access Identity 1 or 2 with its bit set
provided by upper layers, and no applicable slicing prioritization, takes it (clause
5.1.1a). -/
@[req "REQ-38321-5.1.1-055" "REQ-38321-5.1.1-056"]
theorem prio4_accessIdentity (cfg : RaConfig) (e : RaPrioEntries) (n : Option Nat)
    (ais : List Nat) (v : RaVars) (trig : RaTrigger) (sw bfrCfg ltm : Bool) (q : RaPrio)
    (ht : v.raType = .fourStep) (hb : ((trig.isBfr && bfrCfg) && e.bfr.isSome) = false)
    (hd : (raDedicatedInit trig ltm && e.dedicated.isSome) = false)
    (ha : e.accessIdentity = some q) (hbit : ais.any (aiBit e) = true)
    (hno : (n.bind fun i => e.slicing.lookup i) = none) :
    let w := initTypeVars { cfg with prio4 := raPrioSources e n ais } v trig sw bfrCfg
      (raDedicatedInit trig ltm)
    w.powerRampingStep =
        q.step.getD (initFourStepBfr cfg (initFourStepBase cfg v) trig bfrCfg).powerRampingStep ∧
      w.scalingFactorBi = q.scalingFactorBI.getD 100 :=
  initTypeVars_fourStep_accessIdentityPrio { cfg with prio4 := raPrioSources e n ais } v trig sw
    bfrCfg _ q ht hb hd (by simp [raPrioSources, hbit, ha]) hno

end FiveGLean.TS38321
