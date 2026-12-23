/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.2.2.7: what follows the reception of SIB1

Cell barring, the maximum transmit power and what is forwarded to upper layers.
The choice of `cellAccessRelatedInfo` is in `SystemInfo.lean`.
-/

namespace FiveGLean.TS36331.Sib1

/-- One entry of `NS-PmaxList`: an `additionalSpectrumEmission` and its
optional `additionalPmax`. -/
structure NsEntry where
  emission : Nat
  additionalPmax : Option Int := none
  deriving Repr, DecidableEq

/-- What the UE applies. -/
structure Power where
  emission : Nat
  pmax : Int
  deriving Repr, DecidableEq

/-- The first listed emission value the UE supports, with the `additionalPmax`
of the same entry or else `p-Max`; without one, the value of SIB2. -/
@[req "REQ-36331-5.2.2.7-029" "REQ-36331-5.2.2.7-030" "REQ-36331-5.2.2.7-031"
  "REQ-36331-5.2.2.7-032"]
def power (nsList : List NsEntry) (supported : List Nat) (pMax : Int) (sib2Emission : Nat) :
    Power :=
  match nsList.find? (fun e => supported.contains e.emission) with
  | some e => ⟨e.emission, e.additionalPmax.getD pMax⟩
  | none => ⟨sib2Emission, pMax⟩

/-- The applied emission value is supported by the UE or is the one of SIB2. -/
theorem power_supported (l : List NsEntry) (s : List Nat) (p : Int) (d : Nat) :
    (power l s p d).emission ∈ s ∨ (power l s p d).emission = d := by
  unfold power
  split
  · next e h =>
    have := List.find?_some h
    simp only [List.contains_iff_mem] at this
    exact .inl this
  · exact .inr rfl

/-- The NB-IoT version of the same choice, with the list of SIB1-NB. -/
@[req "REQ-36331-5.2.2.7-047" "REQ-36331-5.2.2.7-048" "REQ-36331-5.2.2.7-049"
  "REQ-36331-5.2.2.7-050"]
def powerNb (nsList : List NsEntry) (supported : List Nat) (pMax : Int) (sib2Emission : Nat) :
    Power :=
  power nsList supported pMax sib2Emission

/-- How a cell is treated. -/
structure Barring where
  barred : Bool
  /-- `intraFreqReselection` to assume. -/
  reselectionAllowed : Option Bool := none
  csgIndication : Option Bool := none
  deriving Repr, DecidableEq

/-- Aerial UE: a listed band information without any supported value bars the
cell, else the choice of `power` applies to the aerial list. -/
@[req "REQ-36331-5.2.2.7-024" "REQ-36331-5.2.2.7-026" "REQ-36331-5.2.2.7-027"
  "REQ-36331-5.2.2.7-028"]
def aerial (nsList : List NsEntry) (supported : List Nat) (pMax : Int) (sib2Emission : Nat) :
    Barring ⊕ Power :=
  if nsList.any (fun e => supported.contains e.emission) then
    .inr (power nsList supported pMax sib2Emission)
  else .inl ⟨true, some false, some false⟩

/-- Category 0 without `category0Allowed` in idle or during T311. -/
@[req "REQ-36331-5.2.2.7-004"]
def category0 (idleOrT311 isCat0 allowed : Bool) : Bool := idleOrT311 && isCat0 && !allowed

/-- An IAB-MT with no `iab-Support` treats reselection as allowed. -/
@[req "REQ-36331-5.2.2.7-011" "REQ-36331-5.2.2.7-012"]
def iab (isIabMt supported : Bool) : Option Barring :=
  if isIabMt && !supported then some ⟨true, some true, some false⟩ else none

/-- No supported downlink band: barred and reselection not allowed. -/
@[req "REQ-36331-5.2.2.7-033" "REQ-36331-5.2.2.7-034" "REQ-36331-5.2.2.7-051"
  "REQ-36331-5.2.2.7-052"]
def noBand (bands supportedBands : List Nat) : Option Barring :=
  if bands.any supportedBands.contains then none else some ⟨true, some false, some false⟩

/-- One item forwarded or indicated to upper layers. -/
inductive Indication
  | cellIdentity
  | trackingAreaCode
  | trackingAreaList
  | plmnIdentity
  | storeAndForward (on : Bool)
  | imsEmergency
  | eCallOverIms
  | imsEmergency5gc
  | eCallOverIms5gc
  | cpCiot5gs
  | upCiot5gs
  | attachWithoutPdn (present : Bool)
  | ngUDataTransfer
  deriving Repr, DecidableEq

/-- Optional fields present in SIB1 for the selected PLMN. -/
structure Present where
  trackingAreaList : Bool := false
  sfOperationMode : Bool := false
  imsEmergency : Bool := false
  eCallOverIms : Bool := false
  imsEmergency5gc : Bool := false
  eCallOverIms5gc : Bool := false
  cpCiot5gs : Bool := false
  upCiot5gs : Bool := false
  attachWithoutPdn : Bool := false
  ngUDataTransfer : Bool := false
  deriving Repr, DecidableEq

/-- Keep the items whose flag holds. -/
def kept (l : List (Bool × Indication)) : List Indication := (l.filter (·.1)).map (·.2)

/-- In RRC_CONNECTED outside T311 only the cell and tracking area go up. -/
@[req "REQ-36331-5.2.2.7-007" "REQ-36331-5.2.2.7-008" "REQ-36331-5.2.2.7-009"
  "REQ-36331-5.2.2.7-010"]
def connected (p : Present) : List Indication :=
  kept [(true, .cellIdentity), (true, .trackingAreaCode),
    (p.trackingAreaList, .trackingAreaList)]

/-- Store and Forward mode, for NTN capable UEs. -/
@[req "REQ-36331-5.2.2.7-005" "REQ-36331-5.2.2.7-006" "REQ-36331-5.2.2.7-041"
  "REQ-36331-5.2.2.7-042"]
def storeAndForward (ntnCapable : Bool) (p : Present) : List Indication :=
  if ntnCapable then [.storeAndForward p.sfOperationMode] else []

/-- The idle mode indications of SIB1. -/
@[req "REQ-36331-5.2.2.7-015" "REQ-36331-5.2.2.7-016" "REQ-36331-5.2.2.7-018"
  "REQ-36331-5.2.2.7-019"]
def idle (nas5g : Bool) (p : Present) : List Indication :=
  kept [(true, .cellIdentity), (true, .trackingAreaCode),
    (p.trackingAreaList, .trackingAreaList), (true, .plmnIdentity),
    (p.imsEmergency, .imsEmergency), (p.eCallOverIms, .eCallOverIms),
    (nas5g && p.imsEmergency5gc, .imsEmergency5gc),
    (nas5g && p.eCallOverIms5gc, .eCallOverIms5gc),
    (nas5g && p.cpCiot5gs, .cpCiot5gs), (nas5g && p.upCiot5gs, .upCiot5gs)]

/-- Without 5G NAS no 5GC indication is given. -/
@[req "REQ-36331-5.2.2.7-020" "REQ-36331-5.2.2.7-021" "REQ-36331-5.2.2.7-022"
  "REQ-36331-5.2.2.7-023"]
theorem no_5gc_without_nas (p : Present) :
    ∀ i ∈ idle false p, i ≠ .imsEmergency5gc ∧ i ≠ .eCallOverIms5gc ∧
      i ≠ .cpCiot5gs ∧ i ≠ .upCiot5gs := by
  obtain ⟨tal, _, ims, ecall, _, _, _, _, _, _⟩ := p
  cases tal <;> cases ims <;> cases ecall <;> simp [idle, kept]

/-- An RNA update when the serving cell left the notification area. -/
@[req "REQ-36331-5.2.2.7-017"]
def rnaUpdate (inactive triggeredByUpper inArea : Bool) : Bool :=
  inactive && !triggeredByUpper && !inArea

/-- The NB-IoT indications. -/
@[req "REQ-36331-5.2.2.7-043" "REQ-36331-5.2.2.7-044" "REQ-36331-5.2.2.7-045"
  "REQ-36331-5.2.2.7-046"]
def idleNb (nas5g : Bool) (p : Present) : List Indication :=
  kept [(true, .cellIdentity), (true, .trackingAreaCode),
    (p.trackingAreaList, .trackingAreaList)] ++
  [.attachWithoutPdn p.attachWithoutPdn] ++
  kept [(nas5g && p.ngUDataTransfer, .ngUDataTransfer), (nas5g && p.upCiot5gs, .upCiot5gs)]

end FiveGLean.TS36331.Sib1
