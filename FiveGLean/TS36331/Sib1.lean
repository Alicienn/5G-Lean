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

/-- The first emission value of `NS-PmaxList` that the UE supports, with the
`additionalPmax` of the same entry or else `p-Max`. It applies when the band
information is present (`nsList`) and the UE is capable of `multiNS-Pmax`;
otherwise the value of SIB2 and `p-Max` apply. -/
@[req "REQ-36331-5.2.2.7-029" "REQ-36331-5.2.2.7-030" "REQ-36331-5.2.2.7-031"
  "REQ-36331-5.2.2.7-032"]
def power (multiNsPmax : Bool) (nsList : Option (List NsEntry)) (supported : List Nat)
    (pMax : Int) (sib2Emission : Nat) : Power :=
  match (if multiNsPmax then
      nsList.bind (·.find? fun e => supported.contains e.emission) else none) with
  | some e => ⟨e.emission, e.additionalPmax.getD pMax⟩
  | none => ⟨sib2Emission, pMax⟩

/-- The applied emission value is supported by the UE or is the one of SIB2. -/
theorem power_supported (m : Bool) (l : Option (List NsEntry)) (s : List Nat) (p : Int) (d : Nat) :
    (power m l s p d).emission ∈ s ∨ (power m l s p d).emission = d := by
  unfold power
  split
  · next e h =>
    left
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      simpa using List.find?_some h
    · cases h
  · exact .inr rfl

/-- The NB-IoT version of the same choice, with the list of SIB1-NB and the
value of SIB2-NB. -/
@[req "REQ-36331-5.2.2.7-047" "REQ-36331-5.2.2.7-048" "REQ-36331-5.2.2.7-049"
  "REQ-36331-5.2.2.7-050"]
def powerNb (multiNsPmax : Bool) (nsList : Option (List NsEntry)) (supported : List Nat)
    (pMax : Int) (sib2Emission : Nat) : Power :=
  power multiNsPmax nsList supported pMax sib2Emission

/-- How a cell is treated. -/
structure Barring where
  barred : Bool
  /-- `intraFreqReselection` to assume. -/
  reselectionAllowed : Option Bool := none
  csgIndication : Option Bool := none
  deriving Repr, DecidableEq

/-- With no listed value supported the cell is barred, intra-frequency
reselection not allowed and no CSG. -/
@[req "REQ-36331-5.2.2.7-024" "REQ-36331-5.2.2.7-025"]
def aerialBarring (supported : List Nat) (l : List NsEntry) : Option Barring :=
  if l.any (fun e => supported.contains e.emission) then none
  else some ⟨true, some false, some false⟩

/-- The aerial rule: with the aerial band information present and a UE capable
of `multiNS-Pmax`, either the cell is barred or the first supported value
applies. `none` when the rule does not apply. -/
@[req "REQ-36331-5.2.2.7-026" "REQ-36331-5.2.2.7-027" "REQ-36331-5.2.2.7-028"]
def aerial (isAerial multiNsPmax : Bool) (info : Option (List NsEntry)) (supported : List Nat)
    (pMax : Int) (sib2Emission : Nat) : Option (Barring ⊕ Power) :=
  match isAerial, multiNsPmax, info with
  | true, true, some l =>
    match aerialBarring supported l with
    | some b => some (.inl b)
    | none => some (.inr (power true (some l) supported pMax sib2Emission))
  | _, _, _ => none

/-- Category 0 without `category0Allowed` in idle or during T311. -/
@[req "REQ-36331-5.2.2.7-004"]
def category0 (idleOrT311 isCat0 allowed : Bool) : Bool := idleOrT311 && isCat0 && !allowed

/-- An IAB-MT whose selected, registered and equivalent PLMNs all lack
`iab-Support` bars the cell, reselection being allowed. -/
@[req "REQ-36331-5.2.2.7-011" "REQ-36331-5.2.2.7-012"]
def iab (isIabMt : Bool) (iabSupport : Nat → Bool) (selected registered : Nat)
    (equivalent : List Nat) : Option Barring :=
  if isIabMt && !(selected :: registered :: equivalent).any iabSupport then
    some ⟨true, some true, some false⟩
  else none

/-- The UE supports the band of `freqBandIndicator`, or, if it supports
`multiBandInfoList`, one of those, and that band is not downlink only. -/
def bandSupported (main : Nat) (multi : List Nat) (supported dlOnly : Nat → Bool)
    (multiBandUe : Bool) : Bool :=
  (supported main && !dlOnly main) ||
    (multiBandUe && multi.any fun b => supported b && !dlOnly b)

/-- No supported band: barred, reselection not allowed. -/
@[req "REQ-36331-5.2.2.7-033" "REQ-36331-5.2.2.7-034"]
def noBand (main : Nat) (multi : List Nat) (supported dlOnly : Nat → Bool)
    (multiBandUe : Bool) : Option Barring :=
  if bandSupported main multi supported dlOnly multiBandUe then none
  else some ⟨true, some false, some false⟩

/-- The NB-IoT case, which says nothing about CSG. -/
@[req "REQ-36331-5.2.2.7-051" "REQ-36331-5.2.2.7-052"]
def noBandNb (main : Nat) (multi : List Nat) (supported : Nat → Bool) : Option Barring :=
  if supported main || multi.any supported then none
  else some ⟨true, some false, none⟩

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

/-- What is forwarded from a cell on a supported band. -/
@[req "REQ-36331-5.2.2.7-013" "REQ-36331-5.2.2.7-014"]
def forwardedIdentity (main : Nat) (multi : List Nat) (supported dlOnly : Nat → Bool)
    (multiBandUe : Bool) : List Indication :=
  if bandSupported main multi supported dlOnly multiBandUe then
    [.cellIdentity, .trackingAreaCode]
  else []

/-- A UE in `RRC_CONNECTED` outside T311 that supports multi-band cells
disregards the frequency bands of a received SIB1. -/
@[req "REQ-36331-5.2.2.7-007"]
def consideredBands (connected t311Running multiBandUe : Bool) (bands : List Nat) : List Nat :=
  if connected && !t311Running && multiBandUe then [] else bands

/-- What such a UE forwards to upper layers; `none` for the other UEs, which
follow the rules of the idle mode. -/
@[req "REQ-36331-5.2.2.7-008" "REQ-36331-5.2.2.7-009" "REQ-36331-5.2.2.7-010"]
def connected (t311Running multiBandUe : Bool) (p : Present) : Option (List Indication) :=
  if !t311Running && multiBandUe then
    some (kept [(true, .cellIdentity), (true, .trackingAreaCode),
      (p.trackingAreaList, .trackingAreaList)])
  else none

/-- Store and Forward mode, when the access is for NTN and the UE is capable of
it. -/
@[req "REQ-36331-5.2.2.7-005" "REQ-36331-5.2.2.7-006" "REQ-36331-5.2.2.7-041"
  "REQ-36331-5.2.2.7-042"]
def storeAndForward (ntnAccess sfCapable : Bool) (p : Present) : List Indication :=
  if ntnAccess && sfCapable then [.storeAndForward p.sfOperationMode] else []

/-- The 4G indications of SIB1 in idle mode. -/
@[req "REQ-36331-5.2.2.7-015" "REQ-36331-5.2.2.7-016" "REQ-36331-5.2.2.7-018"
  "REQ-36331-5.2.2.7-019"]
def idleEps (p : Present) : List Indication :=
  kept [(true, .cellIdentity), (true, .trackingAreaCode),
    (p.trackingAreaList, .trackingAreaList), (true, .plmnIdentity),
    (p.imsEmergency, .imsEmergency), (p.eCallOverIms, .eCallOverIms)]

/-- The 5GC indications, for a UE that uses 5G NAS. -/
@[req "REQ-36331-5.2.2.7-020" "REQ-36331-5.2.2.7-021" "REQ-36331-5.2.2.7-022"
  "REQ-36331-5.2.2.7-023"]
def idle5gc (nas5g : Bool) (p : Present) : List Indication :=
  kept [(nas5g && p.imsEmergency5gc, .imsEmergency5gc),
    (nas5g && p.eCallOverIms5gc, .eCallOverIms5gc),
    (nas5g && p.cpCiot5gs, .cpCiot5gs), (nas5g && p.upCiot5gs, .upCiot5gs)]

/-- The idle mode indications of SIB1. -/
def idle (nas5g : Bool) (p : Present) : List Indication := idleEps p ++ idle5gc nas5g p

/-- Without 5G NAS no 5GC indication is given. -/
theorem no_5gc_without_nas (p : Present) :
    ∀ i ∈ idle false p, i ≠ .imsEmergency5gc ∧ i ≠ .eCallOverIms5gc ∧
      i ≠ .cpCiot5gs ∧ i ≠ .upCiot5gs := by
  obtain ⟨tal, _, ims, ecall, _, _, _, _, _, _⟩ := p
  cases tal <;> cases ims <;> cases ecall <;> simp [idle, idleEps, idle5gc, kept]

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
