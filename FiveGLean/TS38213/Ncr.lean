/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 20: network controlled repeater

When the forwarding entity (NCR-Fwd) transmits and receives, and which beam applies when the
periodic, semi-persistent and dynamic indications of the access link overlap.
-/

namespace FiveGLean.TS38213.Ncr

/-! ### Forwarding and the backhaul link -/

/-- Direction of a symbol in the TDD configuration. -/
inductive Dir | downlink | uplink | flexible
  deriving DecidableEq, Repr

/-- The NCR-Fwd receives on the backhaul or transmits on the access link in DL symbols only. -/
@[req "REQ-38213-20-008" "REQ-38213-20-009"]
def dlForwarding (d : Dir) : Bool := d == .downlink

/-- The NCR-Fwd receives on the access link or transmits on the backhaul in UL symbols only. -/
@[req "REQ-38213-20-010"]
def ulForwarding (d : Dir) : Bool := d == .uplink

theorem not_both_forwarding (d : Dir) : ¬(dlForwarding d = true ∧ ulForwarding d = true) := by
  cases d <;> simp [dlForwarding, ulForwarding]

/-- The NCR-Fwd forwards only after an indication of beams, not during link recovery, and not
while the NCR-MT transmits without simultaneous transmission support. -/
@[req "REQ-38213-20-005" "REQ-38213-20-007" "REQ-38213-20-011"]
def fwdMayTransmit (beamIndicated recovering simultaneousTx mtTransmits : Bool) : Bool :=
  beamIndicated && !recovering && (simultaneousTx || !mtTransmits)

/-- The QCL source of backhaul receptions when not simultaneous with the control link. -/
inductive BackhaulRx | lowestCoreset | unifiedTci | macCeTci
  deriving DecidableEq, Repr

@[req "REQ-38213-20-015" "REQ-38213-20-016" "REQ-38213-20-017" "REQ-38213-20-018"]
def backhaulRxSource (tciSupportedAndIndicated unifiedForMt : Bool) : BackhaulRx :=
  if tciSupportedAndIndicated then .macCeTci
  else if unifiedForMt then .unifiedTci else .lowestCoreset

/-- The spatial filter of backhaul transmissions when not simultaneous. -/
inductive BackhaulTx | smallestPucchResource | unifiedTci | macCe
  deriving DecidableEq, Repr

@[req "REQ-38213-20-020" "REQ-38213-20-021" "REQ-38213-20-022" "REQ-38213-20-023"]
def backhaulTxSource (supportedAndIndicated unifiedForMt : Bool) : BackhaulTx :=
  if supportedAndIndicated then .macCe
  else if unifiedForMt then .unifiedTci else .smallestPucchResource

/-- Simultaneous control and backhaul links share the TCI state or the spatial filter. -/
@[req "REQ-38213-20-012" "REQ-38213-20-013" "REQ-38213-20-025"]
def sharedWithControl {α : Type} (simultaneous : Bool) (control backhaul : α) : α :=
  if simultaneous then control else backhaul

/-! ### Access link beams -/

/-- Where an access link time resource and beam come from. -/
inductive Source
  | periodic (priorityFlag : Bool)
  | semiPersistent (priorityFlag : Bool)
  | dynamic
  deriving DecidableEq, Repr

/-- A time resource with its beam. -/
structure Resource where
  source : Source
  beam : Nat

/-- The beam of overlapping semi-persistent (indicated) and periodic resources: the periodic
one only if it alone has `priorityFlag`. -/
@[req "REQ-38213-20-042" "REQ-38213-20-043" "REQ-38213-20-044" "REQ-38213-20-045"]
def semiVsPeriodic (semiFlag periodicFlag : Bool) (semiBeam periodicBeam : Nat) : Nat :=
  if periodicFlag && !semiFlag then periodicBeam else semiBeam

/-- The beam of a semi static resource against a DCI format 2_8 indication: the semi static one
only with `priorityFlag`. -/
@[req "REQ-38213-20-047" "REQ-38213-20-048" "REQ-38213-20-051" "REQ-38213-20-052"]
def staticVsDynamic (flag : Bool) (staticBeam dynamicBeam : Nat) : Nat :=
  if flag then staticBeam else dynamicBeam

theorem staticVsDynamic_mem (f : Bool) (a b : Nat) :
    staticVsDynamic f a b = a ∨ staticVsDynamic f a b = b := by
  cases f <;> simp [staticVsDynamic]

/-- Of several DCI formats 2_8 the one of the most recent PDCCH monitoring occasion applies. -/
@[req "REQ-38213-20-037"]
def latestDynamic (indications : List (Nat × Nat)) : Option Nat :=
  (indications.foldl (fun best i => match best with
    | none => some i
    | some b => if b.1 ≤ i.1 then some i else some b) (none : Option (Nat × Nat))).map (·.2)

/-- Overlapping resources of one DCI format, or of the semi static sets, carry one beam. -/
@[req "REQ-38213-20-038" "REQ-38213-20-053"]
def beamsConsistent (beams : List Nat) : Bool := beams.eraseDups.length ≤ 1

/-! ### Times -/

/-- A MAC CE for the sets takes effect from the first slot after `k + 3 N_slot^subframe`. -/
@[req "REQ-38213-20-030" "REQ-38213-20-031"]
def macCeSlot (k mu : Nat) : Nat := k + 3 * 2 ^ mu + 1

theorem macCeSlot_after (k mu : Nat) : k + 3 * 2 ^ mu < macCeSlot k mu := by
  unfold macCeSlot; omega

/-- A periodic resource starts `slotOffset` slots after the period start and `symbolOffset`
symbols into the slot, and lasts `duration` symbols. -/
@[req "REQ-38213-20-027" "REQ-38213-20-028" "REQ-38213-20-029" "REQ-38213-20-034"]
def resourceSymbols (periodStartSlot slotOffset symbolOffset symbolsPerSlot duration : Nat) :
    List Nat :=
  (List.range duration).map
    ((periodStartSlot + slotOffset) * symbolsPerSlot + symbolOffset + ·)

theorem resourceSymbols_length (p s o n d : Nat) : (resourceSymbols p s o n d).length = d := by
  simp [resourceSymbols]

/-- An aperiodic resource is counted from the first reference slot that starts no earlier than
the slot after the PDCCH by `delay` slots; with slot lengths in `T_c` or any common unit. -/
@[req "REQ-38213-20-039" "REQ-38213-20-040"]
def referenceSlot (pdcchSlot delay pdcchSlotLen refSlotLen : Nat) : Nat :=
  ((pdcchSlot + delay) * pdcchSlotLen + refSlotLen - 1) / refSlotLen

theorem referenceSlot_after (p d a b : Nat) (hb : 0 < b) :
    (p + d) * a ≤ referenceSlot p d a b * b := by
  unfold referenceSlot
  have h1 := Nat.div_add_mod ((p + d) * a + b - 1) b
  have h2 := Nat.mod_lt ((p + d) * a + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

end FiveGLean.TS38213.Ncr
