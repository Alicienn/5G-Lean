/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 18: multicast and broadcast services

The HARQ-ACK reporting modes of multicast, the NACK only PUCCH resources of Table 18-1 and
the choice of the codebook and PUCCH resource when unicast and multicast are multiplexed.
HARQ-ACK values are `true` for ACK.
-/

namespace FiveGLean.TS38213.Mbs

/-- A multicast HARQ-ACK reporting mode. -/
inductive Mode | ackNack | nackOnly
  deriving DecidableEq, Repr

/-- `harq-FeedbackOptionMulticast` selects the mode. -/
@[req "REQ-38213-18-022"]
def modeOf (nackOnlyOption : Bool) : Mode := if nackOnlyOption then .nackOnly else .ackNack

/-- The first SPS reception after activation cannot use the second mode. -/
@[req "REQ-38213-18-027"]
def effectiveMode (m : Mode) (firstSpsAfterActivation : Bool) : Mode :=
  if firstSpsAfterActivation then .ackNack else m

/-- With the second mode a single ACK is not sent, and no PUCCH carries only ACKs. -/
@[req "REQ-38213-18-026" "REQ-38213-18-028"]
def pucchNeeded (m : Mode) (bits : List Bool) : Bool :=
  match m with
  | .ackNack => !bits.isEmpty
  | .nackOnly => bits.any (!·)

theorem pucchNeeded_allAck (bits : List Bool) (h : ∀ b ∈ bits, b = true) :
    pucchNeeded .nackOnly bits = false := by
  unfold pucchNeeded
  rw [List.any_eq_false]
  intro b hb
  simp [h b hb]

/-! ### NACK only resources (Table 18-1) -/

/-- The value of the bit vector, the first bit least significant. -/
def bitsValue : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * bitsValue t

/-- Table 18-1: the bits select PUCCH resource `value + 1` of the list (1 to 15), or nothing
when all of them are ACK. -/
@[req "REQ-38213-18-041" "REQ-38213-18-042" "REQ-38213-18-043" "REQ-38213-18-044"]
def nackOnlyResource (bits : List Bool) : Option Nat :=
  if bits.all id then none else some (bitsValue bits + 1)

/-- Table 18-1, resources 5 to 8. -/
@[req "REQ-38213-18-045" "REQ-38213-18-046" "REQ-38213-18-047" "REQ-38213-18-048"]
theorem nackOnlyResource_rows5to8 :
    nackOnlyResource [false, false, true] = some 5 ∧ nackOnlyResource [true, false, true] = some 6 ∧
      nackOnlyResource [false, true, true] = some 7 ∧
      nackOnlyResource [true, true, true, false] = some 8 := by decide

/-- Table 18-1, resources 9 to 12. -/
@[req "REQ-38213-18-049" "REQ-38213-18-050" "REQ-38213-18-051" "REQ-38213-18-052"]
theorem nackOnlyResource_rows9to12 :
    nackOnlyResource [false, false, false, true] = some 9 ∧
      nackOnlyResource [true, false, false, true] = some 10 ∧
      nackOnlyResource [false, true, false, true] = some 11 ∧
      nackOnlyResource [true, true, false, true] = some 12 := by decide

/-- Table 18-1, resources 13 to 15. -/
@[req "REQ-38213-18-053" "REQ-38213-18-054" "REQ-38213-18-055"]
theorem nackOnlyResource_rows13to15 :
    nackOnlyResource [false, false, true, true] = some 13 ∧
      nackOnlyResource [true, false, true, true] = some 14 ∧
      nackOnlyResource [false, true, true, true] = some 15 := by decide

theorem bitsValue_lt (l : List Bool) : bitsValue l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsValue]
  | cons b t ih =>
    simp only [bitsValue, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem bitsValue_allTrue (l : List Bool) : l.all id = true ↔ bitsValue l = 2 ^ l.length - 1 := by
  induction l with
  | nil => simp [bitsValue]
  | cons b t ih =>
    have h1 := bitsValue_lt t
    simp only [List.all_cons, id_eq, bitsValue, List.length_cons, Nat.pow_succ,
      Bool.and_eq_true, ih]
    cases b <;> simp <;> omega

/-- With up to four bits the resource index is between 1 and 15. -/
theorem nackOnlyResource_range (bits : List Bool) (hl : bits.length ≤ 4) (r : Nat)
    (h : nackOnlyResource bits = some r) : 1 ≤ r ∧ r ≤ 15 := by
  unfold nackOnlyResource at h
  by_cases ha : bits.all id = true
  · rw [ite_eq_left ha] at h; cases h
  · rw [ite_eq_right ha] at h
    injection h with h
    have h1 := bitsValue_lt bits
    have h2 : bitsValue bits ≠ 2 ^ bits.length - 1 := fun he => ha ((bitsValue_allTrue _).2 he)
    have h3 : 2 ^ bits.length ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hl
    omega

/-- The PUCCH format 0 of the second mode uses `m_cs = 0`; format 1 uses `b(0) = 0`. -/
def nackOnlySymbol : Nat × Nat := (0, 0)

/-! ### Multicast configuration (clause 18) -/

/-- Without `locationAndBandwidthMulticast` the MBS frequency resource is the DL BWP. -/
@[req "REQ-38213-18-015"]
def mbsResource (configured : Option (Nat × Nat)) (dlBwp : Nat × Nat) : Nat × Nat :=
  configured.getD dlBwp

/-- Whether multicast HARQ-ACK is provided: `harq-FeedbackEnablerMulticast` `enabled`, or
`dci-enabler` with format 4_1 or a format 4_2 that asks for it. -/
@[req "REQ-38213-18-064" "REQ-38213-18-066"]
def feedbackProvided (enabled dciEnabler format41 dci42Asks : Bool) : Bool :=
  enabled || (dciEnabler && (format41 || dci42Asks))

/-- Multiplexed with first mode HARQ-ACK, unicast HARQ-ACK or CSI, second mode information is
sent as first mode. -/
@[req "REQ-38213-18-068"]
def muxMode (withFirstModeOrUnicastOrCsi : Bool) (m : Mode) : Mode :=
  if withFirstModeOrUnicastOrCsi then .ackNack else m

/-- The multicast codebooks are appended to the unicast ones. -/
@[req "REQ-38213-18-075" "REQ-38213-18-082"]
def muxCodebooks (unicast multicast : List Bool) : List Bool := unicast ++ multicast

theorem muxCodebooks_length (a b : List Bool) :
    (muxCodebooks a b).length = a.length + b.length := by simp [muxCodebooks]

/-- `n_HARQ-ACK` for the PUCCH power is the sum of those of the two codebooks. -/
def nHarqMux (nUnicast nMulticast : Nat) : Nat := nUnicast + nMulticast

/-- The DCI format that determines the PUCCH resource: a unicast one when unicast HARQ-ACK is
multiplexed, else a first mode multicast one. -/
@[req "REQ-38213-18-085"]
def resourceDci {α : Type} (lastUnicast lastFirstModeMulticast : Option α) : Option α :=
  lastUnicast.or lastFirstModeMulticast

/-- Where the PUCCH resource for unicast SPS plus multicast DCI HARQ-ACK comes from. -/
inductive ResourceSource | spsUnicast | multicastConfig | unicastConfig
  deriving DecidableEq, Repr

/-- The SPS list when provided, else the multicast configuration when provided, else the
unicast one. -/
@[req "REQ-38213-18-092" "REQ-38213-18-093" "REQ-38213-18-094"]
def resourceSource (spsList multicastConfig : Bool) : ResourceSource :=
  if spsList then .spsUnicast else if multicastConfig then .multicastConfig else .unicastConfig

end FiveGLean.TS38213.Mbs
