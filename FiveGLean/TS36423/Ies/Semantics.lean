/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Proc
import FiveGLean.TS23401.Bearer
import FiveGLean.TS36423.EnDc.Contents
import FiveGLean.TS36423.Mobility.Status

/-!
# Semantics of information elements (TS 36.423 clauses 9.1 and 9.2)

The rules of the IE tables: PDCP SN and HFN, report characteristics, which IE overrides
which, ARP, capacity values and bit maps.
-/

namespace FiveGLean.TS36423.Ies

open FiveGLean.TS23401 (Arp)
open FiveGLean.TS36423.Mobility (Count)

/-! ## PDCP SN and HFN -/

/-- The COUNT of an HFN and a PDCP SN of `len` bits. -/
def countNumber (len : Nat) (c : Count) : Nat := c.hfn * 2 ^ len + c.sn

theorem countNumber_injective (len : Nat) (a b : Count) (ha : a.sn < 2 ^ len)
    (hb : b.sn < 2 ^ len) (h : countNumber len a = countNumber len b) : a = b := by
  have key : ∀ c : Count, c.sn < 2 ^ len →
      countNumber len c % 2 ^ len = c.sn ∧ countNumber len c / 2 ^ len = c.hfn := by
    intro c hc
    unfold countNumber
    rw [Nat.mul_comm c.hfn]
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    · rw [Nat.mul_add_div (Nat.two_pow_pos len), Nat.div_eq_of_lt hc, Nat.add_zero]
  have h1 := key a ha
  have h2 := key b hb
  rw [h] at h1
  have hsn : a.sn = b.sn := h1.1.symm.trans h2.1
  have hhfn : a.hfn = b.hfn := h1.2.symm.trans h2.2
  cases a; cases b; simp_all

/-- The SN status transfer gives the COUNT of the next DL SDU without SN, for 12, 15 or 18 bit
SNs: the `k`-th such SDU gets the `k`-th next COUNT. -/
@[req "REQ-36423-9.1.1.4-001" "REQ-36423-9.1.1.4-002" "REQ-36423-9.1.1.4-003"]
def assignedCount (len : Nat) (next : Count) (k : Nat) : Nat := countNumber len next + k

/-- The early status transfer: forwarded DL SDUs with a lower COUNT are discarded, for 12, 15
or 18 bit SNs. -/
@[req "REQ-36423-9.1.1.9-001" "REQ-36423-9.1.1.9-002" "REQ-36423-9.1.1.9-003"]
def discardForwarded (len : Nat) (first sdu : Count) : Bool :=
  countNumber len sdu < countNumber len first

theorem first_not_discarded (len : Nat) (c : Count) : discardForwarded len c c = false := by
  simp [discardForwarded]

/-! ## Report characteristics of resource status requests -/

/-- The periodic composite available capacity bit should be set when one of the first three bits
is set. -/
@[req "REQ-36423-9.1.2.11-001" "REQ-36423-9.1.2.45-002"]
def capacityBitOk (bits : List Bool) : Bool :=
  !(bits.getD 0 false || bits.getD 1 false || bits.getD 2 false) || bits.getD 3 false

/-- Bits after the first `known` ones are ignored by the receiver of the request or answer. -/
@[req "REQ-36423-9.1.2.11-002" "REQ-36423-9.1.2.12-001" "REQ-36423-9.1.2.13-001"]
def consideredBits (known : Nat) (bits : List Bool) : List Bool := bits.take known

/-- The same for the EN-DC resource status messages. -/
@[req "REQ-36423-9.1.2.45-001" "REQ-36423-9.1.2.45-003"]
def consideredEnDcBits (known : Nat) (bits : List Bool) : List Bool := consideredBits known bits

theorem consideredBits_ignores (known : Nat) (bits extra : List Bool)
    (h : known ≤ bits.length) : consideredBits known (bits ++ extra) = consideredBits known bits :=
  List.take_append_of_le_length h

/-! ## IEs that override or disable others -/

/-- An extended bit rate, when included, is used and the basic one is ignored. -/
def effectiveRate (base : Nat) (extended : Option Nat) : Nat := extended.getD base

/-- *GBR QoS Information*: the four extended rates. -/
structure GbrQos where
  mbrDl : Nat
  mbrUl : Nat
  gbrDl : Nat
  gbrUl : Nat
  mbrDlExtended : Option Nat := none
  mbrUlExtended : Option Nat := none
  gbrDlExtended : Option Nat := none
  gbrUlExtended : Option Nat := none
  deriving DecidableEq, Repr

/-- The rates a receiver uses: MBR DL and UL, then GBR DL and UL. -/
@[req "REQ-36423-9.2.10-001" "REQ-36423-9.2.10-002" "REQ-36423-9.2.10-003"
  "REQ-36423-9.2.10-004"]
def GbrQos.rates (q : GbrQos) : Nat × Nat × Nat × Nat :=
  (effectiveRate q.mbrDl q.mbrDlExtended, effectiveRate q.mbrUl q.mbrUlExtended,
    effectiveRate q.gbrDl q.gbrDlExtended, effectiveRate q.gbrUl q.gbrUlExtended)

/-- The UE aggregate maximum bit rates, DL and UL. -/
@[req "REQ-36423-9.2.12-001" "REQ-36423-9.2.12-002"]
def ueAmbrRates (dl ul : Nat) (dlExtended ulExtended : Option Nat) : Nat × Nat :=
  (effectiveRate dl dlExtended, effectiveRate ul ulExtended)

theorem effectiveRate_extended (a b : Nat) : effectiveRate a (some b) = b := rfl

/-- *GBR QoS Information* applies to GBR bearers only. -/
@[req "REQ-36423-9.2.9-001"]
def gbrQosUsed (gbrBearer : Bool) (info : Option GbrQos) : Option GbrQos :=
  if gbrBearer then info else none

/-- In *Served NR Cell Information*, the NR bandwidth extension makes the *UL*, *DL* and
*Transmission Bandwidth* IEs ignored. -/
@[req "REQ-36423-9.2.110-003" "REQ-36423-9.2.110-004" "REQ-36423-9.2.110-005"]
def nrBandwidthUsed (bandwidth : Nat) (extension : Option Nat) : Nat := extension.getD bandwidth

/-- The same for the SUL transmission bandwidth. -/
@[req "REQ-36423-9.2.123-001"]
def sulBandwidthUsed (bandwidth : Nat) (extension : Option Nat) : Nat :=
  nrBandwidthUsed bandwidth extension

/-- In `SGNB CHANGE REQUIRED`, two IEs are ignored when *Conditional PSCell Change Information
Required* is present. -/
@[req "REQ-36423-9.1.4.17-001" "REQ-36423-9.1.4.17-002"]
def usedUnlessCpc {α : Type} (cpcRequired : Bool) (ie : Option α) : Option α :=
  if cpcRequired then none else ie

/-! ## Allocation and Retention Priority -/

/-- The values of *Pre-emption Capability*. -/
inductive PreemptionCapability where
  | shallNotTrigger
  | mayTrigger
  deriving DecidableEq, Repr

/-- The values of *Pre-emption Vulnerability*. -/
inductive PreemptionVulnerability where
  | notPreemptable
  | preemptable
  deriving DecidableEq, Repr

/-- The *Allocation and Retention Priority* IE read as the ARP of TS 23.401; priority level 0 is
a logical error. -/
@[req "REQ-36423-9.2.31-001" "REQ-36423-9.2.31-002" "REQ-36423-9.2.31-003"]
def arpOfIe (level : Nat) (c : PreemptionCapability) (v : PreemptionVulnerability) :
    Option Arp :=
  if level = 0 then none
  else some ⟨level, c == .mayTrigger, v == .preemptable⟩

/-- An E-RAB pre-empts only with the capability and only vulnerable E-RABs are pre-empted. -/
@[req "REQ-36423-9.2.31-004" "REQ-36423-9.2.31-005"]
theorem preemption_needs_both (a b : Nat) (ca cb : PreemptionCapability)
    (va vb : PreemptionVulnerability) (x y : Arp) (hx : arpOfIe a ca va = some x)
    (hy : arpOfIe b cb vb = some y) (h : TS23401.mayPreempt x y = true) :
    ca = .mayTrigger ∧ vb = .preemptable := by
  unfold arpOfIe at hx hy
  split at hx
  · cases hx
  split at hy
  · cases hy
  cases hx
  cases hy
  simp only [TS23401.mayPreempt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem arp_level_zero (c : PreemptionCapability) (v : PreemptionVulnerability) :
    arpOfIe 0 c v = none := rfl

/-! ## Capacity values -/

/-- *Cell Capacity Class Value*: 1 is the minimum capacity and 100 the maximum, linearly. -/
@[req "REQ-36423-9.2.46-001" "REQ-36423-9.2.46-002" "REQ-36423-9.2.165-001"
  "REQ-36423-9.2.165-002"]
def capacityClass (capacity maximum : Nat) : Nat := max 1 (min 100 (100 * capacity / maximum))

theorem capacityClass_range (c m : Nat) : 1 ≤ capacityClass c m ∧ capacityClass c m ≤ 100 := by
  unfold capacityClass
  omega

theorem capacityClass_mono (c d m : Nat) (h : c ≤ d) : capacityClass c m ≤ capacityClass d m := by
  have := Nat.div_le_div_right (c := m) (Nat.mul_le_mul_left 100 h)
  unfold capacityClass
  omega

/-- *Capacity Value*: the share of the resources still available, from 0 to 100, on a linear
scale, keeping the minimum usage of the existing services reserved. -/
@[req "REQ-36423-9.2.47-001" "REQ-36423-9.2.47-002" "REQ-36423-9.2.47-003"]
def capacityValue (total used reserved : Nat) : Nat := 100 * (total - max used reserved) / total

/-- The same for NR cells, SSB areas included. -/
@[req "REQ-36423-9.2.166-001" "REQ-36423-9.2.166-002" "REQ-36423-9.2.166-003"
  "REQ-36423-9.2.166-004"]
def nrCapacityValue (total used reserved : Nat) : Nat := capacityValue total used reserved

@[req "REQ-36423-9.2.166-005"]
def ssbAreaCapacityValue (total used reserved : Nat) : Nat := capacityValue total used reserved

theorem capacityValue_le (t u r : Nat) : capacityValue t u r ≤ 100 :=
  Nat.div_le_of_le_mul (by
    have := Nat.sub_le t (max u r)
    omega)

theorem capacityValue_full (t u r : Nat) (h : t ≤ u) : capacityValue t u r = 0 := by
  have : t - max u r = 0 := by omega
  simp [capacityValue, this]

/-- *CoMP Information* values from -100 to 100. -/
@[req "REQ-36423-9.2.74-001"]
def compValueOk (v : Int) : Bool := -100 ≤ v && v ≤ 100

/-! ## Other value rules -/

/-- A sidelink aggregate maximum bit rate of 0 is a logical error. -/
@[req "REQ-36423-9.2.97-001" "REQ-36423-9.2.159-001"]
def sidelinkAmbrOk (rate : Nat) : Bool := rate != 0

/-- *Criticality Diagnostics* does not use the criticality "ignore". -/
@[req "REQ-36423-9.2.7-001"]
def diagnosticsCriticalityOk (c : RanAp.Criticality) : Bool := c != .ignore

/-- The two causes with an explicit consequence. -/
inductive CauseAdvice where
  /-- The target is not in the pool area of the source: try an S1 handover. -/
  | tryS1Handover
  /-- A PDCP COUNT reached its maximum: the bearer may be released. -/
  | mayReleaseBearer
  deriving DecidableEq, Repr

/-- The cause values with these semantics. -/
inductive AdvisingCause where
  | invalidPoolArea
  | pdcpCountMaximum
  deriving DecidableEq, Repr

@[req "REQ-36423-9.2.6-001" "REQ-36423-9.2.6-002"]
def causeAdvice : AdvisingCause → CauseAdvice
  | .invalidPoolArea => .tryS1Handover
  | .pdcpCountMaximum => .mayReleaseBearer

/-- *Trace Activation*: a bit of the interfaces to trace says with 1 that the interface should
be traced and with 0 that it should not. -/
@[req "REQ-36423-9.2.2-001" "REQ-36423-9.2.2-002"]
def shouldBeTraced (interfaces : List Bool) (n : Nat) : Bool := interfaces.getD n false

/-! ## Bit strings spanning several subframes -/

/-- A bit map over consecutive subframes, one list of bits per subframe. -/
abbrev SubframeMap := List (List Bool)

/-- The resource coordination bit maps and RNTP span at most 40 subframes. -/
@[req "REQ-36423-9.2.19-001" "REQ-36423-9.2.116-001" "REQ-36423-9.2.117-001"]
def coordinationMapOk (m : SubframeMap) : Bool := m.length ≤ 40

/-- The second bit map of the resource coordination IEs has the same limit. -/
@[req "REQ-36423-9.2.116-002" "REQ-36423-9.2.117-002"]
def secondCoordinationMapOk (m : SubframeMap) : Bool := coordinationMapOk m

/-- The pattern of the CoMP hypothesis, data traffic resources and reserved subframes: it may
span several subframes and repeats. -/
@[req "REQ-36423-9.2.75-001" "REQ-36423-9.2.127-001" "REQ-36423-9.2.128-001"]
def patternAt (m : SubframeMap) (subframe : Nat) : Option (List Bool) := m[subframe % m.length]?

end FiveGLean.TS36423.Ies
