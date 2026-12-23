/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part2

/-!
# TS 29.274 information elements, clauses 8.83 to 8.154

Parameters that the clauses define by reference to another specification
(TS 32.422 MDT values, TS 29.336 monitoring values) are kept as raw octets.
The grouped IEs of this range (Overload and Load Control Information, Remote UE
Context, SCEF PDN Connection, V2X Context, PC5 QoS Parameters, PGW Change Info)
have their members listed by the clause 7 tables.
-/

namespace FiveGLean.TS29274.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29274

/-- The entries of a counted list value, or none when absent. -/
def itemsAt (env : Env) (i : Nat) : List (List UInt8) :=
  match env[i]? with
  | some (some (FiveGLean.TS29244.Ie.Val.items l)) => l
  | _ => []

/-- A length or count within bounds. -/
def lengthBetween (lo hi n : Nat) : Bool := decide (lo ≤ n) && decide (n ≤ hi)

/-! ## Features, timers and priorities -/

/-- Node Features (clause 8.83): the Supported-Features bit mask of octet 5. -/
def nodeFeatures : IeDef := { type := 152, layout := [flags] }

/-- Features of Table 8.83-1, bits 1 to 8 of octet 5. -/
inductive NodeFeature where
  | prn | mabr | ntsr | ciot | s1un | eth | mtedt | psset
  deriving DecidableEq, Repr

/-- Bit of a feature in octet 5. -/
def NodeFeature.bit : NodeFeature → Nat
  | .prn => 1 | .mabr => 2 | .ntsr => 3 | .ciot => 4
  | .s1un => 5 | .eth => 6 | .mtedt => 7 | .psset => 8

/-- A feature is supported when its bit is set; spare bits change nothing. -/
def NodeFeature.supported (f : NodeFeature) (vs : Env) : Bool := bitAt vs 0 f.bit

/-- MBMS Time to Data Transfer (clause 8.84). -/
def mbmsTimeToDataTransfer : IeDef := { type := 153, layout := [uint 1] }

/-- Duration of one unit of a 3-bit timer unit field (clauses 8.85 and 8.87). -/
@[req "REQ-29274-8.85-001" "REQ-29274-8.87-001"]
def timerUnitSeconds : Nat → Nat
  | 0 => 2 | 2 => 600 | 3 => 3600 | 4 => 36000 | _ => 60

/-- Seconds of an EPC Timer or Throttling Delay octet: unit in bits 8 to 6,
value in bits 5 to 1. Unit 7 is an infinite (EPC Timer) or deactivated
(Throttling) timer, given as `none`. -/
@[req "REQ-29274-8.87-002"]
def timerSeconds (octet : Nat) : Option Nat :=
  if octet / 32 = 7 then none else some (timerUnitSeconds (octet / 32) * (octet % 32))

/-- Both fields zero mean a stopped timer: a zero duration. -/
theorem timerSeconds_stopped : timerSeconds 0 = some 0 := rfl

/-- A percentage field of clauses 8.85, 8.113 and 8.115: values outside the
range are read as 0. -/
@[req "REQ-29274-8.85-002" "REQ-29274-8.85-003" "REQ-29274-8.113-001" "REQ-29274-8.113-002"]
def percentage (lo : Nat) (v : Nat) : Nat := if lo ≤ v ∧ v ≤ 100 then v else 0

theorem percentage_le (lo v : Nat) : percentage lo v ≤ 100 := by
  unfold percentage; split <;> omega

/-- Throttling (clause 8.85): delay octet and factor. -/
def throttling : IeDef := { type := 154, layout := [uint 1, uint 1] }

/-- Allocation/Retention Priority (clause 8.86): PVI bit 1, PL bits 3 to 6, PCI
bit 7. -/
def arp : IeDef := { type := 155, layout := [flags 0x7D] }

/-- EPC Timer (clause 8.87). -/
def epcTimer : IeDef := { type := 156, layout := [uint 1] }

/-- Signalling Priority Indication (clause 8.88): the LAPI flag. -/
@[req "REQ-29274-8.88-001" "REQ-29274-8.88-002" "REQ-29274-8.88-004"]
def signallingPriority : IeDef := { type := 157, layout := [flags 0x01] }

/-- LAPI is 0 when the IE is applicable but absent. -/
@[req "REQ-29274-8.88-003" "REQ-29274-8.88-005"]
def lapi (ie : Option Ie) : Bool :=
  match ie.bind signallingPriority.decode with
  | some vs => bitAt vs 0 1
  | none => false

theorem lapi_absent : lapi none = false := rfl

/-- TMGI (clause 8.89): the six octets of TS 24.008. -/
@[req "REQ-29274-8.89-001"]
def tmgi : IeDef := { type := 158, layout := [octets 6] }

/-- Additional MM context for SRVCC (clause 8.90): Classmark 2, Classmark 3 and
Supported Codec List, each empty when not available. -/
@[req "REQ-29274-8.90-001"]
def additionalMmContextSrvcc : IeDef := { type := 159, layout := [sized 1, sized 1, sized 1] }

/-- Additional flags for SRVCC (clause 8.91): ICS bit 1, VF bit 2. -/
def additionalFlagsSrvcc : IeDef := { type := 160, layout := [flags 0x03] }

/-! ## Trace, configuration and MBMS -/

/-- MDT Configuration (clause 8.93). Values are defined by TS 32.422; the
presence flags of octet `s` govern the optional parameters. -/
@[req "REQ-29274-8.93-001" "REQ-29274-8.93-002" "REQ-29274-8.93-007"]
def mdtConfiguration : IeDef :=
  { type := 162,
    layout :=
      [uint 1, octets 4, uint 1, uint 1, uint 1, uint 1, uint 1,
       sized 1,
       flags 0x0F,
       (uint 1).ifBit 8 1,
       (uint 1).ifBit 8 2,
       (uint 1).ifBit 8 3,
       (counted 1 3).ifBit 8 4],
    valid := fun (v : Env) =>
      -- the MDT PLMN list, when present, holds 1 to 16 PLMNs
      !bitAt v 8 4 || lengthBetween 1 16 (itemsAt v 12).length }

/-- The optional MDT parameters: field index and the bit of octet `s` (field 8)
that announces it. -/
def mdtOptionalFlags : List (Nat × Nat) := [(9, 1), (10, 2), (11, 3), (12, 4)]

/-- Each optional MDT parameter is present exactly when its flag of octet `s`
is set. -/
@[req "REQ-29274-8.93-003" "REQ-29274-8.93-004" "REQ-29274-8.93-005" "REQ-29274-8.93-006"]
theorem mdtConfiguration_presence (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] mdtConfiguration.layout vs = true)
    (p : Nat × Nat) (hp : p ∈ mdtOptionalFlags) (v : Option Val) (hv : vs[p.1]? = some v) :
    v.isSome = bitAt vs 8 p.2 := by
  simp only [mdtOptionalFlags, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 9 ((uint 1).ifBit 8 1) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 10 ((uint 1).ifBit 8 2) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 11 ((uint 1).ifBit 8 3) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 12 ((counted 1 3).ifBit 8 4) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this

/-- Additional Protocol Configuration Options (clause 8.94): PCO, or ePCO when
the ePDG supports Large APCO, from octet 3 of TS 24.008. -/
@[req "REQ-29274-8.94-001"]
def apco : IeDef := { type := 163, layout := [tailOctets] }

/-- Absolute Time of MBMS Data Transfer (clause 8.95), NTP 64-bit format. -/
def absoluteTimeMbmsDataTransfer : IeDef := { type := 164, layout := [uint 8] }

/-- H(e)NB Information Reporting (clause 8.96): the FTI flag. -/
@[req "REQ-29274-8.96-001"]
def henbInformationReporting : IeDef := { type := 165, layout := [flags 0x01] }

/-- IPv4 Configuration Parameters (clause 8.97): prefix length and default
router. -/
def ip4cp : IeDef :=
  { type := 166, layout := [uint 1, octets 4], valid := fun (v : Env) => decide (numAt v 0 ≤ 32) }

/-- Change to Report Flags (clause 8.98): SNCR bit 1, TZCR bit 2. -/
@[req "REQ-29274-8.98-004" "REQ-29274-8.98-005"]
def changeToReportFlags : IeDef := { type := 167, layout := [flags 0x03] }

/-- A flag of an applicable but absent flags IE is 0; spare bits are masked. -/
@[req "REQ-29274-8.98-003"]
def flagOfIe (d : IeDef) (ie : Option Ie) (bit : Nat) : Bool :=
  match ie.bind d.decode with
  | some vs => bitAt vs 0 bit
  | none => false

theorem flagOfIe_absent (d : IeDef) (bit : Nat) : flagOfIe d none bit = false := rfl

/-- Action Indication (clause 8.99). -/
def actionIndication : IeDef :=
  { type := 168, layout := [flags 0x07], valid := fun (v : Env) => decide (numAt v 0 < 4) }

/-- Actions of Table 8.99-1. -/
inductive Action where
  | none | deactivation | paging | pagingStop
  deriving DecidableEq, Repr

/-- Wire value of an action. -/
def Action.code : Action → Nat
  | .none => 0 | .deactivation => 1 | .paging => 2 | .pagingStop => 3

/-! ## Trusted WLAN and location -/

/-- TWAN Identifier (clause 8.100). Octet 5 holds BSSIDI (bit 1), CIVAI, PLMNI,
OPNAI and LAII (bit 5); each announces its fields. -/
@[req "REQ-29274-8.100-001" "REQ-29274-8.100-002" "REQ-29274-8.100-005" "REQ-29274-8.100-009"]
def twanIdentifier : IeDef :=
  { type := 169,
    layout :=
      [flags 0x1F,
       sized 1,
       (octets 6).ifBit 0 1,
       (sized 1).ifBit 0 2,
       (octets 3).ifBit 0 3,
       (sized 1).ifBit 0 4,
       (uint 1).ifBit 0 5,
       (sized 1).ifBit 0 5,
       (sized 1).ifBit 0 5],
    valid := fun (v : Env) => decide ((bytesAt v 1).length ≤ 32) }

/-- The optional TWAN fields: field index and the bit of octet 5 (field 0)
that announces it. -/
def twanPresenceFlags : List (Nat × Nat) := [(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 5), (8, 5)]

/-- An optional TWAN field is present exactly when its flag of octet 5 is
set. -/
theorem twanIdentifier_presence (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] twanIdentifier.layout vs = true)
    (p : Nat × Nat) (hp : p ∈ twanPresenceFlags) (v : Option Val) (hv : vs[p.1]? = some v) :
    v.isSome = bitAt vs 0 p.2 := by
  simp only [twanPresenceFlags, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 2 ((octets 6).ifBit 0 1) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 3 ((sized 1).ifBit 0 2) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 4 ((octets 3).ifBit 0 3) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 5 ((sized 1).ifBit 0 4) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 6 ((uint 1).ifBit 0 5) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 7 ((sized 1).ifBit 0 5) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 8 ((sized 1).ifBit 0 5) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this

/-- The BSSID is present exactly when BSSIDI is set. -/
@[req "REQ-29274-8.100-006" "REQ-29274-8.100-007" "REQ-29274-8.100-008"]
theorem twanIdentifier_bssid (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] twanIdentifier.layout vs = true)
    (v : Option Val) (hv : vs[2]? = some v) : v.isSome = bitAt vs 0 1 :=
  twanIdentifier_presence vs h (2, 1) (by decide) v hv

/-- The Civic Address field is present exactly when CIVAI is set. -/
@[req "REQ-29274-8.100-010" "REQ-29274-8.100-011"]
theorem twanIdentifier_civicAddress (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] twanIdentifier.layout vs = true)
    (v : Option Val) (hv : vs[3]? = some v) : v.isSome = bitAt vs 0 2 :=
  twanIdentifier_presence vs h (3, 2) (by decide) v hv

/-- The TWAN PLMN-ID and the Operator Name are present exactly when PLMNI and
OPNAI are set. -/
@[req "REQ-29274-8.100-014" "REQ-29274-8.100-018"]
theorem twanIdentifier_operator (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] twanIdentifier.layout vs = true)
    (plmn name : Option Val) (hp : vs[4]? = some plmn) (hn : vs[5]? = some name) :
    plmn.isSome = bitAt vs 0 3 ∧ name.isSome = bitAt vs 0 4 :=
  ⟨twanIdentifier_presence vs h (4, 3) (by decide) plmn hp,
    twanIdentifier_presence vs h (5, 4) (by decide) name hn⟩

/-- The Relay Identity and Circuit-ID fields are present when LAII is set. -/
@[req "REQ-29274-8.100-021"]
theorem twanIdentifier_relay (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] twanIdentifier.layout vs = true)
    (p : Nat × Nat) (hp : p ∈ [(6, 5), (7, 5), (8, 5)])
    (v : Option Val) (hv : vs[p.1]? = some v) (hl : bitAt vs 0 5 = true) : v.isSome = true := by
  have hm : p ∈ twanPresenceFlags := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have h5 : p.2 = 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  rw [twanIdentifier_presence vs h p hm v hv, h5, hl]

/-- Relay Identity Type values of Table 8.100-1. -/
def relayIdentityTypes : List Nat := [0, 1]

/-- ULI Timestamp (clause 8.101), NTP seconds. -/
def uliTimestamp : IeDef := { type := 170, layout := [uint 4] }

/-- MBMS Flags (clause 8.102): MSRI bit 1, LMRI bit 2. -/
def mbmsFlags : IeDef := { type := 171, layout := [flags 0x03] }

/-- TWAN Identifier Timestamp (clause 8.110), NTP seconds. -/
@[req "REQ-29274-8.110-001"]
def twanIdentifierTimestamp : IeDef := { type := 179, layout := [uint 4] }

/-! ## Causes, selection and node identity -/

/-- Protocol types of Table 8.103-0. -/
inductive RanNasProtocol where
  | s1ap | emm | esm | diameter | ikev2
  deriving DecidableEq, Repr

/-- Wire value of a protocol type. -/
@[req "REQ-29274-8.103-001"]
def RanNasProtocol.code : RanNasProtocol → Nat
  | .s1ap => 1 | .emm => 2 | .esm => 3 | .diameter => 4 | .ikev2 => 5

/-- Protocol of a wire value. -/
def RanNasProtocol.ofCode? : Nat → Option RanNasProtocol
  | 1 => some .s1ap | 2 => some .emm | 3 => some .esm | 4 => some .diameter | 5 => some .ikev2
  | _ => none

theorem RanNasProtocol.ofCode_code (p : RanNasProtocol) : ofCode? p.code = some p := by
  cases p <;> rfl

/-- RAN/NAS Cause (clause 8.103): protocol type (bits 8 to 5), cause type
(bits 4 to 1), then the cause value. -/
def ranNasCause : IeDef := { type := 172, layout := [uint 1, tailOctets] }

/-- Cause value of an RAN/NAS Cause field: one octet for S1-AP, EMM and ESM,
two for Diameter and IKEv2. -/
@[req "REQ-29274-8.103-004" "REQ-29274-8.103-007" "REQ-29274-8.103-010" "REQ-29274-8.103-013"]
def ranNasCauseValue? : RanNasProtocol → List UInt8 → Option Nat
  | .s1ap, [a] | .emm, [a] | .esm, [a] => some a.toNat
  | .diameter, [a, b] | .ikev2, [a, b] => some (a.toNat * 256 + b.toNat)
  | _, _ => none

/-- The Cause Type is a RAN cause group for S1-AP and ignored otherwise. -/
@[req "REQ-29274-8.103-008" "REQ-29274-8.103-011" "REQ-29274-8.103-014"]
def ranNasCauseType? (p : RanNasProtocol) (octet : Nat) : Option Nat :=
  if p = .s1ap then some (octet % 16) else none

/-- NAS and core-network causes carry the values of the protocol they name. -/
@[req "REQ-29274-8.103-006" "REQ-29274-8.103-009" "REQ-29274-8.103-012"]
def ranNasCauseOf? (vs : Env) : Option (RanNasProtocol × Option Nat × Nat) := do
  let p ← RanNasProtocol.ofCode? (numAt vs 0 / 16)
  match vs[1]? with
  | some (some (FiveGLean.TS29244.Ie.Val.bytes b)) => (ranNasCauseValue? p b).map (p, ranNasCauseType? p (numAt vs 0), ·)
  | _ => none

/-- CN Operator Selection Entity (clause 8.104). -/
def cnOperatorSelectionEntity : IeDef := { type := 173, layout := [flags 0x03] }

/-- Selection entity as interpreted: values 2 and 3 read as "network". -/
@[req "REQ-29274-8.104-001"]
def selectionEntity (v : Nat) : Nat := if v = 0 then 0 else 1

/-- Trusted WLAN Mode Indication (clause 8.105): SCM bit 1, MCM bit 2. -/
@[req "REQ-29274-8.105-001" "REQ-29274-8.105-002"]
def trustedWlanMode : IeDef := { type := 174, layout := [flags 0x03] }

/-- Node Number (clause 8.106): a non-empty ISDN-AddressString of TS 29.002. -/
@[req "REQ-29274-8.106-001" "REQ-29274-8.106-005"]
def nodeNumber : IeDef :=
  { type := 175, layout := [sized 1],
    valid := fun (v : Env) => !(bytesAt v 0).isEmpty }

/-- SGSN, MME and MSC numbers are international E.164 numbers in that format. -/
@[req "REQ-29274-8.106-004" "REQ-29274-8.106-007" "REQ-29274-8.106-010"]
def internationalNumber (n : List UInt8) : Bool :=
  match n with
  | a :: _ => (a.toNat / 16) % 8 == 1
  | [] => false

/-- Node Identifier (clause 8.107): Diameter name and realm. -/
@[req "REQ-29274-8.107-001"]
def nodeIdentifier : IeDef := { type := 176, layout := [sized 1, sized 1] }

/-- Kinds of identifier that require a name and a realm. -/
@[req "REQ-29274-8.107-005" "REQ-29274-8.107-008"]
def mmeSgsnIdentifierOk (vs : Env) : Bool := !(bytesAt vs 0).isEmpty && !(bytesAt vs 1).isEmpty

/-! ## Presence reporting areas -/

/-- Check the area elements (octets 9 onwards): the six count octets, the lists
in the order TAI, Macro eNodeB, Home eNodeB, ECGI, RAI, SAI, CGI, then the
count of Extended Macro eNodeB identities and those identities. A count of zero
leaves its list absent. -/
@[req "REQ-29274-8.108-010" "REQ-29274-8.108-012" "REQ-29274-8.108-014" "REQ-29274-8.108-016"]
def praElementsOk : List UInt8 → Bool
  | [] => true
  | a :: mm :: hm :: ec :: sai :: cgi :: rest =>
    let tai := a.toNat / 16
    let rai := a.toNat % 16
    let fixed := tai * 5 + (mm.toNat % 64) * 6 + (hm.toNat % 64) * 7 + (ec.toNat % 64) * 7 +
      rai * 7 + (sai.toNat % 64) * 7 + (cgi.toNat % 64) * 7
    match rest.drop fixed with
    | x :: ext => decide (fixed ≤ rest.length) && ext.length == (x.toNat % 64) * 6
    | [] => false
  | _ => false

/-- A valid list has exactly the octets that the counts announce, so a count of
zero leaves its list absent. -/
@[req "REQ-29274-8.108-018" "REQ-29274-8.108-020" "REQ-29274-8.108-022" "REQ-29274-8.108-024"]
theorem praElementsOk_length (a mm hm ec sai cgi : UInt8) (rest : List UInt8)
    (h : praElementsOk (a :: mm :: hm :: ec :: sai :: cgi :: rest) = true) :
    ∃ x ext, rest.drop (a.toNat / 16 * 5 + mm.toNat % 64 * 6 + hm.toNat % 64 * 7 +
        ec.toNat % 64 * 7 + a.toNat % 16 * 7 + sai.toNat % 64 * 7 + cgi.toNat % 64 * 7) =
      x :: ext ∧ ext.length = x.toNat % 64 * 6 := by
  simp only [praElementsOk] at h
  split at h
  · rename_i x ext e
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨x, ext, e, h.2⟩
  · exact absurd h Bool.false_ne_true

/-- Presence Reporting Area Action (clause 8.108): INAPRA (bit 4) and action
(bits 3 to 1), the PRA identifier and optionally the area elements. -/
@[req "REQ-29274-8.108-005" "REQ-29274-8.108-006" "REQ-29274-8.108-008"]
def praAction : IeDef :=
  { type := 177,
    layout := [flags 0x0F, octets 3, tailOctets],
    valid := fun (v : Env) =>
      lengthBetween 1 3 (numAt v 0 % 8) && praElementsOk (bytesAt v 2) }

/-- Exactly one of IPRA (bit 1), OPRA (bit 2) and INAPRA (bit 4) is set. -/
@[req "REQ-29274-8.109-013"]
def praStateOk (flagsNibble : Nat) : Bool :=
  decide (([0, 1, 3].filter (flagsNibble.testBit ·)).length = 1)

/-- Additional PRA entries of a PRA Set: three identifier octets and a flag
octet; the APRA flag (bit 3) announces the next one. -/
@[req "REQ-29274-8.109-005" "REQ-29274-8.109-006" "REQ-29274-8.109-007"]
def praAdditionalOk : Bool → List UInt8 → Bool
  | false, [] => true
  | true, _ :: _ :: _ :: f :: rest =>
    praStateOk f.toNat && praAdditionalOk (f.toNat.testBit 2) rest
  | _, _ => false

/-- Presence Reporting Area Information (clause 8.109): identifier, INAPRA,
APRA, OPRA and IPRA flags, then the additional entries. An inactive PRA Set has
no additional entry. -/
@[req "REQ-29274-8.109-001" "REQ-29274-8.109-002" "REQ-29274-8.109-009"]
def praInformation : IeDef :=
  { type := 178,
    layout := [octets 3, flags 0x0F, tailOctets],
    valid := fun (v : Env) =>
      praStateOk (numAt v 1) && !(bitAt v 1 4 && bitAt v 1 3) &&
        praAdditionalOk (bitAt v 1 3) (bytesAt v 2) }

/-! ## Capacity, paging and numbers -/

/-- Metric (clause 8.113). -/
def metric : IeDef := { type := 182, layout := [uint 1] }

/-- Sequence Number (clause 8.114). -/
def sequenceNumberIe : IeDef := { type := 183, layout := [uint 4] }

/-- The relative capacity of clause 8.115: values outside 1 to 100 are read
as 0. -/
@[req "REQ-29274-8.115-001" "REQ-29274-8.115-002"]
def apnRelativeCapacity (v : Nat) : Nat := percentage 1 v

/-- APN and Relative Capacity (clause 8.115). -/
def apnAndRelativeCapacity : IeDef := { type := 184, layout := [uint 1, sized 1] }

/-- WLAN Offloadability Indication (clause 8.116): UTRAN bit 1, E-UTRAN bit 2. -/
def wlanOffloadability : IeDef := { type := 185, layout := [flags 0x03] }

/-- Paging and Service Information (clause 8.117): EBI, PPI flag and Paging
Policy Indication. -/
@[req "REQ-29274-8.117-001" "REQ-29274-8.117-002" "REQ-29274-8.117-003" "REQ-29274-8.117-004"]
def pagingAndServiceInformation : IeDef :=
  { type := 186, layout := [flags 0x0F, flags 0x01, (flags 0x3F).ifBit 1 1] }

/-- Without PPI the Paging Policy Indication octet is absent. -/
@[req "REQ-29274-8.117-005"]
def pagingPolicy? (vs : Env) : Option Nat := if bitAt vs 1 1 then some (numAt vs 2) else none

/-- Integer Number (clause 8.118): the Length field gives the size. -/
@[req "REQ-29274-8.118-001"]
def integerNumber : IeDef :=
  { type := 187, layout := [tailOctets],
    valid := fun (v : Env) => !(bytesAt v 0).isEmpty }

/-- Uses of the Integer Number IE. -/
inductive IntegerUse where
  | maximumWaitTime | dlBufferingSuggestedPacketCount | ueUsageType
  | remainingRunningServiceGapTimer | dlDataPacketSize
  deriving DecidableEq, Repr

/-- Permitted lengths of each use. -/
@[req "REQ-29274-8.118-002" "REQ-29274-8.118-003" "REQ-29274-8.118-004" "REQ-29274-8.118-005"]
def IntegerUse.lengths : IntegerUse → List Nat
  | .maximumWaitTime => [2]
  | .dlBufferingSuggestedPacketCount => [1, 2]
  | .ueUsageType => [1]
  | .remainingRunningServiceGapTimer => [4]
  | .dlDataPacketSize => [2]

/-- Value of an Integer Number of a given use. -/
@[req "REQ-29274-8.118-006"]
def IntegerUse.value? (u : IntegerUse) (b : List UInt8) : Option Nat :=
  if b.length ∈ u.lengths then some (Bytes.beDecode b) else none

/-- Millisecond Time Stamp (clause 8.119), 48 bits. -/
def millisecondTimeStamp : IeDef := { type := 188, layout := [uint 6] }

/-! ## Monitoring events, cell lists and remote UEs -/

/-- Monitoring Event Information (clause 8.120). The flags SRIE, NSCF, NSUI and
NSUR are in bits 8 to 5 of octet 4 (`Ie.spare`), not in the value. -/
@[req "REQ-29274-8.120-001" "REQ-29274-8.120-007"]
def monitoringEventInformation : IeDef :=
  { type := 189, layout := [uint 4, sized 1, uint 2, tailOctets] }

/-- With SRIE (bit 4 of the flag nibble) the 64-bit SCEF Reference ID Ext is
present and replaces the SCEF Reference ID. -/
@[req "REQ-29274-8.120-002" "REQ-29274-8.120-003"]
def monitoringReferenceId? (flagsNibble : Nat) (vs : Env) : Option Nat :=
  if flagsNibble.testBit 3 then
    if 8 ≤ (bytesAt vs 3).length then some (Bytes.beDecode ((bytesAt vs 3).take 8)) else none
  else some (numAt vs 0)

/-- ECGI List (clause 8.121): a count and that many 7-octet ECGIs. -/
@[req "REQ-29274-8.121-001" "REQ-29274-8.121-002" "REQ-29274-8.121-003" "REQ-29274-8.121-004"]
def ecgiList : IeDef := { type := 190, layout := [counted 2 7] }

/-- Remote User ID (clause 8.123): the IMSI, then MSISDN and IMEI when their
flags (MSISDNF bit 1, IMEIF bit 2) are set, each with its length. -/
@[req "REQ-29274-8.123-001" "REQ-29274-8.123-002" "REQ-29274-8.123-003" "REQ-29274-8.123-004"]
def remoteUserId : IeDef :=
  { type := 192,
    layout := [flags 0x03, sized 1, (sized 1).ifBit 0 1, (sized 1).ifBit 0 2] }

/-- Remote UE IP information (clause 8.124), coded as in TS 24.301. -/
def remoteUeIpInformation : IeDef := { type := 193, layout := [tailOctets] }

/-- CIoT Optimizations Support Indication (clause 8.125): SGNIPDN bit 1,
SCNIPDN, AWOPDN, IHCSI bit 4. -/
def ciotOptimizationsSupport : IeDef := { type := 194, layout := [flags 0x0F] }

/-! ## Compression, rate control and usage reports -/

/-- Header Compression Configuration (clause 8.127): ROHC profile bit map and
MAX_CID. -/
@[req "REQ-29274-8.127-001" "REQ-29274-8.127-004"]
def headerCompressionConfiguration : IeDef :=
  { type := 196, layout := [flags, flags, uint 2],
    valid := fun (v : Env) => decide (1 ≤ numAt v 2) && decide (numAt v 2 ≤ 16383) }

/-- The No Compression profile is allowed as soon as one bit of the two ROHC
profile octets is set. -/
@[req "REQ-29274-8.127-003"]
def noCompressionAllowed (profiles₁ profiles₂ : Nat) : Bool := profiles₁ != 0 || profiles₂ != 0

/-- Extended Protocol Configuration Options (clause 8.128), coded as in
TS 24.301 from octet 4. -/
def epco : IeDef := { type := 197, layout := [tailOctets] }

/-- Serving PLMN Rate Control (clause 8.129): uplink and downlink limits. -/
@[req "REQ-29274-8.129-002"]
def servingPlmnRateControl : IeDef :=
  { type := 198, layout := [uint 2, uint 2],
    valid := fun (v : Env) =>
      (numAt v 0 == 0 || decide (10 < numAt v 0)) &&
        (numAt v 1 == 0 || decide (10 < numAt v 1)) }

/-- A rate of zero means that Serving PLMN Rate Control does not apply. -/
@[req "REQ-29274-8.129-003"]
def rateLimit? (v : Nat) : Option Nat := if v = 0 then none else some v

/-- Counter (clause 8.130): NTP time stamp and counter. -/
@[req "REQ-29274-8.130-001"]
def counterIe : IeDef := { type := 199, layout := [uint 4, uint 1] }

/-- Mapped UE Usage Type (clause 8.131). -/
@[req "REQ-29274-8.131-001" "REQ-29274-8.131-002"]
def mappedUeUsageType : IeDef := { type := 200, layout := [uint 2] }

/-- Secondary RAT Usage Data Report (clause 8.132): flags IRPGW (bit 1), IRSGW
and SRUDN (bit 3), RAT type, EBI, start and end times, downlink and uplink
octet counts and, with SRUDN, the NGAP transfer container. -/
@[req "REQ-29274-8.132-002" "REQ-29274-8.132-003" "REQ-29274-8.132-011" "REQ-29274-8.132-012"]
def secondaryRatUsageDataReport : IeDef :=
  { type := 201,
    layout := [flags 0x07, uint 1, flags 0x0F, uint 4, uint 4, uint 8, uint 8,
      (sized 1).ifBit 0 3] }

/-- Which gateways store a usage report. -/
@[req "REQ-29274-8.132-005"]
def usageReportForSgw (vs : Env) : Bool := bitAt vs 0 2

/-- The SGW forwards the report to the PGW when IRPGW is set. -/
@[req "REQ-29274-8.132-008" "REQ-29274-7.3.14-046"]
def usageReportForPgw (vs : Env) : Bool := bitAt vs 0 1

/-- UP Function Selection Indication Flags (clause 8.133): DCNR bit 1. -/
@[req "REQ-29274-8.133-001" "REQ-29274-8.133-005" "REQ-29274-8.133-006"]
def upFunctionSelectionFlags : IeDef := { type := 202, layout := [flags 0x01] }

/-- DCNR is read through `flagOfIe`, so an absent IE or a spare bit reads 0. -/
@[req "REQ-29274-8.133-004" "REQ-29274-8.133-007"]
def dcnrRequested (ie : Option Ie) : Bool := flagOfIe upFunctionSelectionFlags ie 1

/-- Maximum Packet Loss Rate (clause 8.134): UL flag (bit 1), DL flag (bit 2)
and rates in tenths of percent. -/
@[req "REQ-29274-8.134-001" "REQ-29274-8.134-004" "REQ-29274-8.134-007"]
def maximumPacketLossRate : IeDef :=
  { type := 203, layout := [flags 0x03, (uint 2).ifBit 0 1, (uint 2).ifBit 0 2],
    valid := fun (v : Env) =>
      (!bitAt v 0 1 || decide (numAt v 1 ≤ 1000)) && (!bitAt v 0 2 || decide (numAt v 2 ≤ 1000)) }

/-- Uplink and downlink loss rates, present with their flags. -/
@[req "REQ-29274-8.134-002" "REQ-29274-8.134-003" "REQ-29274-8.134-005" "REQ-29274-8.134-006"]
def lossRates (vs : Env) : Option Nat × Option Nat :=
  (if bitAt vs 0 1 then some (numAt vs 1) else none,
   if bitAt vs 0 2 then some (numAt vs 2) else none)

/-- APN Rate Control Status (clause 8.135). -/
def apnRateControlStatus : IeDef := { type := 204, layout := [uint 4, uint 4, uint 4, uint 8] }

/-! ## Trace, V2X and recent IEs -/

/-- Extended Trace Information (clause 8.136): Trace Reference, then the
length-prefixed TS 32.422 lists and the collection entity address. -/
def extendedTraceInformation : IeDef :=
  { type := 205, layout := [octets 3, octets 3, sized 1, sized 1, uint 1, sized 1, sized 1] }

/-- Monitoring Event Extension Information (clause 8.137): LRTP bit 1, SRIE
bit 2. -/
@[req "REQ-29274-8.137-001" "REQ-29274-8.137-002" "REQ-29274-8.137-003" "REQ-29274-8.137-005"]
def monitoringEventExtension : IeDef :=
  { type := 206,
    layout := [flags 0x03, uint 4, sized 1, (uint 4).ifBit 0 1, (uint 8).ifBit 0 2] }

/-- The extended reference identifier replaces the 32-bit one. -/
@[req "REQ-29274-8.137-004"]
def monitoringExtensionReferenceId (vs : Env) : Nat :=
  if bitAt vs 0 2 then numAt vs 4 else numAt vs 1

/-- The target restarts the periodic location reporting timer. -/
@[req "REQ-29274-8.137-006" "REQ-29274-8.137-007"]
def periodicTimerRestart (remaining periodic : Nat) (expired : Bool) : Nat :=
  if expired then periodic else remaining

/-- Additional RRM Policy Index (clause 8.138). -/
def additionalRrmPolicyIndex : IeDef := { type := 207, layout := [uint 4] }

/-- Services Authorized (clause 8.141): vehicle and pedestrian UE. -/
@[req "REQ-29274-8.141-001"]
def servicesAuthorized : IeDef := { type := 210, layout := [uint 1, uint 1] }

/-- Bit Rate (clause 8.142), kilobits per second. -/
@[req "REQ-29274-8.142-001"]
def bitRate : IeDef := { type := 211, layout := [uint 4] }

/-- PC5 QoS Flow (clause 8.143): Range flag, PQI, guaranteed and maximum flow
bit rates, and the range when flagged. -/
@[req "REQ-29274-8.143-001" "REQ-29274-8.143-002"]
def pc5QosFlow : IeDef :=
  { type := 212, layout := [flags 0x01, uint 1, uint 4, uint 4, (uint 1).ifBit 0 1] }

/-- Rates are rounded up to the next kilobit per second (`kbpsOfBps`); a non-GBR
flow sends both rates as zero. -/
@[req "REQ-29274-8.143-003" "REQ-29274-8.143-004" "REQ-29274-8.143-005"]
def pc5Rates (gbr : Bool) (guaranteedBps maximumBps : Nat) : Nat × Nat :=
  if gbr then (kbpsOfBps guaranteedBps, kbpsOfBps maximumBps) else (0, 0)

/-- IPv4 address field of the SGi PtP tunnel address: four octets, present with
the V4 bit. -/
@[req "REQ-29274-8.144-006"]
def sgiPtpIpv4 : Slot := (octets 4).ifBit 0 1

/-- IPv6 prefix and interface identifier: sixteen octets, present with the V6
bit. -/
@[req "REQ-29274-8.144-007"]
def sgiPtpIpv6 : Slot := (octets 16).ifBit 0 2

/-- UDP port number: two octets, present with the Port bit. -/
@[req "REQ-29274-8.144-008"]
def sgiPtpPort : Slot := (uint 2).ifBit 0 3

/-- SGi PtP Tunnel Address (clause 8.144): V4 (bit 1), V6 (bit 2) and Port
(bit 3); at most one address family. -/
@[req "REQ-29274-8.144-001" "REQ-29274-8.144-002" "REQ-29274-8.144-003" "REQ-29274-8.144-004"]
def sgiPtpTunnelAddress : IeDef :=
  { type := 213,
    layout := [flags 0x07, sgiPtpIpv4, sgiPtpIpv6, sgiPtpPort],
    valid := fun (v : Env) => !(bitAt v 0 1 && bitAt v 0 2) }

/-- The Port Number field is present exactly when the Port bit is set. -/
@[req "REQ-29274-8.144-005"]
theorem sgiPtp_portPresence (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] sgiPtpTunnelAddress.layout vs = true)
    (v : Option Val) (hv : vs[3]? = some v) : v.isSome = bitAt vs 0 3 := by
  have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 3 ((uint 2).ifBit 0 3) v rfl hv
  simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this

/-- PGW FQDN (clause 8.146): DNS labels without the trailing zero octet. -/
@[req "REQ-29274-8.146-002"]
def pgwFqdn : IeDef := { type := 215, layout := [tailOctets] }

/-- Group Id (clause 8.147), coded as in TS 29.244. -/
@[req "REQ-29274-8.147-001"]
def groupId : IeDef := { type := 216, layout := [tailOctets] }

/-- PSCell ID (clause 8.148): PLMN and the 36-bit NR Cell Identity. -/
@[req "REQ-29274-8.148-001" "REQ-29274-8.148-003" "REQ-29274-8.148-004"]
def psCellId : IeDef :=
  { type := 217, layout := [octets 3, flags 0x0F, uint 4] }

/-- The NR Cell Identity: bits 4 to 1 of octet 8 are the most significant. -/
@[req "REQ-29274-8.148-005"]
def nrCellIdentity (vs : Env) : Nat := numAt vs 1 * 2 ^ 32 + numAt vs 2

theorem nrCellIdentity_lt (vs : Env) (h : numAt vs 1 < 16) (h' : numAt vs 2 < 2 ^ 32) :
    nrCellIdentity vs < 2 ^ 36 := by
  simp only [nrCellIdentity]; omega

/-- UP Security Policy (clause 8.149): user plane integrity policy. -/
@[req "REQ-29274-8.149-001" "REQ-29274-8.149-002"]
def upSecurityPolicy : IeDef :=
  { type := 218, layout := [flags 0x03], valid := fun (v : Env) => decide (numAt v 0 < 3) }

/-- Alternative IMSI (clause 8.150): TBCD digits. -/
def alternativeImsi : IeDef :=
  { type := 219, layout := [tailOctets],
    valid := fun (v : Env) => tbcdValid 0 (bytesAt v 0) }

/-- NF Instance ID (clause 8.151): 36 ASCII characters. -/
@[req "REQ-29274-8.151-001" "REQ-29274-8.151-002"]
def nfInstanceId : IeDef :=
  { type := 220, layout := [octets 36],
    valid := fun (v : Env) => (bytesAt v 0).all (fun c => decide (c.toNat < 128)) }

/-- Timer in Seconds (clause 8.152). -/
@[req "REQ-29274-8.152-001"]
def timerInSeconds : IeDef := { type := 221, layout := [uint 3] }

/-- MDT Configuration NR (clause 8.153). Values are defined by TS 32.422; the
flags of octet `c` govern the optional parameters. -/
@[req "REQ-29274-8.153-001" "REQ-29274-8.153-002" "REQ-29274-8.153-008" "REQ-29274-8.153-011"]
def mdtConfigurationNr : IeDef :=
  { type := 222,
    layout :=
      [uint 1, octets 4, uint 1, uint 1, uint 1, uint 1, uint 1, uint 1,
       sized 1,
       flags 0x3F,
       (uint 1).ifBit 9 1,
       (uint 1).ifBit 9 2,
       (uint 1).ifBit 9 3,
       (uint 1).ifBit 9 4,
       (sized 1).ifBit 9 5,
       (counted 1 3).ifBit 9 6],
    valid := fun (v : Env) =>
      (!bitAt v 9 5 || lengthBetween 1 3 (bytesAt v 14).length) &&
        (!bitAt v 9 6 || lengthBetween 1 16 (itemsAt v 15).length) }

/-- The optional NR MDT parameters: field index and the bit of octet `c`
(field 9) that announces it. -/
def mdtNrOptionalFlags : List (Nat × Nat) :=
  [(10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6)]

/-- Each optional NR MDT parameter is present exactly when its flag of octet `c`
is set. -/
theorem mdtConfigurationNr_presence (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] mdtConfigurationNr.layout vs = true)
    (p : Nat × Nat) (hp : p ∈ mdtNrOptionalFlags) (v : Option Val) (hv : vs[p.1]? = some v) :
    v.isSome = bitAt vs 9 p.2 := by
  simp only [mdtNrOptionalFlags, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 10 ((uint 1).ifBit 9 1) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 11 ((uint 1).ifBit 9 2) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 12 ((uint 1).ifBit 9 3) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 13 ((uint 1).ifBit 9 4) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 14 ((sized 1).ifBit 9 5) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this
  · have := FiveGLean.TS29244.Ie.wfFrom_isSome _ [] vs h 15 ((counted 1 3).ifBit 9 6) v rfl hv
    simpa [Slot.ifBit, Slot.when, bitAt, numAt, List.getElem?_take] using this

/-- The NR collection periods and the positioning method follow their flags. -/
@[req "REQ-29274-8.153-003" "REQ-29274-8.153-004" "REQ-29274-8.153-005" "REQ-29274-8.153-006"]
theorem mdtConfigurationNr_periods (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] mdtConfigurationNr.layout vs = true)
    (p : Nat × Nat) (hp : p ∈ [(10, 1), (11, 2), (12, 3), (13, 4)])
    (v : Option Val) (hv : vs[p.1]? = some v) : v.isSome = bitAt vs 9 p.2 :=
  mdtConfigurationNr_presence vs h p
    ((by decide : ∀ q ∈ [(10, 1), (11, 2), (12, 3), (13, 4)], q ∈ mdtNrOptionalFlags) p hp) v hv

/-- The sensor measurement list and the MDT PLMN list follow their flags. -/
@[req "REQ-29274-8.153-007" "REQ-29274-8.153-010"]
theorem mdtConfigurationNr_lists (vs : Env)
    (h : FiveGLean.TS29244.Ie.wfFrom [] mdtConfigurationNr.layout vs = true)
    (p : Nat × Nat) (hp : p ∈ [(14, 5), (15, 6)])
    (v : Option Val) (hv : vs[p.1]? = some v) : v.isSome = bitAt vs 9 p.2 :=
  mdtConfigurationNr_presence vs h p
    ((by decide : ∀ q ∈ [(14, 5), (15, 6)], q ∈ mdtNrOptionalFlags) p hp) v hv

/-- URI (clause 8.154): an RFC 3986 URI. -/
@[req "REQ-29274-8.154-001"]
def uri : IeDef := { type := 223, layout := [tailOctets] }

#guard timerSeconds 0x21 = some 60
#guard timerSeconds 0xE0 = none
#guard praElementsOk []
#guard praElementsOk [0x10, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0]
#guard !praElementsOk [0x10, 0, 0, 0, 0, 0, 1, 2, 3]
#guard praInformation.wf [some (.bytes [1, 2, 3]), some (.num 1), some (.bytes [])]
#guard !praInformation.wf [some (.bytes [1, 2, 3]), some (.num 3), some (.bytes [])]
#guard upSecurityPolicy.decode { type := 218, content := [2] } = some [some (.num 2)]

end FiveGLean.TS29274.Ie
