/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 24.007 clause 11.2.1: formats and categories of standard information elements

A standard information element (IE) has up to three parts, in this order: an
information element identifier (IEI), a length indicator (LI) and a value
part. Table 11.1 lists the seven formats (T, V, TV, LV, TLV, LV-E, TLV-E) and
clause 11.2.1.1.4 the five categories (type 1, 2, 3, 4 and 6).

`IEShape` is how a message description (in TS 24.501 and the other protocol
specifications) declares one IE: its category, its format, and its IEI when
it has one. The format and the type of a shape are derived from it, so a shape
can never pair a type with a format that clause 11.2.1.1.4 does not allow.
-/

namespace FiveGLean.TS24007

open FiveGLean.Core

/-- The L3 protocols named in TS 24.007 (table 11.2 and table 11.2.3.1.1A.1). -/
inductive L3Protocol where
  | groupCallControl | broadcastCallControl | esm | callControl | gttp | mm | rr | emm
  | gmm | sms | sm | ss | lcs | test
  | fiveGMM | fiveGSM
  deriving Repr, DecidableEq, Inhabited

/-- The formats of table 11.1. -/
inductive Format where
  | T | V | TV | LV | TLV | LVE | TLVE
  deriving Repr, DecidableEq, Inhabited

namespace Format

/-- Table 11.1, column "IEI present". -/
@[req "REQ-24007-11.2.1.1-002"]
def hasIEI : Format → Bool
  | T | TV | TLV | TLVE => true
  | V | LV | LVE => false

/-- Table 11.1, column "LI present". -/
@[req "REQ-24007-11.2.1.1-003"]
def hasLI : Format → Bool
  | LV | TLV | LVE | TLVE => true
  | T | V | TV => false

/-- Table 11.1, column "Value part present". -/
@[req "REQ-24007-11.2.1.1-004"]
def hasValue : Format → Bool
  | T => false
  | _ => true

/-- Size in octets of the LI (clause 11.2.1.1.2): one octet for LV and TLV, two
octets (big-endian) for LV-E and TLV-E. -/
def liOctets : Format → Nat
  | LV | TLV => 1
  | LVE | TLVE => 2
  | T | V | TV => 0

/-- Largest value part allowed by the LI (clause 11.2.1.1.1): 255 octets for LV
and TLV, 65535 octets for LV-E and TLV-E; `none` when there is no LI. -/
def maxValueLength : Format → Option Nat
  | LV | TLV => some 255
  | LVE | TLVE => some 65535
  | T | V | TV => none

/-- A non-mandatory IE needs one of these formats (clause 11.2.1.1.3). -/
@[req "REQ-24007-11.2.1.1.3-001"]
def allowedForNonMandatory (f : Format) : Bool := f.hasIEI

/-- Formats LV-E and TLV-E. -/
def isExtended : Format → Bool
  | LVE | TLVE => true
  | _ => false

theorem maxValueLength_some_iff_hasLI (f : Format) : f.maxValueLength.isSome = f.hasLI := by
  cases f <;> rfl

end Format

/-- Clause 11.2.1.1: in GPRS GMM and GPRS SM messages, LV-E and TLV-E may be
used only after the MS and the network have negotiated their support. For the
other protocols that use them (5GMM, 5GSM, EMM, ESM, ...) their use is fixed
by the protocol specification, which is why this predicate only constrains GMM
and SM. -/
@[req "REQ-24007-11.2.1.1-006"]
def extendedFormatUsable (p : L3Protocol) (negotiated : Bool) (f : Format) : Bool :=
  if f.isExtended && (p == .gmm || p == .sm) then negotiated else true

/-- The five categories of standard IEs of clause 11.2.1.1.4. -/
inductive IEType where
  | type1 | type2 | type3 | type4 | type6
  deriving Repr, DecidableEq, Inhabited

/-- Formats allowed for each category (clause 11.2.1.1.4). -/
def IEType.formats : IEType → List Format
  | .type1 => [.V, .TV]
  | .type2 => [.T]
  | .type3 => [.V, .TV]
  | .type4 => [.LV, .TLV]
  | .type6 => [.LVE, .TLVE]

/-- Whether every value of the category has the same length (types 1, 2, 3)
or the length may vary (types 4 and 6). -/
def IEType.variableLength : IEType → Bool
  | .type4 | .type6 => true
  | _ => false

/-- How a message description declares one IE.

* `v1`: type 1, format V, a half-octet value (pairs share an octet, see
  `ImperativePart`).
* `tv1 iei`: type 1, format TV: IEI in bits 8 to 5, value in bits 4 to 1.
* `t2 iei`: type 2, format T: one IEI octet, empty value.
* `v3 len` and `tv3 iei len`: type 3, a value of `len ≥ 1` octets.
* `lv`, `tlv iei`: type 4, one-octet LI, value of 0 to 255 octets.
* `lve`, `tlve iei`: type 6, two-octet LI, value of 0 to 65535 octets. -/
inductive IEShape where
  | v1
  | tv1 (iei : Fin 16)
  | t2 (iei : UInt8)
  | v3 (len : Nat)
  | tv3 (iei : UInt8) (len : Nat)
  | lv
  | tlv (iei : UInt8)
  | lve
  | tlve (iei : UInt8)
  deriving Repr, DecidableEq, Inhabited

namespace IEShape

/-- The category of a shape. -/
def ieType : IEShape → IEType
  | v1 | tv1 _ => .type1
  | t2 _ => .type2
  | v3 _ | tv3 _ _ => .type3
  | lv | tlv _ => .type4
  | lve | tlve _ => .type6

/-- The format of a shape. -/
def format : IEShape → Format
  | v1 | v3 _ => .V
  | tv1 _ | tv3 _ _ => .TV
  | t2 _ => .T
  | lv => .LV
  | tlv _ => .TLV
  | lve => .LVE
  | tlve _ => .TLVE

/-- The full IEI octet of a shape with a one-octet IEI. -/
def ieiOctet? : IEShape → Option UInt8
  | t2 i | tv3 i _ | tlv i | tlve i => some i
  | _ => none

/-- A shape is well formed when a type 3 value has at least one octet
(clause 11.2.1.1.4). -/
def WellFormed : IEShape → Prop
  | v3 len | tv3 _ len => 1 ≤ len
  | _ => True

instance (s : IEShape) : Decidable s.WellFormed := by
  cases s <;> simp only [WellFormed] <;> infer_instance

/-- Every shape pairs its category with a format that clause 11.2.1.1.4
allows for it. -/
theorem format_mem_formats (s : IEShape) : s.format ∈ s.ieType.formats := by
  cases s <;> simp [format, ieType, IEType.formats]

/-- Length of the IEI of a shape, in half octets: a type 1 TV IE has a
half-octet IEI, the other formats with an IEI a full octet, V and LV formats
none. -/
def ieiHalfOctets : IEShape → Nat
  | tv1 _ => 1
  | t2 _ | tv3 _ _ | tlv _ | tlve _ => 2
  | v1 | v3 _ | lv | lve => 0

/-- Clause 11.2.1.1.1: `ValueLengthOk s value iei` says that a value part of
`value` half octets and an IEI of `iei` half octets fit the shape `s`. A value
part is a half octet (type 1: with format TV the IEI is a half octet too) or an
integral number of octets: none for type 2, `len ≥ 1` for type 3, 0 to 255 for
LV and TLV, 0 to 65535 for LV-E and TLV-E. -/
@[req "REQ-24007-11.2.1.1.1-002"]
def ValueLengthOk (s : IEShape) (value iei : Nat) : Prop :=
  iei = s.ieiHalfOctets ∧
  match s with
  | v1 | tv1 _ => value = 1
  | t2 _ => value = 0
  | v3 len | tv3 _ len => value = 2 * len ∧ 1 ≤ len
  | lv | tlv _ => value % 2 = 0 ∧ value ≤ 2 * 255
  | lve | tlve _ => value % 2 = 0 ∧ value ≤ 2 * 65535

/-- Clause 11.2.1.1.2: a shape that admits values of two different lengths has
a format with a length indicator. -/
@[req "REQ-24007-11.2.1.1.2-001"]
theorem hasLI_of_different_lengths (s : IEShape) (n m iei : Nat)
    (hn : s.ValueLengthOk n iei) (hm : s.ValueLengthOk m iei) (h : n ≠ m) :
    s.format.hasLI = true := by
  cases s <;> simp [ValueLengthOk] at hn hm <;> first | rfl | omega

end IEShape
end FiveGLean.TS24007
