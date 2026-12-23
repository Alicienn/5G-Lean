/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 9.9.4.2, 9.9.4.3, 9.9.4.29 and 9.9.4.30: bit rates and QoS

Value codings of the APN-AMBR, EPS quality of service, extended APN-AMBR and extended quality of
service information elements. Bit rates are in kbps. Octet values are natural numbers below 256.
Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.BitRate

open FiveGLean.Spec

/-! ## Value codings -/

/-- Base octet of a bit rate (APN-AMBR octets 3 and 4, QoS octets 4 to 7); `none` for the value
0, which is reserved or "subscribed". The value 255 means 0 kbps. -/
def baseRate (v : Nat) : Option Nat :=
  if v = 0 then none
  else if v ≤ 63 then some v
  else if v ≤ 127 then some (64 + (v - 64) * 8)
  else if v ≤ 254 then some (576 + (v - 128) * 64)
  else some 0

/-- Extended octet, values 1 to 250; 0 means "use the base octet". -/
def extRate (v : Nat) : Nat :=
  if v ≤ 74 then 8600 + v * 100
  else if v ≤ 186 then 16000 + (v - 74) * 1000
  else 128000 + (v - 186) * 2000

/-- Extended-2 octet of the EPS QoS, values 1 to 246. -/
def ext2Rate (v : Nat) : Nat :=
  if v ≤ 61 then 256000 + v * 4000
  else if v ≤ 161 then 500000 + (v - 61) * 10000
  else 1500000 + (v - 161) * 100000

/-- Largest base code not above `r`, for `r` up to 8640 kbps. -/
def encodeBase (r : Nat) : Nat :=
  if r = 0 then 255
  else if r ≤ 63 then r
  else if r < 576 then 64 + (r - 64) / 8
  else 128 + (r - 576) / 64

/-- Extended code for `r` between 8640 kbps and 256 Mbps. -/
def encodeExt (r : Nat) : Nat :=
  if r ≤ 16000 then max 1 ((r - 8600) / 100)
  else if r ≤ 128000 then 74 + (r - 16000) / 1000
  else 186 + (r - 128000) / 2000

/-- Extended-2 code of the EPS QoS for `r` between 256 Mbps and 10 Gbps. -/
def encodeExt2 (r : Nat) : Nat :=
  if r ≤ 500000 then max 1 ((r - 256000) / 4000)
  else if r ≤ 1500000 then 61 + (r - 500000) / 10000
  else 161 + (r - 1500000) / 100000

/-! ## EPS quality of service (9.9.4.3) -/

/-- The octets that carry one bit rate, and whether the extended QoS IE carries it too. -/
structure RateOctets where
  base : Nat
  ext : Nat := 0
  ext2 : Nat := 0
  extendedIe : Bool := false
  deriving DecidableEq, Repr

/-- Coding of one bit rate by the sending entity. -/
def encodeRate (r : Nat) : RateOctets :=
  if r ≤ 8640 then { base := encodeBase r }
  else if r ≤ 256000 then { base := 254, ext := encodeExt r }
  else if r ≤ 10000000 then { base := 254, ext := 250, ext2 := encodeExt2 r }
  else { base := 254, ext := 250, ext2 := 246, extendedIe := true }

/-- The four bit rates of an EPS QoS. -/
structure Rates (α : Type) where
  mbrUl : α
  mbrDl : α
  gbrUl : α
  gbrDl : α
  deriving DecidableEq, Repr

/-- Coding of the four rates: each uses its own base, extended and extended-2 octets. -/
def encodeRates (q : Rates Nat) : Rates RateOctets :=
  ⟨encodeRate q.mbrUl, encodeRate q.mbrDl, encodeRate q.gbrUl, encodeRate q.gbrDl⟩

theorem encodeRate_above_base (r : Nat) (h : 8640 < r) : (encodeRate r).base = 254 := by
  unfold encodeRate
  split
  · omega
  · split
    · rfl
    · split <;> rfl

theorem encodeRate_above_ext (r : Nat) (h : 256000 < r) : (encodeRate r).ext = 250 := by
  unfold encodeRate
  split
  · omega
  · split
    · omega
    · split <;> rfl

theorem encodeRate_above_ext2 (r : Nat) (h : 10000000 < r) :
    (encodeRate r).ext2 = 246 ∧ (encodeRate r).extendedIe = true := by
  unfold encodeRate
  split
  · omega
  · split
    · omega
    · split
      · omega
      · exact ⟨rfl, rfl⟩

theorem encodeExt_pos (r : Nat) : encodeExt r ≠ 0 := by
  unfold encodeExt
  split
  · omega
  · split <;> omega

theorem encodeExt2_pos (r : Nat) : encodeExt2 r ≠ 0 := by
  unfold encodeExt2
  split
  · omega
  · split <;> omega

theorem encodeRate_ext_pos (r : Nat) (h : 8640 < r) : (encodeRate r).ext ≠ 0 := by
  unfold encodeRate
  split
  · omega
  · split
    · exact encodeExt_pos r
    · split <;> exact Nat.succ_ne_zero _

theorem encodeRate_ext2_pos (r : Nat) (h : 256000 < r) : (encodeRate r).ext2 ≠ 0 := by
  unfold encodeRate
  split
  · omega
  · split
    · omega
    · split
      · exact encodeExt2_pos r
      · exact Nat.succ_ne_zero _

theorem encodeRate_ext_value (r : Nat) (h : 8640 < r) (h' : r ≤ 256000) :
    (encodeRate r).ext = encodeExt r := by
  unfold encodeRate
  rw [ite_eq_right (by omega), ite_eq_left h']

theorem encodeRate_ext2_value (r : Nat) (h : 256000 < r) (h' : r ≤ 10000000) :
    (encodeRate r).ext2 = encodeExt2 r := by
  unfold encodeRate
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']

/-- Above 8640 kbps the base octet is 254 (8640 kbps) and the rate goes in the extended octet, up
to its 256 Mbps: uplink and downlink maximum and guaranteed bit rates. -/
@[req "REQ-24301-9.9.4.3-009", req "REQ-24301-9.9.4.3-012", req "REQ-24301-9.9.4.3-017",
  req "REQ-24301-9.9.4.3-020"]
theorem above_8640 (q : Rates Nat) :
      (8640 < q.mbrUl → (encodeRates q).mbrUl.base = 254 ∧
        (encodeRates q).mbrUl.ext ≠ 0 ∧
        (q.mbrUl ≤ 256000 → (encodeRates q).mbrUl.ext = encodeExt q.mbrUl)) ∧
      (8640 < q.mbrDl → (encodeRates q).mbrDl.base = 254 ∧
        (encodeRates q).mbrDl.ext ≠ 0 ∧
        (q.mbrDl ≤ 256000 → (encodeRates q).mbrDl.ext = encodeExt q.mbrDl)) ∧
      (8640 < q.gbrUl → (encodeRates q).gbrUl.base = 254 ∧
        (encodeRates q).gbrUl.ext ≠ 0 ∧
        (q.gbrUl ≤ 256000 → (encodeRates q).gbrUl.ext = encodeExt q.gbrUl)) ∧
      (8640 < q.gbrDl → (encodeRates q).gbrDl.base = 254 ∧
        (encodeRates q).gbrDl.ext ≠ 0 ∧
        (q.gbrDl ≤ 256000 → (encodeRates q).gbrDl.ext = encodeExt q.gbrDl)) := by
  have h : ∀ r, 8640 < r → (encodeRate r).base = 254 ∧ (encodeRate r).ext ≠ 0 ∧
      (r ≤ 256000 → (encodeRate r).ext = encodeExt r) :=
    fun r hr => ⟨encodeRate_above_base r hr, encodeRate_ext_pos r hr,
      encodeRate_ext_value r hr⟩
  exact ⟨h _, h _, h _, h _⟩

/-- Above 256 Mbps the extended octet is 250 (256 Mbps) and the rate goes in the extended-2 octet,
up to its 10 Gbps. -/
@[req "REQ-24301-9.9.4.3-023", req "REQ-24301-9.9.4.3-026", req "REQ-24301-9.9.4.3-029",
  req "REQ-24301-9.9.4.3-032"]
theorem above_256M (q : Rates Nat) :
      (256000 < q.mbrUl → (encodeRates q).mbrUl.ext = 250 ∧
        (encodeRates q).mbrUl.ext2 ≠ 0 ∧
        (q.mbrUl ≤ 10000000 → (encodeRates q).mbrUl.ext2 = encodeExt2 q.mbrUl)) ∧
      (256000 < q.mbrDl → (encodeRates q).mbrDl.ext = 250 ∧
        (encodeRates q).mbrDl.ext2 ≠ 0 ∧
        (q.mbrDl ≤ 10000000 → (encodeRates q).mbrDl.ext2 = encodeExt2 q.mbrDl)) ∧
      (256000 < q.gbrUl → (encodeRates q).gbrUl.ext = 250 ∧
        (encodeRates q).gbrUl.ext2 ≠ 0 ∧
        (q.gbrUl ≤ 10000000 → (encodeRates q).gbrUl.ext2 = encodeExt2 q.gbrUl)) ∧
      (256000 < q.gbrDl → (encodeRates q).gbrDl.ext = 250 ∧
        (encodeRates q).gbrDl.ext2 ≠ 0 ∧
        (q.gbrDl ≤ 10000000 → (encodeRates q).gbrDl.ext2 = encodeExt2 q.gbrDl)) := by
  have h : ∀ r, 256000 < r → (encodeRate r).ext = 250 ∧ (encodeRate r).ext2 ≠ 0 ∧
      (r ≤ 10000000 → (encodeRate r).ext2 = encodeExt2 r) :=
    fun r hr => ⟨encodeRate_above_ext r hr, encodeRate_ext2_pos r hr,
      encodeRate_ext2_value r hr⟩
  exact ⟨h _, h _, h _, h _⟩

/-- Above 10 Gbps the extended-2 octet is 246 and the extended QoS IE carries the rate. -/
@[req "REQ-24301-9.9.4.3-035", req "REQ-24301-9.9.4.3-039", req "REQ-24301-9.9.4.3-043",
  req "REQ-24301-9.9.4.3-047"]
theorem above_10G (q : Rates Nat) :
    (10000000 < q.mbrUl → (encodeRates q).mbrUl.ext2 = 246 ∧
        (encodeRates q).mbrUl.extendedIe = true) ∧
      (10000000 < q.mbrDl → (encodeRates q).mbrDl.ext2 = 246 ∧
        (encodeRates q).mbrDl.extendedIe = true) ∧
      (10000000 < q.gbrUl → (encodeRates q).gbrUl.ext2 = 246 ∧
        (encodeRates q).gbrUl.extendedIe = true) ∧
      (10000000 < q.gbrDl → (encodeRates q).gbrDl.ext2 = 246 ∧
        (encodeRates q).gbrDl.extendedIe = true) :=
  ⟨encodeRate_above_ext2 _, encodeRate_above_ext2 _, encodeRate_above_ext2 _,
    encodeRate_above_ext2 _⟩

/-! ### Values that the protocol does not define -/

/-- The three octet levels of a bit rate. -/
inductive Level where
  | base
  | ext
  | ext2
  deriving DecidableEq, Repr

/-- Largest value defined at a level: every base value is defined, the extended octets stop at
250 and the extended-2 octets at 246. -/
def Level.maxDefined : Level → Nat
  | .base => 255
  | .ext => 250
  | .ext2 => 246

/-- Mapping of an octet value onto a defined one (here the largest defined value). -/
def toDefined (l : Level) (v : Nat) : Nat := min v l.maxDefined

/-- The UE maps an undefined extended-2 value onto the maximum defined value. -/
def ueExt2 (v : Nat) : Nat := if v ≤ 246 then v else 246

@[req "REQ-24301-9.9.4.3-038", req "REQ-24301-9.9.4.3-042", req "REQ-24301-9.9.4.3-046",
  req "REQ-24301-9.9.4.3-050"]
theorem ue_maps_to_maximum (q : Rates Nat) :
    (246 < q.mbrUl → ueExt2 q.mbrUl = 246) ∧ (246 < q.mbrDl → ueExt2 q.mbrDl = 246) ∧
      (246 < q.gbrUl → ueExt2 q.gbrUl = 246) ∧ (246 < q.gbrDl → ueExt2 q.gbrDl = 246) := by
  have h : ∀ v, 246 < v → ueExt2 v = 246 := fun v hv => by
    unfold ueExt2; split <;> omega
  exact ⟨h _, h _, h _, h _⟩

/-- Negotiated value returned by the network for one octet: always an explicitly defined one. -/
def negotiated (l : Level) (requested : Nat) : Nat := toDefined l requested

theorem negotiated_defined (l : Level) (v : Nat) : negotiated l v ≤ l.maxDefined :=
  Nat.min_le_right _ _

/-- Returned values of the base octets. -/
@[req "REQ-24301-9.9.4.3-011", req "REQ-24301-9.9.4.3-014", req "REQ-24301-9.9.4.3-019",
  req "REQ-24301-9.9.4.3-022"]
theorem base_returned (q : Rates Nat) :
    negotiated .base q.mbrUl ≤ 255 ∧ negotiated .base q.mbrDl ≤ 255 ∧
      negotiated .base q.gbrUl ≤ 255 ∧ negotiated .base q.gbrDl ≤ 255 :=
  ⟨negotiated_defined _ _, negotiated_defined _ _, negotiated_defined _ _,
    negotiated_defined _ _⟩

/-- Returned values of the extended octets. -/
@[req "REQ-24301-9.9.4.3-025", req "REQ-24301-9.9.4.3-028", req "REQ-24301-9.9.4.3-031",
  req "REQ-24301-9.9.4.3-034"]
theorem ext_returned (q : Rates Nat) :
    negotiated .ext q.mbrUl ≤ 250 ∧ negotiated .ext q.mbrDl ≤ 250 ∧
      negotiated .ext q.gbrUl ≤ 250 ∧ negotiated .ext q.gbrDl ≤ 250 :=
  ⟨negotiated_defined _ _, negotiated_defined _ _, negotiated_defined _ _,
    negotiated_defined _ _⟩

/-- Returned values of the extended-2 octets. -/
@[req "REQ-24301-9.9.4.3-037", req "REQ-24301-9.9.4.3-041", req "REQ-24301-9.9.4.3-045",
  req "REQ-24301-9.9.4.3-049"]
theorem ext2_returned (q : Rates Nat) :
    negotiated .ext2 q.mbrUl ≤ 246 ∧ negotiated .ext2 q.mbrDl ≤ 246 ∧
      negotiated .ext2 q.gbrUl ≤ 246 ∧ negotiated .ext2 q.gbrDl ≤ 246 :=
  ⟨negotiated_defined _ _, negotiated_defined _ _, negotiated_defined _ _,
    negotiated_defined _ _⟩

/-! ### Requests for zero and presence of the optional octets -/

/-- A sending entity must not request 0 kbps for both maximum bit rates. -/
@[req "REQ-24301-9.9.4.3-015"]
def maySendMaximumRates (ul dl : Nat) : Bool := !(ul == 0 && dl == 0)

/-- The receiver treats a request for 0 kbps in both directions as a syntactical error. -/
@[req "REQ-24301-9.9.4.3-016"]
def isSyntacticalError (ul dl : Nat) : Bool := ul == 0 && dl == 0

/-- Lengths of the contents (from the QCI octet on): QCI alone, then octets up to 7, 11 or 15. -/
def validQosLength (n : Nat) : Bool := n == 1 || n == 5 || n == 9 || n == 13

/-- A content of `n` octets includes octet `o` of the information element. -/
def includesOctet (n o : Nat) : Bool := 3 ≤ o && o ≤ n + 2

/-- Octet 4 brings octets 5 to 7; octet 8 brings octets 4 to 11; octet 12 brings octets 4 to
15. -/
@[req "REQ-24301-9.9.4.3-001", req "REQ-24301-9.9.4.3-002", req "REQ-24301-9.9.4.3-003"]
theorem optional_octets (n : Nat) (h : validQosLength n = true) :
    (includesOctet n 4 = true → includesOctet n 7 = true) ∧
      (includesOctet n 8 = true → includesOctet n 11 = true) ∧
      (includesOctet n 12 = true → includesOctet n 15 = true) := by
  simp only [validQosLength, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

/-! ### QCI -/

/-- QCI values defined by table 9.9.4.3.1: standardized and operator specific values. -/
def definedQcis : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 82, 83,
    84, 85] ++ (List.range 127).map (· + 128)

/-- The network treats a QCI value that is not defined as unsupported; 0 is "no QCI requested"
from the UE. -/
@[req "REQ-24301-9.9.4.3-004"]
def networkSupports (qci : Nat) : Bool := qci == 0 || definedQcis.contains qci

/-- The QCI the UE uses internally and the one it uses in NAS signalling. -/
structure UeQci where
  internal : Option Nat
  signalled : Nat
  deriving DecidableEq, Repr

/-- A received QCI that the UE does not understand (the reserved 0 and 255 excluded) is replaced,
for internal use only, by a defined QCI of the kind (GBR or not) that the presence of bit rates
indicates. The classification `isGbr` is that of TS 23.203. -/
@[req "REQ-24301-9.9.4.3-005", req "REQ-24301-9.9.4.3-006", req "REQ-24301-9.9.4.3-007"]
def ueQci (isGbr : Nat → Bool) (received : Nat) (hasRates : Bool) : UeQci :=
  if definedQcis.contains received || received == 0 || received == 255 then
    ⟨some received, received⟩
  else
    ⟨definedQcis.find? (fun q => isGbr q == hasRates), received⟩

/-- For a non-GBR QCI the maximum and guaranteed bit rates are ignored. -/
@[req "REQ-24301-9.9.4.3-008"]
def effectiveRates (isGbr : Nat → Bool) (qci : Nat) (r : Rates Nat) : Option (Rates Nat) :=
  if isGbr qci then some r else none

/-! ## APN aggregate maximum bit rate (9.9.4.2) -/

/-- Lengths of the contents (from octet 3 on): octets 3-4, 3-6 or 3-8. -/
def validAmbrLength (n : Nat) : Bool := n == 2 || n == 4 || n == 6

/-- Octet 5 brings octet 6; octet 7 brings octet 8. -/
@[req "REQ-24301-9.9.4.2-001", req "REQ-24301-9.9.4.2-002"]
theorem ambr_optional_octets (n : Nat) (h : validAmbrLength n = true) :
    (includesOctet n 5 = true → includesOctet n 6 = true) ∧
      (includesOctet n 7 = true → includesOctet n 8 = true) := by
  simp only [validAmbrLength, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

/-- Base, extended and extended-2 octets of one direction of an APN-AMBR. -/
structure AmbrOctets where
  base : Nat
  ext : Nat := 0
  ext2 : Nat := 0
  extendedIe : Bool := false
  deriving DecidableEq, Repr

/-- Coding of an APN-AMBR by the sending entity. Above 256 Mbps the extended-2 octet counts
steps of 256 Mbps on top of the value of the base and extended octets. -/
def encodeAmbr (r : Nat) : AmbrOctets :=
  if r ≤ 8640 then { base := encodeBase r }
  else if r ≤ 256000 then { base := 254, ext := encodeExt r }
  else if r ≤ 65280000 then
    let k := (r - 8700) / 256000
    { base := 254, ext := encodeExt (min (r - k * 256000) 256000), ext2 := k }
  else { base := 254, ext := 250, ext2 := 254, extendedIe := true }

theorem encodeAmbr_above_base (r : Nat) (h : 8640 < r) : (encodeAmbr r).base = 254 := by
  unfold encodeAmbr
  split
  · omega
  · split
    · rfl
    · split <;> rfl

theorem encodeAmbr_ext_pos (r : Nat) (h : 8640 < r) : (encodeAmbr r).ext ≠ 0 := by
  unfold encodeAmbr
  split
  · omega
  · split
    · exact encodeExt_pos r
    · split
      · exact encodeExt_pos _
      · exact Nat.succ_ne_zero _

theorem encodeAmbr_above_max (r : Nat) (h : 65280000 < r) :
    encodeAmbr r = { base := 254, ext := 250, ext2 := 254, extendedIe := true } := by
  unfold encodeAmbr
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

theorem encodeAmbr_ext_value (r : Nat) (h : 8640 < r) (h' : r ≤ 256000) :
    (encodeAmbr r).ext = encodeExt r := by
  unfold encodeAmbr
  rw [ite_eq_right (by omega), ite_eq_left h']

/-- Downlink rates above 8640 kbps set octet 3 to 254 and are coded in octet 5; above 65280 Mbps octet 5 is 250, octet 7
is 254 and the extended APN-AMBR IE carries the rate. -/
@[req "REQ-24301-9.9.4.2-003", req "REQ-24301-9.9.4.2-006"]
theorem ambr_downlink (dl : Nat) :
    (8640 < dl → (encodeAmbr dl).base = 254 ∧ (encodeAmbr dl).ext ≠ 0 ∧
        (dl ≤ 256000 → (encodeAmbr dl).ext = encodeExt dl)) ∧
      (65280000 < dl → (encodeAmbr dl).ext = 250 ∧ (encodeAmbr dl).ext2 = 254 ∧
        (encodeAmbr dl).extendedIe = true) :=
  ⟨fun h => ⟨encodeAmbr_above_base dl h, encodeAmbr_ext_pos dl h, encodeAmbr_ext_value dl h⟩,
    fun h => by rw [encodeAmbr_above_max dl h]; exact ⟨rfl, rfl, rfl⟩⟩

/-- Uplink rates above 65280 Mbps set octet 8 to 254 and use the extended APN-AMBR IE. -/
@[req "REQ-24301-9.9.4.2-007"]
theorem ambr_uplink (ul : Nat) (h : 65280000 < ul) :
    (encodeAmbr ul).ext2 = 254 ∧ (encodeAmbr ul).extendedIe = true := by
  rw [encodeAmbr_above_max ul h]; exact ⟨rfl, rfl⟩

/-- Reading of the extended octet: values above 250 are read as 250. -/
@[req "REQ-24301-9.9.4.2-004"]
def readAmbrExt (v : Nat) : Nat := min v 250

/-- Reading of the extended-2 octet: 255 is read as 0. -/
@[req "REQ-24301-9.9.4.2-005"]
def readAmbrExt2 (v : Nat) : Nat := if v = 255 then 0 else v

/-! ## Extended APN-AMBR (9.9.4.29) and extended QoS (9.9.4.30) -/

/-- Unit codes 3 to 21, from 4 Mbps to 256 Pbps, in kbps. -/
def unitsFrom3 : List Nat :=
  [4000, 16000, 64000, 256000, 1000000, 4000000, 16000000, 64000000, 256000000, 1000000000,
    4000000000, 16000000000, 64000000000, 256000000000, 1000000000000, 4000000000000,
    16000000000000, 64000000000000, 256000000000000]

/-- Unit of the extended APN-AMBR: codes 0 to 2 are read as 4 Mbps, codes above 21 as 256
Pbps. -/
@[req "REQ-24301-9.9.4.29-002"]
def ambrUnit (code : Nat) : Nat :=
  if code ≤ 2 then 4000 else unitsFrom3.getD (code - 3) 256000000000000

/-- A value of the extended APN-AMBR IE not higher than 65280 Mbps is ignored. -/
@[req "REQ-24301-9.9.4.29-001"]
def extendedAmbr (code value : Nat) : Option Nat :=
  let r := ambrUnit code * value
  if 65280000 < r then some r else none

/-- Unit of the extended QoS: 200 kbps (also for code 0), 1 Mbps, then 4 Mbps to 256 Pbps; codes
above 21 are read as 256 Pbps. -/
@[req "REQ-24301-9.9.4.30-003"]
def qosUnit (code : Nat) : Nat :=
  if code ≤ 1 then 200 else if code = 2 then 1000 else unitsFrom3.getD (code - 3) 256000000000000

/-- A value of the extended QoS IE not higher than 10 Gbps is ignored. -/
@[req "REQ-24301-9.9.4.30-002"]
def extendedQos (code value : Nat) : Option Nat :=
  let r := qosUnit code * value
  if 10000000 < r then some r else none

/-- When only one of the two rates of a pair is above 10 Gbps, the other is coded as 0. -/
def extendedQosField (rate coded : Nat) : Nat := if 10000000 < rate then coded else 0

@[req "REQ-24301-9.9.4.30-001"]
theorem extendedQos_other_zero (ul dl cu cd : Nat) (hu : 10000000 < ul) (hd : dl ≤ 10000000) :
    extendedQosField ul cu = cu ∧ extendedQosField dl cd = 0 := by
  unfold extendedQosField
  exact ⟨ite_eq_left_iff.2 (fun h => absurd hu h), ite_eq_right_iff.2 (fun h => by omega)⟩

end FiveGLean.TS24301.BitRate
