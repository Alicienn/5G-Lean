/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Applications

/-!
# TS 31.102: annexes (images, relay node, IOPS, USIM types) and remaining rules of clause 7

The raster image codings of Annex B, the relay node USIM of Annex L, the IOPS USIM of
Annex M, the two USIM types of Annex N, the authentication context codes and the information
the USIM needs to compute a SUCI.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS33501 FiveGLean.TS23003
open FiveGLean.TS23003.Subscriber

/-! ## Images (Annex B) -/

/-- Eight raster points in one byte, the first one in bit 8 (bit order from knowledge, the
drawing of the clause is lost in conversion, see `docs/FROM_MEMORY.md`). -/
def pack8 (b : List Bool) : UInt8 :=
  UInt8.ofNat (b.foldl (fun a x => 2 * a + (if x then 1 else 0)) 0)

def unpack8 (b : UInt8) : List Bool :=
  (List.range 8).map fun i => b.toNat.testBit (7 - i)

theorem unpack8_pack8 (a b c d e f g h : Bool) :
    unpack8 (pack8 [a, b, c, d, e, f, g, h]) = [a, b, c, d, e, f, g, h] := by
  revert a b c d e f g h
  decide

/-- The bits of an image body, unused bits of the last byte set to 1. -/
@[req "REQ-31102-B.1-001" "REQ-31102-B.2-006"]
def packBits : List Bool → Bytes
  | [] => []
  | a :: b :: c :: d :: e :: f :: g :: h :: r => pack8 [a, b, c, d, e, f, g, h] :: packBits r
  | l => [pack8 (l ++ List.replicate (8 - l.length) true)]

theorem unpack8_padded (l : List Bool) (h : l.length ≤ 8) :
    (unpack8 (pack8 (l ++ List.replicate (8 - l.length) true))).take l.length = l := by
  have e : ∀ x : List Bool, x.length = 8 → unpack8 (pack8 x) = x := by
    intro x hx
    match x, hx with
    | [a, b, c, d, e, f, g, h], _ => exact unpack8_pack8 a b c d e f g h
  rw [e _ (by simp; omega), List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem unpack_packBits (l : List Bool) : ((packBits l).flatMap unpack8).take l.length = l := by
  induction l using packBits.induct with
  | case1 => rfl
  | case2 a b c d e f g h r ih =>
    rw [packBits, List.flatMap_cons, unpack8_pack8]
    have el : (a :: b :: c :: d :: e :: f :: g :: h :: r).length = 8 + r.length := by
      simp only [List.length_cons]; omega
    rw [el]
    have s : ∀ t : List Bool, ([a, b, c, d, e, f, g, h] ++ t).take (8 + r.length) =
        [a, b, c, d, e, f, g, h] ++ t.take r.length := by
      intro t
      rw [List.take_append, List.take_of_length_le (by simp)]
      simp
    rw [s, ih]
    rfl
  | case3 l h1 h2 =>
    have h : l.length ≤ 8 := by
      match l, h2 with
      | [], _ => simp
      | [_], _ => simp
      | [_, _], _ => simp
      | [_, _, _], _ => simp
      | [_, _, _, _], _ => simp
      | [_, _, _, _, _], _ => simp
      | [_, _, _, _, _, _], _ => simp
      | [_, _, _, _, _, _, _], _ => simp
      | a :: b :: c :: d :: e :: f :: g :: i :: r, x => exact absurd rfl (x a b c d e f g i r)
    rw [packBits]
    · simpa using unpack8_padded l h
    · exact h1
    · exact h2

/-- A basic (black and white) image: width, height and one bit per point. -/
def encodeBasicImage (width height : UInt8) (points : List Bool) : Bytes :=
  width :: height :: packBits points

def decodeBasicImage : Bytes → Option (UInt8 × UInt8 × List Bool)
  | w :: h :: body => some (w, h, (body.flatMap unpack8).take (w.toNat * h.toNat))
  | _ => none

theorem decodeBasicImage_encode (w h : UInt8) (p : List Bool) (hp : p.length = w.toNat * h.toNat) :
    decodeBasicImage (encodeBasicImage w h p) = some (w, h, p) := by
  simp only [decodeBasicImage, encodeBasicImage, ← hp, unpack_packBits]

/-- The number of CLUT entries, '0' meaning 256. -/
@[req "REQ-31102-B.2-004"]
def clutEntries (c : UInt8) : Nat := if c = 0 then 256 else c.toNat

/-- A coloured image: B bits per point (1 to 8), C entries (1 to 2^B) referenced from the body,
and the offset of the CLUT in the same file. -/
structure ColourHeader where
  width : UInt8
  height : UInt8
  bitsPerPoint : Nat
  clutCount : UInt8
  clutOffset : Fin 65536

@[req "REQ-31102-B.2-001" "REQ-31102-B.2-002" "REQ-31102-B.2-003"]
structure ColourHeader.Wf (h : ColourHeader) : Prop where
  bits : 1 ≤ h.bitsPerPoint ∧ h.bitsPerPoint ≤ 8
  entries : 1 ≤ clutEntries h.clutCount ∧ clutEntries h.clutCount ≤ 2 ^ h.bitsPerPoint

@[req "REQ-31102-B.2-005"]
def encodeColourHeader (h : ColourHeader) : Bytes :=
  [h.width, h.height, UInt8.ofNat h.bitsPerPoint, h.clutCount] ++ beEncode 2 h.clutOffset.val

theorem encodeColourHeader_length (h : ColourHeader) : (encodeColourHeader h).length = 6 := by
  simp [encodeColourHeader]

/-- Full 8 bit references allow 256 colours, which is coded '0'. -/
theorem clutEntries_256 : clutEntries 0 = 2 ^ 8 := rfl

/-! ## USIM types (Annex N) -/

inductive UsimType where
  | imsiBased
  | nonImsiBased
  deriving DecidableEq

/-- An IMSI based USIM has service n°130 not available; a non-IMSI based one has it. -/
@[req "REQ-31102-N.1-001" "REQ-31102-N.1-002"]
def usimType (ust : ServiceTable) : UsimType :=
  if avail ust 130 then .nonImsiBased else .imsiBased

theorem usimType_imsi_iff (ust : ServiceTable) :
    usimType ust = .imsiBased ↔ avail ust 130 = false := by
  cases h : avail ust 130 <;> simp [usimType, h]

/-- The two types use different AID ranges. -/
@[req "REQ-31102-N.1-003"]
def aidRangesDistinct (imsiRange nonImsiRange : List Bytes) : Prop :=
  ∀ a ∈ imsiRange, a ∉ nonImsiRange

/-- A non-IMSI based USIM may be alone or beside an IMSI based one; it holds all mandatory and any
optional EF of a USIM except EF_IMSI. -/
@[req "REQ-31102-N.2-001" "REQ-31102-N.2-002"]
def nonImsiFiles (files : List String) : List String := files.filter (· != "EF_IMSI")

theorem nonImsiFiles_no_imsi (f : List String) : "EF_IMSI" ∉ nonImsiFiles f := by
  simp [nonImsiFiles]

/-! ## Relay node (Annex L) -/

/-- A UICC of a relay node with the certificate procedure holds USIM-RN and USIM-INI. -/
structure RelayUicc where
  hasRn : Bool
  hasIni : Bool
  uiccCertificate : Bool
  rootCertificate : Bool

@[req "REQ-31102-L.2-001" "REQ-31102-L.3-002" "REQ-31102-L.5-001"]
def certificateBasedOk (u : RelayUicc) : Prop :=
  u.hasRn = true ∧ u.hasIni = true ∧ u.uiccCertificate = true ∧ u.rootCertificate = true

/-- The UICC supports BIP server mode, and may support the inter chip USB interface, to run the
TLS handshake; the handshake gives the key material of the Master SA of secured APDU. -/
@[req "REQ-31102-L.1-001" "REQ-31102-L.3-003" "REQ-31102-L.4-002"]
structure RelayCapabilities where
  bipServer : Bool
  usbInterface : Bool
  letterClassE : Bool

def RelayCapabilities.sufficient (c : RelayCapabilities) : Bool := c.bipServer && c.letterClassE

/-- USIM-INI may use any logical channel; USIM-RN is on a new channel other than 0 and is selected
implicitly or explicitly, an explicit SELECT being sent in clear before the secure channel. -/
inductive RnApp where
  | rn
  | ini
  deriving DecidableEq

@[req "REQ-31102-L.2-002" "REQ-31102-L.2-003" "REQ-31102-L.2-004" "REQ-31102-L.2-005"]
def channelAllowed (app : RnApp) (channel : Nat) : Bool :=
  match app with
  | .ini => true
  | .rn => channel != 0

theorem rn_not_on_channel_0 : channelAllowed .rn 0 = false := rfl

/-- USIM-RN only accepts secured APDUs. -/
@[req "REQ-31102-L.3-001"]
def rnAccepts (app : RnApp) (secured : Bool) : Bool :=
  match app with
  | .rn => secured
  | .ini => true

theorem rn_rejects_plain : rnAccepts .rn false = false := rfl

/-- The commands the relay node may restrict TRANSACT DATA to. -/
@[req "REQ-31102-L.4-001"]
def relayCommands : List String :=
  ["READ BINARY", "READ RECORD", "SELECT", "STATUS", "UPDATE BINARY", "UPDATE RECORD",
    "AUTHENTICATE"]

/-- USAT commands are sent on logical channel 0. -/
@[req "REQ-31102-L.4-003"]
def usatChannel : Nat := 0

/-- When the TRANSACT DATA counter reaches its maximum, new key material is derived. -/
@[req "REQ-31102-L.6.2.2-001"]
def mustRekey (maximum counter : Nat) : Bool := decide (maximum ≤ counter)

theorem mustRekey_at_max (m : Nat) : mustRekey m m = true := by simp [mustRekey]

/-! ## IOPS (Annex M) -/

/-- Each local HSS should use its own authentication credentials. -/
@[req "REQ-31102-M.1-001"]
def distinctCredentials (credentials : List Bytes) : Prop := credentials.Nodup

/-- The IOPS USIM is a regular USIM, alone or secondary, with the mandatory EFs; for several local
HSSs it should support the AMF mechanism and operator specific local keys. -/
structure IopsUsim where
  secondary : Bool
  mandatoryFiles : Bool
  amfMechanism : Bool
  localKeyDerivation : Bool

@[req "REQ-31102-M.2-002"]
def IopsUsim.regular (u : IopsUsim) : Bool := u.mandatoryFiles

@[req "REQ-31102-M.2-003" "REQ-31102-M.2-004" "REQ-31102-M.2-005"]
def IopsUsim.severalLocalHss (u : IopsUsim) : Bool := u.amfMechanism && u.localKeyDerivation

/-! ## Authentication contexts and instruction codes (clause 7.1.2) -/

inductive AuthContext where
  | gsm
  | threeG
  | vgcsVbs
  | gba
  | mbms
  | localKey
  deriving DecidableEq

/-- Bits b3 to b1 of P2 for each context. -/
def AuthContext.p2 : AuthContext → UInt8
  | .gsm => 0
  | .threeG => 1
  | .vgcsVbs => 2
  | .gba => 4
  | .mbms => 5
  | .localKey => 6

theorem AuthContext.p2_injective (a b : AuthContext) (h : a.p2 = b.p2) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The contexts with BER-TLV encapsulated data use the odd instruction code '89'. -/
@[req "REQ-31102-7.1.2-001"]
def AuthContext.instruction : AuthContext → UInt8
  | .mbms => 0x89
  | .localKey => 0x89
  | _ => 0x88

theorem instruction_odd_iff (c : AuthContext) :
    c.instruction = 0x89 ↔ c = .mbms ∨ c = .localKey := by
  cases c <;> decide

/-! ## The information needed for the SUCI (clause 7.5.1) -/

/-- What the files of the USIM provide. -/
structure SuciFiles where
  imsiHome : Option HomeNetworkId
  naiHome : Option HomeNetworkId
  routingIndicator : Option RoutingIndicator
  publicKey : Option (Fin 256 × Octets)
  scheme : Option SchemeId
  supiType : SupiType
  supi : Option Octets
  nid : Option Bytes

/-- The home network identifier comes from EF_IMSI for an IMSI SUPI and from EF_SUPI_NAI
otherwise. -/
@[req "REQ-31102-7.5.1.1-003" "REQ-31102-7.5.1.2-003"]
def SuciFiles.home (f : SuciFiles) : Option HomeNetworkId :=
  if f.supiType = .imsi then f.imsiHome else f.naiHome

/-- The routing indicator, protection scheme and SUPI must be there; the public key may be
absent (null scheme). -/
@[req "REQ-31102-7.5.1.1-004" "REQ-31102-7.5.1.1-005" "REQ-31102-7.5.1.1-006"
  "REQ-31102-7.5.1.1-007"]
def SuciFiles.source (f : SuciFiles) : Option SuciSource :=
  match f.home, f.routingIndicator, f.scheme, f.supi with
  | some h, some r, some s, some u => some ⟨h, r, s, f.publicKey, f.supiType, u⟩
  | _, _, _, _ => none

@[req "REQ-31102-7.5.1.2-004" "REQ-31102-7.5.1.2-005" "REQ-31102-7.5.1.2-006"
  "REQ-31102-7.5.1.2-007"]
def SuciFiles.nswoSource (f : SuciFiles) : Option SuciSource := f.source

/-- With the information not correctly configured the USIM returns an error instead of a SUCI. -/
@[req "REQ-31102-7.5.1.1-008" "REQ-31102-7.5.1.1-013" "REQ-31102-7.5.1.2-008"
  "REQ-31102-7.5.1.2-013"]
theorem SuciFiles.source_needs_supi (f : SuciFiles) (h : f.supi = none) : f.source = none := by
  unfold SuciFiles.source
  split <;> simp_all

@[req "REQ-31102-7.5.1.2-002" "REQ-31102-7.5.1.2-009"]
def SuciFiles.nswoNetworkId (f : SuciFiles) : Option Bytes := f.nid

/-! ## Remaining rules -/

/-- A MIKEY message that only updates key validity data is acknowledged with '9000', and with the
V bit set the USIM returns the verification message. -/
@[req "REQ-31102-7.1.1.6-011" "REQ-31102-7.1.1.6-012"]
def mskResponse (vBit : Bool) (verification : Bytes) : Sw × Option Bytes :=
  (.ok, if vBit then some verification else none)

/-- The service provider fixes at pre-issuance the minimum number of local keys stored. -/
@[req "REQ-31102-7.1.1.11-001"]
def localKeyCapacityOk (minimum capacity : Nat) : Prop := minimum ≤ capacity

/-- The alpha identifier of a service dialling number or a barred URI may use any of the UCS2
options. -/
@[req "REQ-31102-4.2.29-002" "REQ-31102-4.2.98-010"]
def diallingAlpha (size : Nat) (t : AlphaText) : Bytes := encodeAlpha size t

/-- The phonebook files may be read in any order: when no identifier occurs twice, what the ME
finds under an identifier does not depend on the order of reading. -/
@[req "REQ-31102-5.3.1.1-001"]
theorem phonebook_read_order (files order : List (Nat × Bytes)) (h : order.Perm files)
    (u : (files.map (·.1)).Nodup) (id : Nat) : order.lookup id = files.lookup id := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.map_cons, List.nodup_cons] at u
    simp only [List.lookup_cons, ih u.2]
  | swap x y l =>
    obtain ⟨k, v⟩ := x
    obtain ⟨k', v'⟩ := y
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at u
    have ne : k ≠ k' := u.1.1
    simp only [List.lookup_cons]
    cases a : id == k <;> cases b : id == k' <;> try rfl
    exact absurd ((beq_iff_eq.1 a).symm.trans (beq_iff_eq.1 b)) ne
  | trans p q ih₁ ih₂ =>
    have u' := (q.map (·.1)).nodup_iff.2 u
    exact (ih₁ u').trans (ih₂ u)

end FiveGLean.TS31102
