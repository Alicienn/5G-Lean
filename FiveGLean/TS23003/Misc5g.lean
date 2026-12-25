/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.Slicing

/-!
# TS 23.003 clauses 12, 28.20 to 28.22, 29, 30, 31: miscellaneous 5GS identities

* Clause 12: identities of the UTRAN (CN domain identifiers, CN-Id, RNC-Id,
  Service Area Identifier, Shared Network Area Identifier) and the PEN-based
  NID of assignment mode 0 (12.7.2).
* Clause 28.20 to 28.22: LCS identifiers, MPQUIC Context ID, non-3GPP device
  identifier.
* Clause 29: UE radio capability ID (RACS).
* Clause 30: MBS identifiers (TMGI, Area Session ID, MBS FSA ID, Associated
  Session ID).
* Clause 31: Ambient IoT identifiers (device permanent identifier, filtering
  information, area ID, temporary identifier information, identification
  information), as bit strings.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Misc5g

open FiveGLean.Spec
open FiveGLean.TS23003.Slicing

/-! ## Hexadecimal fields after a PLMN-Id -/

/-- Prints a sequence of fixed-width hexadecimal fields, given as pairs
(width, value). -/
def hexFields : List (Nat × Nat) → List Char
  | [] => []
  | (w, n) :: r => hexFixed w n ++ hexFields r

/-- Reads a sequence of fixed-width hexadecimal fields. -/
def takeHexFields : List Nat → List Char → Option (List Nat × List Char)
  | [], cs => some ([], cs)
  | w :: ws, cs => do
    let (n, r) ← takeHex w cs
    let (ns, r') ← takeHexFields ws r
    some (n :: ns, r')

theorem hexFields_length (fs : List (Nat × Nat)) :
    (hexFields fs).length = (fs.map Prod.fst).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [hexFields, ih]

theorem takeHexFields_hexFields (fs : List (Nat × Nat)) (h : ∀ f ∈ fs, f.2 < 16 ^ f.1)
    (rest : List Char) :
    takeHexFields (fs.map Prod.fst) (hexFields fs ++ rest) = some (fs.map Prod.snd, rest) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨w, n⟩ := f
    have h1 : n < 16 ^ w := h (w, n) (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [hexFields, List.append_assoc, List.map_cons, takeHexFields,
      takeHex_hexFixed w n h1, Option.bind_eq_bind, Option.bind_some, h2]

/-- Reads a PLMN-Id followed by exactly the hexadecimal fields of widths `ws`
(and nothing else). -/
def parsePlmnFields? (ws : List Nat) (cs : List Char) : Option (PlmnId × List Nat) := do
  let (p, r) ← parsePlmnPrefix? ws.sum cs
  let (ns, rest) ← takeHexFields ws r
  if rest = [] then some (p, ns) else none

theorem parsePlmnFields?_print (p : PlmnId) (fs : List (Nat × Nat))
    (h : ∀ f ∈ fs, f.2 < 16 ^ f.1) :
    parsePlmnFields? (fs.map Prod.fst) (plmnToChars p ++ hexFields fs) =
      some (p, fs.map Prod.snd) := by
  have hl := hexFields_length fs
  have hp := parsePlmnPrefix?_plmnToChars p (hexFields fs)
  rw [hl] at hp
  simp only [parsePlmnFields?, hp, Option.bind_eq_bind, Option.bind_some]
  have ht := takeHexFields_hexFields fs h []
  rw [List.append_nil] at ht
  rw [ht]
  simp

/-! ## Clause 12: identities of the UTRAN -/

/-- Location Area Code: 16 bits. -/
abbrev Lac := Fin (2 ^ 16)
/-- Routing Area Code: 8 bits. -/
abbrev Rac := Fin (2 ^ 8)
/-- Service Area Code: 16 bits. -/
abbrev Sac := Fin (2 ^ 16)
/-- CN-Id: 12 bits (`0..4095`). -/
abbrev CnId := Fin (2 ^ 12)
/-- RNC-Id: up to 16 bits. -/
abbrev RncId := Fin (2 ^ 16)
/-- Shared Network Area Code: 16 bits. -/
abbrev Snac := Fin (2 ^ 16)

/-- CN CS Domain-Id = PLMN-Id || LAC (clause 12.2). -/
structure CnCsDomainId where
  plmn : PlmnId
  lac : Lac
  deriving DecidableEq, Repr

/-- CN PS Domain-Id = PLMN-Id || LAC || RAC (clause 12.2). -/
structure CnPsDomainId where
  plmn : PlmnId
  lac : Lac
  rac : Rac
  deriving DecidableEq, Repr

/-- Global CN-Id = PLMN-Id || CN-Id (clause 12.3). -/
structure GlobalCnId where
  plmn : PlmnId
  cnId : CnId
  deriving DecidableEq, Repr

/-- Global RNC-Id = PLMN-Id || RNC-Id (clause 12.4). -/
structure GlobalRncId where
  plmn : PlmnId
  rncId : RncId
  deriving DecidableEq, Repr

/-- SAI = PLMN-Id || LAC || SAC (clause 12.5). -/
structure Sai where
  plmn : PlmnId
  lac : Lac
  sac : Sac
  deriving DecidableEq, Repr

/-- SNA-Id = PLMN-Id || SNAC (clause 12.6). -/
structure SnaId where
  plmn : PlmnId
  snac : Snac
  deriving DecidableEq, Repr

namespace CnCsDomainId
def toChars (x : CnCsDomainId) : List Char := plmnToChars x.plmn ++ hexFields [(4, x.lac.val)]
def parse? (cs : List Char) : Option CnCsDomainId :=
  match parsePlmnFields? [4] cs with
  | some (p, [a]) => if h : a < 2 ^ 16 then some ⟨p, ⟨a, h⟩⟩ else none
  | _ => none
theorem parse?_toChars (x : CnCsDomainId) : parse? x.toChars = some x := by
  obtain ⟨p, ⟨a, ha⟩⟩ := x
  have := parsePlmnFields?_print p [(4, a)] (by simpa using ha)
  simp only [List.map_cons, List.map_nil] at this
  simp [parse?, toChars, this, ha]
end CnCsDomainId

namespace CnPsDomainId
def toChars (x : CnPsDomainId) : List Char :=
  plmnToChars x.plmn ++ hexFields [(4, x.lac.val), (2, x.rac.val)]
def parse? (cs : List Char) : Option CnPsDomainId :=
  match parsePlmnFields? [4, 2] cs with
  | some (p, [a, b]) => if h : a < 2 ^ 16 ∧ b < 2 ^ 8 then some ⟨p, ⟨a, h.1⟩, ⟨b, h.2⟩⟩ else none
  | _ => none
theorem parse?_toChars (x : CnPsDomainId) : parse? x.toChars = some x := by
  obtain ⟨p, ⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  have := parsePlmnFields?_print p [(4, a), (2, b)] (by
    intro f hf; simp at hf; rcases hf with rfl | rfl <;> simp <;> omega)
  simp only [List.map_cons, List.map_nil] at this
  simp [parse?, toChars, this, ha, hb]
end CnPsDomainId

namespace GlobalCnId
def toChars (x : GlobalCnId) : List Char := plmnToChars x.plmn ++ hexFields [(3, x.cnId.val)]
def parse? (cs : List Char) : Option GlobalCnId :=
  match parsePlmnFields? [3] cs with
  | some (p, [a]) => if h : a < 2 ^ 12 then some ⟨p, ⟨a, h⟩⟩ else none
  | _ => none
theorem parse?_toChars (x : GlobalCnId) : parse? x.toChars = some x := by
  obtain ⟨p, ⟨a, ha⟩⟩ := x
  have := parsePlmnFields?_print p [(3, a)] (by simpa using ha)
  simp only [List.map_cons, List.map_nil] at this
  simp [parse?, toChars, this, ha]
end GlobalCnId

namespace GlobalRncId
def toChars (x : GlobalRncId) : List Char := plmnToChars x.plmn ++ hexFields [(4, x.rncId.val)]
def parse? (cs : List Char) : Option GlobalRncId :=
  match parsePlmnFields? [4] cs with
  | some (p, [a]) => if h : a < 2 ^ 16 then some ⟨p, ⟨a, h⟩⟩ else none
  | _ => none
theorem parse?_toChars (x : GlobalRncId) : parse? x.toChars = some x := by
  obtain ⟨p, ⟨a, ha⟩⟩ := x
  have := parsePlmnFields?_print p [(4, a)] (by simpa using ha)
  simp only [List.map_cons, List.map_nil] at this
  simp [parse?, toChars, this, ha]
end GlobalRncId

namespace Sai
def toChars (x : Sai) : List Char :=
  plmnToChars x.plmn ++ hexFields [(4, x.lac.val), (4, x.sac.val)]
def parse? (cs : List Char) : Option Sai :=
  match parsePlmnFields? [4, 4] cs with
  | some (p, [a, b]) => if h : a < 2 ^ 16 ∧ b < 2 ^ 16 then some ⟨p, ⟨a, h.1⟩, ⟨b, h.2⟩⟩ else none
  | _ => none
theorem parse?_toChars (x : Sai) : parse? x.toChars = some x := by
  obtain ⟨p, ⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  have := parsePlmnFields?_print p [(4, a), (4, b)] (by
    intro f hf; simp at hf; rcases hf with rfl | rfl <;> simp <;> omega)
  simp only [List.map_cons, List.map_nil] at this
  simp [parse?, toChars, this, ha, hb]
end Sai

namespace SnaId
def toChars (x : SnaId) : List Char := plmnToChars x.plmn ++ hexFields [(4, x.snac.val)]
def parse? (cs : List Char) : Option SnaId :=
  match parsePlmnFields? [4] cs with
  | some (p, [a]) => if h : a < 2 ^ 16 then some ⟨p, ⟨a, h⟩⟩ else none
  | _ => none
theorem parse?_toChars (x : SnaId) : parse? x.toChars = some x := by
  obtain ⟨p, ⟨a, ha⟩⟩ := x
  have := parsePlmnFields?_print p [(4, a)] (by simpa using ha)
  simp only [List.map_cons, List.map_nil] at this
  simp [parse?, toChars, this, ha]
end SnaId

/-- The Service Areas a cell belongs to: one, or two. When it belongs to two,
one is applicable in the Broadcast (BC) domain and the other in both the CS and
PS domains. `Sa` is the type of Service Area Identifiers. -/
@[req "REQ-23003-12.5-001"]
inductive CellServiceAreas (Sa : Type) where
  | one (sa : Sa)
  | two (bc : Sa) (csPs : Sa)
  deriving DecidableEq, Repr

namespace CellServiceAreas
variable {Sa : Type}

/-- The Service Areas of the cell. -/
def areas : CellServiceAreas Sa → List Sa
  | one a => [a]
  | two a b => [a, b]

/-- A cell belongs to one or two Service Areas. -/
theorem areas_length_one_or_two (c : CellServiceAreas Sa) :
    c.areas.length = 1 ∨ c.areas.length = 2 := by
  cases c <;> simp [areas]

/-- A list of Service Areas is the area list of a cell only if it has one or
two elements. -/
theorem exists_of_length {l : List Sa} (h : l.length = 1 ∨ l.length = 2) :
    ∃ c : CellServiceAreas Sa, c.areas = l := by
  match l, h with
  | [a], _ => exact ⟨.one a, rfl⟩
  | [a, b], _ => exact ⟨.two a b, rfl⟩

end CellServiceAreas

/-! ## Clause 12.7.2: NID PEN -/

theorem toFixed_mod (b : Nat) [NeZero b] (w n : Nat) : toFixed b w (n % b ^ w) = toFixed b w n := by
  have := toFixed_ofDigitsBE b (toFixed b w n)
  rwa [toFixed_length, ofDigitsBE_toFixed] at this

theorem toFixed_add (b : Nat) [NeZero b] (w₁ w₂ n : Nat) :
    toFixed b (w₁ + w₂) n = toFixed b w₁ (n / b ^ w₂) ++ toFixed b w₂ n := by
  induction w₂ generalizing n with
  | zero => simp [toFixed]
  | succ w ih =>
    have e : toFixed b (w₁ + (w + 1)) n = toFixed b (w₁ + w) (n / b) ++ [⟨n % b, Nat.mod_lt _ (Nat.pos_of_neZero b)⟩] := rfl
    rw [e, ih, toFixed]
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm b]
    simp [List.append_assoc]

/-- The NID PEN is an IANA private enterprise number printed as a fixed length
8 digit hexadecimal number. -/
def penToChars (pen : Fin (2 ^ 32)) : List Char := hexFixed 8 pen.val

/-- The example of clause 12.7.2: the PEN 32473 is `00007ed9` within the NID. -/
example : String.ofList (penToChars ⟨32473, by decide⟩) = "00007ed9" := by decide

/-- The PEN part of the NID of assignment mode 0 is its first 8 hexadecimal
digits. -/
theorem nid_pen_chars (pen : Fin (2 ^ 32)) (code : Fin (2 ^ 8)) :
    (Nid.ofPen pen code).toChars = hexFixed 1 0 ++ penToChars pen ++ hexFixed 2 code.val := by
  have h1 : (pen.val * 2 ^ 8 + code.val) / 16 ^ 2 = pen.val := by
    have := code.isLt; omega
  have h2 : (pen.val * 2 ^ 8 + code.val) % 16 ^ 2 = code.val := by
    have := code.isLt; omega
  have h3 : hexFixed 10 (pen.val * 2 ^ 8 + code.val) = hexFixed 8 pen.val ++ hexFixed 2 code.val := by
    simp only [hexFixed, hexToChars]
    rw [show (10 : Nat) = 8 + 2 from rfl, toFixed_add, h1, ← List.map_append]
    have h4 := toFixed_mod 16 2 (pen.val * 2 ^ 8 + code.val)
    rw [h2] at h4
    rw [← h4]
  simp [Nid.toChars, Nid.ofPen, penToChars, h3]

example : String.ofList (Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩).toChars =
    "000007ed9d5" := by decide

theorem hexDigit_isLowerHex : ∀ d : HexDigit, isLowerHex d.toChar = true := by decide

theorem mem_hexFixed_lowerHex (w n : Nat) {c : Char} (h : c ∈ hexFixed w n) :
    isLowerHex c = true := by
  simp only [hexFixed, hexToChars, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  exact hexDigit_isLowerHex d

/-! ## Clauses 28.20 to 28.22: LCS, MPQUIC and non-3GPP device identifiers -/

/-- An alpha-numerical string: at least one ASCII letter or digit. -/
def isAlnumChars (l : List Char) : Bool := !l.isEmpty && l.all Char.isAlphanum

/-- An alpha-numerical string. -/
structure AlnumString where
  val : List Char
  valid : isAlnumChars val = true
  deriving DecidableEq

/-- An IP address (IPv4 or IPv6). -/
inductive IpAddr where
  | v4 (a : Fin (2 ^ 32))
  | v6 (a : Fin (2 ^ 128))
  deriving DecidableEq, Repr

/-- Text form of an IP address: dotted decimal for IPv4, eight groups of four
hexadecimal digits for IPv6. -/
def IpAddr.toChars : IpAddr → List Char
  | .v4 a =>
    (Nat.repr (a.val / 16777216)).toList ++ '.' :: (Nat.repr (a.val / 65536 % 256)).toList ++
      '.' :: (Nat.repr (a.val / 256 % 256)).toList ++ '.' :: (Nat.repr (a.val % 256)).toList
  | .v6 a =>
    (List.range 8).foldr (fun i acc =>
      hexFixed 4 (a.val / 2 ^ (16 * (7 - i)) % 2 ^ 16) ++ (if i = 7 then [] else ':' :: acc)) []

/-- The ways in which a routing identifier may be encoded: as an IP address,
UUID, URI or generic alpha-numerical string. -/
inductive IdEncoding where
  | ip (a : IpAddr)
  | uuid (u : Uuid)
  | uri (s : List Char)
  | alnum (s : AlnumString)
  deriving DecidableEq

/-- The string value of an encoded identifier. -/
@[req "REQ-23003-28.20.2.3-001"]
def IdEncoding.toChars : IdEncoding → List Char
  | .ip a => a.toChars
  | .uuid u => u.toChars
  | .uri s => s
  | .alnum s => s.val

/-- The deferred routing identifier for EPS initiated deferred location: a
pre-defined string value. -/
@[req "REQ-23003-28.20.2.4-001"]
def epsDeferredRoutingId : List Char := "lmf.eps.deferred.location".toList

/-- The LCS Session Identity: an LCS correlation identifier (alpha-numerical
string assigned by an LMF or AMF), or a routing identifier (UUID version 4
assigned by an AMF), or a deferred routing identifier (assigned by an LMF,
encoded as an IP address, UUID, URI or alpha-numerical string, or the
pre-defined EPS value). -/
@[req "REQ-23003-28.20.2-001"]
inductive LcsSessionIdentity where
  | correlation (c : AlnumString)
  | routing (u : Uuid) (v4 : u.IsV4)
  | deferred (d : IdEncoding)
  | epsDeferred

namespace LcsSessionIdentity

/-- The value as a string. -/
def value : LcsSessionIdentity → List Char
  | .correlation c => c.val
  | .routing u _ => u.toChars
  | .deferred d => d.toChars
  | .epsDeferred => epsDeferredRoutingId

/-- The value is a variable length string of 1 to 255 octets (one octet per
character here, the strings being ASCII). -/
def Valid (x : LcsSessionIdentity) : Prop := 1 ≤ x.value.length ∧ x.value.length ≤ 255

theorem routing_valid (u : Uuid) (h : u.IsV4) : (routing u h).Valid := by
  have : u.toChars.length = 36 := by
    simp [Uuid.toChars]
  simp [Valid, value, this]

theorem epsDeferred_valid : epsDeferred.Valid := by
  simp [Valid, value, epsDeferredRoutingId]

theorem correlation_valid_iff (c : AlnumString) :
    (correlation c).Valid ↔ c.val.length ≤ 255 := by
  have h := c.valid
  simp only [isAlnumChars, Bool.and_eq_true, Bool.not_eq_true'] at h
  have : 1 ≤ c.val.length := by
    cases hc : c.val with
    | nil => rw [hc] at h; simp at h
    | cons _ _ => simp
  simp [Valid, value]
  omega

end LcsSessionIdentity

/-- The LCS-UP Binding ID: an alpha-numerical string of 4 to 255 octets. -/
structure LcsUpBindingId where
  id : AlnumString
  len : 4 ≤ id.val.length ∧ id.val.length ≤ 255

/-- LMF Routing Information: an IP address, UUID version 4, URI or generic
alpha-numerical string. -/
inductive LmfRoutingInfo where
  | ip (a : IpAddr)
  | uuid (u : Uuid) (v4 : u.IsV4)
  | uri (s : List Char)
  | alnum (s : AlnumString)

/-- MPQUIC Context ID: a QUIC variable-length integer (62 bits). -/
abbrev ContextId := Fin (2 ^ 62)

/-- The steering functionality that uses the MPQUIC connection. -/
inductive MpquicSteering where
  | udp
  | ip
  | ethernet
  deriving DecidableEq, Repr

/-- The proxying payload whose contents the Context ID determines. -/
inductive ProxyingPayload where
  | udpProxying       -- RFC 9298
  | ipProxying        -- RFC 9484
  | ethernetProxying  -- draft-ietf-masque-connect-ethernet
  deriving DecidableEq, Repr

/-- 3GPP specified Datagram mode 1 or 2 (TS 24.193). -/
inductive DatagramMode where
  | mode1
  | mode2
  deriving DecidableEq, Repr

/-- The payload kind selected by the steering functionality. -/
def MpquicSteering.payload : MpquicSteering → ProxyingPayload
  | .udp => .udpProxying
  | .ip => .ipProxying
  | .ethernet => .ethernetProxying

/-- A Context ID in use between the UE and the anchor UPF: it determines the
payload contents (given the steering functionality) and the Datagram mode. -/
structure MpquicContext where
  id : ContextId
  steering : MpquicSteering
  mode : DatagramMode
  deriving DecidableEq, Repr

/-- The Non-3GPP Device Identifier: a string allocated by the operator or by a
third-party application, indicating the username of the device. -/
structure Non3gppDeviceId where
  val : List Char
  deriving DecidableEq, Repr

/-! ## Clause 29: UE radio capability ID -/

/-- Type Field (one hexadecimal digit). -/
inductive TfKind where
  /-- `0`: manufacturer-assigned UE radio capability ID. -/
  | manufacturer
  /-- `1`: network-assigned UE radio capability ID. -/
  | network
  /-- `2` to `F`: spare values for future use. -/
  | spare (v : Fin 16) (isSpare : 2 ≤ v.val)
  deriving DecidableEq

/-- The value of the Type Field. -/
@[req "REQ-23003-29.2-003" "REQ-23003-29.2-004"]
def TfKind.code : TfKind → Fin 16
  | manufacturer => 0
  | network => 1
  | spare v _ => v

/-- The Type Field values `2` to `F` are the spare ones. -/
@[req "REQ-23003-29.2-005"]
theorem TfKind.spare_codes (k : TfKind) :
    (2 ≤ k.code.val ∧ k.code.val ≤ 15) ↔ ∃ v h, k = .spare v h := by
  cases k with
  | manufacturer => simp [TfKind.code]
  | network => simp [TfKind.code]
  | spare v h => exact ⟨fun _ => ⟨v, h, rfl⟩, fun _ => ⟨h, Nat.le_of_lt_succ v.isLt⟩⟩

def TfKind.ofCode (v : Fin 16) : TfKind :=
  if _h0 : v.val = 0 then manufacturer
  else if _h1 : v.val = 1 then network
  else spare v (by omega)

theorem TfKind.ofCode_code (k : TfKind) : TfKind.ofCode k.code = k := by
  cases k with
  | spare v h =>
    show ofCode v = spare v h
    unfold ofCode
    simp only [show ¬ v.val = 0 by omega, show ¬ v.val = 1 by omega, dite_false]
  | _ => rfl

theorem TfKind.code_ofCode (v : Fin 16) : (TfKind.ofCode v).code = v := by
  unfold ofCode
  split
  · rename_i h; exact Fin.ext (by simp [code, h])
  · split
    · rename_i h h'; exact Fin.ext (by simp [code, h'])
    · rfl

/-- The UE radio capability ID: a Type Field, then a Vendor ID (8 hexadecimal
digits, a Private Enterprise Number) for a manufacturer-assigned ID or a
Version ID (2 hexadecimal digits) for a network-assigned ID, then the Radio
Configuration Identifier (11 hexadecimal digits). Spare Type Field values have
no defined structure and are not represented. -/
inductive UeRadioCapId where
  | manufacturer (vendor : Fin (2 ^ 32)) (rci : Fin (2 ^ 44))
  | network (version : Fin (2 ^ 8)) (rci : Fin (2 ^ 44))
  deriving DecidableEq, Repr

namespace UeRadioCapId

/-- Type Field: identifies the type of UE radio capability ID. -/
@[req "REQ-23003-29.2-002"]
def typeField : UeRadioCapId → TfKind
  | manufacturer _ _ => .manufacturer
  | network _ _ => .network

/-- The Vendor ID (a Private Enterprise Number issued by IANA): present only if
the Type Field is set to 0. -/
@[req "REQ-23003-29.2-009"]
def vendorId? : UeRadioCapId → Option (Fin (2 ^ 32))
  | manufacturer v _ => some v
  | network _ _ => none

/-- The Version ID configured in the UCMF: present only if the Type Field is
set to 1. -/
def versionId? : UeRadioCapId → Option (Fin (2 ^ 8))
  | manufacturer _ _ => none
  | network v _ => some v

/-- The Radio Configuration Identifier. -/
def rci : UeRadioCapId → Fin (2 ^ 44)
  | manufacturer _ r => r
  | network _ r => r

/-- The Vendor ID is present exactly when the Type Field is 0. -/
theorem vendorId?_isSome_iff (x : UeRadioCapId) :
    x.vendorId?.isSome = true ↔ x.typeField = .manufacturer := by
  cases x <;> simp [vendorId?, typeField]

theorem versionId?_isSome_iff (x : UeRadioCapId) :
    x.versionId?.isSome = true ↔ x.typeField = .network := by
  cases x <;> simp [versionId?, typeField]

/-- All elements are hexadecimal digits: Type Field, Vendor ID or Version ID,
and RCI. -/
@[req "REQ-23003-29.2-001" "REQ-23003-29.2-008" "REQ-23003-29.2-012" "REQ-23003-29.2-014"]
def toChars : UeRadioCapId → List Char
  | manufacturer v r => hexFixed 1 0 ++ hexFixed 8 v.val ++ hexFixed 11 r.val
  | network v r => hexFixed 1 1 ++ hexFixed 2 v.val ++ hexFixed 11 r.val

/-- Reads a UE radio capability ID. -/
def parse? (cs : List Char) : Option UeRadioCapId :=
  match takeHex 1 cs with
  | some (0, r) =>
    match takeHex 8 r with
    | some (v, r) =>
      match takeHex 11 r with
      | some (x, []) =>
        if h : v < 2 ^ 32 ∧ x < 2 ^ 44 then some (manufacturer ⟨v, h.1⟩ ⟨x, h.2⟩) else none
      | _ => none
    | none => none
  | some (1, r) =>
    match takeHex 2 r with
    | some (v, r) =>
      match takeHex 11 r with
      | some (x, []) =>
        if h : v < 2 ^ 8 ∧ x < 2 ^ 44 then some (network ⟨v, h.1⟩ ⟨x, h.2⟩) else none
      | _ => none
    | none => none
  | _ => none

theorem parse?_toChars (x : UeRadioCapId) : parse? x.toChars = some x := by
  cases x with
  | manufacturer v r =>
    obtain ⟨v, hv⟩ := v
    obtain ⟨r, hr⟩ := r
    have e : (manufacturer ⟨v, hv⟩ ⟨r, hr⟩).toChars =
        hexFixed 1 0 ++ (hexFixed 8 v ++ hexFixed 11 r) := by simp [toChars]
    rw [e]
    have hv' : v < 16 ^ 8 := by simpa using hv
    have hr' : r < 16 ^ 11 := by simpa using hr
    simp [parse?, takeHex_hexFixed 1 0 (by decide), takeHex_hexFixed 8 v hv',
      takeHex_hexFixed' 11 r hr', hv, hr]
  | network v r =>
    obtain ⟨v, hv⟩ := v
    obtain ⟨r, hr⟩ := r
    have e : (network ⟨v, hv⟩ ⟨r, hr⟩).toChars =
        hexFixed 1 1 ++ (hexFixed 2 v ++ hexFixed 11 r) := by simp [toChars]
    rw [e]
    have hv' : v < 16 ^ 2 := by simpa using hv
    have hr' : r < 16 ^ 11 := by simpa using hr
    simp [parse?, takeHex_hexFixed 1 1 (by decide), takeHex_hexFixed 2 v hv',
      takeHex_hexFixed' 11 r hr', hv, hr]

theorem toChars_injective : Function.Injective toChars := by
  intro a b h
  have := parse?_toChars a
  rw [h, parse?_toChars] at this
  exact (Option.some.inj this).symm

/-- A manufacturer-assigned ID has 20 hexadecimal digits (1 + 8 + 11), a
network-assigned one has 14 (1 + 2 + 11). -/
theorem toChars_length (x : UeRadioCapId) :
    x.toChars.length = (match x with | manufacturer _ _ => 20 | network _ _ => 14) := by
  cases x <;> simp [toChars]

theorem toChars_hex (x : UeRadioCapId) : ∀ c ∈ x.toChars, isLowerHex c = true := by
  intro c hc
  cases x <;> simp only [toChars, List.mem_append] at hc <;>
    rcases hc with (hc | hc) | hc <;> exact mem_hexFixed_lowerHex _ _ hc

end UeRadioCapId

/-- The example of clause 29.2: the PEN 32473 is the Vendor ID `00007ed9`. -/
example : String.ofList (UeRadioCapId.toChars
    (.manufacturer ⟨32473, by decide⟩ ⟨0x123456789ab, by decide⟩)) =
    "000007ed9123456789ab" := by decide

example : UeRadioCapId.parse? "100123456789ab".toList =
    some (.network ⟨0, by decide⟩ ⟨0x123456789ab, by decide⟩) := by decide

/-! ## Clause 30: MBS identifiers -/

/-- Temporary Mobile Group Identity for MBS: MBS Service ID (3 octets, 6
hexadecimal digits), MCC and MNC. -/
structure Tmgi where
  serviceId : Fin (2 ^ 24)
  plmn : PlmnId
  deriving DecidableEq, Repr

namespace Tmgi

/-- MBS Service ID, MCC, MNC. -/
def toChars (t : Tmgi) : List Char := hexFixed 6 t.serviceId.val ++ plmnToChars t.plmn

/-- Reads a TMGI. -/
def parse? (cs : List Char) : Option Tmgi := do
  let (n, r) ← takeHex 6 cs
  let (p, rest) ← parsePlmnPrefix? 0 r
  if h : n < 2 ^ 24 ∧ rest = [] then some ⟨⟨n, h.1⟩, p⟩ else none

theorem parse?_toChars (t : Tmgi) : parse? t.toChars = some t := by
  obtain ⟨⟨n, hn⟩, p⟩ := t
  have h16 : n < 16 ^ 6 := by simpa using hn
  have hp := parsePlmnPrefix?_plmnToChars p []
  simp only [List.length_nil, List.append_nil] at hp
  simp only [parse?, toChars, takeHex_hexFixed 6 n h16, Option.bind_eq_bind, Option.bind_some, hp]
  simp [hn]

/-- The special TMGI PLMN: MCC 901 and MNC 56 identify neither a country nor a
PLMN. -/
def NoCountryNoPlmn (t : Tmgi) : Prop :=
  t.plmn.mcc = ⟨9, 0, 1⟩ ∧ t.plmn.mnc = .two 5 6

instance (t : Tmgi) : Decidable t.NoCountryNoPlmn := inferInstanceAs (Decidable (_ ∧ _))

end Tmgi

/-- In a SNPN, the TMGI is used together with the NID to identify an MBS
Session. -/
structure SnpnTmgi where
  tmgi : Tmgi
  nid : Nid
  deriving DecidableEq, Repr

/-- A Source Specific IP Multicast address: source and group addresses. -/
structure SsmAddress where
  source : IpAddr
  group : IpAddr
  deriving DecidableEq, Repr

/-- An MBS Session ID: a TMGI or a Source Specific IP Multicast address. -/
inductive MbsSessionId where
  | tmgi (t : Tmgi)
  | ssm (a : SsmAddress)
  deriving DecidableEq, Repr

/-- Area Session ID: a decimal number between 0 and 65535 (inclusive). -/
@[req "REQ-23003-30.3-002"]
abbrev AreaSessionId := Fin 65536

/-- The decimal text of an Area Session ID. -/
def AreaSessionId.toChars (a : AreaSessionId) : List Char := (Nat.repr a.val).toList

example : String.ofList (AreaSessionId.toChars ⟨65535, by decide⟩) = "65535" := by decide
example : String.ofList (AreaSessionId.toChars ⟨0, by decide⟩) = "0" := by decide

/-- A location-dependent MBS session in an MBS Service Area. -/
structure AreaSession (Area : Type) where
  session : MbsSessionId
  areaSession : AreaSessionId
  area : Area
  deriving DecidableEq

/-- An Area Session ID together with an MBS Session ID uniquely identifies an
MBS session in a specific MBS Service Area: `key` gives the triple (MBS Session
ID, Area Session ID, MBS Service Area) of each session, and two sessions with the
same triple are the same session. -/
@[req "REQ-23003-30.3-001"]
def AreaSessionsUnique {S Area : Type} (sessions : List S) (key : S → AreaSession Area) : Prop :=
  ∀ a ∈ sessions, ∀ b ∈ sessions, key a = key b → a = b

/-- MBS Frequency Selection Area ID: a string of 6 hexadecimal digits. -/
structure MbsFsaId where
  val : Fin (2 ^ 24)
  deriving DecidableEq, Repr

namespace MbsFsaId

@[req "REQ-23003-30.4-001"]
def toChars (c : MbsFsaId) : List Char := hexFixed 6 c.val.val

def parse? (cs : List Char) : Option MbsFsaId :=
  match parseHexFixed 6 cs with
  | some n => if h : n < 2 ^ 24 then some ⟨⟨n, h⟩⟩ else none
  | none => none

theorem parse?_toChars (c : MbsFsaId) : parse? c.toChars = some c := by
  obtain ⟨⟨n, hn⟩⟩ := c
  have h16 : n < 16 ^ 6 := by simpa using hn
  simp [parse?, toChars, parseHexFixed_hexFixed 6 n h16, hn]

theorem toChars_length (c : MbsFsaId) : c.toChars.length = 6 := by simp [toChars]

end MbsFsaId

/-- Associated Session ID: a Source Specific IP Multicast address or a string. -/
@[req "REQ-23003-30.5-001"]
inductive AssociatedSessionId where
  | ssm (a : SsmAddress)
  | str (s : List Char)
  deriving DecidableEq, Repr

example : String.ofList (Tmgi.toChars ⟨⟨0xabcdef, by decide⟩, ⟨⟨9, 0, 1⟩, .two 5 6⟩⟩) =
    "abcdef90156" := by decide
example : Tmgi.NoCountryNoPlmn ⟨⟨0, by decide⟩, ⟨⟨9, 0, 1⟩, .two 5 6⟩⟩ := by decide

/-! ## Clause 31: Ambient IoT identifiers -/

namespace Aiot

/-! ### Bit strings -/

/-- The `w` least significant bits of `n`, most significant bit first. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n => natBits w (n / 2) ++ [n % 2 == 1]

/-- The value of a bit string, most significant bit first. -/
def bitsNat (bs : List Bool) : Nat := bs.foldl (fun a b => 2 * a + b.toNat) 0

@[simp] theorem natBits_length (w n : Nat) : (natBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [natBits, ih]

theorem bitsNat_append_singleton (bs : List Bool) (b : Bool) :
    bitsNat (bs ++ [b]) = 2 * bitsNat bs + b.toNat := by
  simp [bitsNat, List.foldl_append]

theorem bitsNat_natBits (w n : Nat) : bitsNat (natBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [natBits, bitsNat, Nat.mod_one]
  | succ w ih =>
    rw [natBits, bitsNat_append_singleton, ih, Nat.pow_succ', Nat.mod_mul]
    have : (n % 2 == 1).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [this]; omega

theorem bitsNat_lt (bs : List Bool) : bitsNat bs < 2 ^ bs.length := by
  obtain ⟨rs, rfl⟩ : ∃ rs, bs = rs.reverse := ⟨bs.reverse, by simp⟩
  induction rs with
  | nil => simp [bitsNat]
  | cons b rs ih =>
    rw [List.reverse_cons, bitsNat_append_singleton, List.length_append, List.length_singleton,
      Nat.pow_succ]
    have := Bool.toNat_le b
    omega

/-- Reads `w` bits as a number. -/
def takeBits (w : Nat) (bs : List Bool) : Option (Nat × List Bool) :=
  if w ≤ bs.length then some (bitsNat (bs.take w), bs.drop w) else none

theorem takeBits_natBits (w n : Nat) (h : n < 2 ^ w) (rest : List Bool) :
    takeBits w (natBits w n ++ rest) = some (n, rest) := by
  have hl := natBits_length w n
  have hl' : w ≤ (natBits w n ++ rest).length := by simp [hl]
  simp [takeBits, List.take_left' hl, List.drop_left' hl, bitsNat_natBits,
    Nat.mod_eq_of_lt h]

/-- A fixed-width field. -/
def encodeFin (w : Nat) (x : Fin (2 ^ w)) : List Bool := natBits w x.val

/-- Reads a fixed-width field. -/
def decodeFin (w : Nat) (bs : List Bool) : Option (Fin (2 ^ w) × List Bool) :=
  match takeBits w bs with
  | some (v, r) => if h : v < 2 ^ w then some (⟨v, h⟩, r) else none
  | none => none

theorem decodeFin_encodeFin (w : Nat) (x : Fin (2 ^ w)) (rest : List Bool) :
    decodeFin w (encodeFin w x ++ rest) = some (x, rest) := by
  simp [decodeFin, encodeFin, takeBits_natBits w x.val x.isLt]

/-- Optional part of an identifier: present only when its flag is set. -/
def encodeOpt {α : Type} (o : Option α) (e : α → List Bool) : List Bool :=
  match o with
  | some a => e a
  | none => []

def decodeOpt {α : Type} (flag : Bool) (p : List Bool → Option (α × List Bool))
    (bs : List Bool) : Option (Option α × List Bool) :=
  if flag then (p bs).map (fun x => (some x.1, x.2)) else some (none, bs)

theorem decodeOpt_encodeOpt {α : Type} (o : Option α) (e : α → List Bool)
    (p : List Bool → Option (α × List Bool))
    (hp : ∀ a rest, p (e a ++ rest) = some (a, rest)) (rest : List Bool) :
    decodeOpt o.isSome p (encodeOpt o e ++ rest) = some (o, rest) := by
  cases o <;> simp [decodeOpt, encodeOpt, hp]

/-- Padding bits are placed at the end of the identifier, up to an octet
boundary. -/
def padToOctets (bs : List Bool) : List Bool :=
  bs ++ List.replicate ((8 - bs.length % 8) % 8) false

theorem padToOctets_length_mod (bs : List Bool) : (padToOctets bs).length % 8 = 0 := by
  simp [padToOctets]; omega

theorem padToOctets_prefix (bs : List Bool) : bs <+: padToOctets bs := ⟨_, rfl⟩

/-- Decoding a padded identifier gives the identifier back, followed only by
padding bits. -/
theorem decode_padToOctets {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (hrt : ∀ x rest, dec (enc x ++ rest) = some (x, rest)) (x : α) :
    ∃ pad, dec (padToOctets (enc x)) = some (x, pad) ∧ (∀ b ∈ pad, b = false) ∧ pad.length < 8 := by
  refine ⟨List.replicate ((8 - (enc x).length % 8) % 8) false, hrt x _, ?_, ?_⟩
  · intro b hb; exact (List.eq_of_mem_replicate hb)
  · simp; omega

/-- The bits sent over a binary interface: what the interface specification says about
padding if it says something, and otherwise padding bits at the end. -/
def binaryInterfaceBits (override : Option (List Bool → List Bool)) (bits : List Bool) :
    List Bool :=
  match override with
  | some f => f bits
  | none => padToOctets bits

/-! ### PLMN Identifier and NID parts -/

/-- The 24-bit PLMN Identifier: six nibbles, the three MCC digits followed by
three MNC nibbles where the filler `1111` stands for the missing most
significant MNC digit of a 2-digit MNC. -/
@[req "REQ-23003-31.2-024"]
def plmnNat (p : PlmnId) : Nat :=
  let m := p.mcc
  let (n1, n2, n3) : Nat × Nat × Nat :=
    match p.mnc with
    | .two a b => (15, a.val, b.val)
    | .three a b c => (a.val, b.val, c.val)
  ((((m.d1.val * 16 + m.d2.val) * 16 + m.d3.val) * 16 + n1) * 16 + n2) * 16 + n3

def digitOf? (n : Nat) : Option Digit := if h : n < 10 then some ⟨n, h⟩ else none

theorem digitOf?_val (d : Digit) : digitOf? d.val = some d := by
  simp [digitOf?, d.isLt]

def plmnOfNat? (v : Nat) : Option PlmnId := do
  let d1 ← digitOf? (v / 1048576 % 16)
  let d2 ← digitOf? (v / 65536 % 16)
  let d3 ← digitOf? (v / 4096 % 16)
  let n2 ← digitOf? (v / 16 % 16)
  let n3 ← digitOf? (v % 16)
  if v / 256 % 16 = 15 then some ⟨⟨d1, d2, d3⟩, .two n2 n3⟩
  else
    let n1 ← digitOf? (v / 256 % 16)
    some ⟨⟨d1, d2, d3⟩, .three n1 n2 n3⟩

theorem plmnNat_lt (p : PlmnId) : plmnNat p < 2 ^ 24 := by
  obtain ⟨⟨d1, d2, d3⟩, mnc⟩ := p
  have := d1.isLt; have := d2.isLt; have := d3.isLt
  cases mnc with
  | two a b => have := a.isLt; have := b.isLt; simp [plmnNat]; omega
  | three a b c => have := a.isLt; have := b.isLt; have := c.isLt; simp [plmnNat]; omega

theorem plmnOfNat?_plmnNat (p : PlmnId) : plmnOfNat? (plmnNat p) = some p := by
  obtain ⟨⟨d1, d2, d3⟩, mnc⟩ := p
  have h1 := d1.isLt; have h2 := d2.isLt; have h3 := d3.isLt
  cases mnc with
  | two a b =>
    have := a.isLt; have := b.isLt
    have e1 : plmnNat ⟨⟨d1, d2, d3⟩, .two a b⟩ / 1048576 % 16 = d1.val := by
      simp only [plmnNat]; omega
    have e2 : plmnNat ⟨⟨d1, d2, d3⟩, .two a b⟩ / 65536 % 16 = d2.val := by
      simp only [plmnNat]; omega
    have e3 : plmnNat ⟨⟨d1, d2, d3⟩, .two a b⟩ / 4096 % 16 = d3.val := by
      simp only [plmnNat]; omega
    have e4 : plmnNat ⟨⟨d1, d2, d3⟩, .two a b⟩ / 256 % 16 = 15 := by
      simp only [plmnNat]; omega
    have e5 : plmnNat ⟨⟨d1, d2, d3⟩, .two a b⟩ / 16 % 16 = a.val := by
      simp only [plmnNat]; omega
    have e6 : plmnNat ⟨⟨d1, d2, d3⟩, .two a b⟩ % 16 = b.val := by
      simp only [plmnNat]; omega
    simp [plmnOfNat?, e1, e2, e3, e4, e5, e6, digitOf?_val]
  | three a b c =>
    have := a.isLt; have := b.isLt; have := c.isLt
    have e1 : plmnNat ⟨⟨d1, d2, d3⟩, .three a b c⟩ / 1048576 % 16 = d1.val := by
      simp only [plmnNat]; omega
    have e2 : plmnNat ⟨⟨d1, d2, d3⟩, .three a b c⟩ / 65536 % 16 = d2.val := by
      simp only [plmnNat]; omega
    have e3 : plmnNat ⟨⟨d1, d2, d3⟩, .three a b c⟩ / 4096 % 16 = d3.val := by
      simp only [plmnNat]; omega
    have e4 : plmnNat ⟨⟨d1, d2, d3⟩, .three a b c⟩ / 256 % 16 = a.val := by
      simp only [plmnNat]; omega
    have e5 : plmnNat ⟨⟨d1, d2, d3⟩, .three a b c⟩ / 16 % 16 = b.val := by
      simp only [plmnNat]; omega
    have e6 : plmnNat ⟨⟨d1, d2, d3⟩, .three a b c⟩ % 16 = c.val := by
      simp only [plmnNat]; omega
    have hne : a.val ≠ 15 := by omega
    simp [plmnOfNat?, e1, e2, e3, e4, e5, e6, digitOf?_val, hne]

/-- The 24-bit PLMN Identifier part. -/
@[req "REQ-23003-31.2-023"]
def encodePlmn (p : PlmnId) : List Bool := natBits 24 (plmnNat p)

def decodePlmn (bs : List Bool) : Option (PlmnId × List Bool) :=
  match takeBits 24 bs with
  | some (v, r) => (plmnOfNat? v).map (fun p => (p, r))
  | none => none

theorem decodePlmn_encodePlmn (p : PlmnId) (rest : List Bool) :
    decodePlmn (encodePlmn p ++ rest) = some (p, rest) := by
  simp [decodePlmn, encodePlmn, takeBits_natBits 24 _ (plmnNat_lt p), plmnOfNat?_plmnNat]

/-- The 44-bit NID part: bits 43 to 40 hold the assignment mode digit, bits 39
to 0 the NID value. -/
@[req "REQ-23003-31.2-025"]
def encodeNid (n : Nid) : List Bool := natBits 44 (n.mode.val * 2 ^ 40 + n.value.val)

def decodeNid (bs : List Bool) : Option (Nid × List Bool) :=
  match takeBits 44 bs with
  | some (v, r) =>
    if h : v / 2 ^ 40 < 16 ∧ v % 2 ^ 40 < 2 ^ 40 then
      some (⟨⟨v / 2 ^ 40, h.1⟩, ⟨v % 2 ^ 40, h.2⟩⟩, r)
    else none
  | none => none

theorem decodeNid_encodeNid (n : Nid) (rest : List Bool) :
    decodeNid (encodeNid n ++ rest) = some (n, rest) := by
  obtain ⟨⟨m, hm⟩, ⟨v, hv⟩⟩ := n
  have hlt : m * 2 ^ 40 + v < 2 ^ 44 := by omega
  have e1 : (m * 2 ^ 40 + v) / 2 ^ 40 = m := by omega
  have e2 : (m * 2 ^ 40 + v) % 2 ^ 40 = v := by omega
  simp only [decodeNid, encodeNid, takeBits_natBits 44 _ hlt, e1, e2]
  simp [hm, hv]


/-! ### Clause 31.2: AIoT Device Permanent Identifier -/

/-- Type of the Identification Information (bits 4 and 3 of the ID Type):
`00` Electronic Product Code, `01` unstructured information; `10` and `11` are
spare. -/
inductive IdInfoType where
  | epc
  | unstructured
  deriving DecidableEq, Repr

@[req "REQ-23003-31.2-010" "REQ-23003-31.2-011"]
def IdInfoType.bits : IdInfoType → Bool × Bool
  | .epc => (false, false)
  | .unstructured => (false, true)

@[req "REQ-23003-31.2-012"]
def IdInfoType.ofBits? : Bool → Bool → Option IdInfoType
  | false, false => some .epc
  | false, true => some .unstructured
  | _, _ => none

theorem IdInfoType.ofBits?_bits (t : IdInfoType) : ofBits? t.bits.1 t.bits.2 = some t := by
  cases t <;> rfl

/-- The spare values `10` and `11` are rejected. -/
theorem IdInfoType.spare_none (b : Bool) : ofBits? true b = none := by cases b <;> rfl

/-- Length of the Identification Information (bits 2 to 0 of the ID Type):
`000` 32 bits, `001` 64, `010` 96, `011` 128, `100` 256, `101` 496; `110` and
`111` are reserved. -/
inductive IdInfoLen where
  | b32
  | b64
  | b96
  | b128
  | b256
  | b496
  deriving DecidableEq, Repr

def IdInfoLen.bits : IdInfoLen → Bool × Bool × Bool
  | .b32 => (false, false, false)
  | .b64 => (false, false, true)
  | .b96 => (false, true, false)
  | .b128 => (false, true, true)
  | .b256 => (true, false, false)
  | .b496 => (true, false, true)

@[req "REQ-23003-31.2-027"]
def IdInfoLen.length : IdInfoLen → Nat
  | .b32 => 32
  | .b64 => 64
  | .b96 => 96
  | .b128 => 128
  | .b256 => 256
  | .b496 => 496

def IdInfoLen.ofBits? : Bool → Bool → Bool → Option IdInfoLen
  | false, false, false => some .b32
  | false, false, true => some .b64
  | false, true, false => some .b96
  | false, true, true => some .b128
  | true, false, false => some .b256
  | true, false, true => some .b496
  | _, _, _ => none

theorem IdInfoLen.ofBits?_bits (l : IdInfoLen) :
    ofBits? l.bits.1 l.bits.2.1 l.bits.2.2 = some l := by
  cases l <;> rfl

/-- The lengths that the values `011`, `100` and `101` indicate. -/
@[req "REQ-23003-31.2-017" "REQ-23003-31.2-018" "REQ-23003-31.2-019"]
def IdInfoLen.upperLengthOfBits? : Bool → Bool → Bool → Option Nat
  | false, true, true => some 128
  | true, false, false => some 256
  | true, false, true => some 496
  | _, _, _ => none

/-- The length of the Identification Information, in bits, that bits 2 to 0 of the ID Type
indicate. -/
@[req "REQ-23003-31.2-013" "REQ-23003-31.2-014" "REQ-23003-31.2-015" "REQ-23003-31.2-016"]
def IdInfoLen.lengthOfBits? : Bool → Bool → Bool → Option Nat
  | false, false, false => some 32
  | false, false, true => some 64
  | false, true, false => some 96
  | b2, b1, b0 => IdInfoLen.upperLengthOfBits? b2 b1 b0

/-- Values `110` and `111` are reserved. -/
@[req "REQ-23003-31.2-020" "REQ-23003-31.2-021"]
theorem IdInfoLen.reserved_none (b : Bool) : ofBits? true true b = none := by cases b <;> rfl

/-- AIoT Device Permanent Identifier: an ID Type, domain information (optional
PLMN Identifier, NID and Third Party Identifier) and the Identification
Information, whose length is 32, 64, 96, 128, 256 or 496 bits. -/
@[req "REQ-23003-31.2-001" "REQ-23003-31.2-022"]
structure AiotPermId where
  plmn : Option PlmnId
  nid : Option Nid
  thirdParty : Option (Fin (2 ^ 24))
  infoType : IdInfoType
  infoLen : IdInfoLen
  info : List Bool
  info_len : info.length = infoLen.length

namespace AiotPermId

/-- The 8 bits of the ID Type: bit 7 PLMN present, bit 6 NID present, bit 5
Third Party Identifier present, bits 4-3 type of Identification Information,
bits 2-0 its length. -/
@[req "REQ-23003-31.2-003" "REQ-23003-31.2-004" "REQ-23003-31.2-005" "REQ-23003-31.2-006"
  "REQ-23003-31.2-007" "REQ-23003-31.2-008" "REQ-23003-31.2-009"]
def idTypeBits (x : AiotPermId) : List Bool :=
  [x.plmn.isSome, x.nid.isSome, x.thirdParty.isSome, x.infoType.bits.1, x.infoType.bits.2,
    x.infoLen.bits.1, x.infoLen.bits.2.1, x.infoLen.bits.2.2]

theorem idTypeBits_length (x : AiotPermId) : x.idTypeBits.length = 8 := rfl

/-- Bit 7 (the leftmost bit): the PLMN ID part is included (1) or not (0). -/
theorem idTypeBits_plmn (x : AiotPermId) : x.idTypeBits[0]? = some x.plmn.isSome := rfl

/-- Bit 6: the NID part is included (1) or not (0). -/
theorem idTypeBits_nid (x : AiotPermId) : x.idTypeBits[1]? = some x.nid.isSome := rfl

/-- Bit 5: the Third Party Identifier part is included (1) or not (0). -/
theorem idTypeBits_thirdParty (x : AiotPermId) :
    x.idTypeBits[2]? = some x.thirdParty.isSome := rfl

/-- The identifier as a bit string: ID Type, then the PLMN Identifier, NID and
Third Party Identifier when present, then the Identification Information. -/
@[req "REQ-23003-31.2-002" "REQ-23003-31.2-026" "REQ-23003-31.2-029"]
def encode (x : AiotPermId) : List Bool :=
  x.idTypeBits ++ encodeOpt x.plmn encodePlmn ++ encodeOpt x.nid encodeNid ++
    encodeOpt x.thirdParty (encodeFin 24) ++ x.info

/-- Reads an identifier, returning the bits that follow it. -/
def decode? : List Bool → Option (AiotPermId × List Bool)
  | p :: n :: t :: a :: b :: c :: d :: e :: r => do
    let ty ← IdInfoType.ofBits? a b
    let ln ← IdInfoLen.ofBits? c d e
    let (plmn, r) ← decodeOpt p decodePlmn r
    let (nid, r) ← decodeOpt n decodeNid r
    let (tp, r) ← decodeOpt t (decodeFin 24) r
    if h : ln.length ≤ r.length then
      some (⟨plmn, nid, tp, ty, ln, r.take ln.length, by simp [h]⟩, r.drop ln.length)
    else none
  | _ => none

theorem decode?_encode (x : AiotPermId) (rest : List Bool) :
    decode? (x.encode ++ rest) = some (x, rest) := by
  obtain ⟨plmn, nid, tp, ty, ln, info, hinfo⟩ := x
  have e : (AiotPermId.mk plmn nid tp ty ln info hinfo).encode ++ rest =
      plmn.isSome :: nid.isSome :: tp.isSome :: ty.bits.1 :: ty.bits.2 :: ln.bits.1 ::
        ln.bits.2.1 :: ln.bits.2.2 ::
        (encodeOpt plmn encodePlmn ++ (encodeOpt nid encodeNid ++
          (encodeOpt tp (encodeFin 24) ++ (info ++ rest)))) := by
    simp [encode, idTypeBits]
  rw [e]
  simp only [decode?, IdInfoType.ofBits?_bits, IdInfoLen.ofBits?_bits, Option.bind_eq_bind,
    Option.bind_some]
  rw [decodeOpt_encodeOpt plmn encodePlmn decodePlmn decodePlmn_encodePlmn]
  simp only [Option.bind_some]
  rw [decodeOpt_encodeOpt nid encodeNid decodeNid decodeNid_encodeNid]
  simp only [Option.bind_some]
  rw [decodeOpt_encodeOpt tp (encodeFin 24) (decodeFin 24) (decodeFin_encodeFin 24)]
  simp only [Option.bind_some]
  have hl : ln.length ≤ (info ++ rest).length := by simp [hinfo]
  simp only [hl, dite_true]
  simp [hinfo]

/-- The identifier as transmitted over a binary interface: padding bits are
placed at the end. -/
def transmit (x : AiotPermId) : List Bool := padToOctets x.encode

/-- The identifier over a binary interface: padding bits at the end, unless the
specification of the interface places them otherwise. -/
def transmitOver (override : Option (List Bool → List Bool)) (x : AiotPermId) : List Bool :=
  binaryInterfaceBits override x.encode

theorem decode?_transmit (x : AiotPermId) :
    ∃ pad, decode? x.transmit = some (x, pad) ∧ (∀ b ∈ pad, b = false) ∧ pad.length < 8 :=
  decode_padToOctets encode decode? decode?_encode x

/-- The ID Type determines the total length of the identifier: 8 bits, plus 24
for a PLMN, 44 for a NID, 24 for a Third Party Identifier, plus the length of
the Identification Information. -/
theorem encode_length (x : AiotPermId) :
    x.encode.length = 8 + (if x.plmn.isSome then 24 else 0) + (if x.nid.isSome then 44 else 0) +
      (if x.thirdParty.isSome then 24 else 0) + x.infoLen.length := by
  obtain ⟨plmn, nid, tp, ty, ln, info, hinfo⟩ := x
  cases plmn <;> cases nid <;> cases tp <;>
    simp [encode, idTypeBits, encodeOpt, encodePlmn, encodeNid, encodeFin, hinfo] <;> omega

/-- Over a binary interface the padding bits of the AIoT Device Permanent Identifier are placed at the
end, unless the specification of the interface places them otherwise. -/
@[req "REQ-23003-31.2-028"]
theorem transmitOver_padding (x : AiotPermId) :
    (∃ n, transmitOver none x = x.encode ++ List.replicate n false) ∧
    ∀ pad, transmitOver (some pad) x = pad x.encode :=
  ⟨⟨_, rfl⟩, fun _ => rfl⟩

end AiotPermId


/-! ### Clause 31.3: Filtering Information -/

/-- A Filtering Element. Its Filtering Type (3 bits) says which component of
the AIoT Device Permanent Identifier it is matched against: `000` ID Type,
`001` PLMN ID, `010` NID, `011` Third Party Identifier, `100` Identification
Information (`101` to `111` are reserved). The bit string components are
compared from the position `offset` (0 means the first bit) over `len + 1`
bits. -/
inductive FilterElem where
  /-- Offset and length on 3 bits, component value of 1 to 8 bits. -/
  | idType (offset len : Nat) (value : List Bool)
  | plmn (p : PlmnId)
  | nid (n : Nid)
  | thirdParty (t : Fin (2 ^ 24))
  /-- Offset and length on 9 bits, component value of 1 to 496 bits. -/
  | info (offset len : Nat) (value : List Bool)
  deriving DecidableEq

namespace FilterElem

/-- Well-formedness: offsets and lengths fit their fields, the component value
has `len + 1` bits, and lengths over 495 are reserved. -/
def WF : FilterElem → Prop
  | idType o l v => o < 8 ∧ l < 8 ∧ v.length = l + 1
  | info o l v => o < 512 ∧ l ≤ 495 ∧ v.length = l + 1
  | _ => True

instance (e : FilterElem) : Decidable e.WF := by
  cases e <;> simp only [WF] <;> infer_instance

/-- The Filtering Type. -/
def typeCode : FilterElem → Nat
  | idType .. => 0
  | plmn _ => 1
  | nid _ => 2
  | thirdParty _ => 3
  | info .. => 4

/-- A Filtering Element as the binary representation of the value to match,
preceded by its Filtering Type. -/
@[req "REQ-23003-31.3-004"]
def encode : FilterElem → List Bool
  | idType o l v => natBits 3 0 ++ natBits 3 o ++ natBits 3 l ++ v
  | plmn p => natBits 3 1 ++ encodePlmn p
  | nid n => natBits 3 2 ++ encodeNid n
  | thirdParty t => natBits 3 3 ++ encodeFin 24 t
  | info o l v => natBits 3 4 ++ natBits 9 o ++ natBits 9 l ++ v

/-- Reads a Filtering Element. -/
def decode? (bs : List Bool) : Option (FilterElem × List Bool) :=
  match takeBits 3 bs with
  | some (0, r) => do
    let (o, r) ← takeBits 3 r
    let (l, r) ← takeBits 3 r
    if l + 1 ≤ r.length then some (idType o l (r.take (l + 1)), r.drop (l + 1)) else none
  | some (1, r) => (decodePlmn r).map (fun x => (plmn x.1, x.2))
  | some (2, r) => (decodeNid r).map (fun x => (nid x.1, x.2))
  | some (3, r) => (decodeFin 24 r).map (fun x => (thirdParty x.1, x.2))
  | some (4, r) => do
    let (o, r) ← takeBits 9 r
    let (l, r) ← takeBits 9 r
    if l ≤ 495 ∧ l + 1 ≤ r.length then some (info o l (r.take (l + 1)), r.drop (l + 1)) else none
  | _ => none

theorem decode?_encode (e : FilterElem) (h : e.WF) (rest : List Bool) :
    decode? (e.encode ++ rest) = some (e, rest) := by
  cases e with
  | idType o l v =>
    obtain ⟨ho, hl, hv⟩ := h
    have ho' : o < 2 ^ 3 := by omega
    have hl' : l < 2 ^ 3 := by omega
    have e : (idType o l v).encode ++ rest = natBits 3 0 ++ (natBits 3 o ++ (natBits 3 l ++ (v ++ rest))) := by
      simp [encode]
    rw [e]
    simp only [decode?, takeBits_natBits 3 0 (by omega), takeBits_natBits 3 o ho',
      takeBits_natBits 3 l hl', Option.bind_eq_bind, Option.bind_some]
    have : l + 1 ≤ (v ++ rest).length := by simp [hv]
    simp [hv]
  | plmn p =>
    have e : (plmn p).encode ++ rest = natBits 3 1 ++ (encodePlmn p ++ rest) := by simp [encode]
    rw [e]
    simp [decode?, takeBits_natBits 3 1 (by omega), decodePlmn_encodePlmn]
  | nid n =>
    have e : (nid n).encode ++ rest = natBits 3 2 ++ (encodeNid n ++ rest) := by simp [encode]
    rw [e]
    simp [decode?, takeBits_natBits 3 2 (by omega), decodeNid_encodeNid]
  | thirdParty t =>
    have e : (thirdParty t).encode ++ rest = natBits 3 3 ++ (encodeFin 24 t ++ rest) := by
      simp [encode]
    rw [e]
    simp [decode?, takeBits_natBits 3 3 (by omega), decodeFin_encodeFin]
  | info o l v =>
    obtain ⟨ho, hl, hv⟩ := h
    have ho' : o < 2 ^ 9 := by omega
    have hl' : l < 2 ^ 9 := by omega
    have e : (info o l v).encode ++ rest = natBits 3 4 ++ (natBits 9 o ++ (natBits 9 l ++ (v ++ rest))) := by
      simp [encode]
    rw [e]
    simp only [decode?, takeBits_natBits 3 4 (by omega), takeBits_natBits 9 o ho',
      takeBits_natBits 9 l hl', Option.bind_eq_bind, Option.bind_some]
    have : l + 1 ≤ (v ++ rest).length := by simp [hv]
    simp [hv, hl]

/-- The fixed-length fields: PLMN ID 24 bits, NID 44 bits, Third Party
Identifier 24 bits; each is present only when its Filtering Type is `001`,
`010`, `011` respectively. -/
@[req "REQ-23003-31.3-008" "REQ-23003-31.3-009" "REQ-23003-31.3-010"]
theorem fixed_lengths (p : PlmnId) (n : Nid) (t : Fin (2 ^ 24)) :
    ((plmn p).encode.length = 3 + 24 ∧ (plmn p).typeCode = 1) ∧
    ((nid n).encode.length = 3 + 44 ∧ (nid n).typeCode = 2) ∧
    ((thirdParty t).encode.length = 3 + 24 ∧ (thirdParty t).typeCode = 3) := by
  simp [encode, encodePlmn, encodeNid, encodeFin, typeCode]

/-- The element for an ID Type has a variable length of 7 to 14 bits (after the
Filtering Type), the one for the Identification Information 19 to 514. -/
theorem variable_lengths (o l : Nat) (v : List Bool) (h : (idType o l v).WF) :
    7 ≤ (idType o l v).encode.length - 3 ∧ (idType o l v).encode.length - 3 ≤ 14 := by
  obtain ⟨_, hl, hv⟩ := h
  simp [encode, hv]; omega

theorem variable_lengths_info (o l : Nat) (v : List Bool) (h : (info o l v).WF) :
    19 ≤ (info o l v).encode.length - 3 ∧ (info o l v).encode.length - 3 ≤ 514 := by
  obtain ⟨_, hl, hv⟩ := h
  simp [encode, hv]; omega

/-- Does the element match the part of the identifier it is about? The bit
string of the component is compared from the offset over `len + 1` bits. A
component absent from the identifier never matches. -/
def isMatch (e : FilterElem) (d : AiotPermId) : Bool :=
  let cmp (bits : List Bool) (o l : Nat) (v : List Bool) : Bool :=
    decide (o + l + 1 ≤ bits.length) && ((bits.drop o).take (l + 1) == v)
  match e with
  | idType o l v => cmp d.idTypeBits o l v
  | plmn p => d.plmn == some p
  | nid n => d.nid == some n
  | thirdParty t => d.thirdParty == some t
  | info o l v => cmp d.info o l v

end FilterElem

/-- Filtering Information: a count of Filtering Elements (4 bits, never 0)
followed by the elements. -/
structure FilterInfo where
  elems : List FilterElem

namespace FilterInfo

/-- Maximum length of the Filtering Information in bits. -/
def maxBits : Nat := 700

/-- The Filtering Information. -/
@[req "REQ-23003-31.3-006"]
def encode (f : FilterInfo) : List Bool :=
  natBits 4 f.elems.length ++ f.elems.flatMap FilterElem.encode

/-- At most one Filtering Element for each of ID Type, PLMN ID, NID and Third
Party Identifier. -/
@[req "REQ-23003-31.3-002"]
def AtMostOnePerComponent (f : FilterInfo) : Prop :=
  (f.elems.filter (fun e => e.typeCode == 0)).length ≤ 1 ∧
  (f.elems.filter (fun e => e.typeCode == 1)).length ≤ 1 ∧
  (f.elems.filter (fun e => e.typeCode == 2)).length ≤ 1 ∧
  (f.elems.filter (fun e => e.typeCode == 3)).length ≤ 1

instance (f : FilterInfo) : Decidable f.AtMostOnePerComponent :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A valid Filtering Information: at least one and at most 15 elements (the
count is on 4 bits and is not 0), well-formed elements, at most one element per
component other than the Identification Information (for which several are
allowed), and at most 700 bits in total. -/
@[req "REQ-23003-31.3-003" "REQ-23003-31.3-007"]
def Valid (f : FilterInfo) : Prop :=
  1 ≤ f.elems.length ∧ f.elems.length < 16 ∧ (∀ e ∈ f.elems, e.WF) ∧ f.AtMostOnePerComponent ∧
    f.encode.length ≤ maxBits

/-- Reads a list of `n` Filtering Elements. -/
def decodeN : Nat → List Bool → Option (List FilterElem × List Bool)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (e, r) ← FilterElem.decode? bs
    let (es, r') ← decodeN n r
    some (e :: es, r')

theorem decodeN_encode (es : List FilterElem) (h : ∀ e ∈ es, e.WF) (rest : List Bool) :
    decodeN es.length (es.flatMap FilterElem.encode ++ rest) = some (es, rest) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : e.WF := h e (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, decodeN, List.flatMap_cons, List.append_assoc,
      FilterElem.decode?_encode e he, Option.bind_eq_bind, Option.bind_some, ih']

/-- Reads a Filtering Information. A count of 0 is rejected. -/
def decode? (bs : List Bool) : Option (FilterInfo × List Bool) :=
  match takeBits 4 bs with
  | some (0, _) => none
  | some (n, r) => (decodeN n r).map (fun x => (⟨x.1⟩, x.2))
  | none => none

theorem decode?_encode (f : FilterInfo) (h : f.Valid) (rest : List Bool) :
    decode? (f.encode ++ rest) = some (f, rest) := by
  obtain ⟨es⟩ := f
  obtain ⟨h1, h2, h3, _⟩ := h
  simp only at h1 h2 h3
  have e : (FilterInfo.mk es).encode ++ rest =
      natBits 4 es.length ++ (es.flatMap FilterElem.encode ++ rest) := by
    simp [encode]
  rw [e]
  have hlen : es.length < 2 ^ 4 := by omega
  have hne : es.length ≠ 0 := by omega
  obtain ⟨n, hn⟩ : ∃ n, es.length = n + 1 := ⟨es.length - 1, by omega⟩
  have := decodeN_encode es h3 rest
  simp only [decode?, takeBits_natBits 4 es.length hlen]
  rw [hn] at this ⊢
  simp [this]

/-- A count of 0 is not allowed. -/
theorem decode?_zero (r : List Bool) : decode? (natBits 4 0 ++ r) = none := by
  simp [decode?, takeBits_natBits 4 0 (by omega)]

/-- The Filtering Information as transmitted: padding at the end. -/
def transmit (f : FilterInfo) : List Bool := padToOctets f.encode

/-- The identifier over a binary interface: padding bits at the end, unless the
specification of the interface places them otherwise. -/
def transmitOver (override : Option (List Bool → List Bool)) (f : FilterInfo) : List Bool :=
  binaryInterfaceBits override f.encode

theorem decode?_transmit (f : FilterInfo) (h : f.Valid) :
    ∃ pad, decode? f.transmit = some (f, pad) ∧ (∀ b ∈ pad, b = false) ∧ pad.length < 8 := by
  refine ⟨List.replicate ((8 - f.encode.length % 8) % 8) false, ?_, ?_, ?_⟩
  · exact decode?_encode f h _
  · intro b hb; exact List.eq_of_mem_replicate hb
  · simp; omega

/-- All Filtering Elements shall be matched. -/
@[req "REQ-23003-31.3-005"]
def isMatch (f : FilterInfo) (d : AiotPermId) : Bool := f.elems.all (fun e => e.isMatch d)

theorem isMatch_iff (f : FilterInfo) (d : AiotPermId) :
    f.isMatch d = true ↔ ∀ e ∈ f.elems, e.isMatch d = true := by
  simp [isMatch]

/-- Over a binary interface the padding bits of the Filtering Information are placed at the
end, unless the specification of the interface places them otherwise. -/
@[req "REQ-23003-31.3-011"]
theorem transmitOver_padding (f : FilterInfo) :
    (∃ n, transmitOver none f = f.encode ++ List.replicate n false) ∧
    ∀ pad, transmitOver (some pad) f = pad f.encode :=
  ⟨⟨_, rfl⟩, fun _ => rfl⟩

/-- A Filtering Information has a maximum length of 700 bits. -/
@[req "REQ-23003-31.3-001"]
theorem Valid.length_le_700 {f : FilterInfo} (h : f.Valid) : f.encode.length ≤ 700 :=
  h.2.2.2.2

end FilterInfo

/-- Several Filtering Elements for the Identification Information are
allowed in one Filtering Information. -/
example : (FilterInfo.mk [.info 0 3 [true, false, true, true], .info 8 1 [false, true]]).Valid := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro e he
  simp at he
  rcases he with rfl | rfl <;> decide


/-! ### Clause 31.4: AIoT Area ID -/

/-- AIoT Area ID: MCC, MNC, a 3-octet AIoT Area Code and an optional NID. -/
structure AiotAreaId where
  plmn : PlmnId
  areaCode : Fin (2 ^ 24)
  nid : Option Nid
  deriving DecidableEq, Repr

namespace AiotAreaId

/-- The AIoT Area Code coded using a full hexadecimal representation (6
digits). -/
@[req "REQ-23003-31.4-001"]
def areaCodeToChars (c : Fin (2 ^ 24)) : List Char := hexFixed 6 c.val

theorem areaCodeToChars_length (c : Fin (2 ^ 24)) : (areaCodeToChars c).length = 6 := by
  simp [areaCodeToChars]

/-- Binary coding: PLMN Identifier (24 bits, as in clause 31.2), AIoT Area Code
(24 bits), then the NID (44 bits) when present. -/
def encode (x : AiotAreaId) : List Bool :=
  encodePlmn x.plmn ++ encodeFin 24 x.areaCode ++ encodeOpt x.nid encodeNid

/-- Reads an AIoT Area ID. The presence of the NID is not signalled in the
identifier itself, so the reader is told whether it is present. -/
def decode? (hasNid : Bool) (bs : List Bool) : Option (AiotAreaId × List Bool) := do
  let (p, r) ← decodePlmn bs
  let (c, r) ← decodeFin 24 r
  let (n, r) ← decodeOpt hasNid decodeNid r
  some (⟨p, c, n⟩, r)

theorem decode?_encode (x : AiotAreaId) (rest : List Bool) :
    decode? x.nid.isSome (x.encode ++ rest) = some (x, rest) := by
  obtain ⟨p, c, n⟩ := x
  have e : (AiotAreaId.mk p c n).encode ++ rest =
      encodePlmn p ++ (encodeFin 24 c ++ (encodeOpt n encodeNid ++ rest)) := by simp [encode]
  rw [e]
  simp only [decode?, decodePlmn_encodePlmn, decodeFin_encodeFin, Option.bind_eq_bind,
    Option.bind_some]
  rw [decodeOpt_encodeOpt n encodeNid decodeNid decodeNid_encodeNid]
  rfl

/-- Over a binary interface, padding bits are placed at the end. -/
def transmit (x : AiotAreaId) : List Bool := padToOctets x.encode

/-- The identifier over a binary interface: padding bits at the end, unless the
specification of the interface places them otherwise. -/
def transmitOver (override : Option (List Bool → List Bool)) (x : AiotAreaId) : List Bool :=
  binaryInterfaceBits override x.encode

theorem decode?_transmit (x : AiotAreaId) :
    ∃ pad, decode? x.nid.isSome x.transmit = some (x, pad) ∧ (∀ b ∈ pad, b = false) ∧
      pad.length < 8 := by
  refine ⟨List.replicate ((8 - x.encode.length % 8) % 8) false, ?_, ?_, ?_⟩
  · exact decode?_encode x _
  · intro b hb; exact List.eq_of_mem_replicate hb
  · simp; omega

/-- Over a binary interface the padding bits of the AIoT Area ID are placed at the
end, unless the specification of the interface places them otherwise. -/
@[req "REQ-23003-31.4-002"]
theorem transmitOver_padding (x : AiotAreaId) :
    (∃ n, transmitOver none x = x.encode ++ List.replicate n false) ∧
    ∀ pad, transmitOver (some pad) x = pad x.encode :=
  ⟨⟨_, rfl⟩, fun _ => rfl⟩

end AiotAreaId

/-! ### Clauses 31.5 and 31.6: AIoT Device Temporary Identifier Information -/

/-- AIoT Device Temporary Identifier Information: a T-ID Type (2 bits: `00`
stored, `01` concealed, `10` and `11` reserved), for a stored T-ID a 1-bit
Stored T-ID Update Indication (`0` update without Command procedure, `1` update
with Command procedure), and the 128-bit AIoT Device Temporary Identifier. -/
inductive AiotTempIdInfo where
  | stored (updateWithCommand : Bool) (tid : Fin (2 ^ 128))
  | concealed (tid : Fin (2 ^ 128))
  deriving DecidableEq, Repr

namespace AiotTempIdInfo

@[req "REQ-23003-31.6-001" "REQ-23003-31.6-002" "REQ-23003-31.6-003" "REQ-23003-31.6-004"
  "REQ-23003-31.6-005" "REQ-23003-31.6-008" "REQ-23003-31.6-011"]
def encode : AiotTempIdInfo → List Bool
  | stored u t => false :: false :: u :: encodeFin 128 t
  | concealed t => false :: true :: encodeFin 128 t

/-- The Stored T-ID Update Indication is `0` for an update without Command procedure and `1`
for an update with Command procedure. -/
@[req "REQ-23003-31.6-009" "REQ-23003-31.6-010"]
theorem stored_update_indication (t : Fin (2 ^ 128)) :
    encode (.stored (updateWithCommand := false) t) =
      false :: false :: false :: encodeFin 128 t ∧
    encode (.stored (updateWithCommand := true) t) =
      false :: false :: true :: encodeFin 128 t :=
  ⟨rfl, rfl⟩

/-- Reads the Temporary Identifier Information. Reserved T-ID Type values `10`
and `11` are rejected. -/
@[req "REQ-23003-31.6-006" "REQ-23003-31.6-007"]
def decode? : List Bool → Option (AiotTempIdInfo × List Bool)
  | false :: false :: u :: r => (decodeFin 128 r).map (fun x => (stored u x.1, x.2))
  | false :: true :: r => (decodeFin 128 r).map (fun x => (concealed x.1, x.2))
  | _ => none

theorem decode?_encode (x : AiotTempIdInfo) (rest : List Bool) :
    decode? (x.encode ++ rest) = some (x, rest) := by
  cases x <;> simp [encode, decode?, decodeFin_encodeFin]

theorem decode?_reserved (b : Bool) (r : List Bool) : decode? (true :: b :: r) = none := rfl

/-- The T-ID Type is on 2 bits, the Update Indication on 1 bit and present only
for a stored T-ID, the T-ID on 128 bits. -/
theorem encode_length (x : AiotTempIdInfo) :
    x.encode.length = (match x with | stored _ _ => 2 + 1 + 128 | concealed _ => 2 + 128) := by
  cases x <;> simp [encode, encodeFin]

/-- Over a binary interface, padding bits are placed at the end. -/
def transmit (x : AiotTempIdInfo) : List Bool := padToOctets x.encode

/-- The identifier over a binary interface: padding bits at the end, unless the
specification of the interface places them otherwise. -/
def transmitOver (override : Option (List Bool → List Bool)) (x : AiotTempIdInfo) : List Bool :=
  binaryInterfaceBits override x.encode

theorem decode?_transmit (x : AiotTempIdInfo) :
    ∃ pad, decode? x.transmit = some (x, pad) ∧ (∀ b ∈ pad, b = false) ∧ pad.length < 8 :=
  decode_padToOctets encode decode? decode?_encode x

/-- Over a binary interface the padding bits of the AIoT temporary identifier are placed at the
end, unless the specification of the interface places them otherwise. -/
@[req "REQ-23003-31.6-012"]
theorem transmitOver_padding (x : AiotTempIdInfo) :
    (∃ n, transmitOver none x = x.encode ++ List.replicate n false) ∧
    ∀ pad, transmitOver (some pad) x = pad x.encode :=
  ⟨⟨_, rfl⟩, fun _ => rfl⟩

end AiotTempIdInfo

/-! ### Clause 31.7: AIoT Identification Information -/

/-- AIoT Identification Information: Filtering Information, an AIoT Device
Permanent Identifier or an AIoT Device Temporary Identifier Information,
preceded by a 2-bit type (`00`, `01`, `10`; `11` is reserved). -/
inductive AiotIdentInfo where
  | filtering (f : FilterInfo)
  | permanent (d : AiotPermId)
  | temporary (t : AiotTempIdInfo)

namespace AiotIdentInfo

@[req "REQ-23003-31.7-001" "REQ-23003-31.7-002"]
def encode : AiotIdentInfo → List Bool
  | filtering f => false :: false :: f.encode
  | permanent d => false :: true :: d.encode
  | temporary t => true :: false :: t.encode

def decode? : List Bool → Option (AiotIdentInfo × List Bool)
  | false :: false :: r => (FilterInfo.decode? r).map (fun x => (filtering x.1, x.2))
  | false :: true :: r => (AiotPermId.decode? r).map (fun x => (permanent x.1, x.2))
  | true :: false :: r => (AiotTempIdInfo.decode? r).map (fun x => (temporary x.1, x.2))
  | _ => none

/-- Well-formedness: a Filtering Information must be valid. -/
def Valid : AiotIdentInfo → Prop
  | filtering f => f.Valid
  | _ => True

theorem decode?_encode (x : AiotIdentInfo) (h : x.Valid) (rest : List Bool) :
    decode? (x.encode ++ rest) = some (x, rest) := by
  cases x with
  | filtering f => simp [encode, decode?, FilterInfo.decode?_encode f h]
  | permanent d => simp [encode, decode?, AiotPermId.decode?_encode]
  | temporary t => simp [encode, decode?, AiotTempIdInfo.decode?_encode]

theorem decode?_reserved (r : List Bool) : decode? (true :: true :: r) = none := rfl

/-- Over a binary interface, padding bits are placed at the end. -/
def transmit (x : AiotIdentInfo) : List Bool := padToOctets x.encode

/-- The identifier over a binary interface: padding bits at the end, unless the
specification of the interface places them otherwise. -/
def transmitOver (override : Option (List Bool → List Bool)) (x : AiotIdentInfo) : List Bool :=
  binaryInterfaceBits override x.encode

theorem decode?_transmit (x : AiotIdentInfo) (h : x.Valid) :
    ∃ pad, decode? x.transmit = some (x, pad) ∧ (∀ b ∈ pad, b = false) ∧ pad.length < 8 := by
  refine ⟨List.replicate ((8 - x.encode.length % 8) % 8) false, ?_, ?_, ?_⟩
  · exact decode?_encode x h _
  · intro b hb; exact List.eq_of_mem_replicate hb
  · simp; omega

/-- The AIoT Device Temporary Identifier (T-ID) of TS 33.369 may be used as AIoT
Device Identification Information in the Inventory procedure if privacy
protection is used: an identification information that carries a temporary
identifier is only admissible when privacy protection is in use. -/
def PrivacyConsistent (privacyProtection : Bool) (i : AiotIdentInfo) : Prop :=
  (∃ t, i = .temporary t) → privacyProtection = true

theorem privacyConsistent_permanent (b : Bool) (d : AiotPermId) :
    PrivacyConsistent b (.permanent d) := by
  rintro ⟨t, h⟩; cases h

theorem privacyConsistent_filtering (b : Bool) (f : FilterInfo) :
    PrivacyConsistent b (.filtering f) := by
  rintro ⟨t, h⟩; cases h

theorem privacyConsistent_temporary (b : Bool) (t : AiotTempIdInfo) :
    PrivacyConsistent b (.temporary t) ↔ b = true :=
  ⟨fun h => h ⟨t, rfl⟩, fun h _ => h⟩

/-- Over a binary interface the padding bits of the AIoT identification information are placed at the
end, unless the specification of the interface places them otherwise. -/
@[req "REQ-23003-31.7-003"]
theorem transmitOver_padding (x : AiotIdentInfo) :
    (∃ n, transmitOver none x = x.encode ++ List.replicate n false) ∧
    ∀ pad, transmitOver (some pad) x = pad x.encode :=
  ⟨⟨_, rfl⟩, fun _ => rfl⟩

end AiotIdentInfo

/-! ### Examples and executable tests -/

private def exPlmn : PlmnId := ⟨⟨2, 0, 8⟩, .two 9 3⟩
private def exPlmn3 : PlmnId := ⟨⟨3, 1, 0⟩, .three 4 1 0⟩

/-- A 2-digit MNC uses the filler `1111` at bits 11 to 8. -/
example : plmnNat exPlmn = 0x208F93 := by decide
example : plmnNat exPlmn3 = 0x310410 := by decide
example : plmnOfNat? 0x208F93 = some exPlmn := by decide
example : encodePlmn exPlmn3 = natBits 24 0x310410 := rfl

private def exPerm : AiotPermId :=
  ⟨some exPlmn, none, some ⟨0xabcdef, by decide⟩, .epc, .b32, List.replicate 32 true, by decide⟩

#guard exPerm.encode.length == 8 + 24 + 24 + 32
#guard exPerm.idTypeBits == [true, false, true, false, false, false, false, false]
#guard (AiotPermId.decode? exPerm.encode).map (fun x => x.1.encode) == some exPerm.encode
#guard (AiotPermId.decode? (exPerm.encode ++ [true])).map (fun x => x.2) == some [true]
#guard exPerm.transmit.length % 8 == 0
#guard (AiotPermId.decode? (false :: List.replicate 20 false)).isNone

private def exFilter : FilterInfo :=
  ⟨[.plmn exPlmn, .info 0 3 [true, false, true, true]]⟩

#guard exFilter.encode.length == 4 + (3 + 24) + (3 + 9 + 9 + 4)
#guard (FilterInfo.decode? exFilter.encode).map (fun x => x.1.elems.length) == some 2
example : exFilter.Valid := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro e he
  simp [exFilter] at he
  rcases he with rfl | rfl <;> decide

/-- A filter matches the permanent identifier it was built from. -/
example : exFilter.isMatch exPerm = false := by decide
private def exFilter2 : FilterInfo := ⟨[.plmn exPlmn, .info 0 3 (List.replicate 4 true)]⟩
example : exFilter2.isMatch exPerm = true := by decide

private def exTemp : AiotTempIdInfo := .stored true ⟨5, by decide⟩
#guard exTemp.encode.length == 131
#guard (AiotTempIdInfo.decode? exTemp.encode).map (fun x => x.1) == some exTemp
#guard (AiotTempIdInfo.decode? (true :: true :: [])).isNone

private def exArea : AiotAreaId := ⟨exPlmn, ⟨0x123456, by decide⟩, none⟩
#guard exArea.encode.length == 48
#guard (AiotAreaId.decode? false exArea.encode).map (fun x => x.1) == some exArea
example : String.ofList (AiotAreaId.areaCodeToChars ⟨0x123456, by decide⟩) = "123456" := by decide

private def exIdent : AiotIdentInfo := .permanent exPerm
#guard (AiotIdentInfo.decode? exIdent.encode).map (fun x => x.2.length) == some 0

end Aiot
end FiveGLean.TS23003.Misc5g
