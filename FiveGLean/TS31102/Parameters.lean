/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Commands

/-!
# TS 31.102: operator and application parameters (rest of clause 4.2)

IMEI(SV) pairing lists, operator controlled signal thresholds, connectivity parameters for IP
and MMS, URI dialling files with their enforcement of FDN and BDN, group identifiers, the
network parameters kept by the terminal and the mandatory presence of dependent files.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## IMEI(SV) allowed lists (clause 4.2.100) -/

/-- A range of IMEI or IMEISV values, both ends included, as the numbers their digits denote. -/
structure ImeiRange where
  low : Nat
  high : Nat

def ImeiRange.covers (r : ImeiRange) (imei : Nat) : Bool := r.low ≤ imei && imei ≤ r.high

/-- The file holds at least one range to which the USIM may be paired. -/
@[req "REQ-31102-4.2.100-002"]
structure ImeiAllowList where
  ranges : List ImeiRange
  nonEmpty : ranges ≠ []

def ImeiAllowList.authorised (l : ImeiAllowList) (imei : Nat) : Bool :=
  l.ranges.any (·.covers imei)

/-- An individual IMEI or IMEISV is a range whose two ends are its value. -/
@[req "REQ-31102-4.2.100-003"]
def ImeiRange.single (imei : Nat) : ImeiRange := ⟨imei, imei⟩

theorem ImeiRange.single_covers (a b : Nat) : (ImeiRange.single a).covers b = decide (b = a) := by
  by_cases h : b = a
  · simp [ImeiRange.single, ImeiRange.covers, h]
  · have e : (decide (a ≤ b) && decide (b ≤ a)) = false := by
      by_cases l : a ≤ b
      · have : ¬ b ≤ a := by omega
        simp [this]
      · simp [l]
    exact e.trans (decide_eq_false h).symm

/-- For an IMEISV, the TAC|SNR part and the software version may be checked separately. -/
@[req "REQ-31102-4.2.100-004"]
def authorisedSv (tacSnr : ImeiAllowList) (versions : List ImeiRange) (tacSnrValue sv : Nat) :
    Bool :=
  tacSnr.authorised tacSnrValue && versions.any (·.covers sv)

/-! ## Operator controlled signal thresholds (clause 4.2.115) -/

/-- An entry: the access technology if configured, and the threshold byte. -/
structure ThresholdEntry where
  technology : Option Nat
  threshold : UInt8

/-- With SENSE configured, the threshold of the first entry for the technology is used; entries
with no technology and the threshold 'FF' are ignored. -/
@[req "REQ-31102-4.2.115-002" "REQ-31102-4.2.115-004" "REQ-31102-4.2.115-005"
  "REQ-31102-4.2.115-006"]
def signalThreshold (sense : Bool) (entries : List ThresholdEntry) (technology : Nat) :
    Option UInt8 :=
  if !sense then none
  else (entries.find? fun e => e.technology == some technology).bind fun e =>
    if e.threshold = 0xFF then none else some e.threshold

theorem signalThreshold_first (e : ThresholdEntry) (r : List ThresholdEntry) (t : Nat)
    (h : e.technology = some t) (ht : e.threshold ≠ 0xFF) :
    signalThreshold true (e :: r) t = some e.threshold := by
  simp [signalThreshold, h, ht]

/-- A threshold 'FF' is never handed to the ME. -/
theorem signalThreshold_ne_FF (s : Bool) (l : List ThresholdEntry) (t : Nat) :
    signalThreshold s l t ≠ some 0xFF := by
  intro h
  unfold signalThreshold at h
  split at h
  · cases h
  · obtain ⟨e, _, he⟩ := Option.bind_eq_some_iff.1 h
    split at he
    · cases he
    · rename_i ne
      exact ne (Option.some.inj he)

/-- Each entry should configure exactly one access technology. -/
@[req "REQ-31102-4.2.115-003"]
def wellConfigured (entries : List ThresholdEntry) : Prop :=
  ∀ e ∈ entries, e.technology.isSome = true

/-! ## Network connectivity parameters (clause 4.2.90) -/

/-- One record: the access point name with its login and password, a data destination address
range and the bearer description. -/
structure ConnectivitySet where
  apn : Option Bytes
  login : Option Bytes
  password : Option Bytes
  /-- Address and prefix length of the data destination address range. -/
  destination : Option (Nat × Nat)
  bearer : Option Bytes

/-- A record may give a login and a password, the password only together with a login. -/
@[req "REQ-31102-4.2.90-002" "REQ-31102-4.2.90-004"]
def ConnectivitySet.Wf (c : ConnectivitySet) : Prop :=
  c.password.isSome = true → c.login.isSome = true

structure ApnDefaults where
  apn : Bytes
  login : Option Bytes
  password : Option Bytes

/-- What the ME authenticates with: the record values, falling back on its default password or
login, and nothing when no authentication is requested. -/
@[req "REQ-31102-4.2.90-005" "REQ-31102-4.2.90-006" "REQ-31102-4.2.90-007"
  "REQ-31102-4.2.90-008"]
def authParameters (requested : Bool) (c : ConnectivitySet) (d : ApnDefaults) :
    Option (Option Bytes × Option Bytes) :=
  if !requested then none
  else
    match c.login, c.password with
    | some l, some p => some (some l, some p)
    | some l, none => some (some l, d.password)
    | none, _ => some (d.login, d.password)

/-- In a well formed record without a login, both defaults of the ME are used. -/
theorem authParameters_no_login (c : ConnectivitySet) (d : ApnDefaults) (w : c.Wf)
    (h : c.login = none) :
    authParameters true c d = some (d.login, d.password) ∧ c.password = none := by
  refine ⟨by simp [authParameters, h], ?_⟩
  cases p : c.password with
  | none => rfl
  | some x => simp [ConnectivitySet.Wf, p, h] at w

theorem authParameters_unrequested (c : ConnectivitySet) (d : ApnDefaults) :
    authParameters false c d = none := rfl

/-- Does the address (of `width` bits) fall in the destination range of the record? A prefix of
length zero matches every address. -/
def ConnectivitySet.covers (width : Nat) (c : ConnectivitySet) (address : Nat) : Bool :=
  match c.destination with
  | some (network, len) => address / 2 ^ (width - len) == network / 2 ^ (width - len)
  | none => false

/-- A packet uses the parameters of the first record, in record order, whose destination range
holds its address. -/
@[req "REQ-31102-4.2.90-003"]
def recordFor (width : Nat) (records : List ConnectivitySet) (address : Nat) :
    Option ConnectivitySet :=
  records.find? fun c => c.covers width address

theorem recordFor_covers (width : Nat) (records : List ConnectivitySet) (address : Nat)
    (c : ConnectivitySet) (h : recordFor width records address = some c) :
    c ∈ records ∧ c.covers width address = true := by
  unfold recordFor at h
  exact ⟨List.mem_of_find?_eq_some h,
    List.find?_some (p := fun x : ConnectivitySet => x.covers width address) h⟩

/-- A range of prefix length zero catches every address of the type. -/
theorem covers_zero_prefix (width : Nat) (c : ConnectivitySet) (network address : Nat)
    (h : c.destination = some (network, 0)) (a : address < 2 ^ width)
    (n : network < 2 ^ width) : c.covers width address = true := by
  simp [ConnectivitySet.covers, h, Nat.div_eq_of_lt a, Nat.div_eq_of_lt n]

/-- The activation parameters of a record go with its destination range. Without an access point
name the ME may use its default one. -/
@[req "REQ-31102-4.2.90-009" "REQ-31102-4.2.90-010"]
def activation (c : ConnectivitySet) (d : ApnDefaults) :
    Bytes × Option (Nat × Nat) × Option Bytes :=
  (c.apn.getD d.apn, c.destination, c.bearer)

/-- Parts of the data coding scheme other than the character set are ignored. -/
@[req "REQ-31102-4.2.90-011" "REQ-31102-4.2.90-012"]
def characterSet (dcs : UInt8) : Nat := dcs.toNat / 4 % 4

theorem characterSet_ignores (a b : UInt8) (h : a.toNat / 4 % 4 = b.toNat / 4 % 4) :
    characterSet a = characterSet b := h

/-! ## MMS connectivity and preferences (clauses 4.2.69 to 4.2.71) -/

/-- One set of issuer or user connectivity parameters: exactly one implementation object and
any number of core network and bearer objects, then optionally a gateway. -/
structure MmsSet where
  implementation : UInt8
  bearers : List Bytes
  gateway : Option Bytes

@[req "REQ-31102-4.2.69-002" "REQ-31102-4.2.69-003" "REQ-31102-4.2.71-002"
  "REQ-31102-4.2.71-003"]
def mmsTlvs (s : MmsSet) : List Tlv :=
  ⟨0x80, [s.implementation]⟩ :: (s.bearers.map (⟨0x81, ·⟩) ++ s.gateway.toList.map (⟨0x82, ·⟩))

theorem mmsTlvs_one_implementation (s : MmsSet) :
    ((mmsTlvs s).filter (·.tag == 0x80)).length = 1 := by
  have h : ∀ l : List Bytes, (l.map fun v => (⟨0x81, v⟩ : Tlv)).filter (·.tag == 0x80) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons a r ih => simp [ih]
  cases s with
  | mk i b g =>
    cases g <;> simp [mmsTlvs, h]

/-- The information of a bearer: address, type, speed, call type and authentication. -/
@[req "REQ-31102-4.2.69-004" "REQ-31102-4.2.69-005"]
structure BearerInfo where
  bearer : Option Bytes
  address : Option Bytes
  addressType : Option Bytes
  authId : Option Bytes
  authPassword : Option Bytes

/-- The optional user preferences for MMS: sender visibility, delivery report, read reply,
priority, expiry and earliest delivery time. -/
@[req "REQ-31102-4.2.70-005"]
structure MmsPreferences where
  senderVisibility : Option Bool
  deliveryReport : Option Bool
  readReply : Option Bool
  priority : Option UInt8
  expiry : Option Nat
  earliestDelivery : Option Nat

/-- The alpha identifier of a preference set is coded in SMS 7 bit or UCS2 and left justified;
the preference object has tag '82'. -/
@[req "REQ-31102-4.2.70-002" "REQ-31102-4.2.70-003" "REQ-31102-4.2.70-004"
  "REQ-31102-4.2.70-006"]
def mmsAlpha (size : Nat) (t : AlphaText) : Bytes := encodeAlpha size t

@[req "REQ-31102-4.2.70-007"]
def mmsPreferenceTlv (info : Bytes) : Tlv := ⟨0x82, info⟩

/-! ## Numbers given as URIs (clauses 4.2.97 to 4.2.99) -/

/-- An entry of EF_FDNURI, EF_BDNURI or EF_SDNURI: a URI in UTF-8 with an optional alpha tag. -/
structure UriEntry where
  uri : Bytes
  alpha : Option AlphaText

@[req "REQ-31102-4.2.97-002" "REQ-31102-4.2.98-002" "REQ-31102-4.2.99-002"
  "REQ-31102-4.2.97-006"]
def encodeUriEntry (alphaSize uriSize : Nat) (e : UriEntry) : Bytes :=
  (match e.alpha with
    | some a => encodeAlpha alphaSize a
    | none => List.replicate alphaSize 0xFF) ++ padFF uriSize e.uri

/-- The alpha tag uses the SMS default 7 bit alphabet (bit 8 zero) or one of the UCS2 options,
left justified and padded with 'FF'. -/
@[req "REQ-31102-4.2.97-003" "REQ-31102-4.2.97-004" "REQ-31102-4.2.97-005"
  "REQ-31102-4.2.97-010"]
theorem fdnUri_alpha (size : Nat) (t : AlphaText) (h : (alphaBytes t).length ≤ size) :
    (encodeAlpha size t).length = size := padFF_length size _ h

@[req "REQ-31102-4.2.98-003" "REQ-31102-4.2.98-004" "REQ-31102-4.2.98-005"
  "REQ-31102-4.2.98-006"]
def bdnUriEntry (alphaSize uriSize : Nat) (e : UriEntry) : Bytes :=
  encodeUriEntry alphaSize uriSize e

@[req "REQ-31102-4.2.99-003" "REQ-31102-4.2.99-004" "REQ-31102-4.2.99-005"
  "REQ-31102-4.2.99-006"]
def sdnUriEntry (alphaSize uriSize : Nat) (e : UriEntry) : Bytes :=
  encodeUriEntry alphaSize uriSize e

/-- A destination is a number or a URI. -/
inductive Destination where
  | number (digits : List (Fin 10))
  | uri (u : Bytes)
  deriving DecidableEq

/-- With FDN enabled, a call is only allowed if its destination is in EF_FDN or EF_FDNURI, even
when a number is stored in the ME as a URI. -/
@[req "REQ-31102-4.2.97-007" "REQ-31102-4.2.97-008" "REQ-31102-4.2.97-009"]
def fdnDestinationAllowed (enabled : Bool) (efFdn : List (List (Fin 10))) (efFdnUri : List Bytes) :
    Destination → Bool
  | .number d => !enabled || efFdn.contains d
  | .uri u => !enabled || efFdnUri.contains u

/-- With BDN enabled, only destinations in neither EF_BDN nor EF_BDNURI are allowed. -/
@[req "REQ-31102-4.2.98-007" "REQ-31102-4.2.98-008" "REQ-31102-4.2.98-009"]
def bdnDestinationAllowed (enabled : Bool) (efBdn : List (List (Fin 10))) (efBdnUri : List Bytes) :
    Destination → Bool
  | .number d => !enabled || !efBdn.contains d
  | .uri u => !enabled || !efBdnUri.contains u

/-- Service numbers are taken from EF_SDN or EF_SDNURI. -/
@[req "REQ-31102-4.2.99-007" "REQ-31102-4.2.99-008"]
def sdnDestinations (efSdn : List (List (Fin 10))) (efSdnUri : List Bytes) : List Destination :=
  efSdn.map .number ++ efSdnUri.map .uri

theorem fdn_uri_disabled (l : List (List (Fin 10))) (u : List Bytes) (d : Destination) :
    fdnDestinationAllowed false l u d = true := by
  cases d <;> rfl

theorem fdn_blocks_uri (l : List (List (Fin 10))) (u : List Bytes) (x : Bytes) (h : x ∉ u) :
    fdnDestinationAllowed true l u (.uri x) = false := by
  simp [fdnDestinationAllowed, h]

theorem bdn_blocks_listed (l : List (List (Fin 10))) (u : List Bytes) (x : Bytes) (h : x ∈ u) :
    bdnDestinationAllowed true l u (.uri x) = false := by
  simp [bdnDestinationAllowed, h]

/-! ## VGCS and VBS group identifiers (clauses 4.2.73 to 4.2.76) -/

/-- A group identifier of at most 8 digits in 4 bytes, unused nibbles 'F'; missing identifiers
of the n possible are 'FF'. -/
@[req "REQ-31102-4.2.73-002" "REQ-31102-4.2.75-002"]
def encodeGroupId (digits : List (Fin 10)) : Bytes := encodeDigits 4 digits

@[req "REQ-31102-4.2.73-003" "REQ-31102-4.2.75-003"]
def encodeGroupList (n : Nat) (ids : List (List (Fin 10))) : Bytes :=
  padFF (4 * n) (ids.flatMap encodeGroupId)

theorem decode_encodeGroupId (d : List (Fin 10)) :
    decodeDigits (encodeGroupId d) = some d := decodeDigits_encode 4 d

/-- The status file is allocated whenever the group list is. -/
@[req "REQ-31102-4.2.74-002" "REQ-31102-4.2.76-002"]
def statusAllocated (groupList status : Bool) : Prop := groupList = true → status = true

/-! ## Files that require EF_EST (clauses 4.2.24, 4.2.44, 4.2.48) -/

/-- Any of EF_FDN, EF_BDN and EF_ACL being present requires EF_EST. -/
@[req "REQ-31102-4.2.24-003" "REQ-31102-4.2.44-004" "REQ-31102-4.2.48-002"]
def estPresent (fdn bdn acl est : Bool) : Prop := (fdn || bdn || acl) = true → est = true

/-! ## Network parameters stored by the terminal (clause 4.2.57) -/

/-- The radio capabilities of a terminal. -/
structure Capability where
  gsm : Bool
  fdd : Bool
  tdd : Bool

inductive CarrierKind where
  | gsm
  | fdd
  | tdd
  deriving DecidableEq

def Capability.supports (c : Capability) : CarrierKind → Bool
  | .gsm => c.gsm
  | .fdd => c.fdd
  | .tdd => c.tdd

/-- The terminal ignores objects beyond its capabilities. -/
@[req "REQ-31102-4.2.57-001" "REQ-31102-4.2.57-002" "REQ-31102-4.2.57-003"]
def usableCarriers (c : Capability) (stored : List (CarrierKind × Nat)) : List (CarrierKind × Nat) :=
  stored.filter fun p => c.supports p.1

theorem usableCarriers_supported (c : Capability) (l : List (CarrierKind × Nat))
    (p : CarrierKind × Nat) (h : p ∈ usableCarriers c l) : c.supports p.1 = true := by
  simp [usableCarriers] at h
  exact h.2

/-- An update writes the current values from the start of the file, ignoring what another
terminal stored there before. -/
@[req "REQ-31102-4.2.57-004" "REQ-31102-4.2.57-005" "REQ-31102-4.2.57-006"]
def updateNetPar (size : Nat) (_previous current : Bytes) : Bytes := padFF size current

theorem updateNetPar_forgets (size : Nat) (a b c : Bytes) :
    updateNetPar size a c = updateNetPar size b c := rfl

/-- BCCH and UARFCN values received from the network are converted to frequencies (the
conversions of TS 44.018 and TS 25.101 are parameters) before storage. -/
@[req "REQ-31102-4.2.57-007" "REQ-31102-4.2.57-009"]
def storedFrequencies (convert : Nat → Nat) (channels : List Nat) : List Nat := channels.map convert

/-- The intra frequency information holds at most 32 scrambling codes. -/
@[req "REQ-31102-4.2.57-008"]
def intraCodesOk (codes : List Nat) : Prop := codes.length ≤ 32

/-! ## Other parameters -/

/-- The number of MSK IDs of a record does not exceed the limit of TS 33.246, and EF_MUK holds
no two records with the same Idi. -/
@[req "REQ-31102-4.2.80-002"]
def mskCountOk (limit count : Nat) : Prop := count ≤ limit

theorem updateMsk_count_ok (old : MskIds) (k : Nat) (hk : k ≠ 0) :
    mskCountOk 2 (updateMsk old k).length := (updateMsk_wf old k hk).2.1

@[req "REQ-31102-4.2.81-002"]
def mukDistinctIdi (file : List MukRecord) : Prop := (file.map (·.idi)).Nodup

/-- The USIM keeps EF_MUK free of two records with the same Idi. -/
theorem storeMuk_distinct (c : Nat) (f : List MukRecord) (i m : Bytes) (h : mukDistinctIdi f) :
    mukDistinctIdi (storeMuk c f i m).2 := by
  unfold storeMuk mukDistinctIdi at *
  by_cases a : f.any (·.idi == i) = true
  · rw [ite_eq_left a]
    have e : (f.map fun r => if r.idi == i then ⟨i, m, 0⟩ else r).map (·.idi) =
        f.map (·.idi) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      by_cases x : r.idi = i
      · simp [x]
      · simp [x]
    rw [e]; exact h
  · rw [ite_eq_right a]
    by_cases s : f.length < c
    · rw [ite_eq_left s]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨h, by simp, fun x hx y hy e => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact a (List.any_eq_true.2 ⟨r, hr, by simp [e]⟩)
    · rw [ite_eq_right s]; exact h

/-- The values of EF_3GPPPSDATAOFF: with multiple registrations not supported byte 2 is
ignored. -/
@[req "REQ-31102-4.2.109-002"]
def psDataOffByte2 (ignored : Bool) (byte2 : UInt8) : Option UInt8 :=
  if ignored then none else some byte2

/-- EF_FromPreferred defines whether the From header is used to determine the originating party
identity of the OIP service. The indication is taken to be bit 1 (the other bits are RFU); the
coding is that of TS 24.417. -/
@[req "REQ-31102-4.2.106-002"]
def usesFromHeader (value : UInt8) : Bool := value.toNat % 2 == 1

/-- The priority levels of an LSP PLMN list: one level per entry, in order, when the list is
priority ordered, otherwise a single level with every entry. -/
@[req "REQ-31102-4.2.118-002"]
def lspLevels {α : Type} (priorityOrdered : Bool) (list : List α) : List (List α) :=
  if priorityOrdered then list.map ([·]) else [list]

/-- Either way the same PLMNs are searched. -/
theorem lspLevels_flatten {α : Type} (b : Bool) (list : List α) :
    (lspLevels b list).flatten = list := by
  cases b
  · simp [lspLevels]
  · induction list with
    | nil => rfl
    | cons a r ih => simpa [lspLevels] using ih

/-- The periodic search timer value 0 is not specified and ignored. -/
@[req "REQ-31102-4.2.119-002"]
def lspTimer (value : Nat) : Option Nat := if value = 0 then none else some value

theorem lspTimer_zero_ignored : lspTimer 0 = none := rfl

/-- An EARFCN list object holds one EARFCN and at least one geographical area. -/
@[req "REQ-31102-4.2.112-002"]
structure EarfcnObject (Area : Type) where
  earfcn : Nat
  areas : List Area
  nonEmpty : areas ≠ []

/-- The part of a TERMINAL PROFILE beyond the facility list is compared by the generic rules of
TS 31.111 (a parameter). -/
@[req "REQ-31102-4.2.93-001"]
def facilityCheck (generic : Bytes → Bool) (facilities profile : Bytes) : Bool :=
  (profile.take facilities.length == facilities.take profile.length) &&
    (profile.length ≤ facilities.length || generic (profile.drop facilities.length))

end FiveGLean.TS31102
