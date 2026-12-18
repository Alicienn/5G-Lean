/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24007.IE

/-!
# TS 24.007 clause 11.2.3: header of a standard L3 message

The first octets of a standard L3 message identify the protocol (protocol
discriminator PD, or extended protocol discriminator EPD), the transaction or
bearer or session the message belongs to (TI, EPS bearer identity, PTI, PDU
session identity), its security protection (security header type) and its
message type.

For 5GS (clause 11.2.3.1), the plain 5GMM header is `EPD, spare|SHT, message
type`, the plain 5GSM header is `EPD, PDU session identity, PTI, message
type`, and the security protected header is `EPD, spare|SHT, MAC (4 octets),
sequence number`, followed by a complete plain 5GS NAS message.
-/

namespace FiveGLean.TS24007

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Protocol discriminator (clause 11.2.3.1.1, table 11.2) -/

/-- Values of table 11.2 (bits 4 to 1 of octet 1). -/
inductive PD where
  | groupCallControl | broadcastCallControl | esm | callControl | gttp | mm | rr | emm
  | gmm | sms | sm | ss | lcs | extension | test
  deriving Repr, DecidableEq, Inhabited

namespace PD

/-- Table 11.2: the PD value of each entry. -/
@[req "REQ-24007-11.2.3.1.1-001" "REQ-24007-11.2.3.1.1-002"]
def toNibble : PD → Fin 16
  | groupCallControl => 0 | broadcastCallControl => 1 | esm => 2 | callControl => 3
  | gttp => 4 | mm => 5 | rr => 6 | emm => 7 | gmm => 8 | sms => 9 | sm => 10 | ss => 11
  | lcs => 12 | extension => 14 | test => 15

/-- Table 11.2 read backwards; `none` for `1101`, which the table does not
specify. -/
def ofNibble? (n : Fin 16) : Option PD :=
  [groupCallControl, broadcastCallControl, esm, callControl, gttp, mm, rr, emm, gmm, sms, sm,
    ss, lcs, extension, test].find? (·.toNibble == n)

theorem ofNibble?_toNibble (p : PD) : ofNibble? p.toNibble = some p := by
  cases p <;> rfl

theorem ofNibble?_13 : ofNibble? 13 = none := rfl

theorem toNibble_ofNibble? {n : Fin 16} {p : PD} (h : ofNibble? n = some p) : p.toNibble = n := by
  have := List.find?_some h
  simpa using this

/-- The protocol of a PD; `none` for "extension of the PD to one octet length",
which is resolved by the EPD. -/
def protocol? : PD → Option L3Protocol
  | groupCallControl => some .groupCallControl | broadcastCallControl => some .broadcastCallControl
  | esm => some .esm | callControl => some .callControl | gttp => some .gttp | mm => some .mm
  | rr => some .rr | emm => some .emm | gmm => some .gmm | sms => some .sms | sm => some .sm
  | ss => some .ss | lcs => some .lcs | extension => none | test => some .test

end PD

/-! ## Extended protocol discriminator (clause 11.2.3.1.1A) -/

/-- The EPD values of table 11.2.3.1.1A.1 that are not reserved. -/
inductive EPD where
  | fiveGSM
  | fiveGMM
  deriving Repr, DecidableEq, Inhabited

namespace EPD

/-- Table 11.2.3.1.1A.1: `0010 1110` for 5GSM, `0111 1110` for 5GMM. -/
@[req "REQ-24007-11.2.3.1.1A-001" "REQ-24007-11.2.3.1.1A-002"]
def toOctet : EPD → UInt8
  | fiveGSM => 0x2E
  | fiveGMM => 0x7E

/-- Table 11.2.3.1.1A.1 read backwards; every other value, reserved ones
included, is not a specified EPD (see AMB-0005). -/
def ofOctet? (b : UInt8) : Option EPD :=
  if b = 0x2E then some fiveGSM else if b = 0x7E then some fiveGMM else none

theorem ofOctet?_toOctet (e : EPD) : ofOctet? e.toOctet = some e := by
  cases e <;> rfl

theorem toOctet_ofOctet? {b : UInt8} {e : EPD} (h : ofOctet? b = some e) : e.toOctet = b := by
  unfold ofOctet? at h
  split at h
  · cases h; subst_vars; rfl
  · split at h
    · cases h; subst_vars; rfl
    · cases h

/-- NOTE of table 11.2.3.1.1A.1: bits 4 to 1 of every EPD hold the PD value
"extension of the PD to one octet length". -/
theorem lo_toOctet (e : EPD) : PD.ofNibble? (lo e.toOctet) = some .extension := by
  cases e <;> rfl

/-- The protocol identified by an EPD. -/
def protocol : EPD → L3Protocol
  | fiveGSM => .fiveGSM
  | fiveGMM => .fiveGMM

end EPD

/-! ## Receiving the first octet -/

/-- Clauses 11.2.3.1.1 and 11.2.3.1.1A, mobile station side: a standard L3
message whose PD is not in table 11.2, whose EPD is not in table
11.2.3.1.1A.1, or whose protocol the MS does not support is ignored (`none`).
Otherwise the protocol of the message is returned. -/
@[req "REQ-24007-11.2.3.1.1-002" "REQ-24007-11.2.3.1.1A-002"]
def msProtocolOf (supported : L3Protocol → Bool) (octet1 : UInt8) : Option L3Protocol :=
  match PD.ofNibble? (lo octet1) with
  | none => none
  | some .extension =>
    match EPD.ofOctet? octet1 with
    | some e => if supported e.protocol then some e.protocol else none
    | none => none
  | some pd =>
    match pd.protocol? with
    | some p => if supported p then some p else none
    | none => none

/-- What the network does with a message whose PD or EPD is not specified. -/
inductive NetworkUnknownDiscriminatorAction where
  /-- Ignore the message. -/
  | ignore
  /-- Unknown PD: initiate the channel release procedure of TS 44.018. -/
  | channelRelease
  /-- Unknown EPD: initiate the RRC connection release procedure of TS 36.331. -/
  | rrcReleaseEutra
  /-- Unknown EPD: initiate the RRC connection release procedure of TS 38.331. -/
  | rrcReleaseNr
  deriving Repr, DecidableEq

/-- Actions the network may take on an unknown PD (clause 11.2.3.1.1). -/
@[req "REQ-24007-11.2.3.1.1-001"]
def NetworkUnknownDiscriminatorAction.allowedForPD : NetworkUnknownDiscriminatorAction → Bool
  | .ignore | .channelRelease => true
  | _ => false

/-- Actions the network may take on an unknown EPD (clause 11.2.3.1.1A). -/
@[req "REQ-24007-11.2.3.1.1A-001"]
def NetworkUnknownDiscriminatorAction.allowedForEPD : NetworkUnknownDiscriminatorAction → Bool
  | .ignore | .rrcReleaseEutra | .rrcReleaseNr => true
  | _ => false

/-- Network side: the protocol of a message, or, for an unknown PD or EPD,
the action chosen by the implementation among the permitted ones. The choice
is a parameter: `onUnknownPD` and `onUnknownEPD` must satisfy
`allowedForPD`/`allowedForEPD` (see `networkProtocolOf_allowed`). -/
@[req "REQ-24007-11.2.3.1.1-001" "REQ-24007-11.2.3.1.1A-001"]
def networkProtocolOf (onUnknownPD onUnknownEPD : NetworkUnknownDiscriminatorAction)
    (octet1 : UInt8) : Except NetworkUnknownDiscriminatorAction L3Protocol :=
  match PD.ofNibble? (lo octet1) with
  | none => .error onUnknownPD
  | some .extension =>
    match EPD.ofOctet? octet1 with
    | some e => .ok e.protocol
    | none => .error onUnknownEPD
  | some pd =>
    match pd.protocol? with
    | some p => .ok p
    | none => .error onUnknownPD

theorem networkProtocolOf_allowed {a b : NetworkUnknownDiscriminatorAction} {o : UInt8}
    {act : NetworkUnknownDiscriminatorAction}
    (ha : a.allowedForPD = true) (hb : b.allowedForEPD = true)
    (h : networkProtocolOf a b o = .error act) : act.allowedForPD ∨ act.allowedForEPD := by
  unfold networkProtocolOf at h
  split at h
  · cases h; exact Or.inl ha
  · split at h
    · cases h
    · cases h; exact Or.inr hb
  · split at h
    · cases h
    · cases h; exact Or.inl ha

/-! ## Bits 5 to 8 of octet 1 (clauses 11.2.3.1.2 to 11.2.3.1.6) -/

/-- The possible uses of bits 5 to 8 of octet 1, fixed for a given PD and SAP
by the protocol (clause 11.2.3.1.2). -/
@[req "REQ-24007-11.2.3.1.2-001" "REQ-24007-11.2.3.1.3-001" "REQ-24007-11.2.3.1.4-001"
  "REQ-24007-11.2.3.1.5-001" "REQ-24007-11.2.3.1.6-001"]
inductive HighNibbleUse where
  /-- Skip indicator: a spare field unless the protocol says otherwise. -/
  | skipIndicator
  /-- Part of the EPD (clause 11.2.3.1.1A). -/
  | epdPart
  /-- Transaction identifier (clause 11.2.3.1.3). -/
  | transactionIdentifier
  /-- Sub-protocol discriminator (clause 11.2.3.1.4). -/
  | subProtocolDiscriminator
  /-- EPS bearer identity (clause 11.2.3.1.5). -/
  | epsBearerIdentity
  /-- Security header type, EPS protocols only (clause 11.2.3.1.6). -/
  | securityHeaderType
  deriving Repr, DecidableEq

/-- Table 11.4: sub-protocol discriminator values (bits 8 to 5 of octet 1). -/
inductive SPD where
  /-- `0000`: value used by the skip indicator. -/
  | skipIndicator
  /-- `0001`: CTS sub-protocol. -/
  | cts
  /-- `0010` to `1111`: reserved. -/
  | reserved (v : Fin 16)
  deriving Repr, DecidableEq

/-- Table 11.4 decoding. -/
@[req "REQ-24007-11.2.3.1.4-001"]
def SPD.ofNibble (n : Fin 16) : SPD :=
  if n = 0 then .skipIndicator else if n = 1 then .cts else .reserved n

/-- Table 11.5: EPS bearer identity in bits 8 to 5 of octet 1; `0000` means no
EPS bearer identity assigned. -/
@[req "REQ-24007-11.2.3.1.5-001"]
def epsBearerIdentity? (octet1 : UInt8) : Option (Fin 16) :=
  if hi octet1 = 0 then none else some (hi octet1)

/-- Clause 11.2.3.1.6: for EPS protocols the security header type is in bits 5
to 8 of octet 1; for 5GS protocols it is in bits 1 to 4 of octet 2. -/
@[req "REQ-24007-11.2.3.1.6-001" "REQ-24007-11.2.3.1.6-002"]
def securityHeaderTypeField (fiveGS : Bool) (octet1 octet2 : UInt8) : Fin 16 :=
  if fiveGS then lo octet2 else hi octet1

/-! ## Transaction identifier (clause 11.2.3.1.3, figure 11.9, table 11.3) -/

/-- A transaction identifier: the TI flag (bit 8 of octet 1) and the TI value
(0 to 6 in bits 7 to 5 of octet 1, or 7 to 127 in bits 7 to 1 of an extension
octet). -/
structure TI where
  /-- TI flag: `false` (0) when the message is sent from the side that
  originated the TI, `true` (1) when it is sent to that side. -/
  flag : Bool
  /-- TI value. -/
  value : Nat
  deriving Repr, DecidableEq

namespace TI

/-- Values allowed by table 11.3: 0 to 6 without the extension; 7 to 127 with
it, and the extension only when the protocol allows it (TIE values 0 to 6 are
reserved, so a value below 7 never uses the extension). -/
@[req "REQ-24007-11.2.3.1.3-002" "REQ-24007-11.2.3.1.3-003"]
def WellFormed (extensionAllowed : Bool) (t : TI) : Prop :=
  t.value ≤ 6 ∨ (extensionAllowed = true ∧ 7 ≤ t.value ∧ t.value ≤ 127)

instance (e : Bool) (t : TI) : Decidable (t.WellFormed e) := by
  unfold WellFormed; infer_instance

/-- Bits 8 to 5 of octet 1: TI flag in bit 8, TIO in bits 7 to 5. -/
def highNibble (flag : Bool) (tio : Nat) : Fin 16 :=
  ⟨(if flag then 8 else 0) + tio % 8, by split <;> omega⟩

/-- Bits 7 to 1 of the extension octet (TIE). -/
def tie (v : Nat) : Fin 128 := ⟨v % 128, Nat.mod_lt _ (by decide)⟩

@[simp] theorem tie_val (v : Nat) : (tie v).val = v % 128 := rfl

/-- Encodes the TI together with the PD in bits 4 to 1 of octet 1. The
extension octet (EXT bit 8 = `1`, TIE in bits 7 to 1) is used exactly when the
value is 7 or more (clause 11.2.3.1.3). -/
@[req "REQ-24007-11.2.3.1.3-003"]
def encode (pd : Fin 16) (t : TI) : Bytes :=
  if t.value ≤ 6 then [ofNibbles (highNibble t.flag t.value) pd]
  else [ofNibbles (highNibble t.flag 7) pd, IE.extOctet true (tie t.value)]

/-- Decodes the TI (and returns the PD of bits 4 to 1). With the extension the
TI value of octet 1 is ignored and taken from TIE. TIE values 0 to 6 are
reserved. An EXT bit set to `0` (a further extension, reserved for future
evolution) is not decoded (see AMB-0002). -/
@[req "REQ-24007-11.2.3.1.3-002" "REQ-24007-11.2.3.1.3-006"]
def decode (extensionAllowed : Bool) : Decoder (Fin 16 × TI) := fun bs =>
  match bs with
  | [] => .error (.truncated 1 0)
  | o1 :: r =>
    let flag := field o1 8 1 == 1
    let tio := field o1 5 3
    if tio < 7 then .ok ((lo o1, ⟨flag, tio⟩), r)
    else if !extensionAllowed then .error (.invalid "TI value 111 without TI extension")
    else match r with
      | [] => .error (.truncated 1 0)
      | o2 :: r' =>
        if field o2 8 1 != 1 then .error (.invalid "TI extension: EXT bit 0 not supported")
        else
          let tie := field o2 1 7
          if tie < 7 then .error (.invalid "reserved TIE value")
          else .ok ((lo o1, ⟨flag, tie⟩), r')

theorem decode_encode (ext : Bool) (pd : Fin 16) (t : TI) (h : t.WellFormed ext) (rest : Bytes) :
    decode ext (encode pd t ++ rest) = .ok ((pd, t), rest) := by
  obtain ⟨flag, v⟩ := t
  have f8 : ∀ (fl : Bool) (x : Nat) (_ : x < 8),
      field (ofNibbles (highNibble fl x) pd) 8 1 = if fl then 1 else 0 := by
    intro fl x hx
    simp only [field, toNat_ofNibbles, highNibble]
    cases fl <;> simp <;> omega
  have f5 : ∀ (fl : Bool) (x : Nat) (_ : x < 8),
      field (ofNibbles (highNibble fl x) pd) 5 3 = x := by
    intro fl x hx
    simp only [field, toNat_ofNibbles, highNibble]
    cases fl <;> simp <;> omega
  simp only [WellFormed] at h
  unfold encode
  by_cases hv : v ≤ 6
  · simp only [hv, ite_true, List.cons_append, List.nil_append, decode]
    rw [f8 flag v (by omega), f5 flag v (by omega)]
    simp only [show v < 7 by omega, ite_true]
    cases flag <;> simp
  · obtain ⟨hext, h7, h127⟩ := h.resolve_left hv
    subst hext
    simp only [hv, ite_false, List.cons_append, List.nil_append, decode]
    rw [f8 flag 7 (by omega), f5 flag 7 (by omega)]
    have e8 : field (IE.extOctet true (tie v)) 8 1 = 1 := by
      simp only [field, IE.extOctet_toNat, tie_val]; (try simp) <;> omega
    have e1 : field (IE.extOctet true (tie v)) 1 7 = v := by
      simp only [field, IE.extOctet_toNat, tie_val]; (try simp) <;> omega
    rw [e8, e1]
    simp only [Nat.lt_irrefl, ite_false, Bool.not_true, bne_self_eq_false, show ¬ v < 7 by omega]
    cases flag <;> simp

/-- The TI flag a sender puts in a message: `0` when it originated the
transaction, `1` otherwise (table 11.3). -/
@[req "REQ-24007-11.2.3.1.3-005"]
def flagFor (senderOriginated : Bool) : Bool := !senderOriginated

/-- A transaction as seen by one side: who originated it and its TI value. -/
structure TransactionKey where
  /-- `true` when this side originated the transaction. -/
  localOrigin : Bool
  /-- TI value. -/
  value : Nat
  deriving Repr, DecidableEq

/-- The transaction a received TI refers to: flag `0` means the peer (the
sender) originated it, flag `1` means this side did. -/
@[req "REQ-24007-11.2.3.1.3-004" "REQ-24007-11.2.3.1.3-005"]
def receivedKey (t : TI) : TransactionKey := ⟨t.flag, t.value⟩

/-- The receiver identifies the transaction the sender meant. -/
theorem receivedKey_flagFor (senderOriginated : Bool) (v : Nat) :
    (receivedKey ⟨flagFor senderOriginated, v⟩).localOrigin = !senderOriginated := rfl

/-- Two transactions with the same TI value, initiated by different sides, are
told apart by the TI flag (clause 11.2.3.1.3). -/
@[req "REQ-24007-11.2.3.1.3-004" "REQ-24007-11.2.3.1.3-005"]
theorem flag_disambiguates (v : Nat) :
    receivedKey ⟨flagFor true, v⟩ ≠ receivedKey ⟨flagFor false, v⟩ := by
  simp [receivedKey, flagFor]

end TI

/-! ## Procedure transaction identity and PDU session identity -/

/-- Table 11.6: procedure transaction identity. -/
inductive PTI where
  /-- `0000 0000`: no procedure transaction identity assigned. -/
  | unassigned
  /-- `0000 0001` to `1111 1110`: a PTI value. -/
  | value (v : Nat)
  /-- `1111 1111`: reserved. -/
  | reserved
  deriving Repr, DecidableEq

/-- Table 11.6 decoding (a 5GSM message carries the PTI in octet 3, clause
11.2.3.1). -/
@[req "REQ-24007-11.2.3.1.6-003" "REQ-24007-5.1-001" "REQ-24007-5.1-002"]
def PTI.ofOctet (b : UInt8) : PTI :=
  if b.toNat = 0 then .unassigned else if b.toNat = 255 then .reserved else .value b.toNat

/-- Table 11.2.3.1b.1: PDU session identity. -/
inductive PSI where
  /-- `0000 0000`: no PDU session identity assigned. -/
  | unassigned
  /-- 1 to 15: a PDU session identity value. -/
  | value (v : Nat)
  /-- All other values are reserved. -/
  | reserved (v : Nat)
  deriving Repr, DecidableEq

/-- Table 11.2.3.1b.1 decoding (octet 2 of a 5GSM message). -/
@[req "REQ-24007-11.2.3.1.6-004"]
def PSI.ofOctet (b : UInt8) : PSI :=
  if b.toNat = 0 then .unassigned else if b.toNat ≤ 15 then .value b.toNat else .reserved b.toNat

/-! ## Message type octet (clause 11.2.3.2.2) -/

/-- A message shorter than 16 bits, received where a standard L3 message is
expected, is ignored. -/
@[req "REQ-24007-11.2.3.2.2-001"]
def tooShortToProcess (msg : Bytes) : Bool := msg.length < 2

/-- Default value of bit 8 of the message type (clause 11.2.3.2.2): `1` for
ESM and 5GSM, `0` otherwise. -/
def defaultBit8 : L3Protocol → Bool
  | .esm | .fiveGSM => true
  | _ => false

/-- Default value of bit 7 of the message type: `1` for SM, EMM, ESM, 5GMM and
5GSM, `0` for the other protocols, none for RR. -/
def defaultBit7? : L3Protocol → Option Bool
  | .rr => none
  | .sm | .emm | .esm | .fiveGMM | .fiveGSM => some true
  | _ => some false

/-- Diagnoses produced from the message type. -/
inductive MessageTypeDiagnosis where
  /-- The message type is acceptable. -/
  | ok
  /-- "message not defined for the PD". -/
  | notDefinedForPD
  /-- The message type corresponds to a function the receiver does not
  implement. -/
  | notImplemented
  deriving Repr, DecidableEq

/-- Checks bits 7 and 8 of the message type octet (clause 11.2.3.2.2).
`usesLowerLayerTransport` is `true` when the receiving entity uses the
transmission functionality of the RR and/or access stratum layer, in which case
these bits may carry a send sequence number and are not checked here (see
AMB-0001 for 5GS). An RR entity checks bit 8 only. -/
@[req "REQ-24007-11.2.3.2.2-002" "REQ-24007-11.2.3.2.2-003"]
def checkDefaultBits (p : L3Protocol) (usesLowerLayerTransport : Bool) (mt : UInt8) : Bool :=
  if p == .rr then bit mt 8 == defaultBit8 p
  else if usesLowerLayerTransport then true
  else bit mt 8 == defaultBit8 p && (match defaultBit7? p with
    | some b => bit mt 7 == b
    | none => true)

/-- Analysis of the message type: the protocol lists, for the message's
direction and SAP, the allowed message types and those implemented by the
receiver. Analysis of the message stops at the first non-`ok` diagnosis, so
the receiver is not forced to analyse the message further; the reaction is
left to the protocol specification (clause 11.2.3.2.2). -/
@[req "REQ-24007-11.2.3.2.2-002" "REQ-24007-11.2.3.2.2-003" "REQ-24007-11.2.3.2.2-004"
  "REQ-24007-11.2.3.2.2-005" "REQ-24007-11.2.3.2.2-006"]
def diagnoseMessageType (p : L3Protocol) (usesLowerLayerTransport : Bool)
    (allowed implemented : UInt8 → Bool) (mt : UInt8) : MessageTypeDiagnosis :=
  if !checkDefaultBits p usesLowerLayerTransport mt then .notDefinedForPD
  else if !allowed mt then .notDefinedForPD
  else if !implemented mt then .notImplemented
  else .ok

/-- Clause 11.2.3.2.1, when the radio connection started with a Release 98
or older network: bit 8 of the message type octet must be `0`; bit 7 must have
its default value (`0`, or `1` for SM, no default for RR) unless the entity uses
the transmission functionality of the RR layer (send sequence number). Any
other message type not in the protocol's list is "not defined for the PD",
and analysis stops at the first non-`ok` diagnosis. -/
@[req "REQ-24007-11.2.3.2.1-002" "REQ-24007-11.2.3.2.1-003" "REQ-24007-11.2.3.2.1-004"
  "REQ-24007-11.2.3.2.1-005" "REQ-24007-11.2.3.2.1-006"]
def diagnoseMessageTypeRel98 (p : L3Protocol) (usesRrTransport : Bool)
    (allowed implemented : UInt8 → Bool) (mt : UInt8) : MessageTypeDiagnosis :=
  let bit7ok := usesRrTransport || p == .rr || (bit mt 7 == (p == .sm))
  if bit mt 8 || !bit7ok then .notDefinedForPD
  else if !allowed mt then .notDefinedForPD
  else if !implemented mt then .notImplemented
  else .ok

/-- Clause 11.2.3.2.1: a message shorter than 16 bits is ignored (as in
clause 11.2.3.2.2). -/
@[req "REQ-24007-11.2.3.2.1-001"]
theorem tooShort_rel98 (msg : Bytes) : tooShortToProcess msg = decide (msg.length < 2) := by
  simp [tooShortToProcess]

/-! ## 5GS header (clause 11.2.3.1) -/

/-- The header of a 5GS NAS message. -/
@[req "REQ-24007-11.2.3.1.6-002" "REQ-24007-11.2.3.1.6-003" "REQ-24007-11.2.3.1.6-004"
  "REQ-24007-5.1-002"]
inductive Header5GS where
  /-- Plain 5GMM: EPD, spare half octet and security header type, message type
  (three octets). -/
  | plain5GMM (sht : Fin 16) (messageType : UInt8)
  /-- Plain 5GSM: EPD, PDU session identity, PTI, message type (four octets). -/
  | plain5GSM (psi pti messageType : UInt8)
  /-- Security protected: EPD, spare half octet and security header type,
  message authentication code (four octets), sequence number (seven octets in
  all). A complete plain 5GS NAS message follows. -/
  | secured (sht : Fin 16) (mac : Bytes) (sqn : UInt8)
  deriving Repr, DecidableEq

namespace Header5GS

/-- Encoding; spare half octets are sent as `0000`. -/
def encode : Header5GS → Bytes
  | plain5GMM sht mt => [EPD.fiveGMM.toOctet, ofNibbles 0 sht, mt]
  | plain5GSM psi pti mt => [EPD.fiveGSM.toOctet, psi, pti, mt]
  | secured sht mac sqn => [EPD.fiveGMM.toOctet, ofNibbles 0 sht] ++ mac ++ [sqn]

/-- Well-formed headers for a given split of security header type values:
`isSecured sht` tells whether the header is a security protected one (the
values are defined by TS 24.501). The MAC has four octets. -/
def WellFormed (isSecured : Fin 16 → Bool) : Header5GS → Prop
  | plain5GMM sht _ => isSecured sht = false
  | plain5GSM _ _ _ => True
  | secured sht mac _ => isSecured sht = true ∧ mac.length = 4

/-- Decoding. Only 5GMM-shaped headers carry a security header type (octet 2
of a 5GSM message is the PDU session identity), so a 5GSM EPD always starts a
plain 5GSM header (see AMB-0003). The spare half octet is not checked. -/
def decode (isSecured : Fin 16 → Bool) : Decoder Header5GS := fun bs =>
  match bs with
  | e :: o2 :: r =>
    match EPD.ofOctet? e with
    | some .fiveGMM =>
      if isSecured (lo o2) then
        match r with
        | m₁ :: m₂ :: m₃ :: m₄ :: sqn :: r' => .ok (secured (lo o2) [m₁, m₂, m₃, m₄] sqn, r')
        | _ => .error (.truncated 5 r.length)
      else
        match r with
        | mt :: r' => .ok (plain5GMM (lo o2) mt, r')
        | [] => .error (.truncated 1 0)
    | some .fiveGSM =>
      match r with
      | pti :: mt :: r' => .ok (plain5GSM o2 pti mt, r')
      | _ => .error (.truncated 2 r.length)
    | none => .error (.invalid "EPD")
  | _ => .error (.truncated 2 bs.length)

theorem decode_encode (isSecured : Fin 16 → Bool) (h : Header5GS) (hw : h.WellFormed isSecured)
    (rest : Bytes) : decode isSecured (h.encode ++ rest) = .ok (h, rest) := by
  cases h with
  | plain5GMM sht mt =>
    simp only [WellFormed] at hw
    simp [encode, decode, EPD.toOctet, EPD.ofOctet?, hw]
  | plain5GSM psi pti mt => simp [encode, decode, EPD.toOctet, EPD.ofOctet?]
  | secured sht mac sqn =>
    obtain ⟨hs, hm⟩ := hw
    match mac, hm with
    | [m₁, m₂, m₃, m₄], _ => simp [encode, decode, EPD.toOctet, EPD.ofOctet?, hs]

/-- The message type octet is the third octet of a plain 5GS NAS message
(clause 11.2.3.2). -/
theorem messageType_third_octet_5GMM (sht : Fin 16) (mt : UInt8) (rest : Bytes) :
    ((plain5GMM sht mt).encode ++ rest)[2]? = some mt := rfl

/-- The 5GSM PTI precedes the message type (clause 11.2.3.1). -/
theorem pti_precedes_messageType (psi pti mt : UInt8) (rest : Bytes) :
    ((plain5GSM psi pti mt).encode ++ rest)[2]? = some pti ∧
    ((plain5GSM psi pti mt).encode ++ rest)[3]? = some mt := ⟨rfl, rfl⟩

end Header5GS
end FiveGLean.TS24007
