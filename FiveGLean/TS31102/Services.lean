/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Files

/-!
# TS 31.102 clause 4.2: names, messaging, call information and subscription files

Service provider name, price per unit, short messages, call logs, multilevel precedence,
dialling restrictions, shared files with a GSM application, PLMN lists and other files of the
USIM application.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Files shared with a GSM application -/

/-- Where a shared value lives: when a GSM application is present and the value is to be shared,
the two applications use the same file. -/
def fileOf (app : Fin 2) (gsmPresent share : Bool) (name : String) : Fin 2 × String :=
  if gsmPresent && share then (0, name) else (app, name)

/-- ACMmax and ACM are one file when shared between GSM and USIM. -/
@[req "REQ-31102-4.2.7-002" "REQ-31102-4.2.9-002"]
def acmShared (gsmPresent share : Bool) : Prop :=
  gsmPresent = true → share = true →
    fileOf 0 gsmPresent share "EF_ACM" = fileOf 1 gsmPresent share "EF_ACM"

theorem acmShared_holds (g s : Bool) : acmShared g s := by
  intro hg hs
  simp [fileOf, hg, hs]

/-- PUCT is one file when shared between GSM and USIM. -/
@[req "REQ-31102-4.2.13-004"]
def puctShared (gsmPresent share : Bool) : Prop :=
  gsmPresent = true → share = true →
    fileOf 0 gsmPresent share "EF_PUCT" = fileOf 1 gsmPresent share "EF_PUCT"

theorem puctShared_holds (g s : Bool) : puctShared g s := by
  intro hg hs
  simp [fileOf, hg, hs]

/-! ## Service provider name (clause 4.2.12) -/

/-- What can be displayed as the service provider name. -/
inductive NameDisplay where
  | text
  | graphical
  | both
  deriving DecidableEq, Repr

/-- The icon qualifier: self-explanatory icons may be shown alone, others need the text. -/
inductive IconKind where
  | selfExplanatory
  | notSelfExplanatory
  deriving DecidableEq, Repr

/-- The displays the ME may choose among: the text, the icon from EF_SPNI, or both, an icon that
is not self-explanatory only together with the text. -/
@[req "REQ-31102-4.2.12-002" "REQ-31102-4.2.12-003"]
def spnDisplays : Option IconKind → List NameDisplay
  | none => [.text]
  | some .selfExplanatory => [.text, .graphical, .both]
  | some .notSelfExplanatory => [.text, .both]

theorem spn_not_self_explanatory_with_text :
    NameDisplay.graphical ∉ spnDisplays (some .notSelfExplanatory) := by decide

/-- The service provider name: 16 bytes after the display condition, SMS default alphabet with
bit 8 set to 0 or a UCS2 option, left justified, unused bytes 'FF'. -/
@[req "REQ-31102-4.2.12-004" "REQ-31102-4.2.12-005" "REQ-31102-4.2.12-006"
  "REQ-31102-4.2.12-007"]
def encodeSpn (displayCondition : UInt8) (name : AlphaText) : Bytes :=
  displayCondition :: encodeAlpha 16 name

/-- The UCS2 option of the name. -/
@[req "REQ-31102-4.2.12-008"]
def decodeSpn : Bytes → Option (UInt8 × AlphaText)
  | c :: r => some (c, decodeAlpha r)
  | [] => none

theorem decodeSpn_encode (c : UInt8) (n : AlphaText) : decodeSpn (encodeSpn c n) = some (c, n) := by
  simp [decodeSpn, encodeSpn, decodeAlpha_encode]

/-! ## Price per unit and currency (clause 4.2.13) -/

/-- The price per unit table: a currency and the price of one unit (in thousandths). -/
structure Puct where
  currency : List Sms7
  price : Nat

/-- The cost of the accumulated call meter in the currency chosen by the subscriber. -/
@[req "REQ-31102-4.2.13-002"]
def callCost (p : Puct) (acm : Nat) : List Sms7 × Nat := (p.currency, acm * p.price)

theorem callCost_additive (p : Puct) (a b : Nat) :
    (callCost p (a + b)).2 = (callCost p a).2 + (callCost p b).2 := by
  simp [callCost, Nat.add_mul]

/-- The currency is an alpha identifier in SMS default alphabet with bit 8 set to 0. -/
@[req "REQ-31102-4.2.13-003"]
def encodeCurrency (s : List Sms7) : Bytes := encodeAlpha 3 (.sms7 s)

/-! ## Multilevel precedence (clauses 4.2.39, 4.2.40) -/

/-- Priority levels of the eMLPP service, A and B then 0 to 4; level 0 is bit b3. -/
inductive PriorityLevel where
  | a | b | l0 | l1 | l2 | l3 | l4
  deriving DecidableEq, Repr

def PriorityLevel.bit : PriorityLevel → Nat
  | .a => 1 | .b => 2 | .l0 => 4 | .l1 => 8 | .l2 => 16 | .l3 => 32 | .l4 => 64

/-- EF_eMLPP: one bit per subscribed priority level. -/
def emlppByte (levels : List PriorityLevel) : Nat := (levels.map PriorityLevel.bit).sum

/-- Example of the specification: levels 0, 1 and 2 are coded '1C'. -/
@[req "REQ-31102-4.2.39-002"]
theorem emlpp_example : emlppByte [.l0, .l1, .l2] = 0x1C := by decide

/-- EF_AaeM: the ME answers automatically the incoming calls of the listed priority levels. -/
@[req "REQ-31102-4.2.40-002"]
def autoAnswers (aaem : List PriorityLevel) (incoming : PriorityLevel) : Bool :=
  aaem.contains incoming

/-! ## Dialling restrictions (clauses 4.2.24, 4.2.44, 4.2.48) -/

/-- The operation that a UE wants to start. -/
inductive Origination where
  | csCall
  | imsCall
  | sms
  deriving DecidableEq, Repr

/-- With FDN enabled, a destination that is not in EF_FDN is not allowed on CS services, IMS
communication or SMS by default. -/
@[req "REQ-31102-4.2.24-004"]
def fdnAllows (enabled : Bool) (efFdn : List (List (Fin 10))) (_o : Origination)
    (dest : List (Fin 10)) : Bool :=
  !enabled || efFdn.contains dest

theorem fdn_blocks_unlisted (l : List (List (Fin 10))) (o : Origination) (d : List (Fin 10))
    (h : d ∉ l) : fdnAllows true l o d = false := by
  simp [fdnAllows, h]

/-- The alpha tag of an EF_FDN entry is optional. -/
@[req "REQ-31102-4.2.24-002"]
structure FdnEntry where
  alpha : Option AlphaText
  number : List (Fin 10)

/-- EF_BDN entries may carry an alpha tag. -/
@[req "REQ-31102-4.2.44-002"]
structure BdnEntry where
  alpha : Option AlphaText
  number : List (Fin 10)

/-- BDN relies on call control: it is only offered if call control is available. -/
@[req "REQ-31102-4.2.44-003"]
def bdnUsable (callControlAvailable bdnAvailable : Bool) : Bool :=
  bdnAvailable && callControlAvailable

theorem bdn_needs_call_control (b : Bool) : bdnUsable false b = false := by
  simp [bdnUsable]

/-- EF_CMI: the meaning is not specified, the card issuer of the BDN feature defines it. -/
@[req "REQ-31102-4.2.46-002"]
structure ComparisonMethod (M : Type) where
  identifier : UInt8
  interpretation : UInt8 → M

/-- EF_ACL entries are APN/DNN data objects with tag 'DD'. -/
@[req "REQ-31102-4.2.48-003"]
def aclEntry (apn : Bytes) : Tlv := ⟨0xDD, apn⟩

theorem aclEntry_tag (apn : Bytes) : (aclEntry apn).tag = 0xDD := rfl

/-! ## Short messages (clauses 4.2.25, 4.2.26, 4.2.27, 4.2.32) -/

/-- The status byte of a stored short message, as far as the specification describes it. -/
inductive SmsStatus where
  | free
  | received
  | sentNoStatusRequest
  | statusRequestedNotReceived
  | statusReceivedNotStored
  | statusReceivedStored
  deriving DecidableEq, Repr

/-- The status of a message sent by the UE is updated when a status report arrives or a
related SMS Command succeeds. -/
@[req "REQ-31102-4.2.25-002"]
def onStatusReport (stored : Bool) : SmsStatus → SmsStatus
  | .statusRequestedNotReceived => if stored then .statusReceivedStored else .statusReceivedNotStored
  | s => s

/-- The TP-Message-Reference of a stored message: 'FF' while it is to be sent, then the value used
in the message sent to the network. -/
@[req "REQ-31102-4.2.25-003"]
def storedReference : Option UInt8 → UInt8
  | none => 0xFF
  | some sent => sent

/-- An EF_SMS record of 176 bytes: the status byte then service centre address and TPDU, the
bytes after the TPDU filled with 'FF'. -/
@[req "REQ-31102-4.2.25-004"]
def smsRecord (status : UInt8) (scAddress tpdu : Bytes) : Bytes :=
  status :: padFF 175 ((scAddress ++ tpdu).take 175)

theorem smsRecord_length (s : UInt8) (a t : Bytes) : (smsRecord s a t).length = 176 := by
  have : ((a ++ t).take 175).length ≤ 175 := by
    rw [List.length_take]; omega
  simp [smsRecord, padFF_length 175 _ this]

/-- A long address with a maximum length TPDU makes 176 bytes together with the status byte
too many: the record keeps bytes 2 to 176 unchanged and drops the last TPDU byte. -/
@[req "REQ-31102-4.2.25-005"]
theorem smsRecord_drops_last (s : UInt8) (a t : Bytes) (h : (a ++ t).length = 176) :
    smsRecord s a t = s :: (a ++ t).take 175 := by
  have : ((a ++ t).take 175).length = 175 := by rw [List.length_take, h]; rfl
  simp only [smsRecord, padFF]
  simp only [this, Nat.sub_self]
  simp

/-- EF_MSISDN may carry an alpha tag. -/
@[req "REQ-31102-4.2.26-002"]
structure MsisdnRecord where
  alpha : Option AlphaText
  number : List (Fin 10)

/-- The MSISDN shown first is the one of the first record. -/
@[req "REQ-31102-4.2.26-003"]
def displayedMsisdn (records : List MsisdnRecord) : Option MsisdnRecord := records.head?

/-- A record of EF_SMSP: each parameter is present or absent independently. -/
@[req "REQ-31102-4.2.27-004"]
structure SmsParameters where
  alpha : Option AlphaText
  destination : Option Bytes
  serviceCentre : Option Bytes
  protocolId : Option UInt8
  codingScheme : Option UInt8
  validity : Option UInt8

/-- The alpha identifier of an SMSP record. -/
@[req "REQ-31102-4.2.27-003"]
def smsParameterAlpha (p : SmsParameters) : Option AlphaText := p.alpha

/-- The first record is the default set of parameters when no other record is selected. -/
@[req "REQ-31102-4.2.27-002"]
def selectedParameters (records : List SmsParameters) (choice : Option Nat) :
    Option SmsParameters :=
  match choice with
  | some i => records[i]?
  | none => records.head?

/-- The parameter in the USIM record is used when the user does not supply a value. -/
@[req "REQ-31102-4.2.27-005"]
def parameterUsed {α : Type} (userValue stored : Option α) : Option α :=
  match userValue with
  | some v => some v
  | none => stored

theorem parameterUsed_default {α : Type} (stored : Option α) :
    parameterUsed none stored = stored := rfl

/-- Unused bytes of an SMSP record are 'FF'. -/
@[req "REQ-31102-4.2.27-006"]
def smsParameterRecord (size : Nat) (content : Bytes) : Bytes := padFF size content

/-- Unused bytes after the TPDU of an EF_SMSR record are 'FF'. -/
@[req "REQ-31102-4.2.32-002"]
def smsStatusRecord (size : Nat) (smsRecordId : UInt8) (tpdu : Bytes) : Bytes :=
  smsRecordId :: padFF size tpdu

/-! ## Call information and timers (clauses 4.2.33 to 4.2.36) -/

/-- A link to a phone book entry: location, EF_PBR record and EF_ADN record, or no link. -/
structure PhonebookLink where
  location : UInt8
  pbr : UInt8
  adn : UInt8
  deriving DecidableEq, Repr

/-- Three bytes, all 'FF' when the ME does not use the link or found no entry. -/
@[req "REQ-31102-4.2.33-006" "REQ-31102-4.2.34-007"]
def encodeLink : Option PhonebookLink → Bytes
  | some l => [l.location, l.pbr, l.adn]
  | none => [0xFF, 0xFF, 0xFF]

theorem encodeLink_none_length : (encodeLink none).length = 3 := rfl

/-- The ME may store the link so that it does not search the phone book again, and must
check that the number is still in the linked entry. -/
@[req "REQ-31102-4.2.33-005" "REQ-31102-4.2.34-006"]
def reuseLink (lookup : PhonebookLink → Option (List (Fin 10))) (link : Option PhonebookLink)
    (number : List (Fin 10)) : Option PhonebookLink :=
  match link with
  | some l => if lookup l = some number then some l else none
  | none => none

theorem reuseLink_checks {lookup : PhonebookLink → Option (List (Fin 10))}
    {link : Option PhonebookLink} {n : List (Fin 10)} {l : PhonebookLink}
    (h : reuseLink lookup link n = some l) : lookup l = some n := by
  unfold reuseLink at h
  split at h
  · split at h
    · rename_i hc
      cases h
      exact hc
    · cases h
  · cases h

/-- Alpha identifier that may come with the call. -/
@[req "REQ-31102-4.2.33-002" "REQ-31102-4.2.34-002"]
structure CallLogEntry where
  alpha : Option AlphaText
  number : List (Fin 10)
  link : Option PhonebookLink

/-- A phase of a call. -/
inductive CallPhase where
  | active
  | disconnected
  deriving DecidableEq, Repr

/-- A cyclic file: the newest record replaces the oldest; it is written only once the call is
disconnected, for EF_ICI, EF_OCI and the timers. -/
@[req "REQ-31102-4.2.33-003" "REQ-31102-4.2.34-003" "REQ-31102-4.2.36-002"]
def logCall {α : Type} (capacity : Nat) (phase : CallPhase) (entry : α) (file : List α) :
    List α :=
  match phase with
  | .active => file
  | .disconnected => (entry :: file).take capacity

theorem logCall_active {α : Type} (n : Nat) (e : α) (f : List α) :
    logCall n .active e f = f := rfl

/-- The timers EF_ICT and EF_OCT have one entry. -/
@[req "REQ-31102-4.2.35-002" "REQ-31102-4.2.36-003"]
def updateTimer (phase : CallPhase) (seconds : Nat) (file : List Nat) : List Nat :=
  logCall 1 phase (seconds + file.headD 0) file

theorem updateTimer_single (s : Nat) (f : List Nat) :
    (updateTimer .disconnected s f).length ≤ 1 := by
  simp only [updateTimer, logCall, List.length_take]; omega

/-- A hidden entry is matched and linked but not shown, and no secret code is asked at call
log time. -/
@[req "REQ-31102-4.2.33-004" "REQ-31102-4.2.34-004" "REQ-31102-4.2.34-005"]
def displayMatch (hidden codeVerified : Bool) : Bool × Bool :=
  (true, !hidden || codeVerified)

theorem displayMatch_hidden : displayMatch true false = (true, false) := rfl

/-- The time zone byte of a call record is 'FF' when the terminal does not support it. -/
@[req "REQ-31102-4.2.33-007"]
def timeZoneByte : Option UInt8 → UInt8
  | some z => z
  | none => 0xFF

/-! ## Capability configuration (clauses 4.2.38, 4.4.2.11) -/

/-- A CCP record holds the bearer capability without the information element identifier: the
first byte is the length of the contents. -/
@[req "REQ-31102-4.2.38-002" "REQ-31102-4.4.2.11-001"]
def ccpRecord (contents : Bytes) : Bytes := UInt8.ofNat contents.length :: contents

theorem ccpRecord_first_byte (c : Bytes) (h : c.length < 256) :
    (ccpRecord c).head?.map UInt8.toNat = some c.length := by
  have : (UInt8.ofNat c.length).toNat = c.length := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  simp [ccpRecord, this]

end FiveGLean.TS31102
