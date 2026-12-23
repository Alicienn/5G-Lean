/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Features

/-!
# TS 29.272 clause 7.3: bit mask AVPs

Every flags AVP is an `Unsigned32` bit mask with bit 0 the least significant. A mask is built
from the set of bits that are set, undefined bits are cleared by the sender and discarded by the
receiver (`discardUndefined`).
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec FiveGLean.TS29212

/-- The value of bit `n` of a mask: bit 0 is the least significant bit. -/
@[req "REQ-29272-7.3.1-003" "REQ-29272-7.3.1-004"]
def bitValue (n : Nat) : Nat := 1 <<< n

theorem bitValue_zero : bitValue 0 = 0x0001 := rfl

/-- A flags AVP value: one bit per element of `bits`. -/
def maskOf (bits : List Nat) : Nat := featureList bits

theorem testBit_maskOf_aux (bits : List Nat) (acc i : Nat) :
    (bits.foldl (fun a b => a ||| (1 <<< b)) acc).testBit i =
      (acc.testBit i || decide (i ∈ bits)) := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : b = i
    · subst h; simp
    · have h' : ¬ i = b := fun e => h e.symm
      simp [h, h']

/-- A bit is set exactly when it was listed. -/
theorem testBit_maskOf (bits : List Nat) (i : Nat) :
    (maskOf bits).testBit i = decide (i ∈ bits) := by
  unfold maskOf featureList
  rw [testBit_maskOf_aux]; simp

/-- The receiver keeps only the `defined` low bits. -/
@[req "REQ-29272-7.3.7-016" "REQ-29272-7.3.153-005" "REQ-29272-7.3.154-003"]
def discardUndefined (defined v : Nat) : Nat := v % 2 ^ defined

theorem testBit_discardUndefined (defined v i : Nat) :
    (discardUndefined defined v).testBit i = (decide (i < defined) && v.testBit i) := by
  unfold discardUndefined; exact Nat.testBit_mod_two_pow v defined i

theorem discardUndefined_idem (n v : Nat) :
    discardUndefined n (discardUndefined n v) = discardUndefined n v := by
  unfold discardUndefined; exact Nat.mod_mod _ _

/-! ## ULR-Flags, ULA-Flags, CLR-Flags, PUA-Flags, PUR-Flags -/

/-- Bits of ULR-Flags (table 7.3.7/1). -/
inductive UlrFlag where
  | singleRegistration | s6aIndicator | skipSubscriberData | gprsSubscriptionDataIndicator
  | nodeType | initialAttach | psLcsNotSupported | smsOnly | dualRegistration5G
  | interPlmnHandover | intraPlmnHandover | noPdnContextSyncUp | disasterRoaming
  deriving DecidableEq, Repr

/-- Bit number of a ULR flag. -/
@[req "REQ-29272-7.3.7-001" "REQ-29272-7.3.7-002"]
def UlrFlag.bit : UlrFlag → Nat
  | .singleRegistration => 0 | .s6aIndicator => 1 | .skipSubscriberData => 2
  | .gprsSubscriptionDataIndicator => 3 | .nodeType => 4 | .initialAttach => 5
  | .psLcsNotSupported => 6 | .smsOnly => 7 | .dualRegistration5G => 8
  | .interPlmnHandover => 9 | .intraPlmnHandover => 10 | .noPdnContextSyncUp => 11
  | .disasterRoaming => 12

theorem UlrFlag.bit_injective (a b : UlrFlag) (h : a.bit = b.bit) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The ULR flags of a request as received: only the defined bits count. -/
def ulrFlagSet (v : Nat) (f : UlrFlag) : Bool := (discardUndefined 13 v).testBit f.bit

/-- Encoding a set of ULR flags and reading it back gives the set. -/
theorem ulrFlagSet_encode (fs : List UlrFlag) (f : UlrFlag) :
    ulrFlagSet (maskOf (fs.map UlrFlag.bit)) f = decide (f ∈ fs) := by
  unfold ulrFlagSet
  rw [testBit_discardUndefined, testBit_maskOf]
  have hb : f.bit < 13 := by cases f <;> decide
  have : (f.bit ∈ fs.map UlrFlag.bit) ↔ f ∈ fs := by
    constructor
    · intro h
      obtain ⟨g, hg, e⟩ := List.mem_map.mp h
      exact UlrFlag.bit_injective _ _ e ▸ hg
    · intro h; exact List.mem_map.mpr ⟨f, h, rfl⟩
  simp [hb, this]

/-- Bits of ULA-Flags (table 7.3.8/1). -/
inductive UlaFlag where | separationIndication | mmeRegisteredForSms
  deriving DecidableEq, Repr

/-- Bit number of a ULA flag. -/
@[req "REQ-29272-7.3.8-001" "REQ-29272-7.3.8-002"]
def UlaFlag.bit : UlaFlag → Nat
  | .separationIndication => 0 | .mmeRegisteredForSms => 1

/-- A Rel-8 HSS sets the Separation Indication; an IWF for a pre Rel-8 HSS/HLR clears it. -/
@[req "REQ-29272-7.3.8-003" "REQ-29272-7.3.8-004"]
def separationIndication (preRel8ViaIwf : Bool) : Bool := !preRel8ViaIwf

/-- Bits of CLR-Flags (table 7.3.152/1). -/
inductive ClrFlag where | s6aIndicator | reattachRequired
  deriving DecidableEq, Repr

/-- Bit number of a CLR flag. -/
@[req "REQ-29272-7.3.152-001" "REQ-29272-7.3.152-002"]
def ClrFlag.bit : ClrFlag → Nat
  | .s6aIndicator => 0 | .reattachRequired => 1

/-- The Reattach-Required bit asks the node to trigger an immediate re-attach. -/
@[req "REQ-29272-7.3.152-003"]
def reattachRequested (clrFlags : Nat) : Bool := clrFlags.testBit ClrFlag.reattachRequired.bit

/-- Bits of PUA-Flags: which temporary identity is frozen. -/
inductive PuaFlag where | freezeMTmsi | freezePTmsi
  deriving DecidableEq, Repr

/-- Bit number of a PUA flag. -/
@[req "REQ-29272-7.3.48-001" "REQ-29272-5.2.1.3.1-011"]
def PuaFlag.bit : PuaFlag → Nat
  | .freezeMTmsi => 0 | .freezePTmsi => 1

/-- The meaning of the freeze bits: the named temporary identity is not reused at once. -/
@[req "REQ-29272-7.3.48-002" "REQ-29272-7.3.48-003"]
def frozenByNode (f : PuaFlag) : String :=
  match f with
  | .freezeMTmsi => "MME: M-TMSI not immediately re-used"
  | .freezePTmsi => "SGSN: P-TMSI not immediately re-used"

/-- Bits of PUR-Flags: the part of a combined node that purged the UE. -/
inductive PurFlag where | purgedInMme | purgedInSgsn
  deriving DecidableEq, Repr

/-- Bit number of a PUR flag. -/
@[req "REQ-29272-7.3.149-001" "REQ-29272-5.2.1.3.1-004"]
def PurFlag.bit : PurFlag → Nat
  | .purgedInMme => 0 | .purgedInSgsn => 1

/-- The kind of node sending a request. -/
inductive NodeKind where | mme | sgsn | combined
  deriving DecidableEq, Repr

/-- A standalone SGSN never sets "UE Purged in MME"; a standalone MME never sets
"UE Purged in SGSN"; a combined node sets "UE Purged in SGSN" for a purge in its SGSN part. -/
@[req "REQ-29272-7.3.149-002" "REQ-29272-7.3.149-003" "REQ-29272-7.3.149-004"]
def purFlagAllowed (n : NodeKind) : PurFlag → Bool
  | .purgedInMme => n != .sgsn
  | .purgedInSgsn => n != .mme

theorem purFlag_standalone : purFlagAllowed .sgsn .purgedInMme = false ∧
    purFlagAllowed .mme .purgedInSgsn = false := by decide

/-! ## DSR-Flags, DSA-Flags, IDA-Flags -/

/-- Bits of DSR-Flags (table 7.3.25/1). -/
inductive DsrFlag where
  | regionalSubscription | completeApnProfile | chargingCharacteristics | pdnContexts | stnSr
  | completePdpList | pdpContexts | roamingRestricted | traceData | csgDeleted | apnOiReplacement
  | gmlcList | lcs | sms | periodicRauTau | vsrvcc | aMsisdn | prose | resetIds
  | dlBuffering | imsiGroupId | monitoringEvents | upIntegrity | msisdn | ueUsageType | v2x
  | externalIdentifier | aerialUe | pagingTimeWindow | activeTime | edrx | serviceGapTime
  deriving DecidableEq, Repr

/-- Bit number of a DSR flag. -/
@[req "REQ-29272-7.3.25-001" "REQ-29272-7.3.25-002" "REQ-29272-7.3.25-003" "REQ-29272-7.3.25-005"]
def DsrFlag.bit : DsrFlag → Nat
  | .regionalSubscription => 0 | .completeApnProfile => 1 | .chargingCharacteristics => 2
  | .pdnContexts => 3 | .stnSr => 4 | .completePdpList => 5 | .pdpContexts => 6
  | .roamingRestricted => 7 | .traceData => 8 | .csgDeleted => 9 | .apnOiReplacement => 10
  | .gmlcList => 11 | .lcs => 12 | .sms => 13 | .periodicRauTau => 14 | .vsrvcc => 15
  | .aMsisdn => 16 | .prose => 17 | .resetIds => 18 | .dlBuffering => 19 | .imsiGroupId => 20
  | .monitoringEvents => 21 | .upIntegrity => 22 | .msisdn => 23 | .ueUsageType => 24
  | .v2x => 25 | .externalIdentifier => 26 | .aerialUe => 27 | .pagingTimeWindow => 28
  | .activeTime => 29 | .edrx => 30 | .serviceGapTime => 31

theorem DsrFlag.bit_lt (f : DsrFlag) : f.bit < 32 := by cases f <;> decide

theorem DsrFlag.bit_injective (a b : DsrFlag) (h : a.bit = b.bit) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The subscription items whose removal each DSR flag asks for. -/
@[req "REQ-29272-7.3.25-004" "REQ-29272-7.3.25-006" "REQ-29272-7.3.25-007" "REQ-29272-7.3.25-008"]
def dsrEffect1 : DsrFlag → String
  | .pdnContexts => "delete the PDN subscription contexts listed in Context-Identifier"
  | .completePdpList => "delete all PDP contexts"
  | .pdpContexts => "delete the PDP contexts listed in Context-Identifier"
  | .roamingRestricted => "delete the roaming restriction"
  | _ => ""

/-- Effects of the trace, CSG and APN-OI bits; the CSG data removed depends on the interface. -/
@[req "REQ-29272-7.3.25-009" "REQ-29272-7.3.25-010" "REQ-29272-7.3.25-011" "REQ-29272-7.3.25-012"]
def dsrEffect2 (csgOverS7 : Bool) : DsrFlag → String
  | .traceData => "delete Trace Data"
  | .csgDeleted => if csgOverS7 then "delete CSG-Subscription-Data from CSS"
      else "delete CSG-Subscription-Data from HSS"
  | .apnOiReplacement => "delete the UE level APN-OI-Replacement"
  | _ => ""

/-- Effects of the LCS, SMS and periodic timer bits. -/
@[req "REQ-29272-7.3.25-013" "REQ-29272-7.3.25-014" "REQ-29272-7.3.25-015" "REQ-29272-7.3.25-016"]
def dsrEffect3 : DsrFlag → String
  | .gmlcList => "delete the LCS GMLC List"
  | .lcs => "delete the LCS service of the SS-Code"
  | .sms => "delete the SMS service of the SS-Code or TS-Code"
  | .periodicRauTau => "delete the subscribed periodic RAU/TAU timer"
  | _ => ""

/-- Effects of the VSRVCC, A-MSISDN, ProSe and Reset-ID bits. -/
@[req "REQ-29272-7.3.25-017" "REQ-29272-7.3.25-018" "REQ-29272-7.3.25-019" "REQ-29272-7.3.25-020"]
def dsrEffect4 : DsrFlag → String
  | .vsrvcc => "delete Subscribed VSRVCC"
  | .aMsisdn => "delete the additional MSISDN"
  | .prose => "delete ProSe subscription data"
  | .resetIds => "delete the set of Reset-IDs"
  | _ => ""

/-- Effects of the buffering, IMSI group, UP integrity and MSISDN bits; the MME ignores the
integrity bit, which only concerns GERAN. -/
@[req "REQ-29272-7.3.25-021" "REQ-29272-7.3.25-022" "REQ-29272-7.3.25-023" "REQ-29272-7.3.25-025"]
def dsrEffect5 (n : NodeKind) : DsrFlag → String
  | .dlBuffering => "delete DL-Buffering-Suggested-Packet-Count"
  | .imsiGroupId => "delete all IMSI-Group-Ids"
  | .upIntegrity => if n == .mme then "" else "user plane integrity no longer required on GERAN"
  | .msisdn => "delete the MSISDN"
  | _ => ""

/-- The MME ignores the user plane integrity withdrawal. -/
@[req "REQ-29272-7.3.25-024"]
def dsrIgnoredByMme (f : DsrFlag) : Bool := f == .upIntegrity

/-- Effects of the usage type, V2X, external identifier and aerial bits. -/
@[req "REQ-29272-7.3.25-026" "REQ-29272-7.3.25-027" "REQ-29272-7.3.25-028" "REQ-29272-7.3.25-029"]
def dsrEffect6 : DsrFlag → String
  | .ueUsageType => "delete the UE Usage Type"
  | .v2x => "delete V2X subscription data"
  | .externalIdentifier => "delete the External-Identifier"
  | .aerialUe => "delete the Aerial UE subscription"
  | _ => ""

/-- Effects of the paging time window, active time, eDRX and service gap bits. -/
@[req "REQ-29272-7.3.25-030" "REQ-29272-7.3.25-031" "REQ-29272-7.3.25-032" "REQ-29272-7.3.25-035"]
def dsrEffect7 : DsrFlag → String
  | .pagingTimeWindow => "delete the Paging Time Window subscription"
  | .activeTime => "delete the Active Time used for PSM"
  | .edrx => "delete the eDRX-Cycle-Length"
  | .serviceGapTime => "delete the Service Gap Time"
  | _ => ""

/-- The eDRX cycle lengths removed: the listed RAT types, or all of them when no
eDRX-Related-RAT is present. -/
@[req "REQ-29272-7.3.25-033" "REQ-29272-7.3.25-034"]
def edrxRemoved (stored related : List Nat) : List Nat :=
  if related.isEmpty then stored else stored.filter (· ∈ related)

theorem edrxRemoved_nil (stored : List Nat) : edrxRemoved stored [] = stored := rfl

/-- DSA-Flags bit 0: the whole SGSN area is restricted by the regional subscription. -/
@[req "REQ-29272-7.3.26-001" "REQ-29272-7.3.26-002"]
def dsaAreaRestrictedBit : Nat := 0

/-- IDA-Flags bit 0, with the same meaning as in DSA-Flags. -/
@[req "REQ-29272-7.3.47-001" "REQ-29272-7.3.47-002"]
def idaAreaRestrictedBit : Nat := dsaAreaRestrictedBit

/-! ## IDR-Flags and NOR-Flags -/

/-- Bits of IDR-Flags (table 7.3.103/1). -/
inductive IdrFlag where
  | ueReachability | tAdsData | epsUserState | epsLocation | currentLocation | localTimeZone
  | removeSmsRegistration | ratTypeRequested | pcscfRestoration
  deriving DecidableEq, Repr

/-- Bit number of an IDR flag. -/
@[req "REQ-29272-7.3.103-001" "REQ-29272-7.3.103-002"]
def IdrFlag.bit : IdrFlag → Nat
  | .ueReachability => 0 | .tAdsData => 1 | .epsUserState => 2 | .epsLocation => 3
  | .currentLocation => 4 | .localTimeZone => 5 | .removeSmsRegistration => 6
  | .ratTypeRequested => 7 | .pcscfRestoration => 8

theorem IdrFlag.bit_lt (f : IdrFlag) : f.bit < 9 := by cases f <;> decide

/-- What each request bit of IDR-Flags asks the serving node for (bits 0 to 3). -/
@[req "REQ-29272-7.3.103-003" "REQ-29272-7.3.103-004" "REQ-29272-7.3.103-005"
  "REQ-29272-7.3.103-006"]
def IdrFlag.request1 : IdrFlag → String
  | .ueReachability => "notify UE reachability"
  | .tAdsData => "IMS voice support, RAT type and last radio contact"
  | .epsUserState => "current user state"
  | .epsLocation => "location information"
  | _ => ""

/-- What bits 4 to 7 ask for. -/
@[req "REQ-29272-7.3.103-007" "REQ-29272-7.3.103-008" "REQ-29272-7.3.103-009"
  "REQ-29272-7.3.103-010"]
def IdrFlag.request2 : IdrFlag → String
  | .currentLocation => "page an idle UE for the most current location"
  | .localTimeZone => "local time zone of the UE location"
  | .removeSmsRegistration => "consider itself unregistered for SMS"
  | .ratTypeRequested => "RAT type of the EPS location"
  | _ => ""

/-- Bit 8 asks for the HSS-based P-CSCF restoration procedure. -/
@[req "REQ-29272-7.3.103-011"]
def IdrFlag.request3 : IdrFlag → String
  | .pcscfRestoration => "execute HSS-based P-CSCF restoration"
  | _ => ""

/-- Bits of NOR-Flags (table 7.3.49/1). -/
inductive NorFlag where
  | singleRegistration | sgsnAreaRestricted | readyForSmSgsn | ueReachableMme | reserved
  | ueReachableSgsn | readyForSmMme | homogeneousImsVoice | s6aIndicator | removeMmeSms
  deriving DecidableEq, Repr

/-- Bit number of a NOR flag. -/
@[req "REQ-29272-7.3.49-001" "REQ-29272-7.3.49-004" "REQ-29272-7.3.49-005" "REQ-29272-7.3.49-006"]
def NorFlag.bit : NorFlag → Nat
  | .singleRegistration => 0 | .sgsnAreaRestricted => 1 | .readyForSmSgsn => 2
  | .ueReachableMme => 3 | .reserved => 4 | .ueReachableSgsn => 5 | .readyForSmMme => 6
  | .homogeneousImsVoice => 7 | .s6aIndicator => 8 | .removeMmeSms => 9

/-- Which node may send each NOR flag: an SGSN never sets the single registration bit, and the
reserved bit carries no meaning. -/
@[req "REQ-29272-7.3.49-002" "REQ-29272-7.3.49-003" "REQ-29272-7.3.49-006"]
def norFlagSendable (n : NodeKind) : NorFlag → Bool
  | .singleRegistration => n != .sgsn
  | .sgsnAreaRestricted => n != .mme
  | .readyForSmSgsn | .ueReachableSgsn => n != .mme
  | .ueReachableMme | .readyForSmMme | .removeMmeSms => n != .sgsn
  | .reserved => false
  | .homogeneousImsVoice | .s6aIndicator => true

/-- The meaning of bits 7 to 9. -/
@[req "REQ-29272-7.3.49-008" "REQ-29272-7.3.49-009" "REQ-29272-7.3.49-010" "REQ-29272-7.3.49-011"]
def NorFlag.meaning : NorFlag → String
  | .readyForSmMme => "UE present or has memory available, via MME"
  | .homogeneousImsVoice => "homogeneous support of IMS voice over PS updated"
  | .s6aIndicator => "sent on S6a: MME or MME part of a combined node"
  | .removeMmeSms => "MME asks to remove its SMS registration"
  | _ => ""

/-- The meaning of bits 1 to 3 and 5. -/
@[req "REQ-29272-7.3.49-007"]
def NorFlag.fromSgsn : NorFlag → Bool
  | .sgsnAreaRestricted | .readyForSmSgsn | .ueReachableSgsn => true
  | _ => false

/-! ## Barring, restrictions and permissions -/

/-- Bits of Operator-Determined-Barring (TS 29.272 table 7.3.30/1). -/
inductive OdbBit where
  | allPacketServices | roamerHplmnAp | roamerVplmnAp | outgoing | outgoingInternational
  | outgoingInternationalNotHome | outgoingInterzonal | outgoingInterzonalNotHome
  | interzonalAndInternationalNotHome
  deriving DecidableEq, Repr

/-- Bit number of an ODB category. -/
@[req "REQ-29272-7.3.30-001"]
def OdbBit.bit : OdbBit → Nat
  | .allPacketServices => 0 | .roamerHplmnAp => 1 | .roamerVplmnAp => 2 | .outgoing => 3
  | .outgoingInternational => 4 | .outgoingInternationalNotHome => 5 | .outgoingInterzonal => 6
  | .outgoingInterzonalNotHome => 7 | .interzonalAndInternationalNotHome => 8

/-- HPLMN-ODB: four HPLMN specific barring types in bits 0 to 3, which may apply to mobile
originated short messages. -/
@[req "REQ-29272-7.3.22-001" "REQ-29272-7.3.22-002"]
def hplmnOdbBarred (mask type : Nat) : Bool := type < 4 && mask.testBit type

/-- Bits of Access-Restriction-Data (table 7.3.31/1). -/
inductive Restriction where
  | utran | geran | gan | iHspa | wbEutran | hoToNon3gpp | nbIot | enhancedCoverage
  | nrSecondary | unlicensedSecondary | nr5gs | lteM | wbEutranExceptLteM
  | wbLeo | wbMeo | wbGeo | wbOtherSat | nbLeo | nbMeo | nbGeo | nbOtherSat
  | mLeo | mMeo | mGeo | mOtherSat | nrLeo | nrMeo | nrGeo | nrOtherSat | redCap | eRedCap
  deriving DecidableEq, Repr

/-- Bit number of a restriction. -/
@[req "REQ-29272-7.3.31-001"]
def Restriction.bit : Restriction → Nat
  | .utran => 0 | .geran => 1 | .gan => 2 | .iHspa => 3 | .wbEutran => 4 | .hoToNon3gpp => 5
  | .nbIot => 6 | .enhancedCoverage => 7 | .nrSecondary => 8 | .unlicensedSecondary => 9
  | .nr5gs => 10 | .lteM => 11 | .wbEutranExceptLteM => 12 | .wbLeo => 13 | .wbMeo => 14
  | .wbGeo => 15 | .wbOtherSat => 16 | .nbLeo => 17 | .nbMeo => 18 | .nbGeo => 19
  | .nbOtherSat => 20 | .mLeo => 21 | .mMeo => 22 | .mGeo => 23 | .mOtherSat => 24
  | .nrLeo => 25 | .nrMeo => 26 | .nrGeo => 27 | .nrOtherSat => 28 | .redCap => 29
  | .eRedCap => 30

theorem Restriction.bit_lt (r : Restriction) : r.bit < 32 := by cases r <;> decide

/-- Whether a mask restricts `r`. -/
def restricts (mask : Nat) (r : Restriction) : Bool := mask.testBit r.bit

/-- WLAN offload of a PDN connection: the UE level restriction "HO-To-Non-3GPP-Access Not
Allowed" wins over the APN level WLAN-offloadability. -/
@[req "REQ-29272-7.3.31-002"]
def wlanOffloadAllowed (mask : Nat) (apnOffloadable : Bool) : Bool :=
  !restricts mask .hoToNon3gpp && apnOffloadable

theorem no_offload_when_restricted (mask : Nat) (a : Bool) (h : restricts mask .hoToNon3gpp = true) :
    wlanOffloadAllowed mask a = false := by simp [wlanOffloadAllowed, h]

/-- WLAN-offloadability-EUTRAN and -UTRAN: bit 0 allows offload from that access with the
radio interworking feature. -/
@[req "REQ-29272-7.3.182-001" "REQ-29272-7.3.182-002"]
def offloadFromEutran (mask : Nat) : Bool := mask.testBit 0

/-- The UTRAN counterpart. -/
@[req "REQ-29272-7.3.183-001" "REQ-29272-7.3.183-002"]
def offloadFromUtran (mask : Nat) : Bool := mask.testBit 0

/-- Core-Network-Restrictions (table 7.3.230-1): bit 0 is reserved and discarded by the MME,
bit 1 disallows 5GC. -/
@[req "REQ-29272-7.3.230-001" "REQ-29272-7.3.230-002" "REQ-29272-7.3.230-003"]
def fiveGcAllowed (mask : Nat) : Bool := !(discardUndefined 2 mask).testBit 1

theorem fiveGcAllowed_bit0 (mask : Nat) : fiveGcAllowed (mask ^^^ 1) = fiveGcAllowed mask := by
  have h1 : Nat.testBit 1 1 = false := by decide
  simp [fiveGcAllowed, testBit_discardUndefined, Nat.testBit_xor, h1]

/-- PLMN-RAT-Usage-Control uses a bit mask of potential restrictions of the serving PLMN. -/
@[req "REQ-29272-7.3.253-001"]
def ratUsageRestricted (mask bit : Nat) : Bool := mask.testBit bit

/-- MPS-Priority (table 7.3.131/1): CS, EPS and messaging priority. -/
inductive MpsBit where | cs | eps | messaging
  deriving DecidableEq, Repr

/-- Bit number of an MPS priority kind. -/
@[req "REQ-29272-7.3.131-001" "REQ-29272-7.3.131-002"]
def MpsBit.bit : MpsBit → Nat | .cs => 0 | .eps => 1 | .messaging => 2

/-- Preferred-Data-Mode: bit 0 user plane preferred, bit 1 control plane preferred. -/
@[req "REQ-29272-7.3.209-001" "REQ-29272-7.3.209-002" "REQ-29272-7.3.209-003"]
def preferredPlane (mask : Nat) : Bool × Bool := (mask.testBit 0, mask.testBit 1)

/-- V2X-Permission: bit 0 vehicle UE, bit 1 pedestrian UE. -/
@[req "REQ-29272-7.3.213-001" "REQ-29272-7.3.213-002"]
def v2xPermission (mask : Nat) : Bool × Bool := (mask.testBit 0, mask.testBit 1)

/-- List-Of-Measurements and Reporting-Trigger are bit masks (values of TS 32.422). -/
@[req "REQ-29272-7.3.139-001" "REQ-29272-7.3.140-001"]
def measurementSelected (mask bit : Nat) : Bool := mask.testBit bit

/-- Bits of Subscription-Data-Flags (table 7.3.165/1). -/
inductive SubDataFlag where
  | psAndSmsOnly | smsInSgsnAllowed | upIntegrity | pdnConnectionRestricted
  | dlNasAckDisabled | timeReferenceDistribution | storeForwardAllowed
  deriving DecidableEq, Repr

/-- Bit number of a subscription data flag. -/
@[req "REQ-29272-7.3.165-001" "REQ-29272-7.3.165-002"]
def SubDataFlag.bit : SubDataFlag → Nat
  | .psAndSmsOnly => 0 | .smsInSgsnAllowed => 1 | .upIntegrity => 2 | .pdnConnectionRestricted => 3
  | .dlNasAckDisabled => 4 | .timeReferenceDistribution => 5 | .storeForwardAllowed => 6

/-- How a node applies the integrity and connection restriction bits: only an SGSN may activate
user plane integrity on GERAN, the MME ignores it; the SGSN ignores the PDN connection
restriction. -/
@[req "REQ-29272-7.3.165-003" "REQ-29272-7.3.165-004" "REQ-29272-7.3.165-006"
  "REQ-29272-7.3.165-007"]
def subDataFlagApplies (n : NodeKind) : SubDataFlag → Bool
  | .upIntegrity => n != .mme
  | .pdnConnectionRestricted => n != .sgsn
  | .dlNasAckDisabled => n != .sgsn
  | _ => true

/-- With "PDN-Connection-Restricted", an MME whose UE supports attach without PDN connection
establishes no non-emergency PDN connection. -/
@[req "REQ-29272-7.3.165-005"]
def nonEmergencyPdnAllowed (flags : Nat) (mmeAndUeSupportNoPdnAttach : Bool) : Bool :=
  !(flags.testBit SubDataFlag.pdnConnectionRestricted.bit && mmeAndUeSupportNoPdnAttach)

/-! ## UVR-Flags, UVA-Flags and AIR-Flags -/

/-- UVR-Flags bit 0: the CSS may skip the subscription data. -/
@[req "REQ-29272-7.3.153-001" "REQ-29272-7.3.153-002"]
def uvrSkipBit : Nat := 0

/-- UVA-Flags bit 0: "Temporary Empty VPLMN CSG Subscription Data". -/
@[req "REQ-29272-7.3.154-001" "REQ-29272-7.3.154-002"]
def uvaTemporaryEmptyBit : Nat := 0

/-- The CSS skips the data only when the skip bit is set and nothing changed since the last
successful update. -/
@[req "REQ-29272-7.3.153-003" "REQ-29272-7.3.153-004"]
def cssSkipsData (uvrFlags : Nat) (changedSinceLastUpdate : Bool) : Bool :=
  uvrFlags.testBit uvrSkipBit && !changedSinceLastUpdate

theorem css_sends_changed_data (f : Nat) : cssSkipsData f true = false := by simp [cssSkipsData]

/-- Bits of AIR-Flags: send UE usage type, disaster roaming in EPS. -/
inductive AirFlag where | sendUeUsageType | disasterRoaming
  deriving DecidableEq, Repr

/-- Bit number of an AIR flag. -/
@[req "REQ-29272-7.3.201-001"]
def AirFlag.bit : AirFlag → Nat | .sendUeUsageType => 0 | .disasterRoaming => 1

end FiveGLean.TS29272
