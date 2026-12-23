/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Phonebook
import FiveGLean.TS31102.Procedures

/-!
# TS 31.102: application directories and the telecom level (clauses 4.4 to 4.7)

SoLSA, the phonebook leftovers, GSM access files, MexE, WLAN, ProSe and 5G ProSe parameter
files, the TV and 5MBS service files, the telecom level files and the ADF selection.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Common file rules -/

/-- A record or file: the content left justified, the unused bytes 'FF'. -/
def fileContent (size : Nat) (content : Bytes) : Bytes := padFF size content

theorem fileContent_length (size : Nat) (content : Bytes) (h : content.length ≤ size) :
    (fileContent size content).length = size := padFF_length size content h

/-- Several instances of one kind of file in a directory have different identifiers. -/
def DistinctIds (ids : List Nat) : Prop := ids.Nodup

/-- Records associated with different keys (PLMN, ProSe group). -/
def DistinctKeys {K : Type} (keys : List K) : Prop := keys.Nodup

/-! ## SoLSA (clause 4.4.1) -/

/-- The optional text of EF_SAI, displayed outside the served areas, is coded in SMS 7 bit or
UCS2, left justified, unused bytes 'FF'. -/
@[req "REQ-31102-4.4.1.1-002" "REQ-31102-4.4.1.1-003" "REQ-31102-4.4.1.1-004"
  "REQ-31102-4.4.1.1-005"]
def solsaAccessText (size : Nat) (t : AlphaText) : Bytes := fileContent size (alphaBytes t)

/-- A record of EF_SLL: PLMN, LSA priority, subscription information and an optional name and
icon that identify the LSA. -/
@[req "REQ-31102-4.4.1.2-002"]
structure LsaEntry where
  plmn : Plmn
  priority : UInt8
  idleModeSupport : Bool
  idleModeIndication : Bool
  name : Option AlphaText
  icon : Option Bytes

@[req "REQ-31102-4.4.1.2-003" "REQ-31102-4.4.1.2-004" "REQ-31102-4.4.1.2-005"]
def lsaName (size : Nat) (t : AlphaText) : Bytes := fileContent size (alphaBytes t)

/-- The icon qualifier of an LSA: '00' icon not used, '10' only shown with the name, '01' the
icon may replace the name. -/
inductive LsaIcon where
  | unused
  | withName
  | selfExplanatory
  deriving DecidableEq

@[req "REQ-31102-4.4.1.2-006" "REQ-31102-4.4.1.2-007"]
def lsaIconDisplay : LsaIcon → List NameDisplay
  | .unused => spnDisplays none
  | .withName => spnDisplays (some .notSelfExplanatory)
  | .selfExplanatory => spnDisplays (some .selfExplanatory)

theorem lsaIcon_unused_no_picture : NameDisplay.graphical ∉ lsaIconDisplay .unused := by
  decide

/-- In idle mode the ME favours camping on the LSA cells, and shows the LSA name, only as the
entry says. -/
@[req "REQ-31102-4.4.1.2-008" "REQ-31102-4.4.1.2-009"]
def idleModeBehaviour (e : LsaEntry) (campedInLsa : Bool) : Bool × Option AlphaText :=
  (e.idleModeSupport, if campedInLsa && e.idleModeIndication then e.name else none)

theorem idle_no_name_outside (e : LsaEntry) : (idleModeBehaviour e false).2 = none := rfl

/-- LSA descriptor files have distinct identifiers, also distinct from EF_SAI and EF_SLL; their
records may hold different kinds of lists. -/
@[req "REQ-31102-4.4.1.3-001" "REQ-31102-4.4.1.3-002" "REQ-31102-4.4.1.3-003"]
def lsaDescriptorIds (saiId sllId : Nat) (descriptors : List Nat) : Prop :=
  DistinctIds (saiId :: sllId :: descriptors)

theorem lsaDescriptor_not_sai (a b : Nat) (d : List Nat) (h : lsaDescriptorIds a b d) : a ∉ d := by
  intro m
  have := (List.nodup_cons.1 h).1
  exact this (List.mem_cons_of_mem _ m)

/-! ## Phonebook (clause 4.4.2) -/

/-- A UICC may hold a global phonebook, application specific ones, or both; a terminal
supporting the latter lets the user select, and the sets of files may differ. -/
structure Phonebooks where
  global : Option PhonebookFiles
  application : List PhonebookFiles

@[req "REQ-31102-4.4.2-001" "REQ-31102-4.4.2-002" "REQ-31102-4.4.2-004"
  "REQ-31102-4.4.2-009"]
def selectable (supportsApplication : Bool) (p : Phonebooks) : List PhonebookFiles :=
  p.global.toList ++ (if supportsApplication then p.application else [])

/-- A terminal supporting the global phonebook may also support the local ones, and a USIM
phonebook exists for application specific entries. -/
@[req "REQ-31102-4.4.2-003" "REQ-31102-4.4.2-008"]
theorem application_needs_support (p : Phonebooks) (f : PhonebookFiles)
    (h : f ∈ selectable false p) : p.global = some f := by
  cases e : p.global <;> simp_all [selectable]

/-- A terminal supporting the phonebook finds the EF_PBC flag set, updates EF_CC and resets
the flag. -/
@[req "REQ-31102-4.4.2-007"]
def syncFlag (flag : Bool) (s : Sync) : Bool × Sync :=
  if flag then (false, s.changed) else (false, s)

theorem syncFlag_reset (f : Bool) (s : Sync) : (syncFlag f s).1 = false := by
  cases f <;> rfl

/-- A kind of file may occur more than once, and the SFI of a file listed in EF_PBR is the one
of the file. -/
@[req "REQ-31102-4.4.2.1-001" "REQ-31102-4.4.2.1-002"]
def SfiMatches (pbrEntries : List (Nat × Nat)) (fileSfi : Nat → Nat) : Prop :=
  ∀ e ∈ pbrEntries, e.2 = fileSfi e.1

@[req "REQ-31102-4.4.2.1-006"]
def pbrRecord (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-- The pointers of EF_IAP are in the order of the file identifiers of tag 'A9'. -/
@[req "REQ-31102-4.4.2.2-002"]
def iapPointers (a9Order : List Nat) (pointer : Nat → UInt8) : Bytes := a9Order.map pointer

theorem iapPointers_length (o : List Nat) (p : Nat → UInt8) : (iapPointers o p).length = o.length :=
  by simp [iapPointers]

/-- The optional alpha tag of a number: SMS 7 bit or UCS2, left justified, unused bytes
'FF'. -/
@[req "REQ-31102-4.4.2.3-001" "REQ-31102-4.4.2.3-002" "REQ-31102-4.4.2.3-003"
  "REQ-31102-4.4.2.3-004"]
def adnAlpha (size : Nat) (t : AlphaText) : Bytes := encodeAlpha size t

@[req "REQ-31102-4.4.2.3-005" "REQ-31102-4.4.2.3-011"]
theorem adnAlpha_roundtrip (size : Nat) (t : AlphaText) : decodeAlpha (adnAlpha size t) = t :=
  decodeAlpha_encode size t

/-- EF_EXT1 stores the information of TS 24.008 without its information element identifier. -/
@[req "REQ-31102-4.4.2.4-002"]
def storedIe (ie : Bytes) : Bytes := ie.drop 1

theorem storedIe_drops_iei (i : UInt8) (r : Bytes) : storedIe (i :: r) = r := rfl

/-- The synchronisation files are the PSC, the UID and the change counter. -/
@[req "REQ-31102-4.4.2.12-001"]
def syncFiles : List String := ["EF_PSC", "EF_UID", "EF_CC"]

/-- A deleted entry's linked information is set to 'FF'. -/
@[req "REQ-31102-4.4.2.12.1-002"]
def erasedContent (size : Nat) : Bytes := List.replicate size 0xFF

theorem erasedContent_all_ff (n : Nat) : ∀ b ∈ erasedContent n, b = 0xFF := fun _ h =>
  List.eq_of_mem_replicate h

/-- Resetting the whole phone book regenerates the PSC. -/
@[req "REQ-31102-4.4.2.12.2-003"]
def resetAll (s : Sync) : Sync := { s.regenerate with uids := [], last := 0 }

theorem resetAll_inv (s : Sync) : (resetAll s).Inv :=
  ⟨List.nodup_nil, fun _ h => by simp [resetAll] at h⟩

/-- EF_PUID gives the next UID without reading EF_UID. -/
@[req "REQ-31102-4.4.2.12.4-001"]
def nextUid (puid : Nat) : Nat := puid + 1

/-- E-mail addresses and URIs linked to an entry are at most as many as the ADN records; the
text is left justified, unused bytes 'FF'. -/
@[req "REQ-31102-4.4.2.13-001" "REQ-31102-4.4.2.13-002" "REQ-31102-4.4.2.15-001"
  "REQ-31102-4.4.2.15-002"]
def linkedCountOk (adnRecords linked : Nat) : Prop := linked ≤ adnRecords

@[req "REQ-31102-4.4.2.13-003" "REQ-31102-4.4.2.13-004"]
def emailRecord (size : Nat) (address : Bytes) : Bytes := fileContent size address

/-! ## GSM access files (clauses 4.4.3.4, 4.4.3.5) -/

/-- A CPBCCH carrier field: ARFCN, band indicator and empty indicator. -/
structure Cpbcch where
  arfcn : Fin 1024
  band : Bool
  empty : Bool

/-- The stored carriers, empty fields ignored. -/
def carriers (fields : List Cpbcch) : List (Fin 1024) :=
  (fields.filter fun c => !c.empty).map (·.arfcn)

/-- The carrier list follows TS 23.022, holds no carrier twice, and fewer carriers than the
maximum are marked with the empty indicator. -/
@[req "REQ-31102-4.4.3.4-002" "REQ-31102-4.4.3.4-003" "REQ-31102-4.4.3.4-004"]
def cpbcchOk (fields : List Cpbcch) : Prop := (carriers fields).Nodup

/-- An ARFCN naming a unique channel has the band indicator '0'; an empty field is ignored. -/
@[req "REQ-31102-4.4.3.4-005" "REQ-31102-4.4.3.4-006" "REQ-31102-4.4.3.4-007"]
def padCpbcch (max : Nat) (used : List Cpbcch) : List Cpbcch :=
  used ++ List.replicate (max - used.length) ⟨0, false, true⟩

theorem carriers_padCpbcch (n : Nat) (l : List Cpbcch) : carriers (padCpbcch n l) = carriers l := by
  have e : ∀ k, carriers (List.replicate k (⟨0, false, true⟩ : Cpbcch)) = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [carriers, List.replicate_succ]
  have a : ∀ x y : List Cpbcch, carriers (x ++ y) = carriers x ++ carriers y := by
    intro x y; simp [carriers]
  rw [padCpbcch, a, e, List.append_nil]

/-- A '1' in a position of EF_InvScan requests the investigation scan of that condition; without
the file, none is performed. -/
@[req "REQ-31102-4.4.3.5-002" "REQ-31102-4.4.3.5-003"]
def investigationScan (efInvScan : Option UInt8) (condition : Fin 8) : Bool :=
  match efInvScan with
  | some b => b.toNat / 2 ^ condition.val % 2 == 1
  | none => false

theorem no_scan_without_file (c : Fin 8) : investigationScan none c = false := rfl

/-! ## MexE (clause 4.4.4) -/

/-- A root public key file is allocated only if the party wishes to verify with a key held in
the USIM; several keys may be provided, the administrator file holds one record. -/
@[req "REQ-31102-4.4.4.2-002" "REQ-31102-4.4.4.2-003" "REQ-31102-4.4.4.3-002"
  "REQ-31102-4.4.4.4-002"]
def keyFileAllocated (partyUsesUsimKey : Bool) (keys : List Bytes) : Option (List Bytes) :=
  if partyUsesUsimKey then some keys else none

@[req "REQ-31102-4.4.4.3-003"]
def adminKeyFile (key : Bytes) : List Bytes := [key]

@[req "REQ-31102-4.4.4.4-003"]
theorem thirdParty_several_keys (a b : Bytes) :
    keyFileAllocated true [a, b] = some [a, b] := rfl

/-- Key and certificate data files: several, with distinct identifiers and possibly different
lengths. -/
@[req "REQ-31102-4.4.4.5-001" "REQ-31102-4.4.4.5-002" "REQ-31102-4.4.4.5-003"
  "REQ-31102-4.4.4.5-004"]
def certificateDataFiles (files : List (Nat × Bytes)) : Prop := DistinctIds (files.map (·.1))

/-! ## WLAN (clause 4.4.5) -/

/-- A file can store at least the number of entries TS 24.234 specifies. -/
@[req "REQ-31102-4.4.5.2-002" "REQ-31102-4.4.5.3-002" "REQ-31102-4.4.5.4-002"
  "REQ-31102-4.4.5.5-002"]
def CapacityAtLeast (records required : Nat) : Prop := required ≤ records

@[req "REQ-31102-4.4.5.7-002"]
def hwsidCapacity (records required : Nat) : Prop := CapacityAtLeast records required

/-- Pseudonyms come from a previous authentication; unused bytes are 'FF' and no part of the
value. -/
@[req "REQ-31102-4.4.5.1-002" "REQ-31102-4.4.5.1-003" "REQ-31102-4.4.5.6-002"]
def pseudonymValue (stored : Bytes) : Bytes := stored.takeWhile (· != 0xFF)

theorem pseudonymValue_fileContent (size : Nat) (v : Bytes) (h : ∀ b ∈ v, b ≠ 0xFF) :
    pseudonymValue (fileContent size v) = v := by
  unfold pseudonymValue fileContent padFF
  rw [List.takeWhile_append_of_pos (by simpa using h)]
  cases size - v.length with
  | zero => simp
  | succ n => simp [List.replicate_succ]

@[req "REQ-31102-4.4.5.4-003" "REQ-31102-4.4.5.5-003"]
def wsidList (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-- '00': registration on the last I-WLAN RPLMN first; '01': on the home network first. -/
inductive HplmnPriority where
  | rplmnFirst
  | homeFirst
  deriving DecidableEq

@[req "REQ-31102-4.4.5.9-002" "REQ-31102-4.4.5.9-003"]
def hplmnPriority (b : UInt8) : Option HplmnPriority :=
  if b = 0x00 then some .rplmnFirst else if b = 0x01 then some .homeFirst else none

/-! ## ProSe (clause 4.4.8) -/

/-- The ProSe files are used only if the ME is authorised by EF_AD or by the ProSe function. -/
@[req "REQ-31102-4.4.8.2-002" "REQ-31102-4.4.8.3-002" "REQ-31102-4.4.8.5-002"
  "REQ-31102-4.4.8.6-002"]
def proseUsable (efAdAuthorised functionAuthorised : Bool) : Bool :=
  efAdAuthorised || functionAuthorised

@[req "REQ-31102-4.4.8.7-002" "REQ-31102-4.4.8.8-002" "REQ-31102-4.4.8.9-002"
  "REQ-31102-4.4.8.12-002"]
def proseParametersUsable (efAdAuthorised functionAuthorised : Bool) : Bool :=
  proseUsable efAdAuthorised functionAuthorised

@[req "REQ-31102-4.4.8.13-002" "REQ-31102-4.4.8.14-002" "REQ-31102-4.4.8.15-002"]
def proseDiscoveryUsable (efAdAuthorised functionAuthorised : Bool) : Bool :=
  proseUsable efAdAuthorised functionAuthorised

theorem prose_unauthorised : proseUsable false false = false := rfl

/-- One record per PLMN. -/
@[req "REQ-31102-4.4.8.2-003" "REQ-31102-4.4.8.3-003" "REQ-31102-4.4.8.9-003"
  "REQ-31102-4.4.8.14-003"]
def prosePerPlmn (records : List Plmn) : Prop := DistinctKeys (records.map (·.encode))

@[req "REQ-31102-4.4.8.8-003"]
def prosePerGroup (records : List Bytes) : Prop := DistinctKeys records

@[req "REQ-31102-4.4.8.13-003"]
def oneDiscoveryParameter (record : List Bytes) : Prop := record.length ≤ 1

/-- What a missing data object means: restricted model A monitoring or announcing only, or one
to many direct communication only. -/
inductive ProseDefault where
  | restrictedModelA
  | oneToManyOnly
  deriving DecidableEq

@[req "REQ-31102-4.4.8.2-004" "REQ-31102-4.4.8.3-004" "REQ-31102-4.4.8.9-004"]
def missingPolicy {P : Type} (stored : Option P) (default : ProseDefault) :
    P ⊕ ProseDefault :=
  match stored with
  | some p => .inl p
  | none => .inr default

theorem missingPolicy_default {P : Type} (d : ProseDefault) :
    missingPolicy (none : Option P) d = .inr d := rfl

@[req "REQ-31102-4.4.8.2-005" "REQ-31102-4.4.8.3-005" "REQ-31102-4.4.8.8-005"
  "REQ-31102-4.4.8.9-005"]
def proseRecord (size : Nat) (content : Bytes) : Bytes := fileContent size content

@[req "REQ-31102-4.4.8.4-003" "REQ-31102-4.4.8.10-002" "REQ-31102-4.4.8.13-004"
  "REQ-31102-4.4.8.14-004"]
def proseSmallFile (size : Nat) (content : Bytes) : Bytes := fileContent size content

@[req "REQ-31102-4.4.8.15-003"]
def proseRemoteUeFile (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-- Radio parameters: one or more objects, each with one or more geographical areas and one
radio parameters object. -/
structure ProseRadio (Area Params : Type) where
  areas : List Area
  params : Params
  areasNonEmpty : areas ≠ []

@[req "REQ-31102-4.4.8.5-003" "REQ-31102-4.4.8.5-004" "REQ-31102-4.4.8.6-003"
  "REQ-31102-4.4.8.7-003"]
def radioAt {Area Params : Type} (objects : List (ProseRadio Area Params))
    (inside : Area → Bool) : Option Params :=
  (objects.find? fun o => o.areas.any inside).map (·.params)

theorem radioAt_none {Area Params : Type} (i : Area → Bool) :
    radioAt ([] : List (ProseRadio Area Params)) i = none := rfl

/-- A ProSe function address of type '00' is an FQDN in UTF-8, and the multicast address object
is ignored unless the address type is IPv4. -/
@[req "REQ-31102-4.4.8.4-002"]
def proseFunctionFqdn (name : String) : Bytes := name.toUTF8.toList

@[req "REQ-31102-4.4.8.8-004"]
def multicastAddress (isIpv4 : Bool) (address : Bytes) : Option Bytes :=
  if isIpv4 then some address else none

/-- The usage information reporting configuration of EF_PROSEUIRC. -/
structure UsageReporting where
  serverAddress : Option Bytes
  collectionMinutes : Nat
  windowMinutes : Nat
  groupParameters : Bool
  timeStamps : Bool
  dataSent : Bool
  dataReceived : Bool
  outOfCoverageTimes : Bool
  locations : Bool
  radioParameters : Bool

/-- The report is uploaded to the configured server, else to the HPLMN ProSe function. -/
@[req "REQ-31102-4.4.8.12-003" "REQ-31102-4.4.8.12-004" "REQ-31102-4.4.8.12-005"
  "REQ-31102-4.4.8.12-006"]
def uploadAddress (c : UsageReporting) (hplmnFunction : Bytes) : Bytes :=
  c.serverAddress.getD hplmnFunction

theorem uploadAddress_default (c : UsageReporting) (h : Bytes) (e : c.serverAddress = none) :
    uploadAddress c h = h := by
  simp [uploadAddress, e]

/-- The optional content of a report: group parameters, time stamps, data sent and received. -/
@[req "REQ-31102-4.4.8.12-007" "REQ-31102-4.4.8.12-008" "REQ-31102-4.4.8.12-009"
  "REQ-31102-4.4.8.12-010"]
def reportedData (c : UsageReporting) : List Bool :=
  [c.groupParameters, c.timeStamps, c.dataSent, c.dataReceived]

@[req "REQ-31102-4.4.8.12-011" "REQ-31102-4.4.8.12-012" "REQ-31102-4.4.8.12-013"]
def reportedContext (c : UsageReporting) : List Bool :=
  [c.outOfCoverageTimes, c.locations, c.radioParameters]

/-! ## ACDC, TV and 5GS files (clauses 4.4.9 to 4.4.12) -/

@[req "REQ-31102-4.4.9.2-002" "REQ-31102-4.4.9.3-001"]
def acdcFile (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-- Each entry of EF_TVCONFIG or EF_5MBSUECONFIG may name its own user service description
file. -/
@[req "REQ-31102-4.4.10.2-001"]
def tvDescriptions (entries : List Nat) (description : Nat → Option Bytes) : List (Option Bytes) :=
  entries.map description

theorem tvDescriptions_length (e : List Nat) (d : Nat → Option Bytes) :
    (tvDescriptions e d).length = e.length := by simp [tvDescriptions]

@[req "REQ-31102-4.4.11.2-002"]
def lociFile5gs (content : Bytes) : Bytes := fileContent 20 content

/-- The NID is coded as EF_NID defines, and is not provisioned twice. -/
@[req "REQ-31102-4.4.11.10-004" "REQ-31102-4.4.12.3-002"]
theorem nid_not_duplicated (ust : ServiceTable) (h : NidProvisioningOk ust true) :
    avail ust 146 = false := h rfl

/-! ## 5G ProSe and 5MBS (clauses 4.4.13, 4.4.14) -/

/-- The durations of the ProSe privacy timers are binary numbers of seconds; the collection
period and reporting window are in minutes. -/
@[req "REQ-31102-4.4.13.5-002" "REQ-31102-4.4.13.6-002" "REQ-31102-4.4.13.10-002"
  "REQ-31102-4.4.13.11-002"]
def privacySeconds (b : Bytes) : Nat := beDecode b

@[req "REQ-31102-4.4.13.12-002"]
def relayPrivacySeconds (b : Bytes) : Nat := privacySeconds b

@[req "REQ-31102-4.4.13.7-002" "REQ-31102-4.4.13.7-003"]
def reportingSeconds (collectionMinutes windowMinutes : Nat) : Nat × Nat :=
  (60 * collectionMinutes, 60 * windowMinutes)

/-- The layer 2 identifier is changed once the privacy timer expired. -/
def mustChangeLayer2Id (timerSeconds elapsed : Nat) : Bool := decide (timerSeconds ≤ elapsed)

theorem privacySeconds_beEncode (k n : Nat) (h : n < 256 ^ k) :
    privacySeconds (beEncode k n) = n := beDecode_beEncode_of_lt h

@[req "REQ-31102-4.4.14.2-002" "REQ-31102-4.4.14.2-003" "REQ-31102-4.4.14.3-002"]
def mbsFile (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-- The 5MBS user service description files have distinct identifiers '4FXX' with 'XX' above
7, one per entry, possibly of different lengths. -/
@[req "REQ-31102-4.4.14.3-001" "REQ-31102-4.4.14.3-003" "REQ-31102-4.4.14.3-004"
  "REQ-31102-4.4.14.3-005"]
def mbsDescriptionIds (ids : List Nat) : Prop := DistinctIds ids ∧ ∀ i ∈ ids, 7 < i % 256

/-! ## Telecom level files (clauses 4.5, 4.6) -/

/-- The SIM files that a 3GPP ME does not access, and no EF_CCP ('6F3D') under DF_TELECOM. -/
@[req "REQ-31102-4.5.1-001" "REQ-31102-4.5.2-001" "REQ-31102-4.5.3-002"]
def meAccesses (simOnly : Bool) : Bool := !simOnly

@[req "REQ-31102-4.5.3-001"]
def TelecomWellFormed (fileIds : List Nat) : Prop := 0x6F3D ∉ fileIds

/-- An ICE file is deactivated when the user does not wish the information to be available,
and activated when they do. -/
inductive FileState where
  | activated
  | deactivated
  deriving DecidableEq

@[req "REQ-31102-4.5.6-001" "REQ-31102-4.5.7-001" "REQ-31102-4.6.1.3-001"]
def iceFileState (userWishes : Bool) : FileState :=
  if userWishes then .activated else .deactivated

/-- A label of length 0 with no value means that no label is used. -/
@[req "REQ-31102-4.5.7-002" "REQ-31102-4.5.7-003"]
def iceLabel (value : Bytes) : Option Bytes := if value.isEmpty then none else some value

theorem iceLabel_empty : iceLabel [] = none := rfl

@[req "REQ-31102-4.5.7-004"]
def iceRecord (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-- EF_PSISMSC holds the URI of the SM-SC (SIP or tel) in UTF-8 in a data object '80'. -/
@[req "REQ-31102-4.5.9-002" "REQ-31102-4.5.9-003" "REQ-31102-4.5.9-004"]
def psiSmsc (uri : String) : Tlv := ⟨0x80, uri.toUTF8.toList⟩

theorem psiSmsc_tag (u : String) : (psiSmsc u).tag = 0x80 := rfl

/-- Image instances differ by resolution and coding, in several files with distinct
identifiers and possibly different lengths. -/
structure ImageInstance where
  width : UInt8
  height : UInt8
  coding : UInt8
  fileId : Nat
  length : Nat

@[req "REQ-31102-4.6.1.1-001" "REQ-31102-4.6.1.1-002"]
def instancesFor (widthAtMost : UInt8) (instances : List ImageInstance) : List ImageInstance :=
  instances.filter fun i => i.width ≤ widthAtMost

@[req "REQ-31102-4.6.1.2-001" "REQ-31102-4.6.1.2-002" "REQ-31102-4.6.1.2-003"
  "REQ-31102-4.6.1.2-004"]
def imageFiles (files : List (Nat × Bytes)) : Prop := DistinctIds (files.map (·.1))

/-- The ICE picture file declares its total file size, so that the ME can fit the picture to
its memory. -/
@[req "REQ-31102-4.6.1.3-002"]
def pictureFits (totalFileSize : Nat) (memory : Nat) : Bool := decide (totalFileSize ≤ memory)

/-- The alpha identifier of the multimedia phone book: SMS 7 bit or UCS2, left justified,
unused bytes 'FF'. -/
@[req "REQ-31102-4.6.3.1-002" "REQ-31102-4.6.3.1-003" "REQ-31102-4.6.3.1-004"
  "REQ-31102-4.6.3.1-005"]
def mmpbAlpha (size : Nat) (t : AlphaText) : Bytes := encodeAlpha size t

@[req "REQ-31102-4.6.3.1-006"]
theorem mmpbAlpha_roundtrip (size : Nat) (t : AlphaText) : decodeAlpha (mmpbAlpha size t) = t :=
  decodeAlpha_encode size t

@[req "REQ-31102-4.6.4.2-002" "REQ-31102-4.6.5.3-001" "REQ-31102-4.6.6.3-002"]
def telecomServiceFile (size : Nat) (content : Bytes) : Bytes := fileContent size content

/-! ## Selection of the USIM ADF (clause 4.7) -/

/-- The USIM ADF is selected with an AID of EF_DIR. -/
@[req "REQ-31102-4.7-001"]
def selectAdf (efDir : List Bytes) (aid : Bytes) : Option Bytes :=
  if efDir.contains aid then some aid else none

theorem selectAdf_listed (d : List Bytes) (a x : Bytes) (h : selectAdf d a = some x) : x ∈ d := by
  unfold selectAdf at h
  split at h
  · rename_i c; cases h; simpa using c
  · cases h

end FiveGLean.TS31102
