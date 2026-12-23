/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Aaa
import FiveGLean.TS29273.SwxProfile

/-!
# TS 29.273 clause 8.1.2: SWx messages, profile update and restoration

The information elements of the SWx commands, the HSS initiated profile update and the recovery
after an HSS restart.
-/

namespace FiveGLean.TS29273.Swx

open FiveGLean.Spec FiveGLean.TS29273

/-! ## Multimedia-Auth request (table 8.1.2.1.1/1) -/

/-- What the AAA Server knows when it builds a MAR. -/
structure MarContext where
  imsi : String
  visitedFromSwd : Option String
  /-- The VPLMN or access network has changed since the last authentication. -/
  networkChanged : Bool
  hssName : Option String
  anid : Option String
  method : Method
  rat : Option Nat
  anTrustDecision : Option Bool
  /-- Terminal information received from the access network. -/
  terminal : Option (String × Option String)
  currentServerUnavailable : Bool
  items : Nat
  auts : Option (List UInt8 × List UInt8)
  deriving Repr

/-- The information elements of a MAR. -/
structure Mar where
  userName : String
  visitedNetwork : Option String
  items : Nat
  destinationHost : Option String
  anid : Option String
  ratType : Nat
  anTrusted : Option Bool
  terminal : Option (String × Option String)
  aaaFailure : Bool
  method : Method
  /-- Authorization information: RAND followed by AUTS after a synchronisation failure. -/
  authorization : Option (List UInt8)
  deriving Repr

/-- VIRTUAL (1), the access type when none is received. -/
def ratVirtual : Nat := 1

def buildMar (c : MarContext) : Mar :=
  { userName := c.imsi
    visitedNetwork := c.visitedFromSwd
    items := c.items
    destinationHost := c.hssName
    anid := if c.method = .eapAkaPrime then c.anid else none
    ratType := c.rat.getD ratVirtual
    anTrusted := c.anTrustDecision
    terminal := c.terminal
    aaaFailure := c.currentServerUnavailable
    method := c.method
    authorization := c.auts.map (fun p => p.1 ++ p.2) }

/-- The MAR carries the IMSI, the visited network received over SWd and the number of vectors
wanted. -/
@[req "REQ-29273-8.1.2.1.1-002" "REQ-29273-8.1.2.1.1-003"
  "REQ-29273-8.1.2.1.1-004" "REQ-29273-8.1.2.1.1-005"]
theorem mar_identity (c : MarContext) : (buildMar c).userName = c.imsi ∧
    (buildMar c).visitedNetwork = c.visitedFromSwd ∧ (buildMar c).items = c.items :=
  ⟨rfl, rfl, rfl⟩

/-- Procedure trigger: the server invokes authentication when the VPLMN or access network has
changed, or when it has no vectors. -/
def needsMar (c : MarContext) (haveVectors : Bool) : Bool := c.networkChanged || !haveVectors

@[req "REQ-29273-8.1.2.1.1-001" "REQ-29273-8.1.2.1.1-006"]
theorem needsMar_changed (c : MarContext) (h : c.networkChanged = true) (v : Bool) :
    needsMar c v = true ∧ (buildMar c).authorization = c.auts.map (fun p => p.1 ++ p.2) := by
  simp [needsMar, h, buildMar]

/-- The HSS name is in Destination-Host when known, taken from the Origin-Host of an earlier
command. -/
@[req "REQ-29273-8.1.2.1.1-007" "REQ-29273-8.1.2.1.1-008"]
theorem mar_hss (c : MarContext) : (buildMar c).destinationHost = c.hssName := rfl

/-- The access network identity is present for EAP-AKA', and the access type defaults to
VIRTUAL. -/
@[req "REQ-29273-8.1.2.1.1-009" "REQ-29273-8.1.2.1.1-010"
  "REQ-29273-8.1.2.1.1-011" "REQ-29273-8.1.2.1.1-012"]
theorem mar_access (c : MarContext) (h : c.method = .eapAkaPrime) (a : String)
    (ha : c.anid = some a) : (buildMar c).anid = some a ∧ (buildMar c).ratType = c.rat.getD 1 := by
  simp [buildMar, h, ha, ratVirtual]

@[req "REQ-29273-8.1.2.1.1-013" "REQ-29273-8.1.2.1.1-014"
  "REQ-29273-8.1.2.1.1-015" "REQ-29273-8.1.2.1.1-016"]
theorem mar_terminal (c : MarContext) : (buildMar c).anTrusted = c.anTrustDecision ∧
    (buildMar c).terminal = c.terminal := ⟨rfl, rfl⟩

/-- The AAA-Failure-Indication says that the registered server is unavailable, and the method is
one of the two AKA methods. -/
@[req "REQ-29273-8.1.2.1.1-017" "REQ-29273-8.1.2.1.1-019"
  "REQ-29273-8.1.2.1.1-020" "REQ-29273-8.1.2.1.1-021"]
theorem mar_method (c : MarContext) : (buildMar c).aaaFailure = c.currentServerUnavailable ∧
    ((buildMar c).method = .eapAka ∨ (buildMar c).method = .eapAkaPrime) := by
  refine ⟨rfl, ?_⟩
  cases h : (buildMar c).method <;> simp

/-- Supported features list the features of the origin host. -/
def supportedFeatureAvp (mask : Nat) : Option (Nat × Nat) :=
  if mask = 0 then none else some (featureListId, mask)

@[req "REQ-29273-8.1.2.1.1-018" "REQ-29273-8.1.2.1.1-022"]
theorem supportedFeature_listId (mask : Nat) (h : mask ≠ 0) :
    supportedFeatureAvp mask = some (1, mask) := by
  simp [supportedFeatureAvp, h, featureListId]

/-- After a synchronisation failure the authorization information is RAND followed by AUTS, both
binary. -/
@[req "REQ-29273-8.1.2.1.1-023" "REQ-29273-8.1.2.1.1-024"]
theorem mar_authorization (c : MarContext) (rand auts : List UInt8)
    (h : c.auts = some (rand, auts)) : (buildMar c).authorization = some (rand ++ auts) := by
  simp [buildMar, h]

/-! ## Multimedia-Auth answer (tables 8.1.2.1.1/2 and /3) -/

/-- An authentication vector. -/
structure AuthVector where
  rand : List UInt8
  autn : List UInt8
  xres : List UInt8
  ck : List UInt8
  ik : List UInt8
  deriving DecidableEq, Repr

/-- A SIP-Auth-Data-Item. -/
structure AuthItem where
  number : Option Nat
  method : Method
  authentication : List UInt8
  authorization : List UInt8
  confidentiality : List UInt8
  integrity : List UInt8
  deriving DecidableEq, Repr

/-- Items are numbered when there are several. -/
def authItems (m : Method) (vs : List AuthVector) : List AuthItem :=
  (vs.zipIdx 1).map fun p =>
    { number := if 1 < vs.length then some p.2 else none
      method := m
      authentication := p.1.rand ++ p.1.autn
      authorization := p.1.xres
      confidentiality := p.1.ck
      integrity := p.1.ik }

structure Maa where
  userName : String
  items : Option Nat
  data : List AuthItem
  aaaServerName : Option String
  result : Result
  deriving Repr

def buildMaa (imsi : String) (m : Method) (vs : List AuthVector) (result : Result)
    (registered : Option String) : Maa :=
  { userName := imsi
    items := if result = .success then some vs.length else none
    data := if result = .success && vs.length ≠ 0 then authItems m vs else []
    aaaServerName := if result = .identityAlreadyRegistered then registered else none
    result := result }

theorem authItems_length (m : Method) (vs : List AuthVector) : (authItems m vs).length = vs.length := by
  simp [authItems]

/-- The answer carries the IMSI, the number of vectors on success, and no authentication data
when that number is zero. -/
@[req "REQ-29273-8.1.2.1.1-025" "REQ-29273-8.1.2.1.1-026"
  "REQ-29273-8.1.2.1.1-027" "REQ-29273-8.1.2.1.1-028"]
theorem maa_contents (imsi : String) (m : Method) (vs : List AuthVector) (r : Option String) :
    (buildMaa imsi m vs .success r).userName = imsi ∧
      (buildMaa imsi m vs .success r).items = some (buildMaa imsi m vs .success r).data.length ∧
      (buildMaa imsi m [] .success r).data = [] := by
  refine ⟨rfl, ?_, by simp [buildMaa]⟩
  cases vs with
  | nil => simp [buildMaa]
  | cons v t => simp [buildMaa, authItems_length]

/-- The name of the other server is returned when the user is already registered elsewhere. -/
@[req "REQ-29273-8.1.2.1.1-029" "REQ-29273-8.1.2.1.1-030"
  "REQ-29273-8.1.2.1.1-031" "REQ-29273-8.1.2.1.1-032"]
theorem maa_server_name (imsi : String) (m : Method) (vs : List AuthVector) (s : String) :
    (buildMaa imsi m vs .identityAlreadyRegistered (some s)).aaaServerName = some s ∧
      (buildMaa imsi m vs .success (some s)).aaaServerName = none ∧
      Result.success.avps.resultCode = some 2001 := ⟨rfl, rfl, rfl⟩

/-- SWx errors use Experimental-Result, grouped with the 3GPP Vendor-Id. -/
@[req "REQ-29273-8.1.2.1.1-033" "REQ-29273-8.1.2.1.1-034" "REQ-29273-8.1.2.1.1-035"]
theorem maa_errors : Result.userUnknown.avps.experimental = some (10415, 5001) ∧
    Result.identityAlreadyRegistered.avps.resultCode = none ∧
    supportedFeatureAvp 1 = some (1, 1) := ⟨rfl, rfl, rfl⟩

/-- Items are processed in the order of their SIP-Item-Number, the low ones first. -/
def processingOrder (l : List AuthItem) : List AuthItem :=
  l.mergeSort (fun a b => a.number.getD 0 ≤ b.number.getD 0)

@[req "REQ-29273-8.1.2.1.1-036" "REQ-29273-8.1.2.1.1-037"]
theorem processingOrder_sorted (l : List AuthItem) :
    (processingOrder l).Pairwise (fun a b => a.number.getD 0 ≤ b.number.getD 0) := by
  have h := List.pairwise_mergeSort (le := fun (a b : AuthItem) =>
    decide (a.number.getD 0 ≤ b.number.getD 0))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa [processingOrder] using h

/-- The authentication information is RAND then AUTN, the authorization information the
XRES. -/
@[req "REQ-29273-8.1.2.1.1-038" "REQ-29273-8.1.2.1.1-039" "REQ-29273-8.1.2.1.1-040"]
theorem item_contents (m : Method) (v : AuthVector) :
    authItems m [v] = [⟨none, m, v.rand ++ v.autn, v.xres, v.ck, v.ik⟩] := rfl

/-- The keys are CK or CK' and IK or IK', binary encoded. -/
@[req "REQ-29273-8.1.2.1.1-041" "REQ-29273-8.1.2.1.1-042"
  "REQ-29273-8.1.2.1.1-043" "REQ-29273-8.1.2.1.1-044"]
theorem item_keys (m : Method) (v : AuthVector) :
    (authItems m [v]).map (·.confidentiality) = [v.ck] ∧
      (authItems m [v]).map (·.integrity) = [v.ik] := ⟨rfl, rfl⟩

/-! ## Server assignment messages (tables 8.1.2.2.2.1) -/

/-- What the AAA Server knows when it builds a SAR. -/
structure SarContext where
  imsi : String
  sat : Sat
  hssName : Option String
  /-- The PDN GW chosen, with the PLMN when its identity is not an FQDN. -/
  pgw : Option (String × Bool × String)
  apnContext : Option Nat
  apnId : Option String
  emergencyPdn : Bool
  emergencySelected : Bool
  terminal : Option (String × Option String)
  terminalChanged : Bool
  trustedOrUntrustedWlan : Bool
  deriving Repr

structure Sar where
  userName : String
  sat : Sat
  destinationHost : Option String
  pgwIdentity : Option String
  pgwPlmn : Option String
  contextIdentifier : Option Nat
  apnId : Option String
  terminal : Option (String × Option String)
  emergencyIndication : Bool
  deriving Repr

def buildSar (c : SarContext) : Sar :=
  { userName := c.imsi
    sat := c.sat
    destinationHost := c.hssName
    pgwIdentity := if c.sat = .pgwUpdate then c.pgw.map (·.1) else none
    pgwPlmn := if c.sat = .pgwUpdate then
        c.pgw.bind (fun p => if p.2.1 then none else some p.2.2) else none
    contextIdentifier := if c.sat = .pgwUpdate && !c.emergencyPdn then c.apnContext else none
    apnId := if c.sat = .pgwUpdate && !c.emergencyPdn then c.apnId else none
    terminal := if c.sat = .registration || c.terminalChanged then c.terminal else none
    emergencyIndication := c.sat = .pgwUpdate && c.emergencySelected }

/-- The SAR carries the IMSI and the type of procedure; an unknown type is an error. -/
@[req "REQ-29273-8.1.2.2.2.1-001" "REQ-29273-8.1.2.2.2.1-002"]
theorem sar_contents (c : SarContext) : (buildSar c).userName = c.imsi ∧
    (buildSar c).sat = c.sat ∧ satStores .restoration = true := ⟨rfl, rfl, rfl⟩

/-- Destination-Host is the HSS learnt from the authentication response. -/
@[req "REQ-29273-8.1.2.2.2.1-004" "REQ-29273-8.1.2.2.2.1-005" "REQ-29273-8.1.2.2.2.1-006"]
theorem sar_hss (c : SarContext) : (buildSar c).destinationHost = c.hssName := rfl

/-- The PDN GW identity is included for PGW_UPDATE, its PLMN ID when the identity is not an
FQDN. -/
@[req "REQ-29273-8.1.2.2.2.1-007" "REQ-29273-8.1.2.2.2.1-008" "REQ-29273-8.1.2.2.2.1-009"]
theorem sar_pgw (c : SarContext) (h : c.sat = .pgwUpdate) (id plmn : String) (fqdn : Bool)
    (hp : c.pgw = some (id, fqdn, plmn)) : (buildSar c).pgwIdentity = some id ∧
      (buildSar c).pgwPlmn = (if fqdn then none else some plmn) := by
  simp [buildSar, h, hp]

/-- For a non emergency PDN connection the context and APN are sent, for an emergency one the
context is left out. -/
@[req "REQ-29273-8.1.2.2.2.1-010" "REQ-29273-8.1.2.2.2.1-011"
  "REQ-29273-8.1.2.2.2.1-012" "REQ-29273-8.1.2.2.2.1-013"]
theorem sar_apn (c : SarContext) (h : c.sat = .pgwUpdate) :
    (c.emergencyPdn = false → (buildSar c).contextIdentifier = c.apnContext ∧
      (buildSar c).apnId = c.apnId) ∧
    (c.emergencyPdn = true → (buildSar c).contextIdentifier = none) := by
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp [buildSar, h, e]

/-- The terminal information is sent on registration, and whenever it changed. -/
@[req "REQ-29273-8.1.2.2.2.1-015" "REQ-29273-8.1.2.2.2.1-016"]
theorem sar_terminal (c : SarContext) (h : c.sat = .registration ∨ c.terminalChanged = true) :
    (buildSar c).terminal = c.terminal := by
  rcases h with h | h <;> simp [buildSar, h]

/-- The Terminal-Information grouped AVP: the IMEI, and the software version if available. -/
def terminalAvp (imei : String) (version : Option String) : String × Option String :=
  (imei, version)

@[req "REQ-29273-8.1.2.2.2.1-017" "REQ-29273-8.1.2.2.2.1-018"]
theorem terminalAvp_imei (i : String) (v : Option String) : (terminalAvp i v).1 = i ∧
    (terminalAvp i v).2 = v := ⟨rfl, rfl⟩

/-- A new emergency PDN GW is notified with the Emergency-Indication bit, only in a
PGW_UPDATE. -/
@[req "REQ-29273-8.1.2.2.2.1-019" "REQ-29273-8.1.2.2.2.1-020" "REQ-29273-8.1.2.2.2.1-021"]
theorem sar_emergency (c : SarContext) :
    (buildSar c).emergencyIndication = true ↔ c.sat = .pgwUpdate ∧ c.emergencySelected = true := by
  simp [buildSar]

structure Saa where
  userName : String
  result : Result
  profile : Option UserData
  aaaServerName : Option String
  deriving Repr

def buildSaa (imsi : String) (sat : Sat) (r : Result) (d : UserData)
    (registered : Option String) : Saa :=
  { userName := imsi
    result := r
    profile := if (sat = .registration || sat = .userDataRequest) && r = .success then some d
      else none
    aaaServerName := if r = .identityAlreadyRegistered then registered else none }

/-- The profile is returned for AAA_USER_DATA_REQUEST and REGISTRATION on success only. -/
@[req "REQ-29273-8.1.2.2.2.1-022" "REQ-29273-8.1.2.2.2.1-023"
  "REQ-29273-8.1.2.2.2.1-024" "REQ-29273-8.1.2.2.2.1-025"]
theorem saa_result (i : String) (s : Sat) (r : Result) (d : UserData) (g : Option String) :
    (buildSaa i s r d g).result = r ∧ (buildSaa i s r d g).userName = i ∧
      (r ≠ .success → (buildSaa i s r d g).profile = none) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  simp [buildSaa, h]

@[req "REQ-29273-8.1.2.2.2.1-026"]
theorem saa_profile (i : String) (d : UserData) (s : Sat)
    (h : s = .registration ∨ s = .userDataRequest) :
    (buildSaa i s .success d none).profile = some d := by
  rcases h with h | h <;> simp [buildSaa, h]

/-- The other server's name is returned when the user is registered elsewhere. -/
@[req "REQ-29273-8.1.2.2.2.1-027" "REQ-29273-8.1.2.2.2.1-028"]
theorem saa_server_name (i : String) (s : Sat) (d : UserData) (n : String) :
    (buildSaa i s .identityAlreadyRegistered d (some n)).aaaServerName = some n := rfl

/-! ## Network initiated de-registration messages (tables 8.1.2.2.3.1) -/

structure Rtr where
  userName : String
  reason : Deregistration
  destinationHost : String
  deriving Repr

/-- The request is addressed to the server's name as learnt from its Origin-Host. -/
def buildRtr (imsi : String) (d : Deregistration) (originHostOfServer : String) : Rtr :=
  ⟨imsi, d, originHostOfServer⟩

@[req "REQ-29273-8.1.2.2.3.1-001" "REQ-29273-8.1.2.2.3.1-002"
  "REQ-29273-8.1.2.2.3.1-003" "REQ-29273-8.1.2.2.3.1-004"]
theorem rtr_contents (i s : String) (d : Deregistration) : (buildRtr i d s).userName = i ∧
    (buildRtr i d s).reason = d ∧ (buildRtr i d s).destinationHost = s := ⟨rfl, rfl, rfl⟩

/-- The answer carries the result, with supported features. -/
@[req "REQ-29273-8.1.2.2.3.1-005" "REQ-29273-8.1.2.2.3.1-006"
  "REQ-29273-8.1.2.2.3.1-007" "REQ-29273-8.1.2.2.3.1-008"]
theorem rtr_result (r : Result) (h : r.family = .experimental) :
    r.avps.resultCode = none ∧ supportedFeatureAvp 1 = some (featureListId, 1) :=
  ⟨(experimental_encoding r h).1, rfl⟩

@[req "REQ-29273-8.1.2.2.3.1-010"]
theorem rtr_success : Result.success.avps.resultCode = some 2001 ∧
    supportedFeatureAvp 0 = none := ⟨rfl, rfl⟩

/-! ## HSS initiated profile update (clause 8.1.2.3) -/

/-- Why the HSS sends a PPR. -/
inductive Purpose where
  | subscriptionChange | traceControl | accessNetworkInfo | localTimeZone | pcscfRestoration
  | emergencyPgwUpdate
  deriving DecidableEq, Repr

/-- The corresponding feature, which the AAA Server must have indicated. -/
def Purpose.feature : Purpose → Option Feature
  | .accessNetworkInfo => some .accessNetworkInfo
  | .localTimeZone => some .localTimeZone
  | .pcscfRestoration => some .pcscfRestoration
  | .emergencyPgwUpdate => some .emergencyContinuity
  | _ => none

/-- The HSS invokes the procedure only for an indicated feature. -/
def mayPush (supported : List Feature) (p : Purpose) : Bool :=
  p.feature.all (supported.contains ·)

structure Ppr where
  userName : String
  flags : PprFlags
  /-- The profile, possibly an empty grouped AVP. -/
  userData : UserData
  destinationHost : String
  deriving Repr

/-- The PPR of a purpose: requests of information and of the P-CSCF restoration carry an empty
profile. -/
def buildPpr (imsi server : String) (p : Purpose) (d : UserData) : Ppr :=
  { userName := imsi
    destinationHost := server
    flags :=
      match p with
      | .accessNetworkInfo => { accessNetworkInfo := true }
      | .localTimeZone => { localTimeZone := true }
      | .pcscfRestoration => { pcscfRestoration := true }
      | _ => {}
    userData :=
      match p with
      | .accessNetworkInfo | .localTimeZone | .pcscfRestoration => {}
      | _ => d }

/-- The HSS uses the procedure to update the profile, to (de)activate trace, to request access
network information and time zone, and for P-CSCF restoration and emergency PGW updates. -/
@[req "REQ-29273-8.1.2.3.1-001" "REQ-29273-8.1.2.3.1-002"
  "REQ-29273-8.1.2.3.1-003" "REQ-29273-8.1.2.3.1-004"]
theorem ppr_purposes (i s : String) (d : UserData) :
    (buildPpr i s .subscriptionChange d).userData = d ∧
      (buildPpr i s .traceControl d).userData = d ∧
      (buildPpr i s .accessNetworkInfo d).flags.accessNetworkInfo = true ∧
      (buildPpr i s .localTimeZone d).flags.localTimeZone = true := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-8.1.2.3.1-005" "REQ-29273-8.1.2.3.1-006"
  "REQ-29273-8.1.2.3.1-007" "REQ-29273-8.1.2.3.1-008"]
theorem ppr_pcscf (i s : String) (d : UserData) :
    (buildPpr i s .pcscfRestoration d).flags.pcscfRestoration = true ∧
      (buildPpr i s .subscriptionChange d).userName = i ∧
      (buildPpr i s .subscriptionChange d).userData = d := ⟨rfl, rfl, rfl⟩

/-- Trace activation or deactivation may be carried alone under the profile. -/
def traceOnly (t : TraceInfo) : UserData := { traceInfo := t.traceData.or t.traceReference }

@[req "REQ-29273-8.1.2.3.1-009" "REQ-29273-8.1.2.3.1-010"]
theorem ppr_trace_only (a : TraceAction) (i s : String) :
    (buildPpr i s .traceControl (traceOnly a.info)).userData.traceInfo.isSome = true ∧
      (buildPpr i s .traceControl (traceOnly a.info)).destinationHost = s := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- The answer: supported features and result, with the access network information and time
zone when they were requested. -/
structure Ppa where
  result : Result
  accessNetworkInfo : Option String
  localTimeZone : Option String
  deriving Repr

def buildPpa (r : Result) (f : PprFlags) (info zone : Option String) : Ppa :=
  { result := r
    accessNetworkInfo := if f.accessNetworkInfo then info else none
    localTimeZone := if f.localTimeZone then zone else none }

@[req "REQ-29273-8.1.2.3.1-011" "REQ-29273-8.1.2.3.1-012"]
theorem ppa_result (r : Result) (f : PprFlags) (i z : Option String) :
    (buildPpa r f i z).result = r ∧ supportedFeatureAvp 2 = some (1, 2) := ⟨rfl, rfl⟩

@[req "REQ-29273-8.1.2.3.1-015" "REQ-29273-8.1.2.3.1-016"
  "REQ-29273-8.1.2.3.1-017" "REQ-29273-8.1.2.3.1-018"]
theorem ppa_info (r : Result) (i z : Option String) (f : PprFlags) :
    (f.accessNetworkInfo = true → (buildPpa r f i z).accessNetworkInfo = i) ∧
    (f.localTimeZone = true → (buildPpa r f i z).localTimeZone = z) ∧
    (f.accessNetworkInfo = false → (buildPpa r f i z).accessNetworkInfo = none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [buildPpa, h]

/-! ### HSS behaviour (clause 8.1.2.3.2) -/

/-- The HSS updates the profile and requests information. -/
@[req "REQ-29273-8.1.2.3.2-002" "REQ-29273-8.1.2.3.2-003"]
theorem hss_ppr_info (i s : String) (d : UserData) :
    (buildPpr i s .accessNetworkInfo d).userData = {} ∧
      (buildPpr i s .localTimeZone d).userData = {} ∧
      (buildPpr i s .accessNetworkInfo d).userData.isEmpty = true ∧
      (buildPpr i s .accessNetworkInfo d).flags.accessNetworkInfo = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Only an indicated feature lets the HSS push for it. -/
@[req "REQ-29273-8.1.2.3.2-004"]
theorem mayPush_needs_feature (s : List Feature) (p : Purpose) (f : Feature)
    (h : p.feature = some f) (hn : s.contains f = false) : mayPush s p = false := by
  unfold mayPush
  rw [h]
  exact hn

@[req "REQ-29273-8.1.2.3.2-005" "REQ-29273-8.1.2.3.2-006" "REQ-29273-8.1.2.3.2-007"]
theorem hss_push_pcscf_emergency (d : UserData) (i s : String) :
    (buildPpr i s .pcscfRestoration d).flags.pcscfRestoration = true ∧
      (buildPpr i s .pcscfRestoration d).userData = {} ∧
      mayPush [] .emergencyPgwUpdate = false := ⟨rfl, rfl, rfl⟩

/-! ### 3GPP AAA Server behaviour (clause 8.1.2.3.3) -/

/-- Merge a received profile into the stored one: with APN configurations it replaces the whole
profile, without any it only updates what it carries. -/
def applyProfile (old new : UserData) (success : Bool) : UserData :=
  if !success then old
  else if !new.apnConfigs.isEmpty then new
  else
    { old with
      subscriptionId := new.subscriptionId.or old.subscriptionId
      ueAmbr := new.ueAmbr.or old.ueAmbr
      contextIdentifier := new.contextIdentifier.or old.contextIdentifier
      emergencyInfo := new.emergencyInfo.or old.emergencyInfo
      traceInfo := new.traceInfo.or old.traceInfo }

/-- An update with APN configurations overwrites entirely. -/
@[req "REQ-29273-8.1.2.3.3-001"]
theorem applyProfile_replace (o n : UserData) (h : n.apnConfigs ≠ []) :
    applyProfile o n true = n := by
  simp [applyProfile, h]

/-- Without APN configurations the stored ones are kept; after a failure nothing changes. -/
@[req "REQ-29273-8.1.2.3.3-002" "REQ-29273-8.1.2.3.3-003"]
theorem applyProfile_keeps (o n : UserData) (h : n.apnConfigs = []) :
    (applyProfile o n true).apnConfigs = o.apnConfigs ∧ applyProfile o n false = o := by
  simp [applyProfile, h]

/-- An empty Non-3GPP-User-Data with an action flag is not applied. -/
def serverApply (old new : UserData) (f : PprFlags) : UserData :=
  if new.isEmpty && f ≠ {} then old else applyProfile old new true

@[req "REQ-29273-8.1.2.3.3-014"]
theorem serverApply_empty (o : UserData) (f : PprFlags) (h : f ≠ {}) :
    serverApply o {} f = o := by
  simp [serverApply, UserData.isEmpty, h]

/-- The access of the user, as the AAA Server knows it. -/
inductive Access where
  | untrusted | trustedIp | trustedWlan
  deriving DecidableEq, Repr

/-- What the AAA Server starts after a successful profile download. -/
inductive Followup where
  | reauthentication | reauthorization | none
  deriving DecidableEq, Repr

def followup : Option Access → Followup
  | some .untrusted => .reauthentication
  | some .trustedIp | some .trustedWlan => .reauthorization
  | _ => .none

@[req "REQ-29273-8.1.2.3.3-004" "REQ-29273-8.1.2.3.3-005"]
theorem followup_access : followup (some .untrusted) = .reauthentication ∧
    followup (some .trustedIp) = .reauthorization := ⟨rfl, rfl⟩

/-- An authorisation session of the user. -/
structure AuthSession where
  id : Nat
  apn : String
  /-- The APN configuration was downloaded to the ePDG. -/
  downloaded : Bool
  atPgw : Bool
  deriving DecidableEq, Repr

structure Change where
  subscriptionDeleted : Bool := false
  barred : List String := []
  deleted : List String := []
  modified : List String := []
  deriving Repr

/-- The sessions for which re-authorization has to be executed. -/
def reauthSessions (c : Change) (l : List AuthSession) : List AuthSession :=
  if c.subscriptionDeleted then l
  else l.filter fun s =>
    c.barred.contains s.apn || c.deleted.contains s.apn || (s.downloaded && c.modified.contains s.apn)

/-- The server examines each of several sessions; a deleted subscription or a barred APN
re-authorises all sessions of the user that it affects. -/
@[req "REQ-29273-8.1.2.3.3-006" "REQ-29273-8.1.2.3.3-007"]
theorem reauth_deleted (l : List AuthSession) (c : Change) (h : c.subscriptionDeleted = true) :
    reauthSessions c l = l := by simp [reauthSessions, h]

/-- Otherwise the sessions of deleted APNs and of modified downloaded APN data. -/
@[req "REQ-29273-8.1.2.3.3-008" "REQ-29273-8.1.2.3.3-009" "REQ-29273-8.1.2.3.3-010"]
theorem reauth_selected (l : List AuthSession) (c : Change) (h : c.subscriptionDeleted = false)
    (s : AuthSession) (hs : s ∈ reauthSessions c l) :
    c.barred.contains s.apn = true ∨ c.deleted.contains s.apn = true ∨
      (s.downloaded = true ∧ c.modified.contains s.apn = true) := by
  simp only [reauthSessions, h, Bool.false_eq_true, ite_false] at hs
  have := (List.mem_filter.mp hs).2
  simpa [Bool.or_eq_true, Bool.and_eq_true, or_assoc] using this

/-- Trace data is forwarded to every PDN GW with an active authorisation session. -/
def tracePgws (l : List AuthSession) : List AuthSession := l.filter (·.atPgw)

@[req "REQ-29273-8.1.2.3.3-011"]
theorem tracePgws_all (l : List AuthSession) (s : AuthSession) :
    s ∈ tracePgws l ↔ s ∈ l ∧ s.atPgw = true := by simp [tracePgws]

/-- The re-authorization towards the TWAN for a request of location and time zone, with the
request type AUTHORIZE_ONLY (0). -/
def infoReauthorization (attachedToTwan : Bool) (f : PprFlags) : Option Nat :=
  if attachedToTwan && (f.accessNetworkInfo || f.localTimeZone) then some 0 else none

/-- Only a UE attached to a trusted WLAN causes a re-authorization, and no information is
returned otherwise. -/
@[req "REQ-29273-8.1.2.3.3-012" "REQ-29273-8.1.2.3.3-013"]
theorem info_reauth_only_twan (f : PprFlags) :
    infoReauthorization false f = none ∧
      infoReauthorization true { accessNetworkInfo := true } = some 0 := ⟨rfl, rfl⟩

/-- The HSS based P-CSCF restoration is executed for an IMS PDN connection whose PDN GW
indicated support. -/
def pcscfRestorationRuns (flag imsOverWlan pgwSupports : Bool) : Bool :=
  flag && imsOverWlan && pgwSupports

@[req "REQ-29273-8.1.2.3.3-015"]
theorem pcscf_runs_iff (a b c : Bool) :
    pcscfRestorationRuns a b c = true ↔ a = true ∧ b = true ∧ c = true := by
  simp [pcscfRestorationRuns, Bool.and_eq_true, and_assoc]

/-! ### HSS restart (clause 8.1.2.4) -/

/-- The users affected by a restart. -/
inductive UserList where
  | all | imsiPrefixes (l : List String)
  deriving DecidableEq, Repr

/-- The User-List as the string it is sent as; the empty string stands for all users. -/
def UserList.encode : UserList → List String
  | .all => [""]
  | .imsiPrefixes l => l

def UserList.affects (u : UserList) (imsi : String) : Bool :=
  match u with
  | .all => true
  | .imsiPrefixes l => l.any (fun p => imsi.startsWith p)

/-- The list holds either the empty string or leading digits of IMSIs. -/
@[req "REQ-29273-8.1.2.4.1.1-002" "REQ-29273-8.1.2.4.1.1-003"
  "REQ-29273-8.1.2.4.1.1-011"]
theorem userList_all (imsi : String) : UserList.all.affects imsi = true ∧
    UserList.all.encode = [""] := ⟨rfl, rfl⟩

@[req "REQ-29273-8.1.2.4.1.1-012"]
theorem userList_prefix (imsi p : String) (h : imsi.startsWith p = true) :
    (UserList.imsiPrefixes [p]).affects imsi = true := by
  simp [UserList.affects, h]

/-- The reset PPR sets the Reset-Indication bit; it is sent only to a server that indicated HSS
restoration. -/
def resetPpr (supported : List Feature) (imsi server : String) : Option Ppr :=
  if supported.contains .hssRestoration then
    some { userName := imsi, destinationHost := server, flags := { reset := true }, userData := {} }
  else none

@[req "REQ-29273-8.1.2.4.1.1-004" "REQ-29273-8.1.2.4.1.1-005"
  "REQ-29273-8.1.2.4.1.1-006" "REQ-29273-8.1.2.4.1.1-007"]
theorem resetPpr_flag (s : List Feature) (i n : String) (p : Ppr) (h : resetPpr s i n = some p) :
    p.flags.reset = true ∧ s.contains .hssRestoration = true ∧ supportedFeatureAvp 1 =
      some (1, 1) := by
  unfold resetPpr at h
  split at h
  · next hc =>
    injection h with h
    subst h
    exact ⟨rfl, hc, rfl⟩
  · exact nomatch h

@[req "REQ-29273-8.1.2.4.1.1-008" "REQ-29273-8.1.2.4.1.1-009" "REQ-29273-8.1.2.4.1.1-010"]
theorem reset_result : Result.success.avps.resultCode = some 2001 ∧
    Result.userUnknown.avps.experimental = some (10415, 5001) ∧
    supportedFeatureAvp 1 = some (featureListId, 1) := ⟨rfl, rfl, rfl⟩

/-- The HSS uses the procedure to indicate the restart, only to servers that support it, with
the Reset-Indication bit. -/
@[req "REQ-29273-8.1.2.4.1.2-001" "REQ-29273-8.1.2.4.1.2-002" "REQ-29273-8.1.2.4.1.2-003"]
theorem resetPpr_unsupported (i n : String) :
    resetPpr [] i n = none ∧ (resetPpr [.hssRestoration] i n).isSome = true ∧
      (resetPpr [.hssRestoration] i n).map (·.flags.reset) = some true :=
  ⟨rfl, rfl, rfl⟩

/-- A user at the AAA Server with the mark of a pending restoration. -/
structure ServerUser where
  imsi : String
  hssOrigin : String
  pending : Bool := false
  deriving DecidableEq, Repr

/-- On a reset the server marks the affected users served by that HSS. -/
def markPending (hss : String) (u : UserList) (l : List ServerUser) : List ServerUser :=
  l.map fun x => if x.hssOrigin = hss && u.affects x.imsi then { x with pending := true } else x

/-- The server answers success and marks exactly the users of that HSS in the list. -/
@[req "REQ-29273-8.1.2.4.1.3-001" "REQ-29273-8.1.2.4.1.3-002" "REQ-29273-8.1.2.4.1.3-003"]
theorem markPending_spec (hss : String) (u : UserList) (l : List ServerUser) (x : ServerUser)
    (hx : x ∈ l) (h : x.hssOrigin = hss) (ha : u.affects x.imsi = true) :
    { x with pending := true } ∈ markPending hss u l := by
  unfold markPending
  refine List.mem_map.mpr ⟨x, hx, ?_⟩
  simp [h, ha]

/-- The server restores a user only after having been told of the restart, and clears the mark
when the HSS confirms it. -/
def restoreSat (x : ServerUser) : Option Sat := if x.pending then some .restoration else none

def confirmRestoration (r : Result) (x : ServerUser) : ServerUser :=
  if r = .success then { x with pending := false } else x

@[req "REQ-29273-8.1.2.4.2.1-001" "REQ-29273-8.1.2.4.2.1-002"
  "REQ-29273-8.1.2.4.2.1-003" "REQ-29273-8.1.2.4.2.3-001"]
theorem restore_only_pending (x : ServerUser) (s : Sat) (h : restoreSat x = some s) :
    x.pending = true ∧ s = .restoration := by
  unfold restoreSat at h
  split at h <;> simp_all

@[req "REQ-29273-8.1.2.4.2.3-002" "REQ-29273-8.1.2.4.2.3-003" "REQ-29273-8.1.2.4.2.3-004"]
theorem restore_clears (x : ServerUser) (supported : List Feature) :
    (confirmRestoration .success x).pending = false ∧
      (confirmRestoration .unableToComply x) = x ∧
      (supported.contains .hssRestoration = false →
        (resetPpr supported x.imsi x.hssOrigin) = none) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  unfold resetPpr
  rw [h]
  rfl

/-- The data restored for an APN (table of the Active-APN information element). -/
structure ActiveApn where
  contextIdentifier : Nat
  serviceSelection : Option String
  pgwIdentity : Option String
  visitedNetwork : Option String
  /-- For the wildcard APN, the APNs in use with their PDN GW. -/
  specificApnInfo : List (String × String)
  deriving DecidableEq, Repr

/-- An explicitly subscribed APN lists its context, name, PDN GW and PLMN; the wildcard lists its
context and the specific APN information. -/
def activeApn (ctx : Nat) (name : String) (pgw plmn : String) : ActiveApn :=
  ⟨ctx, some name, some pgw, some plmn, []⟩

def activeWildcard (ctx : Nat) (inUse : List (String × String)) : ActiveApn :=
  ⟨ctx, none, none, none, inUse⟩

@[req "REQ-29273-8.1.2.4.2.1-004" "REQ-29273-8.1.2.4.2.1-012"
  "REQ-29273-8.1.2.4.2.1-013" "REQ-29273-8.1.2.4.2.1-014"]
theorem activeApn_fields (c : Nat) (n p v : String) :
    (activeApn c n p v).contextIdentifier = c ∧ (activeApn c n p v).serviceSelection = some n ∧
      (activeApn c n p v).pgwIdentity = some p := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-8.1.2.4.2.1-015"]
theorem activeApn_plmn (c : Nat) (n p v : String) :
    (activeApn c n p v).visitedNetwork = some v := rfl

@[req "REQ-29273-8.1.2.4.2.1-005" "REQ-29273-8.1.2.4.2.1-016" "REQ-29273-8.1.2.4.2.1-017"]
theorem activeWildcard_fields (c : Nat) (l : List (String × String)) :
    (activeWildcard c l).contextIdentifier = c ∧ (activeWildcard c l).specificApnInfo = l ∧
      (activeWildcard c l).serviceSelection = none := ⟨rfl, rfl, rfl⟩

/-- The restoration answer: result and supported features. -/
@[req "REQ-29273-8.1.2.4.2.1-006" "REQ-29273-8.1.2.4.2.1-008"
  "REQ-29273-8.1.2.4.2.1-009"]
theorem restoration_answer : Result.success.avps.resultCode = some 2001 ∧
    supportedFeatureAvp 1 = some (featureListId, 1) ∧
    Result.userUnknown.avps.resultCode = none ∧
    Result.userUnknown.avps.experimental = some (10415, 5001) := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-8.1.2.4.2.1-010" "REQ-29273-8.1.2.4.2.1-011"]
theorem restoration_answer_features (r : Result) :
    r.avps.resultCode.isSome = !r.avps.experimental.isSome ∧ supportedFeatureAvp 1 =
      some (1, 1) := ⟨avps_exactly_one r, rfl⟩

/-- The HSS processing of a restoration: with the feature and a known IMSI it takes over the
server name and the dynamic data. -/
def hssRestore (supports : Bool) (u : Option HssUser) (origin : String)
    (bindings : List PgwBinding) : Option HssUser × Result :=
  match u with
  | none => (none, .userUnknown)
  | some r =>
    if supports then
      (some { r with aaaServer := some origin, status := .registered, bindings }, .success)
    else (some r, .unableToComply)

@[req "REQ-29273-8.1.2.4.2.2-001"]
theorem hssRestore_updates (r : HssUser) (o : String) (b : List PgwBinding) :
    hssRestore true (some r) o b =
      (some { r with aaaServer := some o, status := .registered, bindings := b },
        .success) := rfl

/-! ## Registration procedures (clause 8.1.2.2.1) and the protocol (8.2) -/

/-- What the SWx reference point enables for registration. -/
inductive SwxFunction where
  | registerServer | chargingInfo | deregister | profile
  deriving DecidableEq, Repr

/-- The functions are served by server assignment, de-registration and profile commands. -/
def SwxFunction.command : SwxFunction → Cmd
  | .registerServer | .chargingInfo | .profile => .sar
  | .deregister => .rtr

@[req "REQ-29273-8.1.2.2.1-001" "REQ-29273-8.1.2.2.1-002" "REQ-29273-8.1.2.2.1-003"]
theorem registration_functions : SwxFunction.registerServer.command = .sar ∧
    SwxFunction.chargingInfo.command = .sar ∧ SwxFunction.deregister.command = .rtr :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-8.1.2.2.1-004" "REQ-29273-8.1.2.2.1-005"]
theorem profile_retrieval : SwxFunction.profile.command = .sar ∧ SwxFunction.deregister.command.code
    = 304 := ⟨rfl, rfl⟩

/-- SWx results are those of TS 29.229 clause 6.2 in addition to the base ones. -/
def swxResults : List Result := [.success, .unableToComply, .userUnknown, .identityNotRegistered,
  .identityAlreadyRegistered, .roamingNotAllowed, .noNon3gppSubscription]

@[req "REQ-29273-8.2.2.1-001" "REQ-29273-8.2.2.2-001" "REQ-29273-8.2.2.4-001"]
theorem swxResults_base : Result.success ∈ swxResults ∧ Result.userUnknown ∈ swxResults ∧
    Result.identityAlreadyRegistered ∈ swxResults := by decide

/-- The registration command also restores data lost after a restart. -/
@[req "REQ-29273-8.2.2.3-001" "REQ-29273-8.2.2.3-002"]
theorem registration_restores : satStores .restoration = true ∧ Result.success ∈ swxResults := by
  decide

/-! ## Resolution of a user identity to an HSS (clause 8.3) -/

/-- How a redirect or proxy Diameter agent is used to find the HSS. -/
inductive AgentKind where
  | redirect | proxy
  deriving DecidableEq, Repr

/-- The configuration the AAA Server needs. -/
structure ServerConfig where
  severalHss : Bool
  preconfiguredHss : Option String
  agent : Option String
  deriving Repr

/-- With several HSS and no configured HSS, the server needs the address of the agent. -/
def configValid (c : ServerConfig) : Bool :=
  !(c.severalHss && c.preconfiguredHss.isNone) || c.agent.isSome

@[req "REQ-29273-8.3-001" "REQ-29273-8.3-002" "REQ-29273-8.3-003"]
theorem config_needs_agent (c : ServerConfig) (h : configValid c = true)
    (s : c.severalHss = true) (n : c.preconfiguredHss = none) : c.agent.isSome = true := by
  simpa [configValid, s, n] using h

/-- The first destination of a request normally sent to the HSS. -/
def firstHop (c : ServerConfig) : Option String := c.preconfiguredHss.or c.agent

@[req "REQ-29273-8.3-004"]
theorem firstHop_agent (c : ServerConfig) (h : c.preconfiguredHss = none) :
    firstHop c = c.agent := by simp [firstHop, h]

/-- A redirect agent answers with HSS identities; the server tries them in order, and a proxy
agent forwards to the HSS it determines. -/
@[req "REQ-29273-8.3-005" "REQ-29273-8.3-006" "REQ-29273-8.3-007" "REQ-29273-8.3-008"]
theorem redirect_resolution (ok : String → Bool) (hs : List String) (h : String)
    (e : tryHosts ok hs = some h) : ∃ pre post, hs = pre ++ h :: post ∧ ∀ x ∈ pre, ok x = false :=
  (tryHosts_first ok hs h e).2

@[req "REQ-29273-8.3-009"]
theorem redirect_resolution_fail (ok : String → Bool) (hs : List String)
    (h : ∀ x ∈ hs, ok x = false) : tryHosts ok hs = none := (tryHosts_none ok hs).2 h

/-- A proxy agent picks the HSS with the least reported load when load control is used. -/
def proxyPick (load : String → Nat) (hs : List String) : Option String :=
  hs.foldl (fun acc h => match acc with
    | none => some h
    | some a => if load h < load a then some h else some a) none

@[req "REQ-29273-8.3-010" "REQ-29273-8.3-011"]
theorem proxyPick_single (load : String → Nat) (h : String) :
    proxyPick load [h] = some h := rfl

/-- The identity learnt from the response is kept for later requests of the same user. -/
structure Resolution where
  learnt : Option String := none
  deriving Repr

def Resolution.learn (r : Resolution) (hss : String) : Resolution := { r with learnt := some hss }

def Resolution.destination (r : Resolution) (c : ServerConfig) : Option String :=
  r.learnt.or (firstHop c)

@[req "REQ-29273-8.3-012" "REQ-29273-8.3-013"]
theorem learnt_used (r : Resolution) (c : ServerConfig) (h : String) :
    (r.learn h).destination c = some h := rfl

/-! ## Features and priority of the updated profile -/

/-- The PDN GW update lists the supported features of the origin host like the first MAR. -/
@[req "REQ-29273-8.1.2.2.2.1-014"]
theorem update_features : supportedFeatureAvp 1 = some (featureListId, 1) := rfl

/-- A profile with MPS priority makes the server treat the commands of the UE with priority;
without it and without HPA in the last request, priority ends. -/
@[req "REQ-29273-8.1.2.3.3-016" "REQ-29273-8.1.2.3.3-017"]
theorem priority_from_profile (i : PriorityInputs) :
    (i.hssMps = true → prioritised i = true) ∧
      (i.hssMps = false → i.accessHpa = false → prioritised i = false) := by
  refine ⟨fun h => by simp [prioritised, h], fun h h' => (discontinue_iff i).mpr ⟨h', h⟩⟩

/-- SWx also retrieves and updates mobility parameters, among them static QoS profiles. -/
@[req "REQ-29273-8.1.1-001"]
theorem swx_static_qos (p : ProfileSource) : SwxFunction.profile.command = .sar ∧
    (profileOf p).ueAmbr = some p.ueAmbr := ⟨rfl, rfl⟩

/-- How the errors of this message are carried. -/
@[req "REQ-29273-8.1.2.2.3.1-009" "REQ-29273-8.1.2.3.1-013"
  "REQ-29273-8.1.2.3.1-014"]
theorem swx_error_avps (r : Result) (h : r.family = .experimental) :
    r.avps = ⟨none, some (FiveGLean.TS29212.vendor3gpp, r.code)⟩ :=
  (Result.avps_by_family r).2 h

/-- A Server-Assignment-Type which SWx does not use is an error and changes nothing. -/
@[req "REQ-29273-8.1.2.2.2.1-003"]
theorem sar_other_type (r : HssUser) (q : AssignRequest) (h : Accepted r q) (v : Nat)
    (ht : q.sat = .other v) : sar (some r) q = (some r, .error .unableToComply) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [sar, h1, h2, h3, ht]

end FiveGLean.TS29273.Swx
