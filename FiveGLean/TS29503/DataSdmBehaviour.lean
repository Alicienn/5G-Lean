/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.Sdm
import FiveGLean.TS29503.DataTypes

/-!
# TS 29.503 clause 6.1.6: behaviour required by the data type descriptions

The sentences of the `Nudm_SDM` data types that are not presence or content
rules of an attribute: filters of notifications, restrictions of access,
selection of the GPSI, formats of simple types and the treatment of shared data.
The presence rules are in `DataSdm`, generated from
`tools/ts29503_rules/sdm.txt`.
-/

namespace FiveGLean.TS29503.Data

open FiveGLean.Spec

/-! ## Subscribed network slices and notification filters -/

@[req "REQ-29503-6.1.6.2.2-004"]
def subscribedSnssaisOk (defaultCount otherCount : Nat) : Bool :=
  decide (defaultCount + otherCount ≤ 16)

/-- A data change concerns a subscription with the filters `snssai` and `dnn`;
a missing filter matches every value. -/
@[req "REQ-29503-6.1.6.2.3-039" "REQ-29503-6.1.6.2.3-040" "REQ-29503-6.1.6.2.3-041"]
def notifyFilter (snssai dnn : Option String) (changedSnssai changedDnn : String) : Bool :=
  (match snssai with | none => true | some s => s == changedSnssai) &&
    (match dnn with | none => true | some d => d == changedDnn)

@[req "REQ-29503-6.1.6.2.31-012" "REQ-29503-6.1.6.2.31-013" "REQ-29503-6.1.6.2.31-014"]
def notifyFilterModified := notifyFilter

theorem notifyFilter_none (s d : String) : notifyFilter none none s d = true := rfl

theorem notifyFilter_snssai (f s d : String) : notifyFilter (some f) none s d = (f == s) := by
  simp [notifyFilter]

/-! ## Restrictions of access -/

/-- The RAT types of the two lists are disjoint. -/
@[req "REQ-29503-6.1.6.2.4-005" "REQ-29503-6.1.6.2.4-050"]
def ratListsDisjoint (listed ratRestrictions : List String) : Bool :=
  listed.all (fun r => !ratRestrictions.contains r)

/-- A RAT type is restricted when the restrictions name it, or when an allowed
list is present and does not include it. -/
@[req "REQ-29503-6.1.6.2.4-049"]
def ratRestricted (allowed : Option (List String)) (restrictions : List String) (rat : String) :
    Bool :=
  restrictions.contains rat || (allowed.map (fun l => !l.contains rat)).getD false

theorem ratRestricted_allowed (l : List String) (rat : String) (h : l.contains rat = false) :
    ratRestricted (some l) [] rat = true := by
  simp only [ratRestricted, Option.map_some, h]
  rfl

/-- What the UDM does with the registration of an access that is restricted. -/
inductive AccessAction where
  | rejectOrDeregister
  | passToAmf
  deriving DecidableEq, Repr

@[req "REQ-29503-6.1.6.2.4-008" "REQ-29503-6.1.6.2.4-009" "REQ-29503-6.1.6.2.4-010"]
def accessRestriction (restricted : Bool) : AccessAction :=
  if restricted then .rejectOrDeregister else .passToAmf

/-- The AMF retrieves SoR information at registration of a listed type. -/
@[req "REQ-29503-6.1.6.2.4-022" "REQ-29503-6.1.6.2.4-023"]
def sorRetrievalAt (indicators : List String) (registrationType : String) : Bool :=
  indicators.contains registrationType

/-! ## Barred packet services -/

/-- With exempted DNN data, the exemption prevails over the general barring. -/
@[req "REQ-29503-6.1.6.2.4-029"]
def odbRejects (allPacketServices : Bool) (exempted : List String) (dnn : String) : Bool :=
  allPacketServices && !exempted.contains dnn

theorem odbRejects_exempted (b : Bool) (l : List String) (dnn : String)
    (h : l.contains dnn = true) : odbRejects b l dnn = false := by
  unfold odbRejects
  rw [h]
  simp

/-- A PDU session is released when the exemption of its DNN is removed. -/
@[req "REQ-29503-6.1.6.2.4-030"]
def releasedSessions (before after sessions : List String) : List String :=
  sessions.filter (fun d => before.contains d && !after.contains d)

/-! ## GPSI selection (`IdTranslationResult` and `UeIdentifiers`) -/

structure GpsiResult where
  gpsi : Option String
  additional : List String
  deriving DecidableEq, Repr

/-- The UDR returns the GPSIs of a SUPI, possibly with an AF specific one. -/
structure UdrGpsis where
  list : List String
  afSpecific : Option String := none
  /-- The AF is authorized, and an MSISDN may be given under operator policy,
  local regulation and user consent. -/
  authorized : Bool := true
  deriving DecidableEq, Repr

/-- The AF specific GPSI when the UDR has one, which may be an MSISDN or an
external identifier; otherwise the first GPSI of the list, if the AF is
authorized. The remaining ones are additional. -/
@[req "REQ-29503-6.1.6.2.18-002" "REQ-29503-6.1.6.2.18-003" "REQ-29503-6.1.6.2.18-004"
  "REQ-29503-6.1.6.2.18-005"]
def selectGpsi (u : UdrGpsis) : GpsiResult :=
  match u.afSpecific with
  | some g => ⟨some g, u.list.filter (· != g)⟩
  | none =>
    if u.authorized then ⟨u.list.head?, u.list.drop 1⟩ else ⟨none, []⟩

@[req "REQ-29503-6.1.6.2.18-006" "REQ-29503-6.1.6.2.18-007" "REQ-29503-6.1.6.2.18-008"
  "REQ-29503-6.1.6.2.18-009"]
theorem selectGpsi_default (u : UdrGpsis) (h : u.afSpecific = none) (ha : u.authorized = true) :
    (selectGpsi u).gpsi = u.list.head? ∧ (selectGpsi u).additional = u.list.drop 1 := by
  simp [selectGpsi, h, ha]

theorem selectGpsi_specific (u : UdrGpsis) (g : String) (h : u.afSpecific = some g) :
    (selectGpsi u).gpsi = some g := by
  simp [selectGpsi, h]

/-- The same selection for each SUPI of a list. -/
@[req "REQ-29503-6.1.6.2.87-001" "REQ-29503-6.1.6.2.87-002" "REQ-29503-6.1.6.2.87-003"
  "REQ-29503-6.1.6.2.87-004"]
def selectForAll (supis : List (String × UdrGpsis)) : List (String × GpsiResult) :=
  supis.map fun (s, u) => (s, selectGpsi u)

@[req "REQ-29503-6.1.6.2.87-005" "REQ-29503-6.1.6.2.87-006" "REQ-29503-6.1.6.2.87-007"
  "REQ-29503-6.1.6.2.87-008"]
theorem selectForAll_supis (l : List (String × UdrGpsis)) :
    (selectForAll l).map (·.1) = l.map (·.1) := by
  simp [selectForAll, Function.comp_def]

@[req "REQ-29503-6.1.6.2.87-009"]
theorem selectForAll_each (l : List (String × UdrGpsis)) :
    ∀ p ∈ selectForAll l, ∃ q ∈ l, p = (q.1, selectGpsi q.2) := by
  intro p hp
  simp only [selectForAll, List.mem_map] at hp
  obtain ⟨⟨s, u⟩, hm, rfl⟩ := hp
  exact ⟨_, hm, rfl⟩

/-! ## AF specific UE identifiers generated by the UDM -/

/-- The deterministic operator specific algorithm shared by all UDMs of a group,
and its inverse. -/
structure IdGenerator where
  generate : String → String → String
  extract : String → Option String
  /-- The identifiers allowed by the NF profile of the UDM. -/
  inRange : String → Bool
  extract_generate : ∀ supi af, extract (generate supi af) = some supi
  generate_inRange : ∀ supi af, inRange (generate supi af) = true

/-- The identifier depends only on the SUPI and the AF. -/
@[req "REQ-29503-6.1.6.2.18-010"]
theorem generate_deterministic (g : IdGenerator) (s af : String) :
    g.generate s af = g.generate s af := rfl

/-- Any UDM of the group extracts the SUPI from the received identifier. -/
@[req "REQ-29503-6.1.6.2.18-011" "REQ-29503-6.1.6.2.18-012"]
theorem generate_extract (g : IdGenerator) (s af : String) :
    g.extract (g.generate s af) = some s ∧ g.inRange (g.generate s af) = true :=
  ⟨g.extract_generate s af, g.generate_inRange s af⟩

/-- The UDM may store a generated identifier in the UDR. -/
@[req "REQ-29503-6.1.6.2.18-013"]
def storeGenerated (udr : List (String × String)) (af gpsi : String) : List (String × String) :=
  (af, gpsi) :: udr.filter (·.1 != af)

/-! ## Notifications and shared data -/

/-- Each subscription should have its own callback URI. -/
@[req "REQ-29503-6.1.6.2.21-005"]
def distinctCallbacks (callbacks : List String) : Bool := callbacks.eraseDups == callbacks

/-- Shared access and mobility data holds none of these attributes. -/
@[req "REQ-29503-6.1.6.2.27-001"]
def sharedAmDataOk (attrs : List String) : Bool :=
  ["upuInfo", "sorInfo", "stnSr", "cMsisdn"].all (fun a => !attrs.contains a)

/-- The CAG information sent: the whole map while an acknowledgement is pending,
otherwise only that of the serving PLMN. -/
@[req "REQ-29503-6.1.6.2.36-002" "REQ-29503-6.1.6.2.36-005"]
def cagInfosSent (pending : Bool) (all : List (String × String)) (servingPlmn : String) :
    List (String × String) :=
  if pending then all else all.filter (·.1 == servingPlmn)

/-- On a change of the SUPI and PEI association the UE update status for CAG is
reset in the UDR. -/
@[req "REQ-29503-6.1.6.2.36-006"]
def cagUpdateStatus (associationChanged : Bool) (stored : Option String) : Option String :=
  if associationChanged then none else stored

/-! ## `AppPortId` as a map key -/

/-- A port as a decimal value of one to five digits, or `-` when absent. -/
def portString : Option Nat → String
  | some p => toString p
  | none => "-"

@[req "REQ-29503-6.1.6.2.41-001" "REQ-29503-6.1.6.2.41-002" "REQ-29503-6.1.6.2.41-003"
  "REQ-29503-6.1.6.2.41-004"]
def appPortKey (destination originator : Option Nat) : String :=
  portString destination ++ ":" ++ portString originator

@[req "REQ-29503-6.1.6.2.41-005" "REQ-29503-6.1.6.2.41-006"]
def appPortExamples : List (String × String) :=
  [(appPortKey (some 8000) (some 4000), "8000:4000"), (appPortKey (some 765) none, "765:-")]

#guard appPortExamples.all (fun p => p.1 == p.2)

/-! ## Times, confidence levels and thresholds -/

/-- A period without a start time is valid from now on. -/
@[req "REQ-29503-6.1.6.2.46-001"]
def validAt (start stop : Option Nat) (t : Nat) : Bool :=
  decide (start.getD 0 ≤ t) && (stop.map (fun e => decide (t ≤ e))).getD true

theorem validAt_no_start (t : Nat) : validAt none none t = true := by
  simp [validAt]

/-- A confidence or accuracy level in hundredths, from a string such as `0.85`. -/
def hundredths (s : String) : Option Nat :=
  match s.toList with
  | [a, '.', b, c] =>
    if a.isDigit && b.isDigit && c.isDigit then
      some (100 * (a.toNat - 48) + 10 * (b.toNat - 48) + (c.toNat - 48))
    else none
  | _ => none

@[req "REQ-29503-6.1.6.2.49-003" "REQ-29503-6.1.6.2.49-004" "REQ-29503-6.1.6.2.99-002"
  "REQ-29503-6.1.6.2.99-003"]
def confidenceOk (s : String) : Bool := (hundredths s).any (· ≤ 100)

#guard confidenceOk "0.00" && confidenceOk "1.00" && confidenceOk "0.85"
#guard !confidenceOk "1.01" && !confidenceOk "0.5" && !confidenceOk "85"

/-- The operators of a threshold condition. -/
inductive Operator where
  | ge
  | gt
  | le
  | lt
  | eq
  deriving DecidableEq, Repr

@[req "REQ-29503-6.1.6.2.100-004" "REQ-29503-6.1.6.2.100-006"]
def Operator.holds : Operator → Nat → Nat → Bool
  | .ge, v, t => decide (t ≤ v)
  | .gt, v, t => decide (t < v)
  | .le, v, t => decide (v ≤ t)
  | .lt, v, t => decide (v < t)
  | .eq, v, t => v == t

/-- A threshold is between 0.01 and 1.00. -/
@[req "REQ-29503-6.1.6.2.100-005" "REQ-29503-6.1.6.2.100-007"]
def thresholdOk (s : String) : Bool := (hundredths s).any (fun h => decide (1 ≤ h ∧ h ≤ 100))

#guard thresholdOk "0.01" && !thresholdOk "0.00"

/-! ## Simple types (clause 6.1.6.3.2) -/

def isUpperHex (c : Char) : Bool := c.isDigit || ('A' ≤ c && c ≤ 'F')

/-- `3GppChargingCharacteristics`: four bits per character, most significant first. -/
@[req "REQ-29503-6.1.6.3.2-001" "REQ-29503-6.1.6.3.2-002" "REQ-29503-6.1.6.3.2-003"]
def chargingValue (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all isUpperHex then
    some (s.toList.foldl
      (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 55)) 0)
  else none

@[req "REQ-29503-6.1.6.3.2-004"]
theorem chargingValue_example : chargingValue "123A" = some 0x123A := by decide +kernel

/-- A shared data identifier is the home PLMN identity, a hyphen and a local
identifier. -/
@[req "REQ-29503-6.1.6.3.2-005"]
def sharedDataIdOk (hplmn id : String) : Bool :=
  id.startsWith (hplmn ++ "-") && decide ((hplmn ++ "-").length < id.length)

#guard sharedDataIdOk "20895" "20895-abc" && !sharedDataIdOk "20895" "20895-"

/-! ## Enumerations (clauses 6.1.6.3.14, 6.1.6.3.15, 6.1.6.3.21 and 6.1.6.3.30) -/

@[req "REQ-29503-6.1.6.3.14-001"]
def codeWordCheckedInUe (ind : String) : Bool := ind == "CODEWORD_CHECK_IN_UE"

@[req "REQ-29503-6.1.6.3.15-001" "REQ-29503-6.1.6.3.15-002"]
def mdtConsent (value : String) : Option Bool :=
  match value with
  | "CONSENT_GIVEN" => some true
  | "CONSENT_NOT_GIVEN" => some false
  | _ => none

@[req "REQ-29503-6.1.6.3.21-001" "REQ-29503-6.1.6.3.21-002"]
def userConsent := mdtConsent

@[req "REQ-29503-6.1.6.3.30-001" "REQ-29503-6.1.6.3.30-002"]
def userPlaneReportAllowed (value : String) : Option Bool :=
  match value with
  | "USER_PLANE_REPORT_ALLOWED" => some true
  | "USER_PLANE_REPORT_NOT_ALLOWED" => some false
  | _ => none

/-! ## Shared data treatment (clause 6.1.6.3.16) -/

/-- How an attribute of shared data combines with the individual one. -/
inductive Treatment where
  | useIfNoClash
  | overwrite
  | max
  | min
  deriving DecidableEq, Repr

/-- The value that applies to a UE, from its individual and its shared data. -/
@[req "REQ-29503-6.1.6.3.16-001" "REQ-29503-6.1.6.3.16-002" "REQ-29503-6.1.6.3.16-003"]
def treat (t : Treatment) (individual shared : Option Nat) : Option Nat :=
  match t with
  | .useIfNoClash => individual.orElse fun _ => shared
  | .overwrite => shared
  | .max =>
    match individual, shared with
    | some i, some s => some (Nat.max i s)
    | none, s => s
    | i, none => i
  | .min =>
    match individual, shared with
    | some i, some s => some (Nat.min i s)
    | none, s => s
    | i, none => i

@[req "REQ-29503-6.1.6.3.16-004" "REQ-29503-6.1.6.3.16-006"]
theorem treat_no_clash (t : Treatment) (s : Nat) (ht : t ≠ .overwrite) :
    treat t none (some s) = some s := by
  cases t <;> simp_all [treat]

@[req "REQ-29503-6.1.6.3.16-005" "REQ-29503-6.1.6.3.16-007"]
theorem treat_clash (i s : Nat) :
    treat .max (some i) (some s) = some (Nat.max i s) ∧
      treat .min (some i) (some s) = some (Nat.min i s) := ⟨rfl, rfl⟩

theorem treat_overwrite_absent (i : Option Nat) : treat .overwrite i none = none := rfl

end FiveGLean.TS29503.Data
