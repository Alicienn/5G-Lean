/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.212 clause 5.4.1: supported features on Gx

A feature is a bit of one of two feature lists. The client advertises what it supports, the
server answers with the common part, and the session only uses that part.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Features of Feature-List-ID 1 (table 5.4.1.1), in bit order; bit 18 is void. -/
inductive Feature1 where
  | rel8 | rel9 | provAfSignalFlow | rel10 | sponsoredConnectivity | ifom | adc | vsrvcc
  | epcRouted | rsrvcc | netLoc | umch | extendedFilter | trustedWlan | sgwRest | timeBasedUm
  | pendingTransaction | abc | netLocTrustedWlan | fbac | conditionalApnPolicyInfo
  | ranNasCause | cnoUli | pcscfRestorationEnhancement | missionCriticalQcis | resShare
  | exUsage | nbifom | tsc | netLocUntrustedWlan | condPolicyInfo
  deriving DecidableEq, Repr

/-- Bit number in the Feature-List AVP, least significant bit 0. -/
def Feature1.bit : Feature1 → Nat
  | .rel8 => 0 | .rel9 => 1 | .provAfSignalFlow => 2 | .rel10 => 3 | .sponsoredConnectivity => 4
  | .ifom => 5 | .adc => 6 | .vsrvcc => 7 | .epcRouted => 8 | .rsrvcc => 9 | .netLoc => 10
  | .umch => 11 | .extendedFilter => 12 | .trustedWlan => 13 | .sgwRest => 14
  | .timeBasedUm => 15 | .pendingTransaction => 16 | .abc => 17 | .netLocTrustedWlan => 19
  | .fbac => 20 | .conditionalApnPolicyInfo => 21 | .ranNasCause => 22 | .cnoUli => 23
  | .pcscfRestorationEnhancement => 24 | .missionCriticalQcis => 25 | .resShare => 26
  | .exUsage => 27 | .nbifom => 28 | .tsc => 29 | .netLocUntrustedWlan => 30
  | .condPolicyInfo => 31

/-- Features of Feature-List-ID 2 (table 5.4.1.2), in bit order. -/
inductive Feature2 where
  | enhRanNasCause | enbChange | ruleVersioning | multiplePra | condPolicyInfoDefaultQos
  | ruleBoundToDefaultBearer | psDataOff | extendedBwNr | ranSupportInfo | mcVideoQci
  | ueStatusChange | adcAddRedirection | vbclte | mpsForDts | userEquipmentInfoExtension
  | cnHealthMonitor
  deriving DecidableEq, Repr

/-- Bit number in the Feature-List AVP of list 2. -/
def Feature2.bit : Feature2 → Nat
  | .enhRanNasCause => 0 | .enbChange => 1 | .ruleVersioning => 2 | .multiplePra => 3
  | .condPolicyInfoDefaultQos => 4 | .ruleBoundToDefaultBearer => 5 | .psDataOff => 6
  | .extendedBwNr => 7 | .ranSupportInfo => 8 | .mcVideoQci => 9 | .ueStatusChange => 10
  | .adcAddRedirection => 11 | .vbclte => 12 | .mpsForDts => 13
  | .userEquipmentInfoExtension => 14 | .cnHealthMonitor => 15

/-- Features of list 1 that are mandatory in this release. -/
def Feature1.mandatory : Feature1 → Bool
  | .rel8 | .rel9 | .rel10 => true
  | _ => false

/-- The Feature-List AVP value: one bit per supported feature. -/
def featureList (bits : List Nat) : Nat :=
  bits.foldl (fun acc b => acc ||| (1 <<< b)) 0

/-- One Supported-Features AVP instance. -/
structure SupportedFeatures where
  vendorId : Nat
  listId : Nat
  bits : List Nat
  mandatoryFlag : Bool
  deriving DecidableEq, Repr

/-- What a node supports, per feature list. -/
structure Support where
  list1 : List Feature1
  list2 : List Feature2
  deriving DecidableEq, Repr

def Support.isBase (s : Support) : Bool := s.list1.isEmpty && s.list2.isEmpty

/-- The AVPs a node builds: one instance per non-empty feature list, vendor 3GPP, told apart by
the Feature-List-ID; none if only the base functionality is supported. -/
@[req "REQ-29212-5.4.1-006" "REQ-29212-5.4.1-008" "REQ-29212-5.4.1-009"]
def supportedAvps (s : Support) (mandatory : Bool) : List SupportedFeatures :=
  (if s.list1.isEmpty then []
    else [⟨10415, 1, s.list1.map Feature1.bit, mandatory⟩]) ++
  (if s.list2.isEmpty then []
    else [⟨10415, 2, s.list2.map Feature2.bit, mandatory⟩])

theorem supportedAvps_base (s : Support) (m : Bool) (h : s.isBase = true) :
    supportedAvps s m = [] := by
  simp [Support.isBase] at h
  simp [supportedAvps, h.1, h.2]

/-- The CCR of a PCEF: the M bit is cleared when it can interoperate with a Rel-7 PCRF and set
otherwise. -/
@[req "REQ-29212-5.4.1-001" "REQ-29212-5.4.1-011" "REQ-29212-5.4.1-012"]
def ccrFeatures (pcef : Support) (interoperatesWithRel7 : Bool) : List SupportedFeatures :=
  supportedAvps pcef (!interoperatesWithRel7)

/-- The common features, the only ones usable in the session. -/
def Support.common (a b : Support) : Support :=
  { list1 := a.list1.filter (fun f => b.list1.contains f)
    list2 := a.list2.filter (fun f => b.list2.contains f) }

/-- The CCA of a Rel-7 capable PCRF: nothing if the CCR had no Supported-Features AVP, else the
common features with the M bit cleared. The M bit of the CCR does not influence acceptance. -/
@[req "REQ-29212-5.4.1-002" "REQ-29212-5.4.1-013" "REQ-29212-5.4.1-015" "REQ-29212-5.4.1-016"]
def ccaFeatures (ccrHadAvp : Bool) (pcef pcrf : Support) : List SupportedFeatures :=
  if ccrHadAvp then supportedAvps (pcef.common pcrf) false else []

theorem ccaFeatures_absent (p q : Support) : ccaFeatures false p q = [] := rfl

theorem ccaFeatures_optional (h : Bool) (p q : Support) :
    ∀ a ∈ ccaFeatures h p q, a.mandatoryFlag = false := by
  intro a ha
  cases h
  · simp [ccaFeatures] at ha
  · simp only [ccaFeatures, supportedAvps, ite_true, List.mem_append] at ha
    rcases ha with ha | ha <;> split at ha <;> simp at ha <;> subst ha <;> rfl

/-- State of a session once negotiated. Without a Supported-Features AVP both sides behave as
specified in Rel-7: no extension feature is used. -/
@[req "REQ-29212-5.4.1-003" "REQ-29212-5.4.1-014" "REQ-29212-5.4.1-017"]
def negotiateFeatures (ccrHadAvp : Bool) (pcef pcrf : Support) : Support :=
  if ccrHadAvp then pcef.common pcrf else ⟨[], []⟩

/-- A command may use a feature only when it was negotiated. -/
@[req "REQ-29212-5.4.1-004"]
def mayUse1 (negotiated : Support) (f : Feature1) : Bool := negotiated.list1.contains f

theorem mayUse1_both (h : Bool) (p q : Support) (f : Feature1)
    (hu : mayUse1 (negotiateFeatures h p q) f = true) : f ∈ p.list1 ∧ f ∈ q.list1 := by
  cases h
  · simp [mayUse1, negotiateFeatures] at hu
  · simpa [mayUse1, negotiateFeatures, Support.common, List.mem_filter] using hu

/-- A new feature adds AVPs with the M bit cleared which the command ABNF does not require. -/
structure NewAvpRule where
  mBit : Bool
  mandatoryInAbnf : Bool
  deriving DecidableEq, Repr

@[req "REQ-29212-5.4.1-007"]
def NewAvpRule.conforms (r : NewAvpRule) : Bool := !r.mBit && !r.mandatoryInAbnf

/-- Features the NetLoc extensions depend on. -/
def dependsOn : Feature1 → List Feature1
  | .netLocTrustedWlan => [.netLoc, .trustedWlan]
  | .netLocUntrustedWlan => [.netLoc]
  | _ => []

/-- A feature is usable only if the features it depends on are also negotiated. -/
@[req "REQ-29212-5.4.1-024" "REQ-29212-5.4.1-028"]
def usable1 (negotiated : Support) (f : Feature1) : Bool :=
  mayUse1 negotiated f && (dependsOn f).all (mayUse1 negotiated)

/-- Clause the table gives for the behaviour a list 1 feature switches on; `none` where the
table gives none or only says "corresponding clauses" (TimeBasedUM). -/
@[req "REQ-29212-5.4.1-018" "REQ-29212-5.4.1-019" "REQ-29212-5.4.1-020" "REQ-29212-5.4.1-023"]
def featureClause1 : Feature1 → Option String
  | .provAfSignalFlow => some "4.5.18"
  | .sponsoredConnectivity => some "4.5.20"
  | .ifom => some "4a.5.7.3"
  | .netLoc => some "4.5.22"
  | .umch => some "4.5.17.6"
  | .cnoUli => some "B.3.16"
  | .resShare => some "4.5.5.11"
  | .tsc => some "4.5.2.8"
  | _ => none

/-- The rows of list 1 pointing to a clause of this specification or of its annexes. -/
@[req "REQ-29212-5.4.1-021" "REQ-29212-5.4.1-022" "REQ-29212-5.4.1-025" "REQ-29212-5.4.1-026"]
theorem featureClause1_rows :
    featureClause1 .netLoc = some "4.5.22" ∧ featureClause1 .umch = some "4.5.17.6" ∧
    featureClause1 .cnoUli = some "B.3.16" ∧ featureClause1 .resShare = some "4.5.5.11" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Clause of a list 2 feature. -/
@[req "REQ-29212-5.4.1-029" "REQ-29212-5.4.1-030" "REQ-29212-5.4.1-031" "REQ-29212-5.4.1-032"]
def featureClause2 : Feature2 → Option String
  | .multiplePra => some "B.3.17"
  | .ruleBoundToDefaultBearer => some "4.5.5.13"
  | .psDataOff => some "4.5.29"
  | .ueStatusChange => some "4.5.31"
  | _ => none

@[req "REQ-29212-5.4.1-027"]
theorem featureClause1_tsc : featureClause1 .tsc = some "4.5.2.8" := rfl

end FiveGLean.TS29212
