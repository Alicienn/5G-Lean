import FiveGLean.TS29503.OpsEe
import FiveGLean.TS29503.OpsPp
import FiveGLean.TS29503.OpsSdm
import FiveGLean.TS29503.OpsUecm

/-!
# TS 29.503: recovered sentences that the generated tables do not carry

Error causes of notifications and custom operations (which have no `Operation`
table), the meaning of some query parameters and the success answers named by
the procedures of clause 5.6.
-/

namespace FiveGLean.TS29503.Recovered

open FiveGLean.Spec FiveGLean.TS29518.Api FiveGLean.TS29503

/-- Causes of the data change notification of clause 6.2.4.2. -/
@[req "REQ-29503-6.2.4.2.2-004"]
def notificationCauses : List (Nat × String) := [(404, "CONTEXT_NOT_FOUND")]

/-- Causes of the identifier deconcealment of clause 6.10.4.2. -/
@[req "REQ-29503-6.10.4.2.2-005" "REQ-29503-6.10.4.2.2-006" "REQ-29503-6.10.4.2.2-007"
  "REQ-29503-6.10.4.2.2-008"]
def deconcealCauses : List (Nat × String) :=
  [(403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER"), (403, "INVALID_SCHEME_OUTPUT"),
   (404, "USER_NOT_FOUND"), (501, "UNSUPPORTED_PROTECTION_SCHEME")]

/-- Causes of the refusal to modify an event exposure subscription. -/
@[req "REQ-29503-6.4.3.3.2.2-008" "REQ-29503-6.4.3.3.2.2-009"]
def eeModificationCauses : List (Nat × String) :=
  [(403, "MODIFICATION_NOT_ALLOWED"), (403, "MUTING_EXC_INSTR_NOT_ACCEPTED")]

/-- The `disaster-roaming-ind` query parameter: absent means false. -/
def disasterRoamingApplied (ind : Option Bool) : Bool := ind.getD false

/-- Meaning of the disaster roaming indicator on the NSSAI retrieval. -/
@[req "REQ-29503-6.1.3.2.3.1-008" "REQ-29503-6.1.3.2.3.1-009"]
theorem disasterRoaming_nssai :
    ("disaster-roaming-ind", "O") ∈ Sdm.c6_1_3_2_3_1.query ∧
      disasterRoamingApplied (some true) = true ∧ disasterRoamingApplied none = false := by
  decide

/-- Meaning of the disaster roaming indicator on the access and mobility data
retrieval. -/
@[req "REQ-29503-6.1.3.5.3.1-012" "REQ-29503-6.1.3.5.3.1-013"]
theorem disasterRoaming_amData :
    ("disaster-roaming-ind", "O") ∈ Sdm.c6_1_3_5_3_1.query ∧
      disasterRoamingApplied (some true) = true ∧ disasterRoamingApplied (some false) = false := by
  decide

/-- Meaning of the disaster roaming indicator on the SMF selection data
retrieval. -/
@[req "REQ-29503-6.1.3.6.3.1-008" "REQ-29503-6.1.3.6.3.1-009"]
theorem disasterRoaming_smfSelection :
    ("disaster-roaming-ind", "O") ∈ Sdm.c6_1_3_6_3_1.query ∧
      disasterRoamingApplied (some true) = true ∧ disasterRoamingApplied none = false := by
  decide

/-- Meaning of the disaster roaming indicator on the session management data
retrieval. -/
@[req "REQ-29503-6.1.3.8.3.1-016" "REQ-29503-6.1.3.8.3.1-017"]
theorem disasterRoaming_smData :
    ("disaster-roaming-ind", "O") ∈ Sdm.c6_1_3_8_3_1.query ∧
      disasterRoamingApplied (some true) = true ∧ disasterRoamingApplied none = false := by
  decide

/-- Meaning of the disaster roaming indicator on the multiple data set
retrieval. -/
@[req "REQ-29503-6.1.3.11.3.1-011" "REQ-29503-6.1.3.11.3.1-012"]
theorem disasterRoaming_dataSets :
    ("disaster-roaming-ind", "O") ∈ Sdm.c6_1_3_11_3_1.query ∧
      disasterRoamingApplied (some true) = true ∧ disasterRoamingApplied none = false := by
  decide

/-- The data sets that condition a query parameter of the multiple data set
retrieval. -/
inductive DataSet
  | accessAndMobility
  | smfSelection
  | sessionManagement
  | userConsent
  | other
  deriving DecidableEq, Repr

/-- The data sets that allow a query parameter; `none` when the parameter is not
tied to the requested data sets. -/
@[req "REQ-29503-6.1.3.11.3.1-010" "REQ-29503-6.1.3.11.3.1-013" "REQ-29503-6.1.3.11.3.1-014"]
def enablingDataSets (parameter : String) : Option (List DataSet) :=
  match parameter with
  | "adjacent-plmns" => some [.accessAndMobility]
  | "disaster-roaming-ind" => some [.accessAndMobility, .smfSelection, .sessionManagement]
  | "single-nssai" | "dnn" => some [.sessionManagement]
  | "uc-purpose" => some [.userConsent]
  | _ => none

/-- A query parameter may be sent when one of its data sets is requested. -/
@[req "REQ-29503-6.1.3.11.3.1-015" "REQ-29503-6.1.3.11.3.1-016"]
def parameterAllowed (requested : List DataSet) (parameter : String) : Bool :=
  match enablingDataSets parameter with
  | some sets => sets.any requested.contains
  | none => true

/-- The DNN and the user consent purpose are tied to their data sets. -/
theorem parameterAllowed_dnn_uc :
    parameterAllowed [.accessAndMobility] "dnn" = false ∧
      parameterAllowed [.sessionManagement] "dnn" = true ∧
      parameterAllowed [.sessionManagement] "uc-purpose" = false := by
  decide

/-- The `ue-id-ind` query parameter: UE identifiers are required only when it is
true. -/
def ueIdentifiersRequired (ind : Option Bool) : Bool := ind.getD false

/-- Meaning of the UE identifier indication. -/
@[req "REQ-29503-6.1.3.20.3.1-007" "REQ-29503-6.1.3.20.3.1-008"]
theorem ueIdentifiers_meaning :
    ("ue-id-ind", "C") ∈ Sdm.c6_1_3_20_3_1.query ∧
      ueIdentifiersRequired (some true) = true ∧ ueIdentifiersRequired none = false := by
  decide

/-- Whether the GPSI list must be present in a multiple identifier translation. -/
@[req "REQ-29503-6.1.3.33.3.1-009"]
def gpsiListRequired (supiListPresent translationSupported : Bool) : Bool :=
  !supiListPresent || !translationSupported

/-- Without the translation feature the GPSI list is always required. -/
theorem gpsiListRequired_unsupported (supiList : Bool) :
    gpsiListRequired supiList false = true := by
  simp [gpsiListRequired]

/-- Whether the UDM unsubscribes the SMF event subscriptions when the SMF
deregisters. -/
@[req "REQ-29503-6.2.3.5.2.2-010"]
def udmUnsubscribesSmfEvents (implicitlyRemoved : Option Bool) : Bool :=
  implicitlyRemoved != some true

/-- Subscriptions that the SMF already removed are not unsubscribed again. -/
theorem removed_not_unsubscribed :
    ("smf-events-implicitly-unsubscribed", "C") ∈ Uecm.c6_2_3_5_2_2.query ∧
      udmUnsubscribesSmfEvents (some true) = false := by
  decide

/-- Success answer of the parameter provisioning update. -/
@[req "REQ-29503-5.6.2.2.2-011"]
theorem ppUpdate_answer : Pp.c6_5_3_2_3_1.answers 204 = true := by decide

/-- Success answer of the update of a per AF provisioning data entry. -/
@[req "REQ-29503-5.6.2.2.5-010"]
theorem ppEntryUpdate_answer : Pp.c6_5_3_4_3_1.answers 204 = true := by decide

/-- Success answer of the deletion of a per AF provisioning data entry. -/
@[req "REQ-29503-5.6.2.4.3-010"]
theorem ppEntryDelete_answer : Pp.c6_5_3_4_3_2.answers 204 = true := by decide

/-- Success answer of the retrieval of a per AF provisioning data entry. -/
@[req "REQ-29503-5.6.2.5.3-010"]
theorem ppEntryGet_answer :
    Pp.c6_5_3_4_3_3.answers 200 = true ∧ ("PpDataEntry", 200) ∈ Pp.c6_5_3_4_3_3.responses := by
  decide

end FiveGLean.TS29503.Recovered
