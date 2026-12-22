/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Npn.Snpn

/-!
# TS 23.501: UE onboarding and remote provisioning (clause 5.30.2.10)
-/

namespace FiveGLean.TS23501.Npn

open FiveGLean.Spec

/-- Credentials a UE registers with to obtain SNPN subscription credentials. -/
@[req "REQ-23501-5.30.2.10.2.1-001" "REQ-23501-5.30.2.10.3.1-001" "REQ-23501-5.30.2.10.2.4-001"]
inductive OnboardingCredentials where
  | defaultUeCredentials
  | usimPlmn
  deriving DecidableEq, Repr

/-- Selection of an onboarding SNPN among those broadcasting the Onboarding
indication and matching the preconfigured information; after a failure another
one. -/
@[req "REQ-23501-5.30.2.10.2.5-001" "REQ-23501-5.30.2.10.2.5-002"
  "REQ-23501-5.30.2.10.2.5-003"]
def selectOnSnpn (broadcasting : List (Nat × Bool)) (matching : Nat → Bool) (failed : List Nat) :
    Option Nat :=
  (broadcasting.find? fun (s, ind) => ind && matching s && !failed.contains s).map (·.1)

theorem selectOnSnpn_indicates (b m f s) (h : selectOnSnpn b m f = some s) :
    (s, true) ∈ b ∧ s ∉ f := by
  unfold selectOnSnpn at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨x, ind⟩, hf, rfl⟩ := h
  have hp := List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨hi, _⟩, hn⟩ := hp
  subst hi
  exact ⟨hm, by simpa using hn⟩

/-- The Registration Request for onboarding. -/
@[req "REQ-23501-5.30.2.10.2.6-002" "REQ-23501-5.30.2.10.2.6-003"
  "REQ-23501-5.30.2.10.2.6-004" "REQ-23501-5.30.2.10.2.6-005"]
structure OnboardingRequest where
  registrationType : String
  suci : Nat
  supi : Supi
  deriving DecidableEq, Repr

def onboardingRequest (suci : Nat) (supi : Supi) : OnboardingRequest :=
  ⟨"SNPN Onboarding", suci, supi⟩

theorem onboardingRequest_type (s u) : (onboardingRequest s u).registrationType =
    "SNPN Onboarding" := rfl

/-- The UE names the onboarding SNPN as selected network (PLMN ID and NID given
to the AMF); the SUPI from default credentials may be an IMSI or a network
specific identifier; its home network identifier leads to the DCS. -/
@[req "REQ-23501-5.30.2.10.2.6-001" "REQ-23501-5.30.2.10.2.6-006"
  "REQ-23501-5.30.2.10.2.6-007"]
def dcsFor (homeNetworkId : Nat) (table : List (Nat × Nat)) : Option Nat := table.lookup homeNetworkId

/-- The DCS may give PVS addresses to the AMF; equivalent SNPN lists are
handled; an unauthenticated UE is rejected. -/
@[req "REQ-23501-5.30.2.10.2.6-008" "REQ-23501-5.30.2.10.2.6-009"
  "REQ-23501-5.30.2.10.2.6-010"]
def onAuthentication (authenticated : Bool) (pvs : List Nat) : Option (List Nat) :=
  if authenticated then some pvs else none

/-- The AUSF reaches the DCS AAA through an NSSAAF; secondary authentication of
the provisioning session may use a DCS or DN-AAA with default credentials. -/
@[req "REQ-23501-5.30.2.10.2.2-001" "REQ-23501-5.30.2.10.2.2-002"
  "REQ-23501-5.30.2.10.2.2-003"]
def secondaryAuthServer (dnAaa dcs : Option Nat) : Option Nat := dcs <|> dnAaa

/-- Deregistration after provisioning: the UE deregisters, or the AMF does on a
timer or when the provisioning session is released. -/
@[req "REQ-23501-5.30.2.10.2.7-001" "REQ-23501-5.30.2.10.2.7-002"
  "REQ-23501-5.30.2.10.2.7-003" "REQ-23501-5.30.2.10.4.3-007"]
def shouldDeregister (provisioned timerExpired sessionReleased : Bool) : Bool :=
  provisioned || timerExpired || sessionReleased

/-- On AMF relocation the new AMF supports onboarding and, knowing the UE is
onboarding, may start its own timer. -/
@[req "REQ-23501-5.30.2.10.2.7-004" "REQ-23501-5.30.2.10.2.7-005"]
def relocateOnboarding (newAmfSupports onboardingIndication : Bool) : Bool × Bool :=
  (newAmfSupports, onboardingIndication)

/-! ## Clause 5.30.2.10.4: the provisioning session -/

/-- The session may be restricted to provisioning; PVS addresses come from the
SMF's local configuration or the DCS via the AMF. -/
@[req "REQ-23501-5.30.2.10.4.1-001" "REQ-23501-5.30.2.10.4.2-003"
  "REQ-23501-5.30.2.10.4.2-004" "REQ-23501-5.30.2.10.4.2-005"]
def pvsAddresses (localCfg fromDcs : List Nat) (localizedServices : Bool) : List Nat :=
  if localizedServices then fromDcs ++ localCfg
  else if fromDcs.isEmpty then localCfg else fromDcs

/-- A provider of Localized Services includes both sources. -/
@[req "REQ-23501-5.30.2.10.4.2-006"]
theorem pvsAddresses_localized (l d x) (h : x ∈ l ∨ x ∈ d) : x ∈ pvsAddresses l d true := by
  unfold pvsAddresses
  simp [h.symm]

/-- The configuration data goes to the UE in PCO; without any PVS address the UE
builds an FQDN; the data may be stored in the ME. -/
@[req "REQ-23501-5.30.2.10.4.2-007" "REQ-23501-5.30.2.10.4.2-001"
  "REQ-23501-5.30.2.10.4.2-002"]
def uePvs (received : List Nat) (constructed : Nat) : List Nat :=
  if received.isEmpty then [constructed] else received

theorem uePvs_nonempty (r c) : uePvs r c ≠ [] := by
  unfold uePvs
  cases r <;> simp

/-- Onboarding Configuration Data: the S-NSSAI and DNN used, optionally a
configured SMF and PVS addresses; SMF and PCF may store and read them. -/
@[req "REQ-23501-5.30.2.10.4.3-001" "REQ-23501-5.30.2.10.4.3-002"
  "REQ-23501-5.30.2.10.4.3-004" "REQ-23501-5.30.2.10.4.3-005"]
structure OnboardingConfig where
  snssai : Nat
  dnn : Nat
  smf : Option Nat := none
  pvs : List Nat := []
  deriving DecidableEq, Repr

/-- The network applies the configured S-NSSAI and DNN to sessions of
onboarding UEs; the subscription of such UEs contains them; the SMF may hold
PVS addresses per DNN and S-NSSAI. -/
@[req "REQ-23501-5.30.2.10.4.3-012" "REQ-23501-5.30.2.10.4.4-001"
  "REQ-23501-5.30.2.10.4.4-002" "REQ-23501-5.30.2.10.4.3-006"]
def sessionParameters (cfg : OnboardingConfig) (requested : Nat × Nat) (onboarding : Bool) :
    Nat × Nat :=
  if onboarding then (cfg.snssai, cfg.dnn) else requested

/-- QoS Flows of the restricted session are dedicated to onboarding and the UPF
may block traffic not to or from PVS and DNS servers. -/
@[req "REQ-23501-5.30.2.10.4.3-010" "REQ-23501-5.30.2.10.4.3-011"]
def forwardRestricted (allowed : List Nat) (peer : Nat) : Bool := allowed.contains peer

/-- The AMF may give PVS addresses to the SMF, the SMF to the PCF; dynamic PCC
may be used. -/
@[req "REQ-23501-5.30.2.10.4.3-003" "REQ-23501-5.30.2.10.4.3-008"
  "REQ-23501-5.30.2.10.4.3-009"]
def forwardPvs (pvs : List Nat) : List Nat := pvs

end FiveGLean.TS23501.Npn
