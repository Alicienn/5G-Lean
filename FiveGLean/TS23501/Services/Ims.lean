/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.CIoT.RateControl

/-!
# TS 23.501: IMS voice and SMS (clauses 5.16.3.2 to 5.16.3.11)
-/

namespace FiveGLean.TS23501.Services

open FiveGLean.Spec

/-! ## Clauses 5.16.3.2 to 5.16.3.4: the indication and P-CSCF addresses -/

/-- What the AMF knows when indicating IMS voice over PS support. -/
structure ImsVoiceContext where
  /-- A local condition allowing voice over 3GPP access (radio capability and
  fallback possibilities). -/
  radioCanCarryVoice : Bool
  /-- The serving PLMN has a roaming agreement for IMS voice with the HPLMN, or
  the UE is not roaming. -/
  agreement : Bool
  /-- A voice QoS Flow can be provided over N3IWF/TNGF. -/
  non3GppVoice : Bool
  deriving DecidableEq, Repr

/-- The indications sent at registration, over 3GPP and non-3GPP access. -/
@[req "REQ-23501-5.16.3.2-001" "REQ-23501-5.16.3.2-003" "REQ-23501-5.16.3.2-004"
  "REQ-23501-5.16.3.2-005"]
def indication (c : ImsVoiceContext) : Bool × Bool :=
  (c.radioCanCarryVoice && c.agreement, c.non3GppVoice && c.agreement)

@[req "REQ-23501-5.16.3.2-007"]
theorem non3Gpp_indication_needs_voice (c) (h : (indication c).2 = true) :
    c.non3GppVoice = true := by
  simp only [indication, Bool.and_eq_true] at h
  exact h.1

theorem indication_needs_agreement (c) (h : c.agreement = false) : indication c = (false, false) := by
  simp [indication, h]

/-- A voice capable UE uses the indication in domain selection, and for the
choice between N3IWF/TNGF and ePDG. -/
@[req "REQ-23501-5.16.3.2-002" "REQ-23501-5.16.3.2-006"]
def useIndication (voiceCapable indicated : Bool) : Bool := voiceCapable && indicated

/-- "Homogeneous Support of IMS Voice over PS Sessions": the AMF tells the UDM
at UECM registration and update; T-ADS uses it. -/
@[req "REQ-23501-5.16.3.3-001" "REQ-23501-5.16.3.3-002" "REQ-23501-5.16.3.3-003"
  "REQ-23501-5.16.3.3-004"]
def homogeneousSupport (supportPerArea : List Bool) : Option Bool :=
  if supportPerArea.all id then some true
  else if supportPerArea.all (!·) then some false
  else none

theorem homogeneous_true (l) (h : ∀ x ∈ l, x = true) : homogeneousSupport l = some true := by
  have : l.all id = true := by rw [List.all_eq_true]; simpa using h
  simp [homogeneousSupport, this]

/-- The SMF sends the P-CSCF addresses transparently through the AMF (and the
V-SMF in home routed), locally configured or discovered. -/
@[req "REQ-23501-5.16.3.4-001" "REQ-23501-5.16.3.4-002" "REQ-23501-5.16.3.4-003"]
def pcscfAddresses (configured discovered : List Nat) : List Nat :=
  if configured.isEmpty then discovered else configured

/-! ## Clause 5.16.3.11: P-CSCF selection -/

/-- The factors of the choice. -/
@[req "REQ-23501-5.16.3.11-003" "REQ-23501-5.16.3.11-004" "REQ-23501-5.16.3.11-005"
  "REQ-23501-5.16.3.11-006"]
structure PcscfCandidate where
  address : Nat
  available : Bool
  snssai : Nat
  dnn : Nat
  distanceToUpf : Nat
  accessTypes : List Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.16.3.11-007" "REQ-23501-5.16.3.11-008" "REQ-23501-5.16.3.11-009"
  "REQ-23501-5.16.3.11-010"]
def selectPcscf (cs : List PcscfCandidate) (snssai dnn access : Nat) : Option PcscfCandidate :=
  Slicing.chooseByLoad (·.distanceToUpf)
    (cs.filter fun c => c.available && c.snssai == snssai && c.dnn == dnn &&
      c.accessTypes.contains access)

/-- Selection is used for IMS sessions; FQDNs from the NRF or configuration are
resolved into addresses for the response. -/
@[req "REQ-23501-5.16.3.11-001" "REQ-23501-5.16.3.11-002" "REQ-23501-5.16.3.11-011"]
def resolve (dns : Nat → List Nat) (fqdns : List Nat) : List Nat := fqdns.flatMap dns

/-! ## Clauses 5.16.3.5 to 5.16.3.7: domain selection -/

/-- The inputs of the UE's access domain selection. -/
@[req "REQ-23501-5.16.3.5-001" "REQ-23501-5.16.3.5-002" "REQ-23501-5.16.3.5-003"
  "REQ-23501-5.16.3.5-004"]
structure DomainSelection where
  imsRegistered : Bool
  imsVoiceIndicated : Bool
  voiceCentric : Bool
  imsVoiceCapable : Bool
  dualRegistration : Bool
  psDataOff : Bool
  voiceExempt : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.16.3.5-005" "REQ-23501-5.16.3.5-006" "REQ-23501-5.16.3.5-007"
  "REQ-23501-5.16.3.5-008"]
def psVoiceUsable (d : DomainSelection) : Bool :=
  d.imsRegistered && d.imsVoiceIndicated && d.imsVoiceCapable && (!d.psDataOff || d.voiceExempt)

/-- A UE attempts Initial Registration in 5GC so that originating calls can
select a domain; a voice centric one keeps voice possible, and does not camp on
a 5GC-only cell when it cannot get voice in 5GS. -/
@[req "REQ-23501-5.16.3.5-009" "REQ-23501-5.16.3.5-010" "REQ-23501-5.16.3.5-011"]
def mayCamp (voiceCentric epcCapable voiceIn5gs cellOnly5gc : Bool) : Bool :=
  !(voiceCentric && epcCapable && !voiceIn5gs && cellOnly5gc)

theorem mayCamp_data_centric (e v o) : mayCamp false e v o = true := rfl

/-- What the AMF returns to a T-ADS query. -/
@[req "REQ-23501-5.16.3.6-001" "REQ-23501-5.16.3.6-002" "REQ-23501-5.16.3.6-003"
  "REQ-23501-5.16.3.6-004"]
structure TadsInfo where
  imsVoice3Gpp : Bool
  imsVoiceWlan : Bool
  lastRadioContact : Nat
  access : Nat
  rat : Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.16.3.6-005" "REQ-23501-5.16.3.6-006"]
def queryTads (detached : Bool) (info : TadsInfo) : Option TadsInfo :=
  if detached then none else some info

/-- A UE configured for IMS voice sends its usage setting; 5GC IMS voice UEs
capable of EPS support it in EPC too. -/
@[req "REQ-23501-5.16.3.7-001" "REQ-23501-5.16.3.7-002"]
def usageSetting (configuredForImsVoice voiceCentric : Bool) : Option Bool :=
  if configuredForImsVoice then some voiceCentric else none

/-! ## Clause 5.16.3.8: SMS -/

/-- HPLMN preferences for SMS over IP. -/
@[req "REQ-23501-5.16.3.8.1-001" "REQ-23501-5.16.3.8.1-002" "REQ-23501-5.16.3.8.1-003"
  "REQ-23501-5.16.3.8.1-004"]
inductive SmsPreference where
  | neverOverIp
  | preferOverIp
  deriving DecidableEq, Repr

@[req "REQ-23501-5.16.3.8.2-001"]
def smsOverNas (p : SmsPreference) (ipDeliveryPossible : Bool) : Bool :=
  p == .neverOverIp || !ipDeliveryPossible

theorem sms_never_ip (b) : smsOverNas .neverOverIp b = true := rfl

/-! ## Clause 5.16.3.10: EPS or RAT fallback -/

inductive Fallback where
  | redirectEps
  | handoverEps
  | redirectEutra5gc
  | handoverEutra5gc
  deriving DecidableEq, Repr

/-- When the NG-RAN is asked for a voice QoS Flow it may reject and trigger a
fallback, depending on UE capabilities, N26, configuration and radio. -/
@[req "REQ-23501-5.16.3.10-001" "REQ-23501-5.16.3.10-002" "REQ-23501-5.16.3.10-003"
  "REQ-23501-5.16.3.10-004"]
def fallbackFor (toEps n26 handoverCapable : Bool) : Fallback :=
  match toEps, handoverCapable && n26 with
  | true, true => .handoverEps
  | true, false => .redirectEps
  | false, true => .handoverEutra5gc
  | false, false => .redirectEutra5gc

@[req "REQ-23501-5.16.3.10-005" "REQ-23501-5.16.3.10-006"]
theorem fallback_handover_needs_n26 (e n h) (hh : fallbackFor e n h = .handoverEps) :
    n = true := by
  unfold fallbackFor at hh
  split at hh <;> simp_all

/-- An ongoing voice session is not impacted by the indicator becoming
unsupported; after fallback the eNB may give idle priorities towards NR and
hand over back once the call ends. -/
@[req "REQ-23501-5.16.3.10-007" "REQ-23501-5.16.3.10-008" "REQ-23501-5.16.3.10-009"]
def keepOngoingSession (ongoing _supported : Bool) : Bool := ongoing

end FiveGLean.TS23501.Services
