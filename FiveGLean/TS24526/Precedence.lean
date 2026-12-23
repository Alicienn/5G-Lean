/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Policy
import FiveGLean.TS24526.Ursp

/-!
# TS 24.526: order of pre-configured and signalled URSP, re-evaluation triggers, IP 3 tuple

The order in which the URSP rule sets and local configuration are tried when only
pre-configured rules apply (4.2.2.2), the events of re-evaluation per device (4.2.2.2 and
4.2.2.3) and the presence bits of the IP 3 tuple traffic descriptor (5.2).
-/

namespace FiveGLean.TS24526

open FiveGLean.Spec

/-! ## The pre-configured URSP of the HPLMN -/

/-- The order with only pre-configured URSP of the HPLMN: the set of the USIM if there is one,
else the one in the ME; its non-default rules, local configuration, its default rule. -/
def stagesPreconfigured (usimHplmn me : Option (List Rule)) : List Stage :=
  stagesUe (preconfiguredInForce usimHplmn me)

@[req "REQ-24526-4.2.2.2-073"]
theorem stagesPreconfigured_usim (u : List Rule) (me : Option (List Rule)) :
    stagesPreconfigured (some u) me = [.rules u, .localConfig, .default u] := rfl

@[req "REQ-24526-4.2.2.2-074" "REQ-24526-4.2.2.2-075" "REQ-24526-4.2.2.2-076"]
theorem stagesPreconfigured_me (m : List Rule) :
    stagesPreconfigured none (some m) = [.rules m, .localConfig, .default m] := rfl

/-! ## A non-subscribed SNPN with credentials from a credentials holder -/

/-- The signalled order: the non-subscribed SNPN's rules, the holder's, local configuration,
and the defaults in the same order. -/
@[req "REQ-24526-4.2.2.2-077" "REQ-24526-4.2.2.2-078" "REQ-24526-4.2.2.2-079"
  "REQ-24526-4.2.2.2-080"]
theorem stagesSnpnHolder_order (nsnpn snpn plmn : List Rule) (h : Bool) :
    stagesSnpnHolder nsnpn snpn plmn h =
      [.rules nsnpn, .rules (if h then snpn else plmn), .localConfig, .default nsnpn,
        .default (if h then snpn else plmn)] := rfl

/-- The pre-configured rules of the credentials holder: those of the subscribed SNPN, or the
HPLMN's in the USIM if present and else in the ME. -/
def holderPreconfigured (holderIsSnpn : Bool) (snpn : List Rule)
    (usimHplmn me : Option (List Rule)) : List Rule :=
  if holderIsSnpn then snpn else preconfiguredInForce usimHplmn me

/-- The order when only pre-configured rules of the non-subscribed SNPN and of the holder
apply. -/
def stagesSnpnPreconfigured (nsnpn : List Rule) (holderIsSnpn : Bool) (snpn : List Rule)
    (usimHplmn me : Option (List Rule)) : List Stage :=
  stagesSnpn nsnpn (holderPreconfigured holderIsSnpn snpn usimHplmn me)

@[req "REQ-24526-4.2.2.2-081" "REQ-24526-4.2.2.2-082" "REQ-24526-4.2.2.2-083"]
theorem preconfigured_snpn_sources (nsnpn snpn : List Rule) (h : Bool)
    (usim me : Option (List Rule)) :
    let holder := holderPreconfigured h snpn usim me
    Stage.rules nsnpn ∈ stagesSnpnPreconfigured nsnpn h snpn usim me ∧
      Stage.rules holder ∈ stagesSnpnPreconfigured nsnpn h snpn usim me ∧
      Stage.localConfig ∈ stagesSnpnPreconfigured nsnpn h snpn usim me := by
  simp [stagesSnpnPreconfigured, stagesSnpn]

/-- The non-default rules of the holder: subscribed SNPN, or HPLMN in the USIM or in the ME. -/
@[req "REQ-24526-4.2.2.2-084" "REQ-24526-4.2.2.2-085" "REQ-24526-4.2.2.2-086"
  "REQ-24526-4.2.2.2-087"]
theorem preconfigured_holder_rules (snpn u m : List Rule) (usim me : Option (List Rule)) :
    holderPreconfigured true snpn usim me = snpn ∧
      holderPreconfigured false snpn (some u) me = u ∧
      holderPreconfigured false snpn none (some m) = m := ⟨rfl, rfl, rfl⟩

/-- The default rules come last, in the same order. -/
@[req "REQ-24526-4.2.2.2-088" "REQ-24526-4.2.2.2-089" "REQ-24526-4.2.2.2-090"
  "REQ-24526-4.2.2.2-091"]
theorem preconfigured_order (nsnpn snpn : List Rule) (h : Bool) (usim me : Option (List Rule)) :
    stagesSnpnPreconfigured nsnpn h snpn usim me =
      [.rules nsnpn, .rules (holderPreconfigured h snpn usim me), .localConfig,
        .default nsnpn, .default (holderPreconfigured h snpn usim me)] := rfl

/-! ## Re-evaluation triggers -/

@[req "REQ-24526-4.2.2.2-092" "REQ-24526-4.2.2.2-093" "REQ-24526-4.2.2.2-094"
  "REQ-24526-4.2.2.2-095"]
theorem ue_triggers_sessions_and_systems :
    [Trigger.periodic, .sessionReleased, .urspUpdated, .interSystemS1ToN1].all
      (Trigger.appliesTo .ue) = true := by decide

@[req "REQ-24526-4.2.2.2-096" "REQ-24526-4.2.2.2-097" "REQ-24526-4.2.2.2-098"
  "REQ-24526-4.2.2.2-099"]
theorem ue_triggers_access_and_slices :
    [Trigger.registeredN1, .wlanChange, .nssaiChanged, .ladnChanged].all
      (Trigger.appliesTo .ue) = true := by decide

@[req "REQ-24526-4.2.2.2-100" "REQ-24526-4.2.2.2-101" "REQ-24526-4.2.2.2-102"]
theorem ue_triggers_backoff_plmn_tai :
    [Trigger.backoffStopped, .plmnChanged, .taiAllowsSnssai].all
      (Trigger.appliesTo .ue) = true := by decide

/-- A 5G-RG or a W-AGF has no WLAN, back-off timer or tracking area triggers. -/
@[req "REQ-24526-4.2.2.3-052" "REQ-24526-4.2.2.3-053" "REQ-24526-4.2.2.3-054"
  "REQ-24526-4.2.2.3-055"]
theorem rg_triggers_sessions_and_systems :
    [Trigger.periodic, .sessionReleased, .urspUpdated, .interSystemS1ToN1].all
      (Trigger.appliesTo .rg) = true ∧ Trigger.appliesTo .rg .wlanChange = false := by decide

@[req "REQ-24526-4.2.2.3-056" "REQ-24526-4.2.2.3-057" "REQ-24526-4.2.2.3-058"
  "REQ-24526-4.2.2.3-059"]
theorem rg_triggers_slices_and_plmn :
    [Trigger.registeredN1, .nssaiChanged, .ladnChanged, .plmnChanged].all
      (Trigger.appliesTo .rg) = true := by decide

/-! ## IP 3 tuple information bitmap (clause 5.2) -/

@[req "REQ-24526-5.2-100" "REQ-24526-5.2-101" "REQ-24526-5.2-102" "REQ-24526-5.2-103"]
theorem IpTuple.address_bits (t : IpTuple) :
    bitOf t.bitmap 0 = t.v4.isSome ∧ bitOf t.bitmap 1 = t.v6.isSome :=
  ⟨t.bits.1, t.bits.2.1⟩

@[req "REQ-24526-5.2-104" "REQ-24526-5.2-105" "REQ-24526-5.2-106" "REQ-24526-5.2-107"]
theorem IpTuple.protocol_and_port_bits (t : IpTuple) :
    bitOf t.bitmap 2 = t.proto.isSome ∧ bitOf t.bitmap 3 = t.port.isSome :=
  ⟨t.bits.2.2.1, t.bits.2.2.2.1⟩

/-- The remote port range bit, and the spare bits 6 to 8 are zero. -/
@[req "REQ-24526-5.2-108" "REQ-24526-5.2-109" "REQ-24526-5.2-110"]
theorem IpTuple.range_and_spare_bits (t : IpTuple) :
    bitOf t.bitmap 4 = t.range.isSome ∧ bitOf t.bitmap 5 = false ∧
      bitOf t.bitmap 6 = false ∧ bitOf t.bitmap 7 = false := by
  refine ⟨t.bits.2.2.2.2, ?_⟩
  unfold IpTuple.bitmap
  generalize t.v4.isSome = a
  generalize t.v6.isSome = b
  generalize t.proto.isSome = c
  generalize t.port.isSome = d
  generalize t.range.isSome = e
  revert a b c d e; decide

end FiveGLean.TS24526
