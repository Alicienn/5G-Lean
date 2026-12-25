/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Ident
import FiveGLean.TS24501.MM.UpdReject

/-!
# TS 24.501 clauses 5.5.1.2.5 and 5.5.1.3.5: what the REGISTRATION REJECT carries

`Reg.Reject.plan` and `Upd.Reject.decide` choose the cause and the IEs of a
rejection. This module gives the values that those IEs carry (`content`), and
computes from separate facts the conditions that `NetInput` receives as one
flag.
-/

namespace FiveGLean.TS24501.MM.RejectContent

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject
open FiveGLean.TS24501.MM.Upd.Reject (NetCtx NetDecision AtcIe)
open FiveGLean.TS24501.MM.Ident (IdType)

/-! ## The conditions -/

/-- A default S-NSSAI of the subscription. -/
structure DefaultSlice where
  notAllowed : Bool := false
  subjectToNssaa : Bool := false
  nssaaFailedOrRevoked : Bool := false
  deriving DecidableEq, Repr

/-- The conditions a) and b) of the cause #62. `reauthForRequestedDefault` is
the decision of the network, based on local policy, to start the slice
specific re-authentication for a requested default S-NSSAI. -/
def noNetworkSlices (allRequestedRejected ueSupportsNssaa : Bool) (defaults : List DefaultSlice)
    (reauthForRequestedDefault : Bool) : Bool :=
  allRequestedRejected &&
    if ueSupportsNssaa then
      defaults.all (·.notAllowed)
        || (defaults.all (·.nssaaFailedOrRevoked) && !reauthForRequestedDefault)
    else defaults.all fun d => d.notAllowed || d.subjectToNssaa

/-- Operator determined barring, in NB-N1 mode. -/
def odbBarring (nbN1Mode rejectedForBarring : Bool) : Bool := nbN1Mode && rejectedForBarring

/-- The UE is where the network is not allowed to operate, on a satellite cell
or on a cell that applies satellite features for a UE indicating NonSATLSP. -/
def locationRejects (viaSatellite selectedFeaturesCell nonSatlspIndicated notAllowedThere : Bool) :
    Bool :=
  (viaSatellite || (selectedFeaturesCell && nonSatlspIndicated)) && notAllowedThere

/-- A request with a CAA-level UAV ID from a UE that may not use UAS services. -/
def uavRejects (requestHasCaaUavId uasAllowed : Bool) : Bool := requestHasCaaUavId && !uasAllowed

/-- A registration for disaster roaming that the AMF does not provide for the
PLMN with disaster condition. -/
def disasterRejects (forDisasterRoaming supportedForPlmn : Bool) : Bool :=
  forDisasterRoaming && !supportedForPlmn

/-- The N3IWF or TNGF is incompatible with the allowed NSSAI, the UE supports
slice-based selection and the AMF chooses to reject. -/
def accessNodeRejects (non3gppAccess incompatible ueSupportsSelection amfRejects : Bool) : Bool :=
  non3gppAccess && incompatible && ueSupportsSelection && amfRejects

/-- The conditions a), b) and c) of the access technology utilization control. -/
def atcRejects (ueSupportsAtuc operatorApplies secureExchange : Bool) : Bool :=
  ueSupportsAtuc && operatorApplies && secureExchange

/-- A UE supporting MINT in a location where the disaster condition no longer
applies. -/
def mintDisasterOver (ueSupportsMint disasterNoLongerApplicable : Bool) : Bool :=
  ueSupportsMint && disasterNoLongerApplicable

/-! ## The content of the message -/

/-- The values that the AMF has for the IEs. -/
structure Values where
  /-- The back-off value assigned to T3346. -/
  t3346 : TimerValue
  /-- The S-NSSAIs of the requested NSSAI. -/
  requested : List Bytes
  /-- The rejection cause the AMF determines for a rejected S-NSSAI. -/
  causeOf : Bytes → NssaiCause
  /-- The mapped S-NSSAI of an S-NSSAI. -/
  mapped : Bytes → Option Bytes
  /-- The requested S-NSSAIs for which the maximum number of UEs is reached. -/
  maxUes : List Bytes
  maxUesBackoff : TimerValue
  cagList : Bytes
  /-- The cause chosen by operator policy for a UE not supporting CAG. -/
  nonCagCause : { c : Nat // c ≠ 76 }
  disasterReturnWait : Bytes

/-- The IEs of the REGISTRATION REJECT. -/
structure Content where
  cause : Nat
  integrityProtected : Bool
  t3346 : Option TimerValue
  nssaiIe : Option NssaiIe
  rejected : List RejectedSnssai
  mapped : List Bytes
  cag : Option (CagIe × Bytes)
  deriving DecidableEq, Repr

/-- The entry of the rejected NSSAI for an S-NSSAI. -/
def rejectedOne (p : NetPlan) (v : Values) (s : Bytes) : RejectedSnssai :=
  if p.maxUesIe && v.maxUes.contains s then
    { snssai := s, cause := .maxUesReached,
      backoff := if p.backoffInIe then some v.maxUesBackoff else none }
  else { snssai := s, cause := v.causeOf s }

/-- All requested S-NSSAIs for #62, otherwise those at their maximum. -/
def rejectedList (p : NetPlan) (v : Values) : List RejectedSnssai :=
  if p.allRequestedRejected then v.requested.map (rejectedOne p v)
  else if p.maxUesIe then (v.requested.filter v.maxUes.contains).map (rejectedOne p v)
  else []

/-- The message of a plan. -/
def content (p : NetPlan) (v : Values) : Content :=
  { cause := if p.asClause5_5_1_2_8_j then v.nonCagCause.1 else p.cause
    integrityProtected := p.integrityProtected
    t3346 := if p.assignT3346 then some v.t3346 else none
    nssaiIe := p.rejectedNssaiIe
    rejected := rejectedList p v
    mapped :=
      if p.mappedSnssai then (rejectedList p v).filterMap fun r => v.mapped r.snssai else []
    cag := p.cagIe.map fun ie => (ie, v.cagList) }

theorem rejectedOne_snssai (p : NetPlan) (v : Values) (s : Bytes) :
    (rejectedOne p v s).snssai = s := by
  unfold rejectedOne
  split <;> rfl

private theorem ite_ind {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop} (ha : P a) (hb : P b) :
    P (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- What every plan shares: the IEs of the maximum number of UEs and the mapped
S-NSSAIs. -/
def Shared (i : NetInput) (mu : Bool) (o : Option NetPlan) : Prop := ∀ p, o = some p →
    p.maxUesIe = mu ∧ p.backoffInIe = (mu && i.includeBackoff)
      ∧ (mu = true → p.rejectedNssaiIe = some .extendedRejectedNssai)
      ∧ (p.rejectedNssaiIe = some .extendedRejectedNssai → i.mappedSnssaiRequired = true → p.mappedSnssai = true)

theorem plan_shared (i : NetInput) :
    Shared i (i.ueSupportsExtendedRejectedNssai && i.maxUesReached) (plan i) := by
  unfold plan
  extract_lets sat mu ie base
  have h1 : base.maxUesIe = mu := rfl
  have h2 : base.backoffInIe = (mu && i.includeBackoff) := rfl
  have h3 : mu = true → base.rejectedNssaiIe = some .extendedRejectedNssai := by
    intro h; simp [base, ie, h]
  have h4 : base.rejectedNssaiIe = some .extendedRejectedNssai → i.mappedSnssaiRequired = true →
      base.mappedSnssai = true := by
    cases h : mu <;> simp [base, ie, h]
  have hmu : (i.ueSupportsExtendedRejectedNssai && i.maxUesReached) = mu := rfl
  clear_value base
  rw [hmu]
  repeat' apply ite_ind (P := Shared i mu)
  all_goals (try cases i.otherCause)
  all_goals intro p h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨h1, h2, h3, h4⟩)
    | (cases h
       refine ⟨h1, h2, fun hm => ?_, fun hie hm => ?_⟩
       · have he : i.ueSupportsExtendedRejectedNssai = true := by
           rw [← hmu, Bool.and_eq_true] at hm; exact hm.1
         simp [he, nssaiIe]
       · have he : i.ueSupportsExtendedRejectedNssai = true := by
           cases hx : i.ueSupportsExtendedRejectedNssai <;> simp_all [nssaiIe]
         simp [he, hm])

/-! ## Initial registration (clause 5.5.1.2.5) -/

variable (v : Values)

/-- General NAS level congestion control: #22 and a value for T3346. -/
@[req "REQ-24501-5.5.1.2.5-002"]
theorem initial_congestion :
    ∃ p, plan { generalCongestion := true } = some p ∧ (content p v).cause = 22
      ∧ (content p v).t3346 = some v.t3346 := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- Operator determined barring in NB-N1 mode: #22 and a value for T3346. -/
@[req "REQ-24501-5.5.1.2.5-004"]
theorem initial_odb (nbN1 barred : Bool) (h1 : nbN1 = true) (h2 : barred = true) :
    ∃ p, plan { nbN1OperatorBarring := odbBarring nbN1 barred } = some p ∧ (content p v).cause = 22
      ∧ (content p v).t3346 = some v.t3346 := by
  subst h1 h2; exact ⟨_, rfl, rfl, rfl⟩

/-- No network slices available: #62, with all the requested S-NSSAIs in the
rejected NSSAI. -/
@[req "REQ-24501-5.5.1.2.5-007" "REQ-24501-5.5.1.2.5-008"]
theorem initial_noNetworkSlices (all nssaa reauth : Bool) (defaults : List DefaultSlice)
    (h : noNetworkSlices all nssaa defaults reauth = true) :
    ∃ p, plan { noNetworkSlices := noNetworkSlices all nssaa defaults reauth } = some p
      ∧ (content p v).cause = 62
      ∧ (content p v).rejected.map (·.snssai) = v.requested := by
  rw [h]
  refine ⟨_, rfl, rfl, ?_⟩
  simp [content, rejectedList, Function.comp_def, rejectedOne_snssai]

/-- With the Extended rejected NSSAI IE and mapped S-NSSAIs required, the
mapped S-NSSAIs of the rejected ones are provided. -/
@[req "REQ-24501-5.5.1.2.5-011"]
theorem initial_mapped (i : NetInput) (p : NetPlan) (hp : plan i = some p)
    (hie : p.rejectedNssaiIe = some .extendedRejectedNssai)
    (hm : i.mappedSnssaiRequired = true) :
    (content p v).mapped = (content p v).rejected.filterMap fun r => v.mapped r.snssai := by
  have h : p.mappedSnssai = true := (plan_shared i p hp).2.2.2 hie hm
  simp [content, h]

/-- The maximum number of UEs is reached for requested S-NSSAIs: they are in the
Extended rejected NSSAI IE with that cause, with a back-off value if the AMF
includes one. -/
@[req "REQ-24501-5.5.1.2.5-012" "REQ-24501-5.5.1.2.5-013"]
theorem initial_maxUes (i : NetInput) (p : NetPlan) (hp : plan i = some p)
    (he : i.ueSupportsExtendedRejectedNssai = true) (hm : i.maxUesReached = true)
    (s : Bytes) (hs : s ∈ v.requested) (hf : s ∈ v.maxUes) :
    (content p v).nssaiIe = some .extendedRejectedNssai
      ∧ { snssai := s, cause := .maxUesReached,
          backoff := if i.includeBackoff then some v.maxUesBackoff else none }
          ∈ (content p v).rejected := by
  obtain ⟨h1, h3, h2, _⟩ := plan_shared i p hp
  simp only [he, hm, Bool.and_self, Bool.true_and] at h1 h2 h3
  refine ⟨h2 trivial, ?_⟩
  have hone : rejectedOne p v s =
      { snssai := s, cause := .maxUesReached,
        backoff := if i.includeBackoff then some v.maxUesBackoff else none } := by
    simp [rejectedOne, h1, h3, hf]
  show _ ∈ rejectedList p v
  unfold rejectedList
  split
  · exact List.mem_map.2 ⟨s, hs, hone⟩
  all_goals first
    | exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simpa using hf⟩, hone⟩
    | simp_all

/-- CAG restrictions, UE supporting CAG: #76, and the CAG information list in
one of the two IEs when the AMF includes it. -/
@[req "REQ-24501-5.5.1.2.5-015"]
theorem initial_cag (extendedSupported prefer : Bool) :
    ∃ p, plan { cagRestriction := true, ueSupportsCag := true,
                ueSupportsExtendedCag := extendedSupported, preferExtendedCag := prefer } = some p
      ∧ (content p v).cause = 76
      ∧ (content p v).cag
        = some (if extendedSupported && prefer then .extendedCagInformationList
            else .cagInformationList, v.cagList) := by
  refine ⟨_, rfl, rfl, ?_⟩
  cases extendedSupported <;> cases prefer <;> rfl

/-- CAG restrictions, UE not supporting CAG: rejected with a cause other than
#76, chosen by operator policy (clause 5.5.1.2.8 j). -/
@[req "REQ-24501-5.5.1.2.5-017"]
theorem initial_cag_unsupported :
    ∃ p, plan { cagRestriction := true, ueSupportsCag := false } = some p
      ∧ (content p v).cause = v.nonCagCause.1 ∧ (content p v).cause ≠ 76 :=
  ⟨_, rfl, rfl, v.nonCagCause.2⟩

/-- The UE is where the network is not allowed to operate: #78. -/
@[req "REQ-24501-5.5.1.2.5-018"]
theorem initial_location (sat features nonSatlsp notAllowed : Bool)
    (h : locationRejects sat features nonSatlsp notAllowed = true) :
    ∃ p, plan { locationNotAllowed := locationRejects sat features nonSatlsp notAllowed } = some p
      ∧ (content p v).cause = 78 := by
  rw [h]; exact ⟨_, rfl, rfl⟩

/-- A CAA-level UAV ID from a UE that may not use UAS services: #79. -/
@[req "REQ-24501-5.5.1.2.5-019"]
theorem initial_uav (hasId allowed : Bool) (h1 : hasId = true) (h2 : allowed = false) :
    ∃ p, plan { uavNotAllowed := uavRejects hasId allowed } = some p ∧ (content p v).cause = 79 := by
  subst h1 h2; exact ⟨_, rfl, rfl⟩

/-- Disaster roaming not provided for the PLMN with disaster condition: #80. -/
@[req "REQ-24501-5.5.1.2.5-020"]
theorem initial_disaster (forDisaster supported : Bool) (h1 : forDisaster = true)
    (h2 : supported = false) :
    ∃ p, plan { disasterRoamingNotSupported := disasterRejects forDisaster supported } = some p
      ∧ (content p v).cause = 80 := by
  subst h1 h2; exact ⟨_, rfl, rfl⟩

/-- An incompatible N3IWF: the AMF may reject with #81, and the message carries the
information for a suitable N3IWF if the AMF chooses to provide it. -/
@[req "REQ-24501-5.5.1.2.5-021"]
theorem initial_n3iwf (non3gpp incompatible supports provide : Bool) (h1 : non3gpp = true)
    (h2 : incompatible = true) (h3 : supports = true) :
    ∃ p, plan { n3iwfIncompatible := accessNodeRejects non3gpp incompatible supports true,
                provideN3iwfId := provide } = some p
      ∧ (content p v).cause = 81 ∧ p.n3iwfIdIe = provide := by
  subst h1 h2 h3; exact ⟨_, rfl, rfl, rfl⟩

/-- An incompatible TNGF: the AMF may reject with #82, and the message carries the
TNAN information IE if the AMF chooses to provide it. -/
@[req "REQ-24501-5.5.1.2.5-022"]
theorem initial_tngf (non3gpp incompatible supports provide : Bool) (h1 : non3gpp = true)
    (h2 : incompatible = true) (h3 : supports = true) :
    ∃ p, plan { tngfIncompatible := accessNodeRejects non3gpp incompatible supports true,
                provideTnan := provide } = some p
      ∧ (content p v).cause = 82 ∧ p.tnanIe = provide := by
  subst h1 h2 h3; exact ⟨_, rfl, rfl, rfl⟩

/-! ## Mobility and periodic registration update (clause 5.5.1.3.5) -/

/-- The content of the decision of the AMF, with the Disaster return wait range
and the Access technology utilization control IE. -/
def updContent (d : NetDecision) (v : Values) : Option (Content × Option Bytes × Option AtcIe) :=
  match d with
  | .reject p wait atc =>
    some (content p v, if wait then some v.disasterReturnWait else none, atc)
  | .asClause5_5_1_3_8_i => some (content { cause := v.nonCagCause.1 } v, none, none)
  | _ => none

/-- An update rejected for the reasons of an initial registration. -/
theorem decide_plan (i : NetInput) (p : NetPlan) (hp : plan i = some p)
    (hj : p.asClause5_5_1_2_8_j = false) (cell : Bytes) :
    Upd.Reject.decide { base := i, cellAccessTech := cell }
      = some (.reject p false
          (if p.accessTechControlIe then some { restrictedTech := cell } else none)) := by
  simp [Upd.Reject.decide, hp, hj]

/-- General NAS level congestion control: #22 and a value for T3346. -/
@[req "REQ-24501-5.5.1.3.5-002"]
theorem update_congestion :
    ∃ c, (Upd.Reject.decide { base := { generalCongestion := true } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = 22 ∧ c.t3346 = some v.t3346 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Congestion control for an SNPN providing localized services: another cause
and no T3346 value. -/
@[req "REQ-24501-5.5.1.3.5-003"]
theorem update_localized_congestion (cause : Nat) (h : cause ≠ 22) :
    ∃ c, (Upd.Reject.decide
          { base := { generalCongestion := true, localizedSnpn := true,
                      localizedCause := cause } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = cause ∧ c.t3346 = none := by
  have h' : (cause != 22) = true := by simpa using h
  have hp : plan { generalCongestion := true, localizedSnpn := true, localizedCause := cause }
      = some { cause := cause } := by
    simp [plan, satelliteForbiddenIes, h']
  refine ⟨content { cause := cause } v, ?_, rfl, rfl⟩
  rw [decide_plan _ _ hp rfl]
  rfl

/-- Operator determined barring in NB-N1 mode: #22 and a value for T3346. -/
@[req "REQ-24501-5.5.1.3.5-004"]
theorem update_odb (nbN1 barred : Bool) (h1 : nbN1 = true) (h2 : barred = true) :
    ∃ c, (Upd.Reject.decide { base := { nbN1OperatorBarring := odbBarring nbN1 barred } }).bind
          (updContent · v)
        = some (c, none, none) ∧ c.cause = 22 ∧ c.t3346 = some v.t3346 := by
  subst h1 h2; exact ⟨_, rfl, rfl, rfl⟩

/-- Redirection for CIoT optimizations: #31. -/
@[req "REQ-24501-5.5.1.3.5-009"]
theorem update_ciot :
    ∃ c, (Upd.Reject.decide { base := { ciotRedirect := true } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = 31 :=
  ⟨_, rfl, rfl⟩

/-- No network slices available, without an emergency PDU session: #62, all the
requested S-NSSAIs in the Extended rejected NSSAI IE if the UE supports it and
in the Rejected NSSAI IE otherwise. -/
@[req "REQ-24501-5.5.1.3.5-010" "REQ-24501-5.5.1.3.5-011" "REQ-24501-5.5.1.3.5-012"]
theorem update_noNetworkSlices (all nssaa reauth extended : Bool) (defaults : List DefaultSlice)
    (h : noNetworkSlices all nssaa defaults reauth = true) :
    ∃ c, (Upd.Reject.decide
          { base := { noNetworkSlices := noNetworkSlices all nssaa defaults reauth,
                      ueSupportsExtendedRejectedNssai := extended },
            noEmergencyPduSession := true }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = 62
      ∧ c.rejected.map (·.snssai) = v.requested
      ∧ c.nssaiIe = some (if extended then .extendedRejectedNssai else .rejectedNssai) := by
  rw [h]
  cases extended <;>
    exact ⟨_, rfl, rfl, by simp [content, rejectedList, Function.comp_def, rejectedOne_snssai], rfl⟩

/-- With the Extended rejected NSSAI IE and mapped S-NSSAIs required, the
mapped S-NSSAIs of the rejected ones are provided. -/
@[req "REQ-24501-5.5.1.3.5-013"]
theorem update_mapped (i : NetInput) (p : NetPlan) (hp : plan i = some p)
    (hie : p.rejectedNssaiIe = some .extendedRejectedNssai)
    (hm : i.mappedSnssaiRequired = true) (hj : p.asClause5_5_1_2_8_j = false) :
    ∃ c a, (Upd.Reject.decide { base := i }).bind (updContent · v) = some (c, none, a)
      ∧ c.mapped = c.rejected.filterMap fun r => v.mapped r.snssai := by
  refine ⟨content p v, if p.accessTechControlIe then some { restrictedTech := [] } else none,
    ?_, initial_mapped v i p hp hie hm⟩
  rw [decide_plan i p hp hj []]
  rfl

/-- The maximum number of UEs is reached for requested S-NSSAIs: they are in the
Extended rejected NSSAI IE with that cause, with a back-off value if the AMF
includes one. -/
@[req "REQ-24501-5.5.1.3.5-014" "REQ-24501-5.5.1.3.5-015"]
theorem update_maxUes (i : NetInput) (p : NetPlan) (hp : plan i = some p)
    (he : i.ueSupportsExtendedRejectedNssai = true) (hm : i.maxUesReached = true)
    (hj : p.asClause5_5_1_2_8_j = false)
    (s : Bytes) (hs : s ∈ v.requested) (hf : s ∈ v.maxUes) :
    ∃ c a, (Upd.Reject.decide { base := i }).bind (updContent · v) = some (c, none, a)
      ∧ c.nssaiIe = some .extendedRejectedNssai
      ∧ { snssai := s, cause := .maxUesReached,
          backoff := if i.includeBackoff then some v.maxUesBackoff else none } ∈ c.rejected := by
  refine ⟨content p v, if p.accessTechControlIe then some { restrictedTech := [] } else none,
    ?_, initial_maxUes v i p hp he hm s hs hf⟩
  rw [decide_plan i p hp hj []]
  rfl

/-- CAG restrictions, UE supporting CAG: #76, and the CAG information list in
one of the two IEs; in the Extended one only if the UE supports it. -/
@[req "REQ-24501-5.5.1.3.5-016" "REQ-24501-5.5.1.3.5-017"]
theorem update_cag (extendedSupported prefer : Bool) :
    ∃ c, (Upd.Reject.decide
          { base := { cagRestriction := true, ueSupportsCag := true,
                      ueSupportsExtendedCag := extendedSupported,
                      preferExtendedCag := prefer } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = 76
      ∧ c.cag = some (if extendedSupported && prefer then .extendedCagInformationList
          else .cagInformationList, v.cagList)
      ∧ (extendedSupported = false → c.cag = some (.cagInformationList, v.cagList)) := by
  cases extendedSupported <;> cases prefer <;>
    exact ⟨_, rfl, rfl, rfl, by intro h; first | rfl | exact absurd h (by decide)⟩

/-- CAG restrictions, UE not supporting CAG: rejected with a cause other than
#76 (clause 5.5.1.3.8 i). -/
@[req "REQ-24501-5.5.1.3.5-018"]
theorem update_cag_unsupported :
    ∃ c, (Upd.Reject.decide { base := { cagRestriction := true } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = v.nonCagCause.1 ∧ c.cause ≠ 76 :=
  ⟨_, rfl, rfl, v.nonCagCause.2⟩

/-- The UE is where the network is not allowed to operate: #78. -/
@[req "REQ-24501-5.5.1.3.5-019"]
theorem update_location (sat features nonSatlsp notAllowed : Bool)
    (h : locationRejects sat features nonSatlsp notAllowed = true) :
    ∃ c, (Upd.Reject.decide
          { base := { locationNotAllowed :=
              locationRejects sat features nonSatlsp notAllowed } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = 78 := by
  rw [h]; exact ⟨_, rfl, rfl⟩

/-- A CAA-level UAV ID from a UE that may not use UAS services: #79. -/
@[req "REQ-24501-5.5.1.3.5-020"]
theorem update_uav (hasId allowed : Bool) (h1 : hasId = true) (h2 : allowed = false) :
    ∃ c, (Upd.Reject.decide { base := { uavNotAllowed := uavRejects hasId allowed } }).bind
          (updContent · v)
        = some (c, none, none) ∧ c.cause = 79 := by
  subst h1 h2; exact ⟨_, rfl, rfl⟩

/-- The disaster condition no longer applies for a UE supporting MINT: #11 for a
forbidden PLMN, otherwise #13, with a Disaster return wait range if the AMF
includes one. -/
@[req "REQ-24501-5.5.1.3.5-021"]
theorem update_mintDisasterOver (mint over forbidden include' : Bool) (h1 : mint = true)
    (h2 : over = true) :
    ∃ c, (Upd.Reject.decide
          { mintDisasterEnded := mintDisasterOver mint over, plmnForbiddenForUe := forbidden,
            includeDisasterReturnWait := include' }).bind (updContent · v)
        = some (c, if include' then some v.disasterReturnWait else none, none)
      ∧ c.cause = if forbidden then 11 else 13 := by
  subst h1 h2; exact ⟨_, rfl, rfl⟩

/-- Disaster roaming not provided for the PLMN with disaster condition: #80. -/
@[req "REQ-24501-5.5.1.3.5-022"]
theorem update_disaster (forDisaster supported : Bool) (h1 : forDisaster = true)
    (h2 : supported = false) :
    ∃ c, (Upd.Reject.decide
          { base := { disasterRoamingNotSupported :=
              disasterRejects forDisaster supported } }).bind (updContent · v)
        = some (c, none, none) ∧ c.cause = 80 := by
  subst h1 h2; exact ⟨_, rfl, rfl⟩

/-- An incompatible N3IWF or TNGF: the AMF may reject with #81 or #82, and the
message carries the information for a suitable N3IWF, or the TNAN information IE,
if the AMF chooses to provide it. -/
@[req "REQ-24501-5.5.1.3.5-023" "REQ-24501-5.5.1.3.5-024"]
theorem update_accessNode (non3gpp incompatible supports provide : Bool) (h1 : non3gpp = true)
    (h2 : incompatible = true) (h3 : supports = true) :
    (∃ p, Upd.Reject.decide
          { base := { n3iwfIncompatible :=
              accessNodeRejects non3gpp incompatible supports true,
                      provideN3iwfId := provide } } = some (.reject p false none)
        ∧ (content p v).cause = 81 ∧ p.n3iwfIdIe = provide)
      ∧ ∃ p, Upd.Reject.decide
          { base := { tngfIncompatible :=
              accessNodeRejects non3gpp incompatible supports true,
                      provideTnan := provide } } = some (.reject p false none)
        ∧ (content p v).cause = 82 ∧ p.tnanIe = provide := by
  subst h1 h2 h3; exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Access technology utilization control: an integrity protected reject with
#15, the IE of type "current PLMN" restricting the access technology of the
cell. -/
@[req "REQ-24501-5.5.1.3.5-038" "REQ-24501-5.5.1.3.5-039"]
theorem update_atc (supports applies secure : Bool) (h1 : supports = true) (h2 : applies = true)
    (h3 : secure = true) (cell : Bytes) :
    ∃ c, (Upd.Reject.decide
          { base := { accessTechControl := atcRejects supports applies secure },
            cellAccessTech := cell }).bind (updContent · v)
        = some (c, none, some { type := .currentPlmn, restrictedTech := cell })
      ∧ c.cause = 15 ∧ c.integrityProtected = true := by
  subst h1 h2 h3; exact ⟨_, rfl, rfl, rfl⟩

/-- The type of identity of the IDENTITY REQUEST of a decision. -/
def identityRequested : NetDecision → Option IdType
  | .identification => some .suci
  | _ => none

/-- After an inter-system change with a failed integrity check, a context that
cannot be retrieved: the AMF may request the SUCI. -/
@[req "REQ-24501-5.5.1.3.5-006"]
theorem update_identification :
    (Upd.Reject.decide
        { s1ToN1IntegrityFailure := true, contextRetrievable := false,
          useIdentification := true }).bind identityRequested = some .suci :=
  rfl

end FiveGLean.TS24501.MM.RejectContent
