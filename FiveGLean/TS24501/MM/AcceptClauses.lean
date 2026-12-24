/-
TS 24.501 clauses 5.5.1.2.4, 5.5.1.3.2, 5.5.1.3.4 and 5.5.1.3.8: sentences whose
condition and effect are computed by different declarations, stated as theorems
over the declaration that produces the effect.
-/
import FiveGLean.TS24501.MM.UpdAccept
import FiveGLean.TS24501.MM.UpdAmf
import FiveGLean.TS24501.MM.UpdRequest
import FiveGLean.TS24501.MM.UpdReject

namespace FiveGLean.TS24501.MM.AcceptClauses

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Accept (RegistrationAccept AmfConfig ReqFacts AmfCtx)
open FiveGLean.TS24501.MM.Upd.Accept (UpdAccept UpdConfig UpdFacts)
open FiveGLean.TS24501.MM.Upd
open FiveGLean.TS24501.MM.Upd.Amf (AmfUpd Pair pagingPlan Assist AcceptAssist IeVal)

/-! ## Timer T3550 -/

/-- 5GMM-COMMON-PROCEDURE-INITIATED is entered and T3550 started with `d` ticks. -/
def Started (d : Nat) (r : AmfCtx × List (TimerCmd AmfTimer)) : Prop :=
  r.1.state = .commonProcedureInitiated ∧ r.2 = [.start .t3550 d]

theorem reg_started (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept)
    (h : Reg.Accept.startsT3550 f m = true) :
    Started c.t3550 (Reg.Accept.amfAfterSend c f a m) := by
  simp [Started, Reg.Accept.amfAfterSend, h]

theorem upd_started (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept)
    (h : Reg.Accept.startsT3550 f.base m.base = true) :
    Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m) := by
  simp only [Started, Upd.Accept.amfAfterSend, Upd.Accept.smsContextAfter, Reg.Accept.amfAfterSend,
    h, ite_true]
  split <;> simp

/-- Initial registration and registration update: T3550 is started when a 5G-GUTI or the SOR transparent container is included. -/
@[req "REQ-24501-5.5.1.2.4-054" "REQ-24501-5.5.1.3.4-010"]
theorem t3550_guti_or_sor :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.guti.isSome ∨ m.sorTransparentContainer.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.guti.isSome ∨ m.base.sorTransparentContainer.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | h <;> simp [h]

/-- Initial registration and registration update: T3550 is started when operator-defined access category definitions, the extended
emergency number list or a CAG information list is included. -/
@[req "REQ-24501-5.5.1.2.4-055" "REQ-24501-5.5.1.3.4-011"]
theorem t3550_access_categories_emergency_cag :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.operatorDefinedAccessCategories.isSome ∨ m.extendedEmergencyNumberList.isSome ∨
      m.cagInformation.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.operatorDefinedAccessCategories.isSome ∨ m.base.extendedEmergencyNumberList.isSome ∨
      m.base.cagInformation.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | h | h <;> simp [h]

/-- Initial registration and registration update: T3550 is started when the UE set the RCMAP bit and negotiated PEIPS assistance information is
included. -/
@[req "REQ-24501-5.5.1.2.4-056" "REQ-24501-5.5.1.3.4-014"]
theorem t3550_peips :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      f.caps.rcmap = true ∧ m.negotiatedPeipsAssistance.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      f.base.caps.rcmap = true ∧ m.base.negotiatedPeipsAssistance.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when the UE radio capability ID or its deletion indication is
included. -/
@[req "REQ-24501-5.5.1.2.4-060" "REQ-24501-5.5.1.3.4-016"]
theorem t3550_radio_capability_id :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.ueRadioCapabilityId.isSome ∨ m.ueRadioCapabilityIdDeletion = true →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.ueRadioCapabilityId.isSome ∨ m.base.ueRadioCapabilityIdDeletion = true →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | h <;> simp [h]

/-- Initial registration and registration update: T3550 is started when the truncated 5G-S-TMSI configuration is included. -/
@[req "REQ-24501-5.5.1.2.4-079" "REQ-24501-5.5.1.3.4-078"]
theorem t3550_truncated_tmsi :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.truncated5gStmsiConfiguration.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.truncated5gStmsiConfiguration.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when the service-level-AA pending indication is included. -/
@[req "REQ-24501-5.5.1.2.4-082" "REQ-24501-5.5.1.3.4-092"]
theorem t3550_uuaa_pending :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      (m.serviceLevelAa.map (·.pending)) = some true →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      (m.base.serviceLevelAa.map (·.pending)) = some true →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when the on-demand NSSAI is included. -/
@[req "REQ-24501-5.5.1.2.4-180" "REQ-24501-5.5.1.3.4-207"]
theorem t3550_on_demand_nssai :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.onDemandNssai.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.onDemandNssai.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when new NSSRG information is included. -/
@[req "REQ-24501-5.5.1.2.4-194" "REQ-24501-5.5.1.3.4-224"]
theorem t3550_nssrg :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.nssrgInformation.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.nssrgInformation.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when S-NSSAI time validity information is included. -/
@[req "REQ-24501-5.5.1.2.4-196" "REQ-24501-5.5.1.3.4-226"]
theorem t3550_time_validity :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.snssaiTimeValidity.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.snssaiTimeValidity.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when S-NSSAI location validity information is included. -/
@[req "REQ-24501-5.5.1.2.4-198" "REQ-24501-5.5.1.3.4-228"]
theorem t3550_location_validity :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      (m.type6.bind (·.snssaiLocationValidity)).isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      (m.base.type6.bind (·.snssaiLocationValidity)).isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when the UE set the RCMAN bit and NSAG information is included. -/
@[req "REQ-24501-5.5.1.2.4-200" "REQ-24501-5.5.1.3.4-280"]
theorem t3550_nsag :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      f.caps.rcman = true ∧ m.nsagInformation.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      f.base.caps.rcman = true ∧ m.base.nsagInformation.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration (stated for both procedures): T3550 is started when an alternative NSSAI is included. -/
@[req "REQ-24501-5.5.1.2.4-205"]
theorem t3550_alternative_nssai :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.alternativeNssai.isSome →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.alternativeNssai.isSome →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration and registration update: T3550 is started when the network slicing subscription change is indicated. -/
@[req "REQ-24501-5.5.1.2.4-212" "REQ-24501-5.5.1.3.4-230"]
theorem t3550_slicing_subscription :
    (∀ (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept),
      m.networkSlicingSubscriptionChanged = some true →
      Started c.t3550 (Reg.Accept.amfAfterSend c f a m)) ∧
    (∀ (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept),
      m.base.networkSlicingSubscriptionChanged = some true →
      Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m)) := by
  constructor <;> intro c f a m h <;>
    first | apply reg_started | apply upd_started
  all_goals
    simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
    simp [h]

/-- Initial registration: T3550 is started when negotiated LP-WUSPS assistance information or the LP-WUS status is
included. -/
@[req "REQ-24501-5.5.1.2.4-057" "REQ-24501-5.5.1.2.4-058"]
theorem t3550_lp_wus (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept)
    (h : m.negotiatedLpWuspsAssistance.isSome ∨ m.lpWusStatus.isSome) :
    Started c.t3550 (Reg.Accept.amfAfterSend c f a m) := by
  apply reg_started
  simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
  rcases h with h | h <;> simp [h]

/-- Registration update: T3550 is started when a new configured NSSAI (with its mapped S-NSSAIs) is included. -/
@[req "REQ-24501-5.5.1.3.4-220"]
theorem t3550_mapped_configured_nssai (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept)
    (h : m.base.configuredNssai.isSome) :
    Started c.base.t3550 (Upd.Accept.amfAfterSend c f a m) := by
  apply upd_started
  simp only [Reg.Accept.startsT3550, Bool.or_eq_true, Bool.and_eq_true]
  simp [h]

/-! ## Paging after a REGISTRATION ACCEPT that was not acknowledged -/

/-- A paging subgroup ID or paging probability information value that the UE did
not have before is used for paging. -/
@[req "REQ-24501-5.5.1.3.8-026" "REQ-24501-5.5.1.3.8-029" "REQ-24501-5.5.1.3.8-034"]
theorem paging_first_value (cfg : Amf.Config) (s : AmfUpd) :
    (∀ (p : Pair Nat) (v : Nat), p.cur = none →
      s.assist.peips = Pair.assign p (.value v) → (pagingPlan cfg s).peipsSubgroups = [v]) ∧
    (∀ (p : Pair Nat) (v : Nat), p.cur = none →
      s.assist.lpWusps = Pair.assign p (.value v) → (pagingPlan cfg s).lpWuspsSubgroups = [v]) ∧
    (∀ (p : Pair Nat) (v : Nat), p.cur = none →
      s.assist.wus = Pair.assign p (.value v) → (pagingPlan cfg s).wusProbabilities = [v]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro p v h ha <;>
    simp_all [pagingPlan, Pair.assign, Pair.paging]

/-- A new value that is the same as the old one is used for paging. -/
@[req "REQ-24501-5.5.1.3.8-027" "REQ-24501-5.5.1.3.8-030" "REQ-24501-5.5.1.3.8-032" "REQ-24501-5.5.1.3.8-035"]
theorem paging_same_value (cfg : Amf.Config) (s : AmfUpd) :
    (∀ (p : Pair Nat) (v : Nat), p.cur = some v →
      s.assist.peips = Pair.assign p (.value v) → (pagingPlan cfg s).peipsSubgroups = [v]) ∧
    (∀ (p : Pair Nat) (v : Nat), p.cur = some v →
      s.assist.lpWusps = Pair.assign p (.value v) → (pagingPlan cfg s).lpWuspsSubgroups = [v]) ∧
    (∀ (p : Pair Bool) (v : Bool), p.cur = some v →
      s.assist.lpWus = Pair.assign p (.value v) → (pagingPlan cfg s).lpWusStatuses = [v]) ∧
    (∀ (p : Pair Nat) (v : Nat), p.cur = some v →
      s.assist.wus = Pair.assign p (.value v) → (pagingPlan cfg s).wusProbabilities = [v]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    intro p v h ha <;>
    simp_all [pagingPlan, Pair.assign, Pair.paging]

/-- With a new value different from the old one, the AMF may first page with the
old value and then with the new one. -/
@[req "REQ-24501-5.5.1.3.8-028" "REQ-24501-5.5.1.3.8-031" "REQ-24501-5.5.1.3.8-033" "REQ-24501-5.5.1.3.8-036"]
theorem paging_changed_value (cfg : Amf.Config) (s : AmfUpd) :
    (∀ (p : Pair Nat) (o v : Nat), p.cur = some o → o ≠ v →
      s.assist.peips = Pair.assign p (.value v) →
      (pagingPlan cfg s).peipsSubgroups = if cfg.oldParamsFirst then [o, v] else [v]) ∧
    (∀ (p : Pair Nat) (o v : Nat), p.cur = some o → o ≠ v →
      s.assist.lpWusps = Pair.assign p (.value v) →
      (pagingPlan cfg s).lpWuspsSubgroups = if cfg.oldParamsFirst then [o, v] else [v]) ∧
    (∀ (p : Pair Bool) (o v : Bool), p.cur = some o → o ≠ v →
      s.assist.lpWus = Pair.assign p (.value v) →
      (pagingPlan cfg s).lpWusStatuses = if cfg.oldParamsFirst then [o, v] else [v]) ∧
    (∀ (p : Pair Nat) (o v : Nat), p.cur = some o → o ≠ v →
      s.assist.wus = Pair.assign p (.value v) →
      (pagingPlan cfg s).wusProbabilities = if cfg.oldParamsFirst then [o, v] else [v]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    intro p o v h hne ha <;>
    simp [pagingPlan, Pair.assign, Pair.paging, ha, h, hne]

/-! ## The 5GS mobile identity after an inter-system change -/

/-- After an inter-system change from S1 mode in single-registration mode, a UE
holding a valid native 4G-GUTI indicates the mapped 5G-GUTI, and includes a valid
5G-GUTI that it holds in the Additional GUTI IE. -/
@[req "REQ-24501-5.5.1.3.2-038" "REQ-24501-5.5.1.3.2-039"]
theorem identity_after_s1 (cfg : Request.Config) (u : UeMm) (g : Bytes)
    (h1 : cfg.sit.singleRegistration = true) (h2 : cfg.sit.s1ToN1 = true)
    (h3 : cfg.base.native4gGuti = some g) :
    Request.selectIdentityUpd cfg u =
      ⟨.mappedGuti (cfg.base.mapGuti g), none, Reg.Request.additionalGutiOf cfg.base u⟩ := by
  have hb : Reg.Request.selectIdentity (Request.identityConfig cfg) u .initial =
      ⟨.mappedGuti (cfg.base.mapGuti g), none, Reg.Request.additionalGutiOf cfg.base u⟩ := by
    simp [Reg.Request.selectIdentity, Request.identityConfig, Reg.Request.mappedGutiOf, h1, h2, h3]
    rfl
  unfold Request.selectIdentityUpd
  simp [hb]

/-! ## Uplink data status for always-on PDU sessions -/

/-- Unless the case is b) (or another case excludes the IE), an always-on PDU
session of the access whose user-plane resources are not established is indicated
in the Uplink data status IE, if no other rule keeps it out. -/
@[req "REQ-24501-5.5.1.3.2-063"]
theorem uplink_status_always_on (cfg : Request.Config) (p : Request.PduSession)
    (hex : Request.uplinkExcluded cfg cfg.sit.triggers = false)
    (hp : p ∈ cfg.sit.pduSessions) (hon : p.alwaysOnNotEstablished = true)
    (hcp : p.controlPlaneOnly = false) (hacc : p.sameAccess = true)
    (hladn : (p.ladn && cfg.sit.outsideLadnArea) = false)
    (huse : p.snssaiNotUsableHere = false)
    (harea : cfg.sit.nonAllowedArea = false ∨ cfg.sit.highPriority = true ∨ p.emergency = true) :
    ∃ l, Request.uplinkDataStatus cfg = some l ∧ p.id ∈ l := by
  have hi : Request.indicated cfg cfg.sit.triggers p = true := by
    rcases harea with h | h | h <;> simp [Request.indicated, hcp, hacc, hladn, huse, hon, h]
  have hm : p.id ∈ ((cfg.sit.pduSessions.filter (Request.indicated cfg cfg.sit.triggers)).map (·.id) ++
      (if cfg.sit.triggers.contains .zp then cfg.sit.switchSessions else [])).eraseDups :=
    List.mem_eraseDups.2 (List.mem_append_left _
      (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, hi⟩, rfl⟩))
  have key : ∀ L : List Nat, p.id ∈ L.eraseDups →
      (if L.isEmpty then none else some L.eraseDups) = some L.eraseDups := by
    intro L h
    cases L with
    | nil => simp at h
    | cons a t => rfl
  refine ⟨_, ?_, hm⟩
  unfold Request.uplinkDataStatus
  simp only [hex, Bool.false_eq_true, ite_false]
  exact key _ hm

/-! ## The assistance information stored by the AMF on a REGISTRATION ACCEPT -/

/-- A new value different from the previous one leaves both valid. -/
@[req "REQ-24501-5.5.1.3.8-004" "REQ-24501-5.5.1.3.8-006" "REQ-24501-5.5.1.3.8-008" "REQ-24501-5.5.1.3.8-010"]
theorem assist_keeps_both (a : Assist) (n : AcceptAssist) :
    (∀ o v, a.peips.cur = some o → o ≠ v → n.peips = .value v → (a.apply n).peips.valid = [o, v]) ∧
    (∀ o v, a.wus.cur = some o → o ≠ v → n.wus = .value v → (a.apply n).wus.valid = [o, v]) ∧
    (∀ o v, a.lpWusps.cur = some o → o ≠ v → n.lpWusps = .value v →
      (a.apply n).lpWusps.valid = [o, v]) ∧
    (∀ o v, a.lpWus.cur = some o → o ≠ v → n.lpWus = .value v → (a.apply n).lpWus.valid = [o, v]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    intro o v h hne hn <;>
    simp [Assist.apply, Pair.assign, Pair.valid, h, hn, hne]

/-- An assistance information IE without a value deletes the stored values. -/
@[req "REQ-24501-5.5.1.3.8-005" "REQ-24501-5.5.1.3.8-007" "REQ-24501-5.5.1.3.8-009"]
theorem assist_no_value_deletes (a : Assist) (n : AcceptAssist) :
    (n.peips = .noValue → (a.apply n).peips.valid = []) ∧
    (n.wus = .noValue → (a.apply n).wus.valid = []) ∧
    (n.lpWusps = .noValue → (a.apply n).lpWusps.valid = []) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro h <;>
    simp [Assist.apply, Pair.assign, Pair.valid, h]

/-- An IE that is not included deletes the stored values. -/
@[req "REQ-24501-5.5.1.3.8-012" "REQ-24501-5.5.1.3.8-013" "REQ-24501-5.5.1.3.8-014"]
theorem assist_absent_deletes (a : Assist) (n : AcceptAssist) :
    (n.wus = .absent → (a.apply n).wus.valid = []) ∧
    (n.lpWusps = .absent → (a.apply n).lpWusps.valid = []) ∧
    (n.lpWus = .absent → (a.apply n).lpWusDisabled = false) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro h <;>
    simp [Assist.apply, Pair.assign, Pair.valid, h]

/-! ## Causes #3, #6 and #7 of a rejected registration update -/

/-- In single-registration mode over 3GPP access, the EMM parameters are handled
as for a rejected tracking area updating with the same cause. -/
@[req "REQ-24501-5.5.1.3.5-050" "REQ-24501-5.5.1.3.5-066"]
theorem update_reject_tau (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (illegal : Bool) (cause : Nat)
    (h1 : cfg.base.singleRegistration = true) (h2 : cfg.base.access = .threeGpp) :
    Upd.Reject.Action.emm (.tauRejected cause) ∈
      (Upd.Reject.cause367 cfg f u illegal cause).2.2 := by
  simp [Upd.Reject.cause367, Upd.Reject.wrap, Upd.Reject.lift, Upd.Reject.liftEmm,
    Reg.Reject.cause367, Reg.Reject.emmFor, h1, h2]

/-- Cause #36 (IAB-node operation not authorized), not in SNPN access operation
mode: the EMM parameters are handled as for a rejected tracking area updating. -/
@[req "REQ-24501-5.5.1.3.5-155"]
theorem update_reject_tau_iab (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h1 : cfg.base.singleRegistration = true) (h2 : cfg.base.access = .threeGpp)
    (h3 : cfg.base.iabNode = true) (h4 : Reg.Reject.snpnMode u = false) :
    Upd.Reject.Action.emm (.tauRejected 36) ∈ (Upd.Reject.cause36 cfg f u).2.2 := by
  simp [Upd.Reject.cause36, Upd.Reject.wrap, Upd.Reject.lift, Upd.Reject.liftEmm,
    Reg.Reject.cause36, Reg.Reject.emmFor, h1, h2, h3, h4]

/-- Cause #11 (PLMN not allowed) over 3GPP access: the EMM parameters are handled
as for a rejected tracking area updating. -/
@[req "REQ-24501-5.5.1.3.5-087"]
theorem update_reject_tau_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h1 : cfg.base.singleRegistration = true) (h2 : cfg.base.access = .threeGpp)
    (h3 : (f.base.cellSnpn && Reg.Reject.snpnMode u) = false) :
    Upd.Reject.Action.emm (.tauRejected 11) ∈ (Upd.Reject.cause11 cfg f u).2.2 := by
  simp [Upd.Reject.cause11, Upd.Reject.wrap, Upd.Reject.lift, Upd.Reject.liftEmm,
    Reg.Reject.cause11, Reg.Reject.emmFor, h1, h2, h3]

/-- Cause #73 (serving network not authorized) over 3GPP access in
single-registration mode: EU3, the EPS identities deleted, the tracking area
updating attempt counter reset and EMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.1.3.5-207" "REQ-24501-5.5.1.3.5-208"]
theorem update_reject_tau_cause73 (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h1 : cfg.base.singleRegistration = true) (h2 : cfg.base.access = .threeGpp)
    (h3 : (f.base.cellSnpn && Reg.Reject.snpnMode u) = false) :
    Upd.Reject.Action.emm (.eps true true false) ∈ (Upd.Reject.cause73 cfg f u).2.2 := by
  simp [Upd.Reject.cause73, Upd.Reject.wrap, Upd.Reject.lift, Upd.Reject.liftEmm,
    Reg.Reject.cause73, Reg.Reject.emmFor, h1, h2, h3]

/-! ## The exceptions while the service gap timer T3447 runs -/

/-- While T3447 runs the AMF neither ignores the Uplink data status IE nor the Follow-on
request indicator if a PDU session indicated by the IE is an emergency PDU session, the
UE is configured for high priority access, the request is a paging response, or the UE
is establishing an emergency PDU session or performing emergency services fallback. -/
@[req "REQ-24501-5.5.1.3.4-461" "REQ-24501-5.5.1.3.4-462" "REQ-24501-5.5.1.3.4-463"
  "REQ-24501-5.5.1.3.4-464"]
theorem t3447_exceptions (c : UpdConfig) (f : UpdFacts)
    (h : (∃ p ∈ f.uplinkDataStatus.getD [], Upd.Accept.isEmergencyPsi c p = true) ∨
      c.base.highPriorityAccess = true ∨ f.pagingResponse = true ∨
      f.emergencyServicesOngoing = true) :
    Upd.Accept.uplinkStatusIgnored c f = false ∧
      Upd.Accept.effectiveFollowOn c f = f.base.followOnPending := by
  have e : Upd.Accept.t3447Exempt c f = true := by
    simp only [Upd.Accept.t3447Exempt, Bool.or_eq_true, List.any_eq_true]
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  simp [Upd.Accept.uplinkStatusIgnored, Upd.Accept.effectiveFollowOn, e]

/-! ## The update accept at the UE, and MICO mode at the AMF -/

/-- Upon the REGISTRATION ACCEPT of an update the UE resets the registration attempt
counter and the service request attempt counter, enters 5GMM-REGISTERED and sets the
5GS update status to 5U1 UPDATED. -/
@[req "REQ-24501-5.5.1.3.4-108"]
theorem upd_accept_updated (cfg : Upd.Accept.UeUpdConfig) (u : UeMm) (m : UpdAccept) :
    (Upd.Accept.ueState cfg u m).registrationAttempts = 0 ∧
      (Upd.Accept.ueState cfg u m).serviceRequestAttempts = 0 ∧
      ((Upd.Accept.ueState cfg u m).acc cfg.base.access).state =
        .registered (Upd.Accept.substateAfter cfg m) ∧
      ((Upd.Accept.ueState cfg u m).acc cfg.base.access).updateStatus = .updated := by
  simp only [Upd.Accept.ueState, Reg.Accept.ueState, Reg.Accept.finish, Reg.Accept.setLists]
  split <;> split <;> cases ha : cfg.base.access <;>
    simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc, Reg.Accept.newAccessData]

/-- A UE that does not include the MICO indication IE in its REGISTRATION REQUEST has
MICO mode disabled by the AMF. -/
@[req "REQ-24501-5.5.1.3.4-060"]
theorem mico_disabled_without_indication (c : UpdConfig) (f : UpdFacts)
    (h : f.base.micoRequested = none) : Upd.Accept.micoEnabledAfter c f = false := by
  simp [Upd.Accept.micoEnabledAfter, Reg.Accept.micoIe, h]

/-! ## Retransmission after a handover -/

/-- An undelivered REGISTRATION ACCEPT or REJECT is retransmitted upon successful
completion of an intra AMF handover with the target TA in the TAI list, and upon a
reported handover failure when the N1 NAS signalling connection exists. -/
@[req "REQ-24501-5.5.1.3.8-050" "REQ-24501-5.5.1.3.8-051"]
theorem retransmit_after_handover (cfg : Upd.Amf.Config) (ctx) (s : AmfUpd)
    (h1 : s.undelivered = true) (m) (h2 : s.lastDl = some m) :
    (Upd.Amf.handle cfg ctx s (.input (.handoverCompleted true))).2.2 = [.dl m] ∧
      (Upd.Amf.handle cfg ctx s (.input (.handoverFailed true))).2.2 = [.dl m] := by
  simp [Upd.Amf.handle, Upd.Amf.onHandover, h1, h2]

end FiveGLean.TS24501.MM.AcceptClauses
