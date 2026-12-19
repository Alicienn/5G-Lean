/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.Core
import FiveGLean.TS24501.IE.Sm

/-!
# TS 24.501 clauses 6.4.1.1 and 6.4.1.5A: when the UE shall not request a PDU session

Vocabulary of the UE-requested PDU session establishment procedure and the start
conditions of clauses 6.4.1.1 and 6.4.1.2:

* `Access`, `Kind` (what the UE asks for: a new PDU session, a handover between accesses, the
  transfer of a PDN connection, an MA PDU session ...), `Intent` and `Env` (the facts of the UE
  context the conditions read);
* `Refusal` and `refusals`: every case of "the UE shall not request" of clause 6.4.1.1 (a to g)
  and of clause 6.4.1.2 (emergency PDU sessions, S-NSSAI of a handover, ATSSS, UAS);
* `allocId`, `allocPti`: the allocation of the PDU session ID and of the PTI (clause 6.4.1.2),
  including the PDU session identity value 15 of the N5CW device and the TWIF;
* clause 6.4.1.5A: the maximum number of user-plane resources of a UE in NB-N1 mode and the
  choice of the PDU session to release.
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core

/-- The access over which a request is sent. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

def Access.other : Access → Access
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

theorem Access.other_other (a : Access) : a.other.other = a := by cases a <;> rfl
theorem Access.other_ne (a : Access) : a.other ≠ a := by cases a <;> decide

/-- What the UE requests (clauses 6.4.1.1 and 6.4.1.2). `handover` moves an existing PDU session to
the access over which the message is sent; `epsTransfer` and `untrustedTransfer` transfer a PDN
connection of the EPS or of an untrusted non-3GPP access connected to the EPC; `maNew` establishes
a new MA PDU session; `maUpgrade` a new PDU session that the network may upgrade to an MA PDU
session; `maOtherAccess` user-plane resources over the other access of an MA PDU session;
`maEpsTransfer` the transfer of a PDN connection that is a user-plane resource of an MA PDU
session. -/
inductive Kind where
  | new
  | handover
  | epsTransfer
  | untrustedTransfer
  | maNew
  | maUpgrade
  | maOtherAccess
  | maEpsTransfer
  deriving DecidableEq, Repr

/-- The kinds that reuse the stored PDU session ID of an existing PDU session
(clause 6.4.1.2: handover, transfers, user-plane resources of an MA PDU session). -/
def Kind.isExisting : Kind → Bool
  | .handover | .epsTransfer | .untrustedTransfer | .maOtherAccess | .maEpsTransfer => true
  | _ => false

/-- The kinds that involve an MA PDU session. -/
def Kind.isMa : Kind → Bool
  | .maNew | .maUpgrade | .maOtherAccess | .maEpsTransfer => true
  | _ => false

/-- A request: its kind, whether it is for an emergency PDU session, and the access over which
the PDU SESSION ESTABLISHMENT REQUEST is sent (for a handover, the target access). -/
structure Intent where
  kind : Kind
  emergency : Bool := false
  access : Access := .threeGpp
  deriving DecidableEq, Repr

/-- The device that requests (clause 6.4.1.2: the N5CW device and the TWIF acting on its behalf
use the PDU session identity value 15 in a particular way). -/
inductive Device where
  | ue
  | n5cw
  | twif
  deriving DecidableEq, Repr

/-- The facts of the UE context read by the start conditions. Every `Bool` is the truth of the
condition named by the field; the default is `false` (no restriction). -/
structure Env where
  device : Device := .ue
  /-- The access that the UE currently uses ("current access"). -/
  currentAccess : Access := .threeGpp
  /-- The UE is registered for emergency services over the access. -/
  regEmergency : Access → Bool := fun _ => false
  /-- The UE has an emergency PDU session. -/
  hasEmergencyPdu : Bool := false
  /-- Emergency services are supported in the NG-RAN cell on which the UE camps. -/
  emergencyInCell : Bool := true
  /-- a) the DNN is an LADN DNN of the LADN information IE and the UE is outside its service area. -/
  ladnOutside : Bool := false
  /-- a1) the DNN is in the Extended LADN information IE and no S-NSSAI is used. -/
  exLadnNoSnssai : Bool := false
  /-- a2) the DNN is in the Extended LADN information IE and the S-NSSAI is not associated. -/
  exLadnSnssaiNotAssoc : Bool := false
  /-- a3) DNN and S-NSSAI are in the Extended LADN information IE and the UE is outside. -/
  exLadnOutside : Bool := false
  /-- b) the 3GPP PS data off UE status is "activated". -/
  psDataOffActivated : Bool := false
  /-- The UE uses the PDU session to send uplink IP packets of a 3GPP PS data off exempt service. -/
  usesExemptService : Bool := false
  /-- The UE is in NB-N1 mode. -/
  nbN1 : Bool := false
  /-- The UE indicated preference for user plane CIoT 5GS optimization and the network accepted. -/
  upCiot : Bool := false
  /-- The UE indicated preference for control plane CIoT 5GS optimization and the network accepted. -/
  cpCiot : Bool := false
  /-- The Control plane only indication IE was received for the PDU session. -/
  cpOnlyReceived : Bool := false
  /-- Number of PDU sessions that currently have user-plane resources established. -/
  upCount : Nat := 0
  /-- The UE's maximum number of supported user-plane resources. -/
  upMax : Nat := 1
  /-- f) the UE is not in the NS-AoS of the S-NSSAI. -/
  outsideNsAoS : Bool := false
  /-- g) the S-NSSAI is in the partially allowed NSSAI and the current TA is not in the TA list. -/
  partialTaNotAllowed : Bool := false
  /-- The S-NSSAI of an existing PDU session is in the allowed NSSAI of the access. -/
  snssaiAllowed : Access → Bool := fun _ => true
  /-- The S-NSSAI of an existing PDU session is in the partially allowed NSSAI for 3GPP access. -/
  snssaiPartial3gpp : Bool := false
  /-- The current TAI is in the list of TAs for which the S-NSSAI is allowed. -/
  taInAllowedList : Bool := true
  /-- The UE is registered over both accesses in the same PLMN and the S-NSSAI to provide is not in
  the allowed NSSAIs of both accesses. -/
  maSnssaiNotInBoth : Bool := false
  /-- The network supports ATSSS. -/
  atsssSupported : Bool := true
  /-- A service level authentication and authorization procedure is ongoing for the same DNN and
  S-NSSAI (UAS services). -/
  slaaOngoingSame : Bool := false
  /-- PDU session IDs in use over either access. -/
  usedIds : List Nat := []
  /-- PTI values in use. -/
  usedPtis : List Nat := []
  deriving Inhabited

/-- Why the UE shall not request the establishment (the cases of clauses 6.4.1.1 and 6.4.1.2). -/
inductive Refusal where
  | ladnOutside | exLadnNoSnssai | exLadnSnssaiNotAssoc | exLadnOutside
  | psDataOffTransfer
  | upResourcesFull
  | cpOnlyTransfer
  | outsideNsAoS
  | partialTaNotAllowed
  | nonEmergencyWhileEmergencyReg
  | emergencyOnOtherAccess
  | secondEmergency
  | emergencyNotSupportedInCell
  | snssaiNotAllowedForTarget
  | snssaiPartialTaNotAllowed
  | maWithoutAtsss
  | maSnssaiNotInBoth
  | slaaOngoing
  deriving DecidableEq, Repr

/-- The transfer of a PDU session or PDN connection to 3GPP access that comes from non-3GPP. -/
def Intent.toThreeGpp (i : Intent) : Bool :=
  i.access == .threeGpp && (i.kind == .handover || i.kind == .untrustedTransfer)

/-- Every case of "the UE shall not request a PDU session establishment" with its truth value in an
environment, in the order of the clauses. -/
@[req "REQ-24501-6.4.1.1-001" "REQ-24501-6.4.1.2-006" "REQ-24501-6.4.1.2-007"
  "REQ-24501-6.4.1.2-008" "REQ-24501-6.4.1.2-041" "REQ-24501-6.4.1.2-046" "REQ-24501-6.4.1.2-047"
  "REQ-24501-6.4.1.2-051" "REQ-24501-6.4.1.2-054" "REQ-24501-6.4.1.2-055" "REQ-24501-6.4.1.2-076"
  "REQ-24501-6.4.1.2-132"]
def conds (e : Env) (i : Intent) : List (Refusal × Bool) :=
  let c := i.access == i.access  -- the access of the request
  let _ := c
  [ (.ladnOutside, e.ladnOutside),
    (.exLadnNoSnssai, e.exLadnNoSnssai),
    (.exLadnSnssaiNotAssoc, e.exLadnSnssaiNotAssoc),
    (.exLadnOutside, e.exLadnOutside),
    -- b) transfer from non-3GPP access to 3GPP access with PS data off activated
    (.psDataOffTransfer,
      i.kind == .handover && i.access == .threeGpp && e.psDataOffActivated && !e.usesExemptService),
    -- c) and e) NB-N1 mode with user plane CIoT 5GS optimization and all user-plane resources used
    (.upResourcesFull, e.nbN1 && e.upCiot && decide (e.upMax ≤ e.upCount)
      && (i.kind != .handover || i.access == .threeGpp)),
    -- d) transfer from 3GPP access to non-3GPP access with control plane only indication
    (.cpOnlyTransfer,
      i.kind == .handover && i.access == .nonThreeGpp && e.cpCiot && e.cpOnlyReceived),
    (.outsideNsAoS, e.outsideNsAoS),
    (.partialTaNotAllowed, e.partialTaNotAllowed),
    (.nonEmergencyWhileEmergencyReg, !i.emergency && e.regEmergency e.currentAccess),
    (.emergencyOnOtherAccess,
      i.emergency && e.regEmergency e.currentAccess && i.access != e.currentAccess
        && !i.kind.isExisting),
    (.secondEmergency, i.emergency && e.hasEmergencyPdu && !i.kind.isExisting),
    (.emergencyNotSupportedInCell,
      i.emergency && i.toThreeGpp && !e.emergencyInCell),
    -- handover of a non-emergency PDU session: S-NSSAI of the target access
    (.snssaiNotAllowedForTarget,
      !i.emergency && i.kind == .handover &&
        !e.snssaiAllowed i.access && !(i.access == .threeGpp && e.snssaiPartial3gpp)),
    (.snssaiPartialTaNotAllowed,
      !i.emergency && i.kind == .handover && i.access == .threeGpp &&
        !e.snssaiAllowed .threeGpp && e.snssaiPartial3gpp && !e.taInAllowedList),
    (.maWithoutAtsss, i.kind.isMa && !e.atsssSupported),
    (.maSnssaiNotInBoth, i.kind == .maNew && e.maSnssaiNotInBoth),
    (.slaaOngoing, e.slaaOngoingSame) ]

/-- All the refusals that apply. -/
def refusals (e : Env) (i : Intent) : List Refusal :=
  (conds e i).filterMap fun p => if p.2 then some p.1 else none

/-- The first refusal, if any (`none`: the UE may request). -/
def refusal (e : Env) (i : Intent) : Option Refusal := (refusals e i).head?

theorem mem_refusals {e : Env} {i : Intent} {r : Refusal} :
    r ∈ refusals e i ↔ (r, true) ∈ conds e i := by
  unfold refusals
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨r', b⟩, hm, h⟩
    cases b <;> simp at h
    rw [← h]; exact hm
  · intro h
    exact ⟨(r, true), h, by simp⟩

/-- The UE may request iff no case applies. -/
def mayRequest (e : Env) (i : Intent) : Bool := (refusals e i).isEmpty

theorem refusal_none_iff {e : Env} {i : Intent} : refusal e i = none ↔ mayRequest e i = true := by
  simp [refusal, mayRequest, List.head?_eq_none_iff]

/-- Soundness of the start conditions: a request is never made while an LADN, NS-AoS or
partially-allowed-NSSAI restriction (a to g of clause 6.4.1.1) applies. -/
@[req "REQ-24501-6.4.1.1-001"]
theorem mayRequest_restrictions {e : Env} {i : Intent} (h : mayRequest e i = true) :
    e.ladnOutside = false ∧ e.exLadnNoSnssai = false ∧ e.exLadnSnssaiNotAssoc = false ∧
    e.exLadnOutside = false ∧ e.outsideNsAoS = false ∧ e.partialTaNotAllowed = false := by
  have hn : ∀ r, r ∈ refusals e i → False := by
    intro r hr
    simp [mayRequest, List.isEmpty_iff] at h
    simp [h] at hr
  have key : ∀ r b, (r, b) ∈ conds e i → b = true → False := by
    intro r b hm hb
    subst hb
    exact hn r (mem_refusals.2 hm)
  have k : ∀ r : Refusal, ∀ b : Bool, (r, b) ∈ conds e i → b = false := by
    intro r b hm
    cases b with
    | false => rfl
    | true => exact (key r true hm rfl).elim
  have g : ∀ (r : Refusal) (b : Bool), (r, b) ∈ conds e i → b = false := k
  refine ⟨g .ladnOutside _ ?_, g .exLadnNoSnssai _ ?_, g .exLadnSnssaiNotAssoc _ ?_,
    g .exLadnOutside _ ?_, g .outsideNsAoS _ ?_, g .partialTaNotAllowed _ ?_⟩ <;> simp [conds]

/-- b): no transfer of a PDU session from non-3GPP to 3GPP access with PS data off activated unless
an exempt service is used. -/
@[req "REQ-24501-6.4.1.1-001"]
theorem psDataOff_refused {e : Env} {i : Intent} (hk : i.kind = .handover) (ha : i.access = .threeGpp)
    (h1 : e.psDataOffActivated = true) (h2 : e.usesExemptService = false) :
    .psDataOffTransfer ∈ refusals e i := by
  rw [mem_refusals]; simp [conds, hk, ha, h1, h2]

/-- A second emergency PDU session is refused (clause 6.4.1.2). -/
@[req "REQ-24501-6.4.1.2-041"]
theorem secondEmergency_refused {e : Env} {i : Intent} (hk : i.kind = .new) (he : i.emergency = true)
    (h : e.hasEmergencyPdu = true) : .secondEmergency ∈ refusals e i := by
  rw [mem_refusals]; simp [conds, hk, he, h, Kind.isExisting]

/-- A non-emergency PDU session is not requested when registered for emergency services. -/
@[req "REQ-24501-6.4.1.2-006"]
theorem nonEmergency_refused {e : Env} {i : Intent} (he : i.emergency = false)
    (h : e.regEmergency e.currentAccess = true) : .nonEmergencyWhileEmergencyReg ∈ refusals e i := by
  rw [mem_refusals]; simp [conds, he, h]

/-- An MA PDU session is not requested in a network that does not support ATSSS. -/
@[req "REQ-24501-6.4.1.2-051" "REQ-24501-6.4.1.2-054" "REQ-24501-6.4.1.2-076"]
theorem ma_refused {e : Env} {i : Intent} (hk : i.kind.isMa = true) (h : e.atsssSupported = false) :
    .maWithoutAtsss ∈ refusals e i := by
  rw [mem_refusals]; simp [conds, hk, h]

/-- The UE may transfer an existing emergency PDU session even if it already has one. -/
@[req "REQ-24501-6.4.1.2-042"]
theorem emergency_transfer_not_second {e : Env} {i : Intent} (hk : i.kind.isExisting = true) :
    .secondEmergency ∉ refusals e i := by
  rw [mem_refusals]; simp [conds, hk]

/-! ## Allocation of the PDU session ID and of the PTI (clause 6.4.1.2) -/

/-- The PDU session identity value 15 (reserved for the N5CW device and the TWIF). -/
def pdu15 : Nat := 15

/-- The PDU session ID of a new PDU session: a value 1 to 15 not used over either access; the N5CW
device supporting 3GPP access refrains from allocating 15 and the TWIF allocates 15. -/
@[req "REQ-24501-6.4.1.2-002" "REQ-24501-6.4.1.2-003" "REQ-24501-6.4.1.2-004"]
def allocId (e : Env) : Option Nat :=
  match e.device with
  | .twif => if pdu15 ∈ e.usedIds then none else some pdu15
  | .n5cw => ((List.range 14).map (· + 1)).find? (fun n => n ∉ e.usedIds)
  | .ue => ((List.range 15).map (· + 1)).find? (fun n => n ∉ e.usedIds)

theorem allocId_unused {e : Env} {n : Nat} (h : allocId e = some n) : n ∉ e.usedIds := by
  unfold allocId at h
  split at h
  · split at h <;> simp_all
  · have := List.find?_some h; simpa using this
  · have := List.find?_some h; simpa using this

theorem allocId_range {e : Env} {n : Nat} (h : allocId e = some n) : 1 ≤ n ∧ n ≤ 15 := by
  unfold allocId at h
  split at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq, pdu15] at h; omega
  · have := List.mem_of_find?_eq_some h
    simp only [List.mem_map, List.mem_range] at this
    omega
  · have := List.mem_of_find?_eq_some h
    simp only [List.mem_map, List.mem_range] at this
    omega

/-- The N5CW device supporting 3GPP access never allocates the value 15. -/
@[req "REQ-24501-6.4.1.2-003"]
theorem n5cw_not15 {e : Env} {n : Nat} (hd : e.device = .n5cw) (h : allocId e = some n) : n ≠ 15 := by
  simp only [allocId, hd] at h
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at this
  omega

/-- The TWIF allocates the value 15 (when it is free). -/
@[req "REQ-24501-6.4.1.2-004"]
theorem twif_is15 {e : Env} {n : Nat} (hd : e.device = .twif) (h : allocId e = some n) : n = 15 := by
  simp only [allocId, hd] at h
  split at h <;> simp_all [pdu15]

/-- The PTI: a value 1 to 254 currently not used (0 means "no procedure transaction identity"
and 255 is reserved). -/
@[req "REQ-24501-6.4.1.2-005"]
def allocPti (e : Env) : Option Nat :=
  ((List.range 254).map (· + 1)).find? (fun n => n ∉ e.usedPtis)

theorem allocPti_unused {e : Env} {n : Nat} (h : allocPti e = some n) : n ∉ e.usedPtis := by
  have := List.find?_some h; simpa using this

theorem allocPti_range {e : Env} {n : Nat} (h : allocPti e = some n) : 1 ≤ n ∧ n ≤ 254 := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at this
  omega

/-! ## Clause 6.4.1.5A: user-plane resources of a UE in NB-N1 mode -/

/-- The UE's maximum number of supported user-plane resources: two when the Multiple user-plane
resources support bit was set to "Multiple user-plane resources supported" at registration, one
otherwise. -/
@[req "REQ-24501-6.4.1.5A-001"]
def maxUpResources (multipleSupported : Bool) : Nat := if multipleSupported then 2 else 1

/-- A PDU session with active user-plane resources. -/
structure UpSession where
  id : Nat
  /-- The PDU session is used for exception data reporting (clause 6.2.13). -/
  exceptionData : Bool := false
  deriving DecidableEq, Repr

/-- The choice of the PDU sessions to release when the maximum is reached and the upper layers ask
for more user-plane resources (implementation specific: `pick` selects among the candidates): a PDU
session used for exception data reporting is never released (clause 6.4.1.5A). -/
@[req "REQ-24501-6.4.1.5A-001"]
def releaseCandidates (active : List UpSession) : List UpSession := active.filter (fun s => !s.exceptionData)

/-- The PDU session released to cater for the request of user-plane resources for exception data
reporting (the choice among the active PDU sessions is implementation specific): when the maximum
is reached, a PDU session that has user-plane resources is released. -/
@[req "REQ-24501-6.4.1.5A-002"]
def releaseForExceptionData (pick : List UpSession → Option UpSession) (max : Nat)
    (active : List UpSession) : Option UpSession :=
  if max ≤ active.length then pick active else none

/-- The release is requested via explicit 5GSM signalling (a PDU SESSION RELEASE REQUEST). -/
@[req "REQ-24501-6.4.1.5A-003"]
def releaseViaSignalling (s : UpSession) : Nat := s.id

theorem releaseCandidates_no_exception (active : List UpSession) :
    ∀ s ∈ releaseCandidates active, s.exceptionData = false := by
  intro s hs
  simpa [releaseCandidates] using (List.mem_filter.1 hs).2

theorem releaseCandidates_sub (active : List UpSession) : ∀ s ∈ releaseCandidates active, s ∈ active :=
  fun _ hs => (List.mem_filter.1 hs).1

theorem releaseForExceptionData_active {pick : List UpSession → Option UpSession}
    (hpick : ∀ l s, pick l = some s → s ∈ l) {max : Nat} {active : List UpSession} {s : UpSession}
    (h : releaseForExceptionData pick max active = some s) : s ∈ active := by
  unfold releaseForExceptionData at h
  split at h
  · exact hpick _ _ h
  · simp at h

theorem releaseForExceptionData_full {pick : List UpSession → Option UpSession} {max : Nat}
    {active : List UpSession} {s : UpSession} (h : releaseForExceptionData pick max active = some s) :
    max ≤ active.length := by
  unfold releaseForExceptionData at h
  split at h
  · assumption
  · simp at h

end FiveGLean.TS24501.SM.Est
