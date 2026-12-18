/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Misc

/-!
# Properties of the miscellaneous 5GMM functions (clauses 5.3.10 to 5.3.19A)
-/

namespace FiveGLean.TS24501.MM.Misc

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## The restart rule -/

/-- If `t1 > t`, the timer restarts with `t1 - t`. -/
@[req "REQ-24501-5.3.17-018" "REQ-24501-5.3.19A.1-005" "REQ-24501-5.3.19A.2-007"]
theorem resume_restart (t1 t : Nat) (h : t < t1) : resume t1 (some t) = .restart (t1 - t) := by
  simp [resume, h]

/-- If the UE cannot determine `t`, the timer restarts with `t1`. -/
@[req "REQ-24501-5.3.17-019" "REQ-24501-5.3.19A.1-006" "REQ-24501-5.3.19A.2-008"]
theorem resume_unknown (t1 : Nat) : resume t1 none = .restart t1 := rfl

/-- If `t1 ≤ t` the time is over. -/
theorem resume_expired (t1 t : Nat) (h : t1 ≤ t) : resume t1 (some t) = .expired := by
  simp [resume, Nat.not_lt.mpr h]

/-- A restarted timer never exceeds the remaining time at switch off. -/
theorem resume_le (t1 : Nat) (e : Option Nat) (v : Nat) (h : resume t1 e = .restart v) : v ≤ t1 := by
  cases e with
  | none => simp [resume] at h; omega
  | some t =>
    by_cases ht : t < t1
    · simp [resume, ht] at h; omega
    · simp [resume, ht] at h

/-! ## Emergency numbers -/

/-- A stored local list never exceeds ten entries. -/
@[req "REQ-24501-5.3.12-014"]
theorem localOn3gpp_length (reg : NetId) (s : Em) (h : s.loc.length ≤ maxLocalEm) (o : Option (List Bytes)) :
    (localOn3gpp reg s o).loc.length ≤ maxLocalEm := by
  cases o with
  | some l' => simpa [localOn3gpp] using Nat.min_le_left maxLocalEm l'.length
  | none =>
    cases hs : s.locSrc with
    | none => simpa [localOn3gpp, hs] using h
    | some src =>
      by_cases c : (src.mcc != reg.mcc) = true
      · simp [localOn3gpp, hs, c]
      · simpa [localOn3gpp, hs, c] using h

/-- The received local list replaces the stored one. -/
@[req "REQ-24501-5.3.12-006"]
theorem localOn3gpp_replace (reg : NetId) (s : Em) (l : List Bytes) (h : l.length ≤ maxLocalEm) :
    (localOn3gpp reg s (some l)).loc = l := by
  simp [localOn3gpp, List.take_of_length_le h]

/-- Without a local list, the stored list is kept in the same country. -/
@[req "REQ-24501-5.3.12-009"]
theorem localOn3gpp_keep (reg src : NetId) (s : Em) (h : s.locSrc = some src) (hc : src.mcc = reg.mcc) :
    localOn3gpp reg s none = s := by
  simp [localOn3gpp, h, hc]

/-- The lists are empty after switch off. -/
@[req "REQ-24501-5.3.12-013"]
theorem emOnSwitchOff_empty (s : Em) : (emOnSwitchOffOrUsimRemoved s).loc = [] ∧ (emOnSwitchOffOrUsimRemoved s).ext = [] :=
  ⟨rfl, rfl⟩

/-- Over non-3GPP access, with nothing received and no condition met the stored
state is kept. -/
@[req "REQ-24501-5.3.12A.1-001"]
theorem onAcceptNon3gpp_empty (snpn : Bool) (c : NonCtx) (reg : NetId) (s : Em)
    (h : discardExtNon3gpp c reg s = false) : onAcceptNon3gpp snpn c reg s {} = s := by
  simp [onAcceptNon3gpp, h]

/-! ## Forbidden tracking areas -/

/-- A list never holds more than `cap` TAIs. -/
@[req "REQ-24501-5.3.13-015"]
theorem insertTai_length (cap : Nat) (l : List Tai) (t : Tai) : (insertTai cap l t).length ≤ cap := by
  simp [insertTai]
  omega

/-- The inserted TAI is the newest entry (when the capacity is not zero); the
oldest entries are the ones dropped. -/
@[req "REQ-24501-5.3.13-016"]
theorem insertTai_getLast (cap : Nat) (l : List Tai) (t : Tai) (h : 0 < cap) :
    (insertTai cap l t).getLast? = some t := by
  simp only [insertTai]
  rw [List.getLast?_drop]
  simp
  omega

/-- No removal when registered for emergency services. -/
@[req "REQ-24501-5.3.13-011"]
theorem removeTais_emergency (s : ForbStore) (a : Access) (k : Scope) (tais : List Tai) :
    removeTais s a k true tais = s := rfl

/-- Causes #12 and #13 update a list over every access; #15 and #62 only over 3GPP. -/
@[req "REQ-24501-5.3.13-014"]
theorem causeList_wireline (c : Nat) (h : c ≠ 12 ∧ c ≠ 13) : causeList .nonThreeGpp c = none := by
  unfold causeList
  split <;> simp_all

/-- The four causes of the 3GPP access update a list. -/
@[req "REQ-24501-5.3.13-012"]
theorem causeList_3gpp : (causeList .threeGpp 12).isSome ∧ (causeList .threeGpp 13).isSome ∧
    (causeList .threeGpp 15).isSome ∧ (causeList .threeGpp 62).isSome := by decide

/-- The periodic erase period is only valid in 12 to 24 hours. -/
@[req "REQ-24501-5.3.13-006"]
theorem periodicEraseDue_range (p e : Nat) (h : periodicEraseDue p e = true) : 12 ≤ p ∧ p ≤ 24 := by
  simp [periodicEraseDue, validErasePeriod] at h
  omega

/-- Switch off, USIM removal and the periodic erasure delete every list of every access. -/
@[req "REQ-24501-5.3.13-004"]
theorem forbErase_get (ev : ForbErase) (h : ∀ x y, ev ≠ .subscriberEntryUpdated x y) (s : ForbStore) (a : Access) (k : Scope) :
    (forbErase ev s).get a k = {} := by
  cases ev with
  | subscriberEntryUpdated x y => exact absurd rfl (h x y)
  | _ => cases a <;> simp [forbErase, ForbStore.get, ForbStore.entries]

/-- SNPN access operation mode does not change the forbidden PLMN lists. -/
@[req "REQ-24501-5.3.13A-001"]
theorem toggleSnpnMode_id (b : Bool) (l : PlmnLists) : toggleSnpnMode b l = l := rfl

/-! ## Equivalent PLMNs -/

/-- The stored list has at most 16 entries and contains the registered PLMN. -/
@[req "REQ-24501-5.3.14-003"]
theorem eqAfterRegistration_len (r : Bytes) (l : List Bytes) :
    (eqAfterRegistration r (some l)).length ≤ maxEqPlmns := by
  unfold eqAfterRegistration
  exact List.length_take_le _ _

@[req "REQ-24501-5.3.14-001"]
theorem eqAfterRegistration_mem (r : Bytes) (l : List Bytes) (_h : 0 < maxEqPlmns) :
    r ∈ eqAfterRegistration r (some l) := by
  simp [eqAfterRegistration, maxEqPlmns]

/-- Equivalence is symmetric. -/
@[req "REQ-24501-5.3.14-002"]
theorem equivalentPlmn_symm (l : List Bytes) (a b : Bytes) : equivalentPlmn l a b = equivalentPlmn l b a := by
  unfold equivalentPlmn
  have h1 : (a == b) = (b == a) := by
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : ¬ b = a := fun h => hab h.symm
      rw [beq_false_of_ne hab, beq_false_of_ne hba]
  rw [h1, Bool.and_comm (l.contains a)]

/-- A registration without a downloaded list deletes the list. -/
theorem eqAfterRegistration_none (r : Bytes) : eqAfterRegistration r none = [] := rfl

/-- The lists of the two accesses are managed independently. -/
@[req "REQ-24501-5.3.14-006"]
theorem eqRegister_other (e : EqPlmns) (r : Bytes) (d : Option (List Bytes)) :
    eqOf (eqRegister e .threeGpp r d) .nonThreeGpp = eqOf e .nonThreeGpp := rfl

/-- A non-supporting UE stores no list of equivalent SNPNs. -/
@[req "REQ-24501-5.3.14A-001"]
theorem eqSnpnStore_unsupported (e : EqSnpns) (h : e.supported = false) (a : Access) (k : Bytes) (l : List Bytes) :
    eqSnpnStore e a k l = e := by
  simp [eqSnpnStore, h]

/-- USIM removal deletes every list of equivalent SNPNs. -/
@[req "REQ-24501-5.3.14A-007"]
theorem eqSnpnDelete_usim (e : EqSnpns) (a : Access) (k : Bytes) :
    eqSnpnOf (eqSnpnDelete e .usimRemoved) a k = [] := by
  cases a <;> simp [eqSnpnOf, eqSnpnDelete]

/-! ## 5G-GUTI deletion -/

/-- The 5G-GUTI is always deleted in 5GMM-REGISTERED. -/
@[req "REQ-24501-5.3.15A-003"]
theorem onGutiDeleted_guti (follow lastN1 : Bool) (d : AccessData) (sub : RegSub) (h : d.state = .registered sub) :
    (onGutiDeleted follow lastN1 d).guti = none := by
  unfold onGutiDeleted
  rw [h]
  simp only
  split <;> simp

/-- With the `should` options followed: 5U2, TAI deleted, 5GMM-DEREGISTERED. -/
@[req "REQ-24501-5.3.15A-001" "REQ-24501-5.3.15A-002"]
theorem onGutiDeleted_follow (d : AccessData) (sub : RegSub) (h : d.state = .registered sub) :
    (onGutiDeleted true true d).updateStatus = .notUpdated ∧ (onGutiDeleted true true d).lastVisitedTai = none ∧
    (onGutiDeleted true true d).taiList = [] ∧ (onGutiDeleted true true d).state = .deregistered .normalService := by
  unfold onGutiDeleted
  rw [h]
  simp

/-! ## eDRX -/

/-- No eDRX request in a registration for emergency services. -/
@[req "REQ-24501-5.3.16-002"]
theorem requestEdrx_emergency (w : Bool) : requestEdrx w true = false := by simp [requestEdrx]

/-- With an emergency PDU session eDRX is not used. -/
@[req "REQ-24501-5.3.16-005" "REQ-24501-5.3.16-009"]
theorem edrx_emergency_pdu (e : Edrx) : drxOf { e with emergencyPdu := true } = .ueSpecific := by
  simp [drxOf, edrxInUse]

/-- eDRX is used only if the IE was negotiated. -/
@[req "REQ-24501-5.3.16-005"]
theorem edrxInUse_negotiated (e : Edrx) (h : edrxInUse e = true) : e.negotiated = true := by
  simp [edrxInUse] at h
  exact h.1.1

/-- After the release of the emergency PDU session eDRX resumes when parameters
were negotiated and the release was not local. -/
@[req "REQ-24501-5.3.16-006" "REQ-24501-5.3.16-007"]
theorem eDrx_resumes (e : Edrx) (h : e.negotiated = true) (hb : e.blocked = false) :
    edrxInUse (onEmergencyPduReleased e false) = true := by
  simp [onEmergencyPduReleased, edrxInUse, h, hb]

/-- After a local release no eDRX until a synchronizing procedure delivers parameters. -/
@[req "REQ-24501-5.3.16-008"]
theorem eDrx_local_release (e : Edrx) : edrxInUse (onEmergencyPduReleased e true) = false := by
  simp [onEmergencyPduReleased, edrxInUse]

theorem eDrx_sync (e : Edrx) (r : Bool) : (onSyncProcedure e r true).blocked = false := rfl

/-- The network uses the UE specific DRX with the old 5G-GUTI. -/
@[req "REQ-24501-5.3.16-011"]
theorem networkDrx_old (e : Edrx) (h : e.negotiated = true) (h1 : e.emergencyPdu = false) (h2 : e.blocked = false) :
    networkDrxFor e true false = .ueSpecific := by
  simp [networkDrxFor, h, h1, h2]

/-! ## Service gap control -/

/-- T3447 is not started for an exempt cause. -/
@[req "REQ-24501-5.3.17-005" "REQ-24501-5.3.17-008"]
theorem sgc_no_start_exempt (u : SgcUe) (c : ConnCause) (h : c.exempt = true) : onConnectionReleased u c = u := by
  unfold onConnectionReleased
  split
  · simp [h]
  · rfl

/-- A zero value does not start T3447. -/
@[req "REQ-24501-5.3.17-004"]
theorem sgc_no_start_zero (u : SgcUe) (c : ConnCause) (h : u.value = some 0) : onConnectionReleased u c = u := by
  simp [onConnectionReleased, h]

/-- The network does not start T3447 if it is already running. -/
@[req "REQ-24501-5.3.17-010"]
theorem amfT3447_running (t : PTimer) (c : ConnCause) (s u : Bool) (a b : Nat) (h : t.running = true) :
    amfT3447 t c s u a b = t := by
  unfold amfT3447
  repeat' split
  all_goals simp_all [PTimer.startIfStopped]

/-- The value for a UE that supports SGC is four minutes less. -/
@[req "REQ-24501-5.3.17-011" "REQ-24501-5.3.17-012"]
theorem amfT3447_values (c : ConnCause) (hc : c.exempt = false) (a b : Nat) (hb : b ≠ 0) :
    amfT3447 {} c true true a b = PTimer.start (a - fourMinutes) ∧
    amfT3447 {} c true false a b = PTimer.start a := by
  simp [amfT3447, hc, hb, PTimer.startIfStopped, PTimer.running]

/-- The value received after the inter-system change replaces the stored one and
the running timer is not touched. -/
@[req "REQ-24501-5.3.17-013" "REQ-24501-5.3.17-014"]
theorem onS1ToN1Accept_timer (u : SgcUe) (ie : Option Nat) : (onS1ToN1Accept u ie).timer = u.timer := by
  unfold onS1ToN1Accept
  split
  · split <;> rfl
  · rfl

/-! ## Enhanced coverage, back-off, T3245 -/

/-- A restricted UE does not use enhanced coverage in the registered PLMN. -/
@[req "REQ-24501-5.3.18-004"]
theorem ecAllowedIn_registered (r : EcRestriction) (h : r ≠ .notRestricted) (reg : Bytes) (eq : List Bytes) :
    ecAllowedIn r reg eq reg = false := by
  cases r <;> simp_all [ecAllowedIn]

/-- High priority UEs are not rejected when the policy says so. -/
@[req "REQ-24501-5.3.19-005"]
theorem mayRejectCpData_hp (b : Option Nat) : mayRejectCpData b true true = false := by
  simp [mayRejectCpData]

/-- T3448 values stay within the spread. -/
@[req "REQ-24501-5.3.19-003"]
theorem t3448Value_range (base spread i v : Nat) (h : t3448Value true true true base spread i = some v) :
    base ≤ v ∧ v ≤ base + spread := by
  simp [t3448Value] at h
  have := Nat.mod_lt i (by omega : spread + 1 > 0)
  omega

/-- T3245 starts only when not running. -/
@[req "REQ-24501-5.3.19A.1-001"]
theorem plmnT3245Start_running (t : PTimer) (v : Nat) (h : t.running = true) : plmnT3245Start true t v = t := by
  simp [plmnT3245Start, PTimer.startIfStopped, h]

/-- On expiry the lists are erased unless registered for disaster roaming. -/
@[req "REQ-24501-5.3.19A.1-002"]
theorem plmnT3245Expiry_erase (p : PlmnForbid) :
    (plmnT3245Expiry false p).forbiddenPlmn = [] ∧ (plmnT3245Expiry false p).usimValid3gpp = true := ⟨rfl, rfl⟩

theorem plmnT3245Expiry_disaster (p : PlmnForbid) : plmnT3245Expiry true p = p := rfl

/-- The SNPN value lies within the range. -/
@[req "REQ-24501-5.3.19A.2-002" "REQ-24501-5.3.19A.2-003"]
theorem drawIn_range (r : Nat × Nat) (u : Nat) (h : r.1 ≤ r.2) : r.1 ≤ drawIn r u ∧ drawIn r u ≤ r.2 := by
  have := Nat.mod_lt u (by omega : r.2 - r.1 + 1 > 0)
  simp [drawIn]
  omega

/-- Without localized services the range is 12 h to 24 h. -/
@[req "REQ-24501-5.3.19A.2-001"]
theorem snpnT3245Range_plain (n : Option (Nat × Nat)) : snpnT3245Range false n = (h12, h24) := rfl

/-- The next valid time period gives the range for localized services. -/
@[req "REQ-24501-5.3.19A.2-003"]
theorem snpnT3245Range_localized (r : Nat × Nat) : snpnT3245Range true (some r) = r := rfl

/-- Expiry erases every SNPN list. -/
@[req "REQ-24501-5.3.19A.2-004"]
theorem snpnT3245Expiry_empty (p : SnpnForbid) : snpnT3245Expiry p = {} := rfl

end FiveGLean.TS24501.MM.Misc
