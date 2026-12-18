/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2Assist

/-!
# Properties of the paging assistance information (clauses 5.3.24, 5.3.25, 5.3.27)

* `usable_requires_received`: the UE uses the information only if the Negotiated IE
  was received in the last counting registration.
* `ue_deleted_without_ie`: a counting registration without the IE deletes the
  information.
* `net_deleted_if_rejected`: the network deletes the information if it does not accept.
* `periodic_peips_unchanged`: a periodic registration changes nothing for PEIPS.
* `suspend_resume`: establishing an emergency PDU session suspends the use, a release
  resumes it.
* `eps_transfer_only_peips`: the transfer to EPS resumes only PEIPS.
* `emergency_registration_no_probability`: no UE paging probability in the listed
  registrations.
-/

namespace FiveGLean.TS24501.MM.Gen2.Assist

open FiveGLean.Core FiveGLean.TS24501.MM

theorem usable_requires_received (u : UeAssist) (h : u.usable = true) : u.receivedLast = true := by
  simp [UeAssist.usable] at h
  exact h.1

theorem ue_deleted_without_ie (k : Kind) (t : RegType) (e m : Bool) (u : UeAssist) (h : counts k t = true) :
    (ueOnRegistration k t e m none u).info = none ∧ (ueOnRegistration k t e m none u).usable = false := by
  simp [ueOnRegistration, h, UeAssist.usable]

theorem ue_received (k : Kind) (t : RegType) (e m : Bool) (b : Bytes) (u : UeAssist) (h : counts k t = true) :
    (ueOnRegistration k t e m (some b) u).usable = true := by
  simp [ueOnRegistration, h, UeAssist.usable]

theorem net_deleted_if_rejected (k : Kind) (t : RegType) (s : Bool) (b : Option Bytes) (n : NetAssist)
    (h : counts k t = true) : (netOnRegistration k t s false b n).info = none := by
  simp [netOnRegistration, h]

theorem net_stores_if_accepted (k : Kind) (t : RegType) (s : Bool) (b : Option Bytes) (n : NetAssist)
    (h : counts k t = true) : (netOnRegistration k t s true b n).info = b := by
  simp [netOnRegistration, h]

theorem periodic_peips_unchanged (e m : Bool) (b : Option Bytes) (u : UeAssist) :
    ueOnRegistration .peips .periodic e m b u = u := by
  simp [ueOnRegistration, counts]

theorem suspend_resume (k : Kind) (u : UeAssist) (h : u.receivedLast = true) :
    ((u.onEvent k .established).usable = false) ∧ ((u.onEvent k .established).onEvent k .released).usable = true := by
  simp [UeAssist.onEvent, h, UeAssist.usable, resumes]

theorem eps_transfer_only_peips : resumes .wus .transferToEps = false ∧ resumes .peips .transferToEps = true := by
  simp [resumes]

theorem emergency_registration_no_probability (s w : Bool) :
    mayIncludeProbability s w { initialForEmergency := true } = false := by
  simp [mayIncludeProbability, RegFacts.forbidsProbability]

theorem lpwus_valid_default : ({} : LpWusSupport).valid = true := rfl

end FiveGLean.TS24501.MM.Gen2.Assist
