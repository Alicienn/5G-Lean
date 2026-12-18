/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gaps

/-!
# Properties of the remaining 5GMM behaviour of `Gaps`

* `resync_first`: the first #21 failure triggers re-synchronisation and a new
  5G AKA procedure.
* `reset_clears`: a reset of the registration attempt counter stops T3519 and
  deletes the SUCI.
* `t3502_started_resets`: starting T3502 resets the two auxiliary counters.
* `ecall_deletes`: the eCall inactivity procedure deletes the 5G-GUTI and the
  ngKSI and enters 5GMM-DEREGISTERED.eCALL-INACTIVE.
* `t3527_bounded`: the UE retransmits at most four times.
* `release_keeps_emergency`: only emergency PDU sessions remain after the release.
-/

namespace FiveGLean.TS24501.MM.Gaps

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

theorem resync_first (m : Bool) : onFailureCause m true 21 = .resynchroniseThenAka := rfl

theorem afterIdentity_wrong : afterIdentity false = .newAuthenticationRequest := rfl

theorem afterIdentity_right : afterIdentity true = .authenticationReject := rfl

theorem reset_clears (att : Bool) (a : Access) (c : RegCounters) :
    (c.apply att a .powerOn).regAttempts = 0 ∧ (c.apply att a .powerOn).t3519Running = false ∧
    (c.apply att a .powerOn).suci = none := by
  simp [RegCounters.apply, resetsRegAttempts, resetsLowerLayer]

theorem t3502_started_resets (att : Bool) (a : Access) (c : RegCounters) :
    (c.apply att a .t3502Started).t3511Stops = 0 ∧ (c.apply att a .t3502Started).whileT3502 = 0 := by
  simp [RegCounters.apply, resetsRegAttempts, resetsLowerLayer]

theorem tai_changed_needs_attempting (a : Access) (c : RegCounters) :
    (c.apply false a .taiChanged).regAttempts = c.regAttempts := by
  simp [RegCounters.apply, resetsRegAttempts, resetsLowerLayer]

theorem ecall_deletes (u : UeMm) (a : Access) (s : Bool) :
    ((ecallInactivity u a s).ue.acc a).guti = none ∧
    ((ecallInactivity u a s).ue.acc a).state = .deregistered .eCallInactive ∧
    ((ecallInactivity u a s).ue.acc a).store.current = none := by
  simp [ecallInactivity, UeMm.acc_setAcc, Store.deleteKsi]

theorem ecall_resets_counters (u : UeMm) (a : Access) (s : Bool) :
    (ecallInactivity u a s).ue.registrationAttempts = 0 := by
  simp [ecallInactivity, UeMm.setAcc]; cases a <;> rfl

theorem ecall_notStarted_plmnSearch (i a b c d : Bool) :
    ecallStart (.registered .plmnSearch) i a b c d = false := by
  simp [ecallStart]

theorem t3527_bounded (u : ProseUe) (p : Nat) (n : Nat) (m : Msg)
    (h : u.t3527 = some n) (hl : u.last = some m) (h4 : 4 ≤ n) :
    (u.onT3527 p).1.t3527 = none := by
  have : ¬ (n + 1 < 5) := by omega
  simp [ProseUe.onT3527, h, hl, this]

theorem t3527_first (u : ProseUe) (p : Nat) (m : Msg) (h : u.t3527 = some 0) (hl : u.last = some m) :
    (u.onT3527 p).2 = [.send m] := by
  simp [ProseUe.onT3527, h, hl]

theorem release_keeps_emergency (l : List Pdu) :
    ∀ p ∈ (releaseNonEmergency false l).1, p.emergency = true := by
  intro p hp
  simpa [releaseNonEmergency] using (List.mem_filter.mp hp).2

/-- With an ongoing establishment nothing is released yet (F33). -/
theorem release_deferred (l : List Pdu) : releaseNonEmergency true l = (l, true) := rfl

theorem fallback_keeps_connection (a b c : Bool) : (authFallback a b c).releaseN1 = false := rfl

theorem t3527_fifth_aborts (u : ProseUe) (p n : Nat) (m : Msg)
    (h : u.t3527 = some n) (hl : u.last = some m) (h4 : 4 ≤ n) :
    (u.onT3527 p).2 = [.aborted] := by
  have : ¬ (n + 1 < 5) := by omega
  simp [ProseUe.onT3527, h, hl, this]

theorem dereg_collision_proceeds (u : ProseUe) (p : Nat) :
    UeOut.proceedDeregistration ∈ (u.onDeregCollision p).2 := by
  simp [ProseUe.onDeregCollision]

theorem release_prti (u : ProseUe) (n : Nat) : ∀ x ∈ (u.release n).prtis, x.1 ≠ n := by
  intro x hx h
  have := (List.mem_filter.mp hx).2
  simp [h] at this

theorem keyReject_aborts (u : ProseUe) (n : Nat) : (u.onKeyReject n).1.t3527 = none := rfl

theorem abnormal_dereg : ProseAmf.abnormal .deregistrationCollision = (false, true) := rfl

end FiveGLean.TS24501.MM.Gaps
