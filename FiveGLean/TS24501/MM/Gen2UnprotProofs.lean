/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2Unprot

/-!
# Properties of the unprotected-reject handling (clauses 5.3.20.2 and 5.3.20.3)

* `handlePlmn_protected`, `handleSnpn_protected`: a message with integrity
  protection, or after secure exchange is established, changes nothing here.
* `preActs_running`: T3247 is started only if it is not running.
* `cause367Tg_gprs`: #3, #6, #7 over 3GPP access increment the "SIM/USIM considered
  invalid for GPRS services" counter when the UE is not registered over another
  access and the counter is below the maximum.
* `cause367Tg_max`: at the maximum, the UE proceeds as in clauses 5.5.1 and 5.6.1 and
  changes nothing.
* `bump_at_max`: counters never exceed their maximum.
* `snpnT3247_*`: the T3247 ranges of clause 5.3.20.3.
* `onUsimRemoved_plmnCnt`, `onUsimRemoved_counters`: removal of the USIM erases the lists and
  resets the event counters.
* `plmnExpiry_mem`: after expiry no tracking area stored for a non-integrity protected
  reject is kept.
* `dropOpen_sub`: pruning only removes entries.
-/

namespace FiveGLean.TS24501.MM.Gen2.Unprot

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

theorem handlePlmn_protected (cfg : Config) (f : Facts) (c : Ctx) (h : f.integrity = true) :
    handlePlmn cfg f c = ⟨c, []⟩ := by
  simp [handlePlmn, applies, h]

theorem handleSnpn_protected (cfg : Config) (f : Facts) (c : Ctx) (h : f.secureEstablished = true) :
    handleSnpn cfg f c = ⟨c, []⟩ := by
  simp [handleSnpn, applies, h]

theorem preActs_running (c : Ctx) (r : Nat × Nat) (h : c.t3247Running = true) :
    preActs c r = [.stopT3510, .stopT3517] := by
  simp [preActs, h]

theorem preActs_idle (c : Ctx) (r : Nat × Nat) (h : c.t3247Running = false) :
    preActs c r = [.stopT3510, .stopT3517, .startT3247 r.1 r.2] := by
  simp [preActs, h]

theorem cause367Tg_gprs (cfg : Config) (f : Facts) (c : Ctx) (h1 : f.registeredOther = false)
    (h2 : c.ue.counters.gprs < c.ue.counterMax) :
    (cause367Tg cfg f c).ctx.ue.counters.gprs = c.ue.counters.gprs + 1 := by
  by_cases h3 : f.isRegReject = true <;> by_cases h4 : f.cause = 7 <;>
    by_cases h5 : c.ue.counters.nonGprs < c.ue.counterMax <;>
    simp [cause367Tg, h1, h2, h3, h4, h5, setUe, storeTai, UeMm.modAcc, UeMm.setAcc, UeMm.acc, resetAttempts]

theorem cause367Tg_max (cfg : Config) (f : Facts) (c : Ctx) (h1 : f.registeredOther = false)
    (h2 : ¬ c.ue.counters.gprs < c.ue.counterMax) :
    cause367Tg cfg f c = ⟨c, [.proceed]⟩ := by
  simp [cause367Tg, h1, h2]

theorem bump_at_max (l : List (Bytes × Nat)) (k : Bytes) (m : Nat) (h : ¬ cntOf l k < m) :
    bump l k m = l := by
  simp [bump, h]

theorem snpnT3247_36_idle : snpnT3247 36 none = (15 * 60, 30 * 60) := rfl

theorem snpnT3247_other_idle : snpnT3247 27 none = (30 * 60, 60 * 60) := rfl

theorem snpnT3247_localized_long (s len : Nat) (h : 60 * 60 < len) :
    snpnT3247 27 (some (s, len)) = (s, s + 60 * 60) := by
  simp [snpnT3247, h]

theorem snpnT3247_localized_short (s len : Nat) (h : len ≤ 30 * 60) :
    snpnT3247 36 (some (s, len)) = (s, s + len) := by
  have : ¬ 30 * 60 < len := by omega
  simp [snpnT3247, this]

theorem onUsimRemoved_plmnCnt (cfg : Config) (c : Ctx) : (onUsimRemoved cfg c).plmnCnt = [] := by
  simp [onUsimRemoved]

theorem onUsimRemoved_counters (cfg : Config) (c : Ctx) :
    (onUsimRemoved cfg c).ue.counters = {} := by
  simp [onUsimRemoved]

theorem plmnExpiry_mem (c : Ctx) : (plmnExpiry c).ctx.fbRoamingMem = [] := rfl

theorem snpnExpiry_t3247 (c : Ctx) : (snpnExpiry c).ctx.t3247Running = false := rfl

theorem dropOpen_sub (l : List (Bytes × Nat)) (m : Nat) (xs : List Bytes) :
    ∀ x ∈ dropOpen l m xs, x ∈ xs := by
  intro x hx
  exact (List.mem_filter.mp hx).1

theorem cause62_discard (f : Facts) (c : Ctx) (cfg : Config) (h : cfg.discard62 = true) :
    cause62 cfg f c = ⟨c, [.discard]⟩ := by
  simp [cause62, h]

theorem cause27_n1 (f : Facts) (c : Ctx) (h : f.access = .threeGpp) :
    (cause27 f c).ctx.n1Cnt = bump c.n1Cnt f.net c.ue.counterMax := by
  simp [cause27, h]

theorem restart_id (c : Ctx) : restart c = c := rfl

end FiveGLean.TS24501.MM.Gen2.Unprot
