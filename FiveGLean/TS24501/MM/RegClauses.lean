/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Batteries.Data.List.Lemmas
import FiveGLean.TS24501.MM.RegAccept
import FiveGLean.TS24501.MM.UpdRequest

/-!
# TS 24.501 clause 5.5.1: sentences of the registration procedure stated on the builders

Statements added when the links of clause 5.5.1 were read a second time: a sentence
whose content is not fully held by a field or a single test of the builders is stated
here as a theorem over the builder itself (`Reg.Request.capabilityOf`,
`Upd.Request.capabilityUpd`), from the facts that the sentence names.
-/

namespace FiveGLean.TS24501.MM.Reg.Clauses

open FiveGLean.Core
open FiveGLean.TS24501.MM.Reg.Request (Capability)

/-- The support information of the UE with the NonSATLSP capability derived from the
two facts that the sentence names: the UE supports the "Operator controlled lower
selection-priority PLMN selector with access technology" list, and it supports the
selected features that are normally applied in the satellite access. -/
def withNonSatlsp (s : Capability) (lowerPriorityList satelliteFeatures : Bool) : Capability :=
  { s with nonSatlsp := lowerPriorityList && satelliteFeatures }

/-- Initial registration: the NonSATLSP bit of the 5GMM capability IE says
"NonSATLSP supported" exactly if the UE supports the list and the satellite features. -/
@[req "REQ-24501-5.5.1.2.2-162"]
theorem nonSatlsp_initial (cfg : Reg.Request.Config) (k : Reg.Kind) (list features : Bool) :
    (Reg.Request.capabilityOf { cfg with sup := withNonSatlsp cfg.sup list features } k).nonSatlsp
      = (list && features) := rfl

/-- Mobility and periodic registration update: the same bit, for all cases except
case b (a REGISTRATION REQUEST for case b alone carries no bit). -/
@[req "REQ-24501-5.5.1.3.2-229"]
theorem nonSatlsp_update (cfg : Upd.Request.Config) (ts : List Upd.Request.Trigger)
    (list features : Bool) :
    (Upd.Request.capabilityUpd
        { cfg with base := { cfg.base with sup := withNonSatlsp cfg.base.sup list features } }
        ts).nonSatlsp
      = (!Upd.Request.onlyB ts && list && features) := by
  unfold Upd.Request.capabilityUpd
  cases h : Upd.Request.onlyB ts <;> rfl

/-- An EPS bearer context of the UE after its stay in S1 mode. -/
structure EpsBearerContext where
  ebi : Nat
  active : Bool
  /-- Interworking to 5GS is supported for the context. -/
  interworking : Bool
  /-- The UE deactivated the context locally in S1 mode without notifying the network. -/
  deactivatedUnnotified : Bool
  deriving DecidableEq, Repr

/-- The EPS bearer context status IE after an inter-system change from S1 mode to N1
mode of a UE in single-registration mode: included if the UE has locally deactivated,
without notifying the network, a context for which interworking to 5GS is supported.
It indicates the EPS bearer identities of the contexts that are active. -/
def epsBearerStatusIe (s : Upd.Request.Situation) (contexts : List EpsBearerContext) :
    Option (List Nat) :=
  if s.singleRegistration && s.s1ToN1
      && contexts.any (fun c => c.deactivatedUnnotified && c.interworking) then
    some ((contexts.filter fun c => c.active && !c.deactivatedUnnotified).map (·.ebi))
  else none

/-! ## The requested NSSAI -/

/-- The NSSAI information with the retried S-NSSAIs derived from the facts: the UE may
include again an S-NSSAI that it chooses, if it is inside the NS-AoS of the S-NSSAI and
the S-NSSAI is in the rejected NSSAI with the cause "S-NSSAI not available in the
current registration area" (`rejectedInArea`), or in the partially rejected NSSAI with
the current TAI in the list of TAs for which it is rejected
(`partiallyRejectedHere`). -/
def withRetriedSlices (n : Reg.Request.NssaiInput) (rejectedInArea : List Bytes)
    (insideNsAos : Bytes → Bool) (choice : List Bytes) : Reg.Request.NssaiInput :=
  { n with retryRejected := choice.filter fun s =>
      insideNsAos s && (rejectedInArea.contains s || n.partiallyRejectedHere.contains s) }

/-- A UE may include again in the requested NSSAI an S-NSSAI that it chooses, if it is
inside the NS-AoS of the S-NSSAI and the S-NSSAI is rejected with the cause "S-NSSAI
not available in the current registration area" (`rejectedInArea`), or partially
rejected with the current TAI in the list of TAs for which it is rejected. The other
hypotheses say that nothing else keeps a requested NSSAI from being built, and that at
most eight S-NSSAIs are candidates. -/
@[req "REQ-24501-5.5.1.2.2-049" "REQ-24501-5.5.1.2.2-050" "REQ-24501-5.5.1.3.2-106"
  "REQ-24501-5.5.1.3.2-107"]
theorem retried_slice_requested (cfg : Reg.Request.Config) (k : Reg.Kind)
    (rejectedInArea choice : List Bytes) (insideNsAos : Bytes → Bool) (s : Bytes)
    (hchoice : s ∈ choice) (haos : insideNsAos s = true)
    (hrej : (s ∈ cfg.nssai.rejected ∧ s ∈ rejectedInArea)
      ∨ s ∈ cfg.nssai.partiallyRejectedHere)
    (hk : (k == .snpnOnboarding) = false)
    (hpend : (!cfg.nssai.intended.isEmpty
      && cfg.nssai.intended.all cfg.nssai.pending.contains) = false)
    (hsets : (cfg.nssai.allowed ++ cfg.nssai.partiallyAllowed
      ++ cfg.nssai.configured).isEmpty = false)
    (htime : cfg.nssai.timeUnavailable s = false) (hnssrg : cfg.nssai.nssrgAvailable = false)
    (hroom : cfg.nssai.allowed.length + cfg.nssai.partiallyAllowed.length
      + cfg.nssai.configured.length + cfg.nssai.toReplace.length + choice.length
      + cfg.nssai.s1ModeAdded.length ≤ Reg.Request.maxRequestedNssai) :
    s ∈ ((Reg.Request.requestedNssai
      { cfg with nssai := withRetriedSlices cfg.nssai rejectedInArea insideNsAos choice }
      k).1.getD []).map (·.1) := by
  have gen : ∀ (a b c d : List Bytes) (p : Bytes → Bool), s ∈ c → p s = true →
      a.length + b.length + c.length + d.length ≤ Reg.Request.maxRequestedNssai →
      s ∈ (((a ++ b ++ c) ++ d).filter p).eraseDups.take Reg.Request.maxRequestedNssai := by
    intro a b c d p hc hp hl
    have hlen : (((a ++ b ++ c) ++ d).filter p).eraseDups.length
        ≤ Reg.Request.maxRequestedNssai := by
      refine Nat.le_trans (List.eraseDups_sublist).length_le ?_
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      simp only [List.length_append]
      omega
    rw [List.take_of_length_le hlen, List.mem_eraseDups, List.mem_filter]
    exact ⟨by simp [hc], hp⟩
  have hret : s ∈ (choice.filter fun x => insideNsAos x
      && (rejectedInArea.contains x || cfg.nssai.partiallyRejectedHere.contains x)).filter
      fun x => cfg.nssai.rejected.contains x || cfg.nssai.partiallyRejectedHere.contains x := by
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨hchoice, ?_⟩, ?_⟩
    · rcases hrej with ⟨_, h⟩ | h <;> simp [haos, h]
    · rcases hrej with ⟨h, _⟩ | h <;> simp [h]
  have main : ∀ base : List Bytes, base.length ≤ cfg.nssai.allowed.length
      + cfg.nssai.partiallyAllowed.length + cfg.nssai.configured.length →
      s ∈ (((((base.filter cfg.nssai.intended.contains).filter fun x =>
          !cfg.nssai.rejected.contains x && !cfg.nssai.partiallyRejectedHere.contains x)
        ++ (cfg.nssai.toReplace.filterMap fun p => if cfg.nssai.configured.contains p.1
          && cfg.nssai.configured.contains p.2 then some p.1 else none)
        ++ ((choice.filter fun x => insideNsAos x
          && (rejectedInArea.contains x || cfg.nssai.partiallyRejectedHere.contains x)).filter
          fun x => cfg.nssai.rejected.contains x || cfg.nssai.partiallyRejectedHere.contains x))
        ++ cfg.nssai.s1ModeAdded).filter fun x => !cfg.nssai.timeUnavailable x).eraseDups.take
          Reg.Request.maxRequestedNssai := by
    intro base hb
    refine gen _ _ _ _ _ hret (by simp [htime]) ?_
    have h1 := Nat.le_trans (List.length_filter_le (fun x =>
        !cfg.nssai.rejected.contains x && !cfg.nssai.partiallyRejectedHere.contains x) _)
      (List.length_filter_le cfg.nssai.intended.contains base)
    have h2 := List.length_filterMap_le (fun p => if cfg.nssai.configured.contains p.1
      && cfg.nssai.configured.contains p.2 then some p.1 else none) cfg.nssai.toReplace
    have h3 := Nat.le_trans (List.length_filter_le (fun x =>
        cfg.nssai.rejected.contains x || cfg.nssai.partiallyRejectedHere.contains x) _)
      (List.length_filter_le (fun x => insideNsAos x
        && (rejectedInArea.contains x || cfg.nssai.partiallyRejectedHere.contains x)) choice)
    omega
  obtain ⟨base, hbase⟩ : ∃ base, base = (match cfg.nssai.choice with
      | .configured => cfg.nssai.configured
      | .allowed => cfg.nssai.allowed ++ cfg.nssai.partiallyAllowed
      | .allowedAndConfigured =>
        cfg.nssai.allowed ++ cfg.nssai.partiallyAllowed ++ cfg.nssai.configured) := ⟨_, rfl⟩
  have hmain := main base (by
    rw [hbase]
    split <;> (try simp only [List.length_append]) <;> omega)
  have hres : (Reg.Request.requestedNssai
      { cfg with nssai := withRetriedSlices cfg.nssai rejectedInArea insideNsAos choice } k).1
      = some (((((((base.filter cfg.nssai.intended.contains).filter fun x =>
          !cfg.nssai.rejected.contains x && !cfg.nssai.partiallyRejectedHere.contains x)
        ++ (cfg.nssai.toReplace.filterMap fun p => if cfg.nssai.configured.contains p.1
          && cfg.nssai.configured.contains p.2 then some p.1 else none)
        ++ ((choice.filter fun x => insideNsAos x
          && (rejectedInArea.contains x || cfg.nssai.partiallyRejectedHere.contains x)).filter
          fun x => cfg.nssai.rejected.contains x || cfg.nssai.partiallyRejectedHere.contains x))
        ++ cfg.nssai.s1ModeAdded).filter fun x => !cfg.nssai.timeUnavailable x).eraseDups.take
          Reg.Request.maxRequestedNssai).map fun x => (x, cfg.nssai.mapped x)) := by
    subst hbase
    unfold Reg.Request.requestedNssai
    simp only [withRetriedSlices, hk, hpend, hsets, Reg.Request.nssrgFilter, hnssrg,
      Bool.false_eq_true, ite_false]
    refine ite_eq_right ?_
    rw [List.isEmpty_iff]
    exact List.ne_nil_of_mem hmain
  rw [hres]
  simpa [List.map_map, Function.comp_def] using hmain

/-- The NSSAI information with the time validity predicate derived from the facts:
whether the UE supports the S-NSSAI time validity information, what that information
says for an S-NSSAI on the current access (`none`: no information, `some false`: not
available), and what it says on the other access in the same PLMN. -/
def withTimeValidity (n : Reg.Request.NssaiInput) (supported : Bool)
    (thisAccess otherAccess : Bytes → Option Bool) : Reg.Request.NssaiInput :=
  { n with timeUnavailable := fun s =>
      (supported && thisAccess s == some false) || otherAccess s == some false }

/-- A list filtered by a predicate, without duplicates and cut, keeps only members that
satisfy the predicate. -/
private theorem of_mem_cut {p : Bytes → Bool} {l : List Bytes} {m : Nat} {s : Bytes}
    (h : s ∈ (l.filter p).eraseDups.take m) : p s = true := by
  have h' := List.mem_of_mem_take h
  rw [List.mem_eraseDups] at h'
  exact (List.mem_filter.mp h').2

private theorem mem_tagged {l : List Bytes} {f : Bytes → Reg.Request.Snssai}
    {x : Reg.Request.Snssai}
    (h : x ∈ (if l.isEmpty then none else some (l.map f)).getD []) : ∃ s ∈ l, f s = x := by
  split at h
  · simp at h
  · simpa using h

private theorem mem_of_ite_none {c : Prop} [Decidable c] {x : Reg.Request.Snssai}
    {o : Option (List Reg.Request.Snssai)} (h : x ∈ (if c then none else o).getD []) :
    x ∈ o.getD [] := by
  split at h
  · simp at h
  · exact h

private theorem mem_of_ite_isEmpty {l : List Reg.Request.Snssai} {x : Reg.Request.Snssai}
    {o : Option Bool}
    (h : x ∈ (if l.isEmpty then (none, none) else (some l, o)).1.getD []) : x ∈ l := by
  split at h
  · simp at h
  · exact h

private theorem requested_available (cfg : Reg.Request.Config) (k : Reg.Kind)
    (x : Reg.Request.Snssai) (h : x ∈ (Reg.Request.requestedNssai cfg k).1.getD []) :
    cfg.nssai.timeUnavailable x.1 = false := by
  unfold Reg.Request.requestedNssai at h
  dsimp only at h
  by_cases h1 : (k == Reg.Kind.snpnOnboarding) = true
  · simp [h1] at h
  by_cases h2 : (!cfg.nssai.intended.isEmpty
      && cfg.nssai.intended.all cfg.nssai.pending.contains) = true
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    simp at h
  rw [ite_eq_right h1, ite_eq_right h2] at h
  by_cases h3 : (cfg.nssai.allowed ++ cfg.nssai.partiallyAllowed
      ++ cfg.nssai.configured).isEmpty = true
  · rw [ite_eq_left h3, apply_ite Prod.fst] at h
    obtain ⟨s, hs, rfl⟩ := mem_tagged h
    simpa using of_mem_cut hs
  · rw [ite_eq_right h3] at h
    obtain ⟨s, hs, rfl⟩ := mem_tagged h
    simpa using of_mem_cut hs

private theorem available_of_facts {supported : Bool} {thisAccess otherAccess : Bytes → Option Bool}
    {s : Bytes}
    (h : ((supported && thisAccess s == some false) || otherAccess s == some false) = false) :
    ¬(supported = true ∧ thisAccess s = some false) ∧ otherAccess s ≠ some false := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne] at h
  exact ⟨fun hs => h.1 hs.1 hs.2, h.2⟩

/-- Initial registration: an S-NSSAI of the requested NSSAI is not one that the time
validity information, on the current access of a UE supporting it or on the other
access in the same PLMN, says to be not available. -/
@[req "REQ-24501-5.5.1.2.2-042" "REQ-24501-5.5.1.2.2-043"]
theorem requestedNssai_timeValid (cfg : Reg.Request.Config) (k : Reg.Kind) (supported : Bool)
    (thisAccess otherAccess : Bytes → Option Bool) (x : Reg.Request.Snssai)
    (h : x ∈ (Reg.Request.requestedNssai
      { cfg with nssai := withTimeValidity cfg.nssai supported thisAccess otherAccess } k).1.getD []) :
    ¬(supported = true ∧ thisAccess x.1 = some false) ∧ otherAccess x.1 ≠ some false :=
  available_of_facts (requested_available _ _ _ h)

/-- Mobility and periodic registration update: the same, also for the S-NSSAIs added
for the PDU sessions and PDN connections of the UE. -/
@[req "REQ-24501-5.5.1.3.2-113" "REQ-24501-5.5.1.3.2-114"]
theorem requestedNssaiUpd_timeValid (cfg : Upd.Request.Config) (ts : List Upd.Request.Trigger)
    (supported : Bool) (thisAccess otherAccess : Bytes → Option Bool) (x : Reg.Request.Snssai)
    (h : x ∈ (Upd.Request.requestedNssaiUpd
      { cfg with base := { cfg.base with
          nssai := withTimeValidity cfg.base.nssai supported thisAccess otherAccess } }
      ts).1.getD []) :
    ¬(supported = true ∧ thisAccess x.1 = some false) ∧ otherAccess x.1 ≠ some false := by
  refine available_of_facts ?_
  unfold Upd.Request.requestedNssaiUpd at h
  dsimp only at h
  rw [apply_ite Prod.fst, apply_ite Prod.fst] at h
  replace h := mem_of_ite_none h
  replace h := mem_of_ite_none h
  replace h := mem_of_ite_isEmpty h
  have h' := List.mem_of_mem_take h
  rw [List.mem_eraseDups] at h'
  rcases List.mem_append.mp (List.mem_filter.mp h').1 with h1 | h2
  · exact requested_available _ _ _ h1
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
    have := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2

end FiveGLean.TS24501.MM.Reg.Clauses
