/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Privacy
import FiveGLean.TS23003.Guti

/-!
# TS 33.501 clause 6.12.3: reallocation of the 5G-GUTI

The decision of the AMF to send a new 5G-GUTI, and the allocation of a fresh 5G-TMSI.
`Privacy.lean` has the individual rules (`newGutiMandatory`, `maySendGuti`); this module
combines them into the AMF decision and proves the properties that make the temporary
identifier useful for privacy: never before NAS security, always for the mandatory triggers,
and a reallocated 5G-TMSI differs from the previous one and from every one in use.
-/

namespace FiveGLean.TS33501

/-- The AMF sends a new 5G-GUTI in the procedure: security active, N1 connection still up,
and either the trigger makes it mandatory or the AMF reallocates more often (NOTE 1 of the
clause leaves this to implementation). -/
def amfSendsNewGuti (t : GutiTrigger) (nasSecurityActive connectionStillUp reallocatesMore : Bool) :
    Bool :=
  maySendGuti nasSecurityActive connectionStillUp && (newGutiMandatory t || reallocatesMore)

/-- A new 5G-GUTI is sent only after a successful activation of NAS security. -/
@[req "REQ-33501-6.12.3-001"]
theorem guti_only_after_nas_security (t : GutiTrigger)
    (nasSecurityActive connectionStillUp reallocatesMore : Bool)
    (sent : amfSendsNewGuti t nasSecurityActive connectionStillUp reallocatesMore = true) :
    nasSecurityActive = true := by
  cases nasSecurityActive
  · simp [amfSendsNewGuti, maySendGuti] at sent
  · rfl

/-- At an initial or mobility registration, at a Service Request after paging and at a resume
after paging the AMF sends a new 5G-GUTI, whatever its own reallocation policy. -/
@[req "REQ-33501-6.12.3-002" "REQ-33501-6.12.3-004" "REQ-33501-6.12.3-006"]
theorem amf_sends_mandatory_guti (reallocatesMore : Bool) :
    amfSendsNewGuti .initialRegistration (nasSecurityActive := true)
        (connectionStillUp := true) reallocatesMore = true ∧
      amfSendsNewGuti .mobilityRegistration true true reallocatesMore = true ∧
      amfSendsNewGuti .pagingServiceRequest true true reallocatesMore = true ∧
      amfSendsNewGuti .pagingResume true true reallocatesMore = true := by
  cases reallocatesMore <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- At a periodic registration update the new 5G-GUTI is recommended and not mandatory: an AMF
that follows the recommendation sends it. -/
@[req "REQ-33501-6.12.3-003"]
theorem amf_periodic_guti_recommended :
    newGutiMandatory .periodicRegistration = false ∧
      amfSendsNewGuti .periodicRegistration (nasSecurityActive := true)
        (connectionStillUp := true) (reallocatesMore := true) = true :=
  ⟨rfl, rfl⟩

/-- A new 5G-GUTI is never sent before NAS security is active. -/
theorem guti_needs_security (t : GutiTrigger) (c r : Bool) :
    amfSendsNewGuti t false c r = false := by
  simp [amfSendsNewGuti, maySendGuti]

/-- It is never sent once the N1 connection is released or suspended. -/
theorem guti_needs_connection (t : GutiTrigger) (s r : Bool) :
    amfSendsNewGuti t s false r = false := by
  simp [amfSendsNewGuti, maySendGuti]

/-- For a mandatory trigger with security active and the connection up, a new 5G-GUTI is
sent. -/
theorem guti_mandatory_sent (t : GutiTrigger) (r : Bool) (h : newGutiMandatory t = true) :
    amfSendsNewGuti t true true r = true := by
  simp [amfSendsNewGuti, maySendGuti, h]

/-- After a paging triggered service request or RRC resume, the 5G-GUTI is renewed. -/
theorem guti_paging_renewed (r : Bool) :
    amfSendsNewGuti .pagingServiceRequest true true r = true ∧
      amfSendsNewGuti .pagingResume true true r = true :=
  ⟨guti_mandatory_sent _ r rfl, guti_mandatory_sent _ r rfl⟩

/-- Periodic registration is only a recommendation: the AMF may keep the 5G-GUTI. -/
theorem guti_periodic_optional : amfSendsNewGuti .periodicRegistration true true false = false := by
  simp [amfSendsNewGuti, maySendGuti, newGutiMandatory]

/-- Allocation of a 5G-TMSI from a source of unpredictable values (`entropy`): the first
candidate that is not in use. `none` after `fuel` collisions. -/
def allocateTmsi (inUse : List UInt32) (entropy : Nat → UInt32) (fuel : Nat) : Option UInt32 :=
  ((List.range fuel).find? fun n => !inUse.contains (entropy n)).map entropy

/-- The allocated 5G-TMSI is not in use. -/
theorem allocateTmsi_fresh (inUse : List UInt32) (entropy : Nat → UInt32) (fuel : Nat)
    (t : UInt32) (h : allocateTmsi inUse entropy fuel = some t) : t ∉ inUse := by
  unfold allocateTmsi at h
  cases hf : (List.range fuel).find? (fun n => !inUse.contains (entropy n)) with
  | none => rw [hf] at h; simp at h
  | some n =>
    rw [hf] at h
    have h' : entropy n = t := by simpa using h
    have := List.find?_some hf
    subst h'
    simpa using this

/-- Reallocation: the new 5G-TMSI differs from the old one and from all others in use. -/
def reallocateTmsi (old : UInt32) (inUse : List UInt32) (entropy : Nat → UInt32) (fuel : Nat) :
    Option UInt32 :=
  allocateTmsi (old :: inUse) entropy fuel

theorem reallocateTmsi_changes (old : UInt32) (inUse : List UInt32) (entropy : Nat → UInt32)
    (fuel : Nat) (t : UInt32) (h : reallocateTmsi old inUse entropy fuel = some t) :
    t ≠ old ∧ t ∉ inUse := by
  have := allocateTmsi_fresh _ _ _ _ h
  simp only [List.mem_cons, not_or] at this
  exact ⟨this.1, this.2⟩

open FiveGLean.TS23003.Guti (Guami FiveGGuti)

/-- The 5G-GUTI that the AMF assigns to a UE whose context holds `current`: its own GUAMI with
a 5G-TMSI that is not in use. With no current 5G-GUTI this is a first assignment, otherwise a
reallocation that also avoids the old 5G-TMSI. -/
def amfAssignGuti (guami : Guami) (current : Option FiveGGuti) (inUse : List UInt32)
    (entropy : Nat → UInt32) (fuel : Nat) : Option FiveGGuti :=
  (allocateTmsi (current.elim inUse fun old => UInt32.ofNat old.tmsi.val :: inUse)
    entropy fuel).map fun t => ⟨guami, ⟨t.toNat, t.toNat_lt⟩⟩

/-- The AMF assigns a 5G-GUTI to a UE that has none. -/
@[req "REQ-33501-5.5.3-002"]
theorem amf_assigns_guti (guami : Guami) (inUse : List UInt32) (entropy : Nat → UInt32)
    (fuel : Nat) (t : UInt32) (h : allocateTmsi inUse entropy fuel = some t) :
    amfAssignGuti guami none inUse entropy fuel = some ⟨guami, ⟨t.toNat, t.toNat_lt⟩⟩ ∧
      t ∉ inUse :=
  ⟨by simp [amfAssignGuti, h], allocateTmsi_fresh inUse entropy fuel t h⟩

/-- A reallocation replaces the 5G-GUTI of the UE with another one, whenever a free 5G-TMSI
other than the old one is found. -/
@[req "REQ-33501-5.5.3-003"]
theorem amf_reallocates_guti (guami : Guami) (old : FiveGGuti) (inUse : List UInt32)
    (entropy : Nat → UInt32) (fuel : Nat) (t : UInt32)
    (h : allocateTmsi (UInt32.ofNat old.tmsi.val :: inUse) entropy fuel = some t) :
    ∃ new, amfAssignGuti guami (some old) inUse entropy fuel = some new ∧ new ≠ old := by
  refine ⟨⟨guami, ⟨t.toNat, t.toNat_lt⟩⟩, ?_, fun e => ?_⟩
  · simp only [amfAssignGuti, Option.elim, h, Option.map_some]
  · have fresh := allocateTmsi_fresh _ _ _ _ h
    have hv : t.toNat = old.tmsi.val := congrArg (fun g : FiveGGuti => g.tmsi.val) e
    apply fresh
    rw [← hv, UInt32.ofNat_toNat]
    exact List.mem_cons_self

#guard allocateTmsi [1, 2] (fun n => UInt32.ofNat (n + 1)) 10 == some 3
#guard allocateTmsi [1, 2] (fun _ => 1) 10 == none
#guard reallocateTmsi 5 [] (fun n => UInt32.ofNat (n + 5)) 10 == some 6

end FiveGLean.TS33501
