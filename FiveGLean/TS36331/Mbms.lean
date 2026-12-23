/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.8 and 5.8a: MBMS and SC-PTM

Radio bearer establishment and release, the MBMS frequencies and services of
interest and the contents of `MBMSInterestIndication`.

Not modelled: MCCH and SC-MCCH acquisition timing, counting, the receive only
mode fields and the SC-PTM notification.
-/

namespace FiveGLean.TS36331.Mbms

/-- An MBMS radio bearer, identified by its TMGI and session. -/
structure Mrb where
  tmgi : Nat
  session : Nat
  lcid : Nat
  deriving Repr, DecidableEq

/-- Establishment (clause 5.8.3.3): the bearer is configured and announced to
upper layers. -/
@[req "REQ-36331-5.8.3.3-005"]
def establish (v : List Mrb) (b : Mrb) : List Mrb × (Nat × Nat) :=
  (v ++ [b], (b.tmgi, b.session))

/-- Release (clause 5.8.3.4) of every bearer of a session. -/
@[req "REQ-36331-5.8.3.4-002" "REQ-36331-5.8.3.4-003"]
def release (v : List Mrb) (tmgi session : Nat) : List Mrb :=
  v.filter fun b => !(b.tmgi == tmgi && b.session == session)

theorem release_removes (v : List Mrb) (t s : Nat) :
    ∀ b ∈ release v t s, ¬(b.tmgi = t ∧ b.session = s) := by
  intro b hb
  simp [release] at hb
  exact fun ⟨h1, h2⟩ => hb.2.elim (fun h => h h1) (fun h => h h2)

/-- A candidate MBMS frequency. -/
structure Freq where
  earfcn : Nat
  /-- A session the UE wants is ongoing or about to start there. -/
  sessionActive : Bool
  /-- Its SAI is announced for the frequency in SIB15, or the session is in
  receive only mode. -/
  announced : Bool
  /-- The UE can receive it together with the other frequencies of interest,
  in some supported band combination. -/
  receivable : Bool
  /-- Higher means more wanted. -/
  interest : Nat
  deriving Repr, DecidableEq

/-- Membership in the frequencies of interest (clause 5.8.5.3). -/
def ofInterest (f : Freq) : Bool := f.sessionActive && f.announced && f.receivable

/-- The frequencies of interest, by decreasing interest (clause 5.8.5.4). -/
def freqList (fs : List Freq) : List Freq :=
  (fs.filter ofInterest).mergeSort fun a b => b.interest ≤ a.interest

/-- A service of interest over SC-MRB (clause 5.8.5.3a). -/
structure Service where
  tmgi : Nat
  scPtmCapable : Bool
  wanted : Bool
  ongoing : Bool
  /-- One of its SAIs is in SIB15 for a frequency of interest. -/
  onInterestFreq : Bool
  deriving Repr, DecidableEq

@[req "REQ-36331-5.8.5.3-004" "REQ-36331-5.8.5.3-005" "REQ-36331-5.8.5.3-006"
  "REQ-36331-5.8.5.3-007"]
def serviceOfInterest (s : Service) : Bool :=
  s.scPtmCapable && s.wanted && s.ongoing && s.onInterestFreq

/-- `MBMSInterestIndication`. -/
structure Indication where
  freqs : List Nat
  priority : Bool
  services : Option (List Nat)
  deriving Repr, DecidableEq

/-- Contents of the message: the services only when the PCell broadcasts
SIB20. -/
@[req "REQ-36331-5.8.5.4-002" "REQ-36331-5.8.5.4-024" "REQ-36331-5.8.5.4-025"]
def indication (fs : List Freq) (mbmsFirst sib20 : Bool) (ss : List Service) : Indication :=
  let l := (freqList fs).map (·.earfcn)
  if l.isEmpty then ⟨[], false, none⟩
  else
    ⟨l, mbmsFirst,
      if sib20 then some ((ss.filter serviceOfInterest).map (·.tmgi)) else none⟩

/-- Every indicated frequency is one of interest. -/
theorem indication_sound (fs : List Freq) (p s : Bool) (ss : List Service) (n : Nat)
    (h : n ∈ (indication fs p s ss).freqs) :
    ∃ f ∈ fs, ofInterest f = true ∧ f.earfcn = n := by
  have h' : n ∈ (freqList fs).map (·.earfcn) := by
    unfold indication at h
    dsimp only at h
    split at h
    · simp at h
    · exact h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h'
  rw [freqList, List.mem_mergeSort, List.mem_filter] at hf
  exact ⟨f, hf.1, hf.2, rfl⟩

/-- Without a frequency of interest, nothing else is indicated. -/
theorem indication_empty (p s : Bool) (ss : List Service) :
    indication [] p s ss = ⟨[], false, none⟩ := by
  simp [indication, freqList]

end FiveGLean.TS36331.Mbms
