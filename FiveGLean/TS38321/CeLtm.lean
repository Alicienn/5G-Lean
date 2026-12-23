/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeLayout
import FiveGLean.Core.Spec

/-!
# TS 38.321 clauses 6.1.3.75 and 6.1.3.75a: LTM Cell Switch Command MAC CEs

The generic codecs of `Ce` keep the octets of these two control elements. This module decodes
them. The presence of the octets of a figure depends on flags of the control element itself
(C: contention-free Random Access Resources, S: SR configuration ID) and, for the UL TCI state ID
octet, on the RRC configuration (`unifiedTCI-StateType` is `separate`, clause 6.1.3.75). The
decoder therefore takes that configuration as a parameter.

Optional octets are `Option` fields; the flags C and S are derived from their presence, so that
they cannot disagree.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- Writes an optional block of a layout. -/
def encodeOpt (l : Layout) : Option (List Nat) → Bytes
  | some xs => encodeFixed l xs
  | none => []

/-- Reads an optional block of a layout when `present`. -/
def takeOpt (present : Bool) (l : Layout) (bs : Bytes) :
    Except DecodeError (Option (List Nat) × Bytes) :=
  if present then
    match takeFixed l bs with
    | .ok (xs, r) => .ok (some xs, r)
    | .error e => .error e
  else .ok (none, bs)

theorem takeOpt_encodeOpt (l : Layout) (o : Option (List Nat)) (r : Bytes)
    (hw : l.width % 8 = 0) (hf : ∀ xs, o = some xs → l.Fits xs) :
    takeOpt o.isSome l (encodeOpt l o ++ r) = .ok (o, r) := by
  cases o with
  | none => simp [takeOpt, encodeOpt]
  | some xs =>
    simp only [takeOpt, encodeOpt, Option.isSome_some, ite_true]
    rw [takeFixed_encodeFixed l xs r hw (hf xs rfl)]

/-- The flag of a presence bit. -/
def flagOf (b : Bool) : Nat := if b then 1 else 0

/-- The contention-free Random Access Resources of an LTM Cell Switch Command. -/
structure LtmRaResources where
  preambleIndex : Nat
  ssPbchIndex : Nat
  praMaskIndex : Nat
  ro : Nat
  su : Nat
  repetition : Nat
  deriving Repr, DecidableEq

def LtmRaResources.toList (r : LtmRaResources) : List Nat :=
  [r.preambleIndex, r.ssPbchIndex, r.praMaskIndex, r.ro, r.su, r.repetition]

def LtmRaResources.ofList (l : List Nat) : LtmRaResources :=
  { preambleIndex := l.getD 0 0, ssPbchIndex := l.getD 1 0, praMaskIndex := l.getD 2 0,
    ro := l.getD 3 0, su := l.getD 4 0, repetition := l.getD 5 0 }

theorem LtmRaResources.ofList_toList (r : LtmRaResources) : ofList r.toList = r := by
  cases r; rfl

/-- The LTM Cell Switch Command MAC CE (clause 6.1.3.75, figure 6.1.3.75-1). -/
structure LtmCellSwitch where
  /-- Target Configuration ID (3 bits). -/
  targetConfigId : Nat
  /-- Timing Advance Command (12 bits); `0xFFF` means that no valid timing adjustment exists. -/
  timingAdvance : Nat
  /-- TCI state ID (7 bits). -/
  tciStateId : Nat
  /-- UL TCI state ID (6 bits): the octet is present when `unifiedTCI-StateType` is `separate`. -/
  ulTciStateId : Option Nat := none
  /-- The contention-free Random Access Resources, present when C = 1 (octets 5 to 7). -/
  ra : Option LtmRaResources := none
  /-- The SR Configuration ID (3 bits), present when S = 1 (octet 8). -/
  srConfigId : Option Nat := none
  deriving Repr, DecidableEq

namespace LtmCellSwitch

def hdrL : Layout := [.v 1, .v 3, .v 12, .v 1, .v 7]
def ulL : Layout := [.r 2, .v 6]
def raL : Layout := [.v 6, .v 6, .v 4, .r 4, .v 1, .v 1, .v 2]
def srL : Layout := [.r 5, .v 3]

/-- The values of the header octets. -/
def hdrVals (x : LtmCellSwitch) : List Nat :=
  [flagOf x.ra.isSome, x.targetConfigId, x.timingAdvance, flagOf x.srConfigId.isSome, x.tciStateId]

/-- Encoder. -/
def encode (x : LtmCellSwitch) : Bytes :=
  encodeFixed hdrL x.hdrVals ++
  (encodeOpt ulL (x.ulTciStateId.map (fun a => [a])) ++
  (encodeOpt raL (x.ra.map LtmRaResources.toList) ++
  encodeOpt srL (x.srConfigId.map (fun a => [a]))))

/-- The raw decoder: header values and the three optional blocks. -/
def decodeRaw (separate : Bool) (bs : Bytes) : Except DecodeError
    (List Nat × Option (List Nat) × Option (List Nat) × Option (List Nat)) :=
  match takeFixed hdrL bs with
  | .error e => .error e
  | .ok (h, r1) =>
    match takeOpt separate ulL r1 with
    | .error e => .error e
    | .ok (u, r2) =>
      match takeOpt (h.getD 0 0 != 0) raL r2 with
      | .error e => .error e
      | .ok (ra, r3) =>
        match takeOpt (h.getD 3 0 != 0) srL r3 with
        | .error e => .error e
        | .ok (sr, r4) =>
          if r4 = [] then .ok (h, u, ra, sr)
          else .error (.invalid "trailing octets in an LTM Cell Switch Command")

/-- Builds the control element from the raw values. -/
def build (r : List Nat × Option (List Nat) × Option (List Nat) × Option (List Nat)) :
    LtmCellSwitch :=
  { targetConfigId := r.1.getD 1 0, timingAdvance := r.1.getD 2 0, tciStateId := r.1.getD 4 0,
    ulTciStateId := r.2.1.map (·.getD 0 0), ra := r.2.2.1.map LtmRaResources.ofList,
    srConfigId := r.2.2.2.map (·.getD 0 0) }

/-- Decoder; `separate` tells whether `unifiedTCI-StateType` of the target configuration is
`separate` (the UL TCI state ID octet is then present). -/
def decode (separate : Bool) (bs : Bytes) : Except DecodeError LtmCellSwitch :=
  (decodeRaw separate bs).map build

/-- Well-formed: the values fit their fields and the UL TCI state ID is present exactly when
the configuration says so. -/
def Wf (separate : Bool) (x : LtmCellSwitch) : Prop :=
  x.ulTciStateId.isSome = separate ∧ x.targetConfigId < 8 ∧ x.timingAdvance < 4096 ∧
  x.tciStateId < 128 ∧ (∀ u, x.ulTciStateId = some u → u < 64) ∧
  (∀ r, x.ra = some r → r.preambleIndex < 64 ∧ r.ssPbchIndex < 64 ∧ r.praMaskIndex < 16 ∧
    r.ro < 2 ∧ r.su < 2 ∧ r.repetition < 4) ∧
  (∀ s, x.srConfigId = some s → s < 8)

theorem decodeRaw_encode (separate : Bool) (H : List Nat) (u ra sr : Option (List Nat))
    (hH : hdrL.Fits H) (hu : u.isSome = separate) (h0 : (H.getD 0 0 != 0) = ra.isSome)
    (h3 : (H.getD 3 0 != 0) = sr.isSome)
    (fu : ∀ xs, u = some xs → ulL.Fits xs) (fr : ∀ xs, ra = some xs → raL.Fits xs)
    (fs : ∀ xs, sr = some xs → srL.Fits xs) :
    decodeRaw separate (encodeFixed hdrL H ++ (encodeOpt ulL u ++ (encodeOpt raL ra ++
      encodeOpt srL sr))) = .ok (H, u, ra, sr) := by
  have hw1 : hdrL.width % 8 = 0 := by simp [hdrL, Layout.width, Layout.Fld.width]
  have hwu : ulL.width % 8 = 0 := by simp [ulL, Layout.width, Layout.Fld.width]
  have hwr : raL.width % 8 = 0 := by simp [raL, Layout.width, Layout.Fld.width]
  have hws : srL.width % 8 = 0 := by simp [srL, Layout.width, Layout.Fld.width]
  have e1 := takeFixed_encodeFixed hdrL H (encodeOpt ulL u ++ (encodeOpt raL ra ++
      encodeOpt srL sr)) hw1 hH
  have e2 := takeOpt_encodeOpt ulL u (encodeOpt raL ra ++ encodeOpt srL sr) hwu fu
  have e3 := takeOpt_encodeOpt raL ra (encodeOpt srL sr) hwr fr
  have e4 := takeOpt_encodeOpt srL sr [] hws fs
  rw [hu] at e2
  rw [← h0] at e3
  rw [← h3] at e4
  unfold decodeRaw
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  rw [e3]
  dsimp only
  simp only [List.append_nil] at e4
  rw [e4]
  dsimp only
  simp

theorem build_raw (x : LtmCellSwitch) :
    build (x.hdrVals, x.ulTciStateId.map (fun a => [a]), x.ra.map LtmRaResources.toList,
      x.srConfigId.map (fun a => [a])) = x := by
  cases x with
  | mk t ta tci ul ra sr =>
    cases ul <;> cases ra <;> cases sr <;>
      simp [build, hdrVals, LtmRaResources.ofList_toList]

theorem decode_encode (separate : Bool) (x : LtmCellSwitch) (h : x.Wf separate) :
    decode separate (encode x) = .ok x := by
  obtain ⟨hsep, h1, h2, h3, h4, h5, h6⟩ := h
  have hfl : ∀ b : Bool, flagOf b < 2 := by intro b; cases b <;> simp [flagOf]
  have hfh : hdrL.Fits x.hdrVals := by
    simp only [hdrVals, hdrL, Layout.Fits]
    exact ⟨by simpa using hfl _, by simpa using h1, by simpa using h2, by simpa using hfl _,
      by simpa using h3, trivial⟩
  have fu : ∀ xs, x.ulTciStateId.map (fun a => [a]) = some xs → ulL.Fits xs := by
    intro xs hx
    cases hu : x.ulTciStateId with
    | none => simp [hu] at hx
    | some u =>
      simp only [hu, Option.map_some, Option.some.injEq] at hx
      subst hx
      have := h4 u hu
      simp only [ulL, Layout.Fits]
      exact ⟨by simpa using this, trivial⟩
  have fr : ∀ xs, x.ra.map LtmRaResources.toList = some xs → raL.Fits xs := by
    intro xs hx
    cases hr : x.ra with
    | none => simp [hr] at hx
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨a, b, c, d, e, f⟩ := h5 r hr
      simp only [raL, Layout.Fits, LtmRaResources.toList]
      exact ⟨by simpa using a, by simpa using b, by simpa using c, by simpa using d,
        by simpa using e, by simpa using f, trivial⟩
  have fs : ∀ xs, x.srConfigId.map (fun a => [a]) = some xs → srL.Fits xs := by
    intro xs hx
    cases hs : x.srConfigId with
    | none => simp [hs] at hx
    | some v =>
      simp only [hs, Option.map_some, Option.some.injEq] at hx
      subst hx
      have := h6 v hs
      simp only [srL, Layout.Fits]
      exact ⟨by simpa using this, trivial⟩
  have h0 : (x.hdrVals.getD 0 0 != 0) = (x.ra.map LtmRaResources.toList).isSome := by
    cases hr : x.ra <;> simp [hdrVals, flagOf, hr]
  have h3' : (x.hdrVals.getD 3 0 != 0) = (x.srConfigId.map (fun a => [a])).isSome := by
    cases hr : x.srConfigId <;> simp [hdrVals, flagOf, hr]
  have key := decodeRaw_encode separate x.hdrVals _ _ _ hfh (by rw [Option.isSome_map]; exact hsep)
    h0 h3' fu fr fs
  unfold decode encode
  rw [key]
  show Except.ok _ = _
  rw [build_raw]

end LtmCellSwitch

/-- The contention-free Random Access Resources of the Enhanced LTM Cell Switch Command that
only exist when C = 1 (octets 6 and 7). -/
structure LtmEnhRa where
  preambleIndex : Nat
  ssPbchIndex : Nat
  praMaskIndex : Nat
  deriving Repr, DecidableEq

/-- The Enhanced LTM Cell Switch Command MAC CE (clause 6.1.3.75a, figure 6.1.3.75a-1). The RO,
NCC value, S/U and Repetition number octet is always present; when C = 0 the RO, S/U and
Repetition number bits are reserved. -/
structure EnhancedLtmCellSwitch where
  targetConfigId : Nat
  timingAdvance : Nat
  tciStateId : Nat
  ulTciStateId : Option Nat := none
  ro : Nat
  nccValue : Nat
  su : Nat
  repetition : Nat
  ra : Option LtmEnhRa := none
  srConfigId : Option Nat := none
  deriving Repr, DecidableEq

namespace EnhancedLtmCellSwitch

open LtmCellSwitch (hdrL ulL srL)

def flagsL : Layout := [.r 1, .v 1, .v 3, .v 1, .v 2]
def raL : Layout := [.v 6, .v 6, .v 4]

def hdrVals (x : EnhancedLtmCellSwitch) : List Nat :=
  [flagOf x.ra.isSome, x.targetConfigId, x.timingAdvance, flagOf x.srConfigId.isSome, x.tciStateId]

def flagVals (x : EnhancedLtmCellSwitch) : List Nat := [x.ro, x.nccValue, x.su, x.repetition]

def raVals (r : LtmEnhRa) : List Nat := [r.preambleIndex, r.ssPbchIndex, r.praMaskIndex]

def encode (x : EnhancedLtmCellSwitch) : Bytes :=
  encodeFixed hdrL x.hdrVals ++
  (encodeOpt ulL (x.ulTciStateId.map (fun a => [a])) ++
  (encodeFixed flagsL x.flagVals ++
  (encodeOpt raL (x.ra.map raVals) ++
  encodeOpt srL (x.srConfigId.map (fun a => [a])))))

def decodeRaw (separate : Bool) (bs : Bytes) : Except DecodeError
    (List Nat × Option (List Nat) × List Nat × Option (List Nat) × Option (List Nat)) :=
  match takeFixed hdrL bs with
  | .error e => .error e
  | .ok (h, r1) =>
    match takeOpt separate ulL r1 with
    | .error e => .error e
    | .ok (u, r2) =>
      match takeFixed flagsL r2 with
      | .error e => .error e
      | .ok (f, r3) =>
        match takeOpt (h.getD 0 0 != 0) raL r3 with
        | .error e => .error e
        | .ok (ra, r4) =>
          match takeOpt (h.getD 3 0 != 0) srL r4 with
          | .error e => .error e
          | .ok (sr, r5) =>
            if r5 = [] then .ok (h, u, f, ra, sr)
            else .error (.invalid "trailing octets in an Enhanced LTM Cell Switch Command")

def build (r : List Nat × Option (List Nat) × List Nat × Option (List Nat) × Option (List Nat)) :
    EnhancedLtmCellSwitch :=
  { targetConfigId := r.1.getD 1 0, timingAdvance := r.1.getD 2 0, tciStateId := r.1.getD 4 0,
    ulTciStateId := r.2.1.map (·.getD 0 0),
    ro := r.2.2.1.getD 0 0, nccValue := r.2.2.1.getD 1 0, su := r.2.2.1.getD 2 0,
    repetition := r.2.2.1.getD 3 0,
    ra := r.2.2.2.1.map (fun l => ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0⟩),
    srConfigId := r.2.2.2.2.map (·.getD 0 0) }

def decode (separate : Bool) (bs : Bytes) : Except DecodeError EnhancedLtmCellSwitch :=
  (decodeRaw separate bs).map build

def Wf (separate : Bool) (x : EnhancedLtmCellSwitch) : Prop :=
  x.ulTciStateId.isSome = separate ∧ x.targetConfigId < 8 ∧ x.timingAdvance < 4096 ∧
  x.tciStateId < 128 ∧ (∀ u, x.ulTciStateId = some u → u < 64) ∧
  x.ro < 2 ∧ x.nccValue < 8 ∧ x.su < 2 ∧ x.repetition < 4 ∧
  (∀ r, x.ra = some r → r.preambleIndex < 64 ∧ r.ssPbchIndex < 64 ∧ r.praMaskIndex < 16) ∧
  (∀ s, x.srConfigId = some s → s < 8)

theorem decodeRaw_encode (separate : Bool) (H F : List Nat) (u ra sr : Option (List Nat))
    (hH : hdrL.Fits H) (hF : flagsL.Fits F) (hu : u.isSome = separate)
    (h0 : (H.getD 0 0 != 0) = ra.isSome) (h3 : (H.getD 3 0 != 0) = sr.isSome)
    (fu : ∀ xs, u = some xs → ulL.Fits xs) (fr : ∀ xs, ra = some xs → raL.Fits xs)
    (fs : ∀ xs, sr = some xs → srL.Fits xs) :
    decodeRaw separate (encodeFixed hdrL H ++ (encodeOpt ulL u ++ (encodeFixed flagsL F ++
      (encodeOpt raL ra ++ encodeOpt srL sr)))) = .ok (H, u, F, ra, sr) := by
  have hw1 : hdrL.width % 8 = 0 := by simp [hdrL, Layout.width, Layout.Fld.width]
  have hwu : ulL.width % 8 = 0 := by simp [ulL, Layout.width, Layout.Fld.width]
  have hwf : flagsL.width % 8 = 0 := by simp [flagsL, Layout.width, Layout.Fld.width]
  have hwr : raL.width % 8 = 0 := by simp [raL, Layout.width, Layout.Fld.width]
  have hws : srL.width % 8 = 0 := by simp [srL, Layout.width, Layout.Fld.width]
  have e1 := takeFixed_encodeFixed hdrL H (encodeOpt ulL u ++ (encodeFixed flagsL F ++
      (encodeOpt raL ra ++ encodeOpt srL sr))) hw1 hH
  have e2 := takeOpt_encodeOpt ulL u (encodeFixed flagsL F ++
      (encodeOpt raL ra ++ encodeOpt srL sr)) hwu fu
  have e2' := takeFixed_encodeFixed flagsL F (encodeOpt raL ra ++ encodeOpt srL sr) hwf hF
  have e3 := takeOpt_encodeOpt raL ra (encodeOpt srL sr) hwr fr
  have e4 := takeOpt_encodeOpt srL sr [] hws fs
  rw [hu] at e2
  rw [← h0] at e3
  rw [← h3] at e4
  unfold decodeRaw
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  rw [e2']
  dsimp only
  rw [e3]
  dsimp only
  simp only [List.append_nil] at e4
  rw [e4]
  dsimp only
  simp

theorem build_raw (x : EnhancedLtmCellSwitch) :
    build (x.hdrVals, x.ulTciStateId.map (fun a => [a]), x.flagVals, x.ra.map raVals,
      x.srConfigId.map (fun a => [a])) = x := by
  cases x with
  | mk t ta tci ul ro ncc su rep ra sr =>
    cases ul <;> cases ra <;> cases sr <;>
      simp [build, hdrVals, flagVals, raVals]

theorem decode_encode (separate : Bool) (x : EnhancedLtmCellSwitch) (h : x.Wf separate) :
    decode separate (encode x) = .ok x := by
  obtain ⟨hsep, h1, h2, h3, h4, h7, h8, h9, h10, h5, h6⟩ := h
  have hfl : ∀ b : Bool, flagOf b < 2 := by intro b; cases b <;> simp [flagOf]
  have hfh : hdrL.Fits x.hdrVals := by
    simp only [hdrVals, hdrL, LtmCellSwitch.hdrL, Layout.Fits]
    exact ⟨by simpa using hfl _, by simpa using h1, by simpa using h2, by simpa using hfl _,
      by simpa using h3, trivial⟩
  have hff : flagsL.Fits x.flagVals := by
    simp only [flagVals, flagsL, Layout.Fits]
    exact ⟨by simpa using h7, by simpa using h8, by simpa using h9, by simpa using h10, trivial⟩
  have fu : ∀ xs, x.ulTciStateId.map (fun a => [a]) = some xs → ulL.Fits xs := by
    intro xs hx
    cases hu : x.ulTciStateId with
    | none => simp [hu] at hx
    | some u =>
      simp only [hu, Option.map_some, Option.some.injEq] at hx
      subst hx
      have := h4 u hu
      simp only [ulL, LtmCellSwitch.ulL, Layout.Fits]
      exact ⟨by simpa using this, trivial⟩
  have fr : ∀ xs, x.ra.map raVals = some xs → raL.Fits xs := by
    intro xs hx
    cases hr : x.ra with
    | none => simp [hr] at hx
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨a, b, c⟩ := h5 r hr
      simp only [raL, Layout.Fits, raVals]
      exact ⟨by simpa using a, by simpa using b, by simpa using c, trivial⟩
  have fs : ∀ xs, x.srConfigId.map (fun a => [a]) = some xs → srL.Fits xs := by
    intro xs hx
    cases hs : x.srConfigId with
    | none => simp [hs] at hx
    | some v =>
      simp only [hs, Option.map_some, Option.some.injEq] at hx
      subst hx
      have := h6 v hs
      simp only [srL, LtmCellSwitch.srL, Layout.Fits]
      exact ⟨by simpa using this, trivial⟩
  have h0 : (x.hdrVals.getD 0 0 != 0) = (x.ra.map raVals).isSome := by
    cases hr : x.ra <;> simp [hdrVals, flagOf, hr]
  have h3' : (x.hdrVals.getD 3 0 != 0) = (x.srConfigId.map (fun a => [a])).isSome := by
    cases hr : x.srConfigId <;> simp [hdrVals, flagOf, hr]
  have key := decodeRaw_encode separate x.hdrVals x.flagVals _ _ _ hfh hff
    (by rw [Option.isSome_map]; exact hsep) h0 h3' fu fr fs
  unfold decode encode
  rw [key]
  show Except.ok _ = _
  rw [build_raw]

end EnhancedLtmCellSwitch

/-- The SS/PBCH index that determines the RACH occasion of the contention-free Random Access
Resources; absent when C = 0 (the fields are then not present). -/
def LtmCellSwitch.rachSsbIndex (x : LtmCellSwitch) : Option Nat := x.ra.map (·.ssPbchIndex)

/-- The RACH occasions of the contention-free Random Access: those of the SS/PBCH block
given by the SS/PBCH index field (`occasionsOfSsb`: the occasions associated with a
block); `none` without contention-free resources. -/
@[req "REQ-38321-6.1.3.75-002"]
def LtmCellSwitch.rachOccasions (occasionsOfSsb : Nat → List Nat) (x : LtmCellSwitch) :
    Option (List Nat) := x.rachSsbIndex.map occasionsOfSsb

/-- Recommendation of the specification: the Random Access Preamble index is not 0b000000. -/
@[req "REQ-38321-6.1.3.75-001"]
def LtmCellSwitch.PreambleRecommended (x : LtmCellSwitch) : Prop :=
  ∀ r, x.ra = some r → r.preambleIndex ≠ 0

/-- As `LtmCellSwitch.rachSsbIndex`, for the enhanced control element. -/
def EnhancedLtmCellSwitch.rachSsbIndex (x : EnhancedLtmCellSwitch) : Option Nat :=
  x.ra.map (·.ssPbchIndex)

/-- As `LtmCellSwitch.rachOccasions`, for the enhanced control element. -/
@[req "REQ-38321-6.1.3.75-004"]
def EnhancedLtmCellSwitch.rachOccasions (occasionsOfSsb : Nat → List Nat)
    (x : EnhancedLtmCellSwitch) : Option (List Nat) := x.rachSsbIndex.map occasionsOfSsb

/-- As `LtmCellSwitch.PreambleRecommended`, for the enhanced control element. -/
@[req "REQ-38321-6.1.3.75-003"]
def EnhancedLtmCellSwitch.PreambleRecommended (x : EnhancedLtmCellSwitch) : Prop :=
  ∀ r, x.ra = some r → r.preambleIndex ≠ 0

end FiveGLean.TS38321
