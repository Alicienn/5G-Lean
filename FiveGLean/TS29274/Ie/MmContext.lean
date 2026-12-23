/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part2

/-!
# MM Context (clause 8.38)

The six MM Context IEs (types 103 to 108) share one shape: a fixed head of
indicator octets and keys, the authentication vectors announced by the counts
of octet 6, and a tail whose optional fields are announced by indicator bits.
One codec with one round-trip theorem serves the six.

All fields up to the end of each figure are required: a shorter value from a
sender of an earlier release is not accepted.
-/

namespace FiveGLean.TS29274.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29274
open FiveGLean.TS29244.Ie (decodeFrom_encode)

/-! ## Authentication vectors (Figures 8.38-7 to 8.38-9) -/

/-- Authentication Triplet: RAND, SRES, Kc. -/
def triplet : Layout := [octets 16, octets 4, octets 8]

/-- Authentication Quintuplet: RAND, XRES, CK, IK, AUTN. -/
def quintuplet : Layout := [octets 16, sized 1, octets 16, octets 16, sized 1]

/-- Authentication Quadruplet: RAND, XRES, AUTN, K_ASME. -/
def quadruplet : Layout := [octets 16, sized 1, sized 1, octets 32]

/-- A layout without a field that takes all remaining octets. -/
def noRest (l : Layout) : Bool := l.all (fun s => s.field != .rest)

/-- Concatenation of vectors. -/
def encodeRows (l : Layout) (rs : List Env) : List UInt8 := rs.flatMap (encodeVals l)

/-- Decode `n` vectors. -/
def decodeRows (l : Layout) : Nat → List UInt8 → Option (List Env × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decodeFrom [] l bs with
    | none => none
    | some (v, r) => (decodeRows l n r).map (fun p => (v :: p.1, p.2))

theorem decodeRows_encode (l : Layout) (rs : List Env) (extra : List UInt8)
    (hr : noRest l = true) (h : rs.all (wfFrom [] l) = true) :
    decodeRows l rs.length (encodeRows l rs ++ extra) = some (rs, extra) := by
  induction rs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e : encodeRows l (v :: vs) ++ extra = encodeVals l v ++ (encodeRows l vs ++ extra) := by
      simp [encodeRows]
    have d := decodeFrom_encode l [] v (encodeRows l vs ++ extra) h.1 (.inr hr)
    simp [decodeRows, e, d, ih h.2]

/-- Decode each vector group in turn with its announced count. -/
def decodeGroups : List (Layout × Nat) → List UInt8 → Option (List (List Env) × List UInt8)
  | [], bs => some ([], bs)
  | (l, n) :: gs, bs =>
    match decodeRows l n bs with
    | none => none
    | some (rs, r) => (decodeGroups gs r).map (fun p => (rs :: p.1, p.2))

/-- Vector groups agree with their layouts and counts. -/
@[req "REQ-29274-8.38-018" "REQ-29274-8.38-021" "REQ-29274-8.38-041" "REQ-29274-8.38-073"]
def groupsWf : List (Layout × Nat) → List (List Env) → Bool
  | [], [] => true
  | (l, n) :: gs, rs :: rss =>
    noRest l && decide (rs.length = n) && decide (n ≤ 5) && rs.all (wfFrom [] l) && groupsWf gs rss
  | _, _ => false

/-- A well-formed context carries at most five vectors of each kind. -/
@[req "REQ-29274-8.38-027" "REQ-29274-8.38-070" "REQ-29274-8.38-072"]
theorem groupsWf_atMostFive (gs : List (Layout × Nat)) (rss : List (List Env))
    (h : groupsWf gs rss = true) : ∀ rs ∈ rss, rs.length ≤ 5 := by
  induction gs generalizing rss with
  | nil => cases rss <;> simp [groupsWf] at h; simp
  | cons g gs ih =>
    obtain ⟨l, n⟩ := g
    cases rss with
    | nil => simp [groupsWf] at h
    | cons rs rss =>
      simp only [groupsWf, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨_, hn⟩, h5⟩, _⟩, ht⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact ih rss ht x hx

/-- The announced counts are the numbers of vectors carried: a count is zero
when no vector of its kind is included. -/
@[req "REQ-29274-8.38-028" "REQ-29274-8.38-032"]
theorem groupsWf_counts (gs : List (Layout × Nat)) (rss : List (List Env))
    (h : groupsWf gs rss = true) : rss.map List.length = gs.map Prod.snd := by
  induction gs generalizing rss with
  | nil => cases rss <;> simp [groupsWf] at h; rfl
  | cons g gs ih =>
    obtain ⟨l, n⟩ := g
    cases rss with
    | nil => simp [groupsWf] at h
    | cons rs rss =>
      simp only [groupsWf, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨_, hn⟩, _⟩, _⟩, ht⟩ := h
      simp [hn, ih rss ht]

/-- Concatenation of the vector groups. -/
def encodeGroups : List (Layout × Nat) → List (List Env) → List UInt8
  | (l, _) :: gs, rs :: rss => encodeRows l rs ++ encodeGroups gs rss
  | _, _ => []

theorem decodeGroups_encode (gs : List (Layout × Nat)) (rss : List (List Env))
    (extra : List UInt8) (h : groupsWf gs rss = true) :
    decodeGroups gs (encodeGroups gs rss ++ extra) = some (rss, extra) := by
  induction gs generalizing rss with
  | nil => cases rss <;> simp [groupsWf] at h; rfl
  | cons g gs ih =>
    obtain ⟨l, n⟩ := g
    cases rss with
    | nil => simp [groupsWf] at h
    | cons rs rss =>
      simp only [groupsWf, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hr, hn⟩, _⟩, hv⟩, ht⟩ := h
      subst hn
      have d := decodeRows_encode l rs (encodeGroups gs rss ++ extra) hr hv
      simp [decodeGroups, encodeGroups, List.append_assoc, d, ih rss ht]

/-! ## The codec -/

/-- Shape of one MM Context IE. -/
structure MmSpec where
  type : Nat
  /-- Security Mode value of octet 5 (Table 8.38-1). -/
  securityMode : Nat
  head : Layout
  /-- Vector layouts with the count each takes from the head. -/
  groups : List (Layout × (Env → Nat))
  tail : Layout

/-- Value of an MM Context IE. -/
structure MmValue where
  head : Env
  vectors : List (List Env)
  tail : Env
  deriving DecidableEq

/-- Vector layouts and counts for a given head. -/
def MmSpec.counts (s : MmSpec) (head : Env) : List (Layout × Nat) :=
  s.groups.map (fun g => (g.1, g.2 head))

/-- Value octets. -/
def MmSpec.content (s : MmSpec) (v : MmValue) : List UInt8 :=
  encodeVals s.head v.head ++ (encodeGroups (s.counts v.head) v.vectors ++ encodeVals s.tail v.tail)

/-- Well-formed values: the Security Mode matches the IE type, at most five
vectors of each kind as announced, and the tail matches the indicators. -/
@[req "REQ-29274-8.38-017" "REQ-29274-8.38-020" "REQ-29274-8.38-040" "REQ-29274-8.38-031"]
def MmSpec.wf (s : MmSpec) (v : MmValue) : Bool :=
  noRest s.head && wfFrom [] s.head v.head && decide (numAt v.head 0 / 32 = s.securityMode) &&
    groupsWf (s.counts v.head) v.vectors && wfFrom v.head s.tail v.tail &&
    decide ((s.content v).length < 65536)

/-- The IE carrying an MM context. -/
def MmSpec.encode (s : MmSpec) (v : MmValue) (inst : Nat := 0) : Ie :=
  { type := s.type, inst, content := s.content v }

/-- Decode an MM Context IE; unknown trailing octets are ignored. -/
def MmSpec.decode (s : MmSpec) (ie : Ie) : Option MmValue :=
  if ie.type ≠ s.type then none
  else
    match decodeFrom [] s.head ie.content with
    | none => none
    | some (h, r) =>
      if numAt h 0 / 32 ≠ s.securityMode then none
      else
        match decodeGroups (s.counts h) r with
        | none => none
        | some (vs, r') => (decodeFrom h s.tail r').map (fun p => ⟨h, vs, p.1⟩)

theorem MmSpec.decode_encode (s : MmSpec) (v : MmValue) (inst : Nat) (h : s.wf v = true) :
    s.decode (s.encode v inst) = some v := by
  simp only [MmSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hr, hh⟩, hm⟩, hg⟩, ht⟩, _⟩ := h
  have d1 := decodeFrom_encode s.head [] v.head
    (encodeGroups (s.counts v.head) v.vectors ++ encodeVals s.tail v.tail) hh (.inr hr)
  have d2 := decodeGroups_encode (s.counts v.head) v.vectors (encodeVals s.tail v.tail) hg
  have d3 := decodeFrom_encode s.tail v.head v.tail [] ht (.inl rfl)
  rw [List.append_nil] at d3
  simp [MmSpec.decode, MmSpec.encode, MmSpec.content, d1, hm, d2, d3]

/-! ## Layouts of Figures 8.38-1 to 8.38-6 -/

/-- Number in bits 8 to 6 of octet 6: triplets or quintuplets. -/
def vectorCount (head : Env) : Nat := numAt head 1 / 32

/-- Number of quadruplets, bits 5 to 3 of octet 6. -/
def quadrupletCount (head : Env) : Nat := numAt head 1 / 4 % 8

/-- DRX parameter, present with DRXI (bit 4 of octet 5). -/
def drxSlot : Slot := (octets 2).when (fun v => bitAt v 0 4)

/-- Subscribed then used UE AMBR in kbps, each uplink and downlink, present
with SAMBRI and UAMBRI. -/
def ambrSlots (sambri : Env → Bool) : Layout :=
  [(uint 4).when sambri, (uint 4).when sambri,
   (uint 4).when (fun v => bitAt v 1 2), (uint 4).when (fun v => bitAt v 1 2)]

/-- UE and MS network capabilities and MEI, each empty when unknown, then the
access restriction bits (UNA bit 1 to ECNA bit 8). -/
@[req "REQ-29274-8.38-006" "REQ-29274-8.38-008" "REQ-29274-8.38-009"]
def capabilitySlots : Layout := [sized 1, sized 1, sized 1, flags]

/-- Voice Domain Preference and UE's Usage Setting. -/
@[req "REQ-29274-8.38-010"]
def voiceSlot : Slot := sized 1

/-- "Higher bitrates than 16 Mbps" flag, empty when not received. -/
def higherBitratesSlot : Slot := sized 1

/-- IOV_updates counter, present with IOVI (bit 5 of octet 6). -/
@[req "REQ-29274-8.38-025" "REQ-29274-8.38-036"]
def iovSlot : Slot := (uint 1).when (fun v => bitAt v 1 5)

/-- Common tail of the GSM and UMTS variants. -/
def legacyTail : Layout :=
  drxSlot :: ambrSlots (fun v => bitAt v 1 1) ++ capabilitySlots ++ [voiceSlot]

/-- GSM Key and Triplets (type 103). -/
@[req "REQ-29274-8.38-016"]
def mmGsmTriplets : MmSpec :=
  { type := 103, securityMode := 0, head := [flags 0xEF, flags 0xE3, flags 0x07, octets 8],
    groups := [(triplet, vectorCount)], tail := legacyTail }

/-- UMTS Key, Used Cipher and Quintuplets (type 104). Octet 7 holds the used
GPRS integrity algorithm (bits 6 to 4) and cipher (bits 3 to 1). -/
def mmUmtsUsedCipher : MmSpec :=
  { type := 104, securityMode := 1,
    head := [flags 0xEF, flags, flags 0x3F, octets 16, octets 16],
    groups := [(quintuplet, vectorCount)], tail := legacyTail ++ [higherBitratesSlot, iovSlot] }

/-- GSM Key, Used Cipher and Quintuplets (type 105). -/
def mmGsmQuintuplets : MmSpec :=
  { type := 105, securityMode := 2, head := [flags 0xEF, flags 0xE3, flags 0x07, octets 8],
    groups := [(quintuplet, vectorCount)], tail := legacyTail ++ [higherBitratesSlot] }

/-- UMTS Key and Quintuplets (type 106), with the Extended Access Restriction
Data. -/
def mmUmtsQuintuplets : MmSpec :=
  { type := 106, securityMode := 3,
    head := [flags 0xEF, flags, flags 0x07, octets 16, octets 16],
    groups := [(quintuplet, vectorCount)],
    tail := legacyTail ++ [higherBitratesSlot, iovSlot, sized 1] }

/-- Old EPS security context of Figure 8.38-5, present with OSCI (bit 1 of
octet 6): NHI_old, RLOS, old KSI and NCC, old K_ASME, and old NH with
NHI_old. -/
@[req "REQ-29274-8.38-050"]
def oldContextSlots : Layout :=
  [flags.when (fun v => bitAt v 1 1), (octets 32).when (fun v => bitAt v 1 1),
   (octets 32).when (fun v => bitAt v 1 1 && bitAt v 17 8)]

/-- EPS Security Context and Quadruplets (type 107), the context exchanged on
N26. Head: octet 5 (security mode, NHI bit 5, DRXI, KSI_ASME), octet 6 (vector
counts, UAMBRI, OSCI), octet 7 (SAMBRI bit 8, NAS integrity bits 7 to 5, NAS
cipher bits 4 to 1), NAS downlink and uplink counts, K_ASME. The tail ends with
octet `a` (ENSCT bits 2 to 1, TRIDI bit 3). -/
def mmEpsSecurityContext : MmSpec :=
  { type := 107, securityMode := 4,
    head := [flags, flags, flags, uint 3, uint 3, octets 32],
    groups := [(quadruplet, quadrupletCount), (quintuplet, vectorCount)],
    tail :=
      [drxSlot, (octets 32).when (fun v => bitAt v 0 5), (flags 0x07).when (fun v => bitAt v 0 5)] ++
        ambrSlots (fun v => bitAt v 2 8) ++ capabilitySlots ++ oldContextSlots ++
        [voiceSlot, sized 2, sized 1, sized 1, sized 1, sized 2, sized 1, sized 1, flags 0x07] }

/-- UMTS Key, Quadruplets and Quintuplets (type 108). -/
@[req "REQ-29274-8.38-075"]
def mmUmtsQuadruplets : MmSpec :=
  { type := 108, securityMode := 5,
    head := [flags 0xEF, flags, flags 0, octets 16, octets 16],
    groups := [(quadruplet, quadrupletCount), (quintuplet, vectorCount)],
    tail := legacyTail ++ [sized 2] }

/-- The MM Context variants by IE type. -/
def mmSpecs : List MmSpec :=
  [mmGsmTriplets, mmUmtsUsedCipher, mmGsmQuintuplets, mmUmtsQuintuplets, mmEpsSecurityContext,
   mmUmtsQuadruplets]

/-! ## Rules between peers -/

/-- A context sent by an AMF to an MME announces no quadruplet and no
quintuplet, carries no unused authentication vector, no 5G DRX parameter and no
used AMBR. -/
@[req "REQ-29274-8.38-045"]
def fromAmfOk (v : MmValue) : Bool :=
  quadrupletCount v.head == 0 && vectorCount v.head == 0 &&
    v.vectors.all (·.isEmpty) && !bitAt v.head 0 4 && !bitAt v.head 1 2

/-- Without the same serving network domain only the current context is sent. -/
@[req "REQ-29274-8.38-039" "REQ-29274-8.38-042" "REQ-29274-8.38-043"]
def otherDomainOk (v : MmValue) : Bool :=
  !bitAt v.head 1 1 && vectorCount v.head == 0 && quadrupletCount v.head == 0

/-- K_ASME and EPS vectors are never sent to an SGSN. -/
@[req "REQ-29274-8.38-074"]
def sgsnMayReceive (s : MmSpec) (v : MmValue) : Bool :=
  s.type != 107 && (s.type != 108 || v.vectors.all (·.isEmpty) || quadrupletCount v.head == 0)

/-- Toward a Gn/Gp SGSN the spare bits of an indicator octet are set to ones. -/
@[req "REQ-29274-8.38-001"]
def gnGpSpareOnes (mask v : Nat) : Nat := v ||| (255 - mask)

/-- The identity of an emergency or RLOS UE without authenticated IMSI is the
MEI. -/
@[req "REQ-29274-8.38-007"]
def meiIsIdentity (emergencyOrRlos uiccless imsiUnauthenticated : Bool) : Bool :=
  emergencyOrRlos && (uiccless || imsiUnauthenticated)

/-- TRIDI is bit 3 of octet `a`. -/
@[req "REQ-29274-8.38-067"]
def triDistribution (octetA : Nat) : Bool := octetA.testBit 2

#guard mmSpecs.map (·.type) = [103, 104, 105, 106, 107, 108]
#guard
  let v : MmValue :=
    { head := [some (.num 0x80), some (.num 0), some (.num 0), some (.num 1), some (.num 2),
        some (.bytes (List.replicate 32 7))],
      vectors := [[], []],
      tail := [none, none, none, none, none, none, none, some (.bytes [1]), some (.bytes []),
        some (.bytes []), some (.num 0), none, none, none, some (.bytes []), some (.bytes []),
        some (.bytes []), some (.bytes []), some (.bytes []), some (.bytes []), some (.bytes []),
        some (.bytes []), some (.num 1)] }
  mmEpsSecurityContext.wf v &&
    mmEpsSecurityContext.decode (mmEpsSecurityContext.encode v) == some v

end FiveGLean.TS29274.Ie
