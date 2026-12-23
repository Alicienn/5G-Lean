/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Services

/-!
# TS 38.305 clauses 7.5 and 7.6: broadcast assistance data and on-demand PRS

The posSIBs: segmentation and ciphering by the LMF, the System Information groups of the
NG-RAN node, their replacement, stop and failure feedback, the on-demand requests of the UE,
and the on-demand transmission of PRS.

Main properties: `segments_reassemble` (the segments of a posSIB give back the posSIB, none
above the size limit), `decipher_cipher` (ciphering with a key stream is undone by the same
key), `stopped_not_broadcast` and `only_predefined_or_allowed`.
-/

namespace FiveGLean.TS38305.Broadcast

open FiveGLean.Spec
open FiveGLean.TS38305.Transactions

/-! ## Ciphering and segmentation at the LMF (7.5.1) -/

/-- Ciphering with a key stream (AES-128 in counter mode gives the key stream): each octet is
combined with the key stream octet of the same position. -/
def cipher (stream : Nat → UInt8) (data : List UInt8) : List UInt8 :=
  data.mapIdx (fun i b => b ^^^ stream i)

/-- A posSIB may be ciphered with the 128 bit AES key stream; each posSIB may use the same or a
different key. -/
@[req "REQ-38305-7.5.1-004"]
theorem decipher_cipher (stream : Nat → UInt8) (data : List UInt8) :
    cipher stream (cipher stream data) = data := by
  apply List.ext_getElem
  · simp [cipher]
  · intro i h1 h2
    simp [cipher, UInt8.xor_assoc]

/-- A posSIB above the maximum size is segmented by the LMF. -/
@[req "REQ-38305-7.5.1-005"]
def segment (maxSize : Nat) (posSib : List UInt8) : List (List UInt8) :=
  chunk (maxSize - 1) posSib

/-- The segments give back the posSIB, and none exceeds the limit. -/
theorem segments_reassemble (m : Nat) (d : List UInt8) (hm : 0 < m) :
    (segment m d).flatten = d ∧ ∀ s ∈ segment m d, s.length ≤ m := by
  refine ⟨chunk_flatten _ d, fun s hs => ?_⟩
  have := chunk_size (m - 1) d s hs
  omega

/-! ## Groups of posSIB types at the NG-RAN node (7.5.2) -/

/-- The meta data of a posSIB type: whether it is ciphered and the GNSS type it applies to. -/
@[req "REQ-38305-7.5.2-002"]
structure MetaData where
  ciphered : Bool := false
  gnssType : Option String := none
  deriving DecidableEq, Repr

/-- A posSIB type, possibly ciphered or segmented at the LMF. -/
@[req "REQ-38305-7.5.2-001"]
structure PosSib where
  sibType : Nat
  info : MetaData := {}
  segments : List (List UInt8)
  deriving DecidableEq, Repr

/-- A System Information group: one broadcast periodicity and the posSIB types scheduled in
the same SI message. -/
structure SiGroup where
  id : Nat
  periodicity : Nat
  posSibs : List PosSib
  deriving DecidableEq, Repr

/-- The groups a node broadcasts. -/
structure Node where
  groups : List SiGroup := []
  deriving Repr

/-- The Assistance Information Control of the LMF: start (or provide changed information) or
stop broadcasting. New information replaces the group with the same identifier. -/
def Node.control (n : Node) (g : SiGroup) (start : Bool) : Node :=
  { groups :=
      let others := n.groups.filter (fun x => x.id != g.id)
      if start then g :: others else others }

/-- A stopped group is no longer broadcast. -/
theorem stopped_not_broadcast (n : Node) (g : SiGroup) :
    ∀ x ∈ (n.control g false).groups, x.id ≠ g.id := by
  simp [Node.control]

/-- The new information of a group replaces the old one: only the last version is broadcast. -/
theorem replaced (n : Node) (g x : SiGroup) (h : x ∈ (n.control g true).groups)
    (hx : x.id = g.id) : x = g := by
  simp only [Node.control, ite_true, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · simp [hx] at h

/-- Ciphering keys sent by the LMF to the AMF: value, identifier, validity period, tracking
areas and posSIB types; the AMF gives them to subscribed UEs. -/
@[req "REQ-38305-7.5.2-003"]
structure CipheringKeyData where
  value : List UInt8
  id : Nat
  validUntil : Nat
  areas : List Nat
  posSibTypes : List Nat
  deriving DecidableEq, Repr

/-- The keys the AMF sends to a UE: valid ones, for a subscribed type, applicable in its
tracking area. -/
def keysFor (keys : List CipheringKeyData) (now area : Nat) (types : List Nat) :
    List CipheringKeyData :=
  keys.filter (fun k => decide (now < k.validUntil) && k.areas.contains area &&
    k.posSibTypes.any types.contains)

/-- A UE never receives an expired key. -/
theorem keys_not_expired (ks : List CipheringKeyData) (now a : Nat) (t : List Nat)
    (k : CipheringKeyData) (h : k ∈ keysFor ks now a t) : now < k.validUntil := by
  simp [keysFor] at h
  exact h.2.1.1

/-- The feedback of the node: a list of the posSIB types it could not configure. -/
@[req "REQ-38305-7.5.2-004" "REQ-38305-7.5.2-005"]
def failureList (supported : Nat → Bool) (requested : List SiGroup) : List Nat :=
  (requested.flatMap (·.posSibs)).filterMap
    (fun p => if supported p.sibType then none else some p.sibType)

/-- A posSIB type that was configured does not appear in the failure list. -/
theorem configured_not_failed (s : Nat → Bool) (g : List SiGroup) (t : Nat)
    (h : t ∈ failureList s g) : s t = false := by
  simp only [failureList, List.mem_filterMap] at h
  obtain ⟨p, _, hp⟩ := h
  split at hp <;> rename_i hs <;> simp at hp
  subst hp
  simpa using hs

/-! ## On-demand requests of posSIB (7.5.1) -/

/-- The RRC state of the requesting UE. -/
inductive RrcState where
  | idle
  | inactive
  | connected
  deriving DecidableEq, Repr

/-- The kind of request. -/
inductive PosSibRequest where
  /-- On-demand SI request. -/
  | posSi
  /-- On-demand SIB request, possibly asking to start or stop deliveries. -/
  | posSib (startStop : Option Bool)
  deriving DecidableEq, Repr

/-- Which request a UE may make in a RRC state. -/
@[req "REQ-38305-7.5.1-001" "REQ-38305-7.5.1-002"]
def mayRequest : RrcState → PosSibRequest → Bool
  | .idle, .posSi | .inactive, .posSi => true
  | .connected, .posSib _ => true
  | _, _ => false

/-- A connected UE uses the SIB request, an idle or inactive one the SI request. -/
theorem connected_uses_sib (r : PosSibRequest) (h : mayRequest .connected r = true) :
    ∃ s, r = .posSib s := by
  cases r
  · simp [mayRequest] at h
  · exact ⟨_, rfl⟩

/-- A U2N Remote UE may request posSIB through a U2N Relay UE, which forwards it unchanged. -/
@[req "REQ-38305-7.5.1-003"]
def relayForward (posSib : List UInt8) : List UInt8 := posSib

/-! ## On-demand PRS transmission (7.6) -/

/-- A PRS configuration: an identifier for a pre-defined one, or explicit parameters. -/
inductive PrsRequest where
  | predefined (id : Nat)
  | explicit (bandwidth periodicity : Nat) (startTransmission : Bool)
  deriving DecidableEq, Repr

/-- What the network offers: pre-defined configurations and the bounds of explicit ones. -/
structure PrsOffer where
  predefined : List Nat := []
  maxBandwidth : Nat := 0
  minPeriodicity : Nat := 1
  deriving Repr

/-- The LMF may learn the configurations the gNB supports in the TRP Information Exchange, and
may configure the UE with pre-defined configurations by LPP or posSI. -/
@[req "REQ-38305-7.6.2-001" "REQ-38305-7.6.2-002"]
def learnOffer (trpInfo : List Nat) (maxBw minPeriod : Nat) : PrsOffer :=
  { predefined := trpInfo, maxBandwidth := maxBw, minPeriodicity := minPeriod }

/-- A request the network can satisfy: a pre-defined identifier that exists, or explicit
parameters within what is allowed. -/
@[req "REQ-38305-7.6.2-003"]
def PrsOffer.admits (o : PrsOffer) : PrsRequest → Bool
  | .predefined i => o.predefined.contains i
  | .explicit bw p _ => decide (bw ≤ o.maxBandwidth) && decide (o.minPeriodicity ≤ p)

/-- An admitted request is pre-defined or within the allowed parameters. -/
theorem only_predefined_or_allowed (o : PrsOffer) (r : PrsRequest) (h : o.admits r = true) :
    (∃ i, r = .predefined i ∧ i ∈ o.predefined) ∨
      (∃ b p s, r = .explicit b p s ∧ b ≤ o.maxBandwidth ∧ o.minPeriodicity ≤ p) := by
  cases r with
  | predefined i => exact Or.inl ⟨i, rfl, by simpa [PrsOffer.admits] using h⟩
  | explicit b p s =>
    simp only [PrsOffer.admits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr ⟨b, p, s, rfl, h.1, h.2⟩

/-- Messages the LMF exchanges with the UE when it initiates the procedure. -/
@[req "REQ-38305-7.6.2-004"]
inductive LmfInitiated where
  | requestMeasurements
  | requestDlPrsCapabilities
  deriving DecidableEq, Repr

/-- The LMF informs the UE of the PRS configuration used, or of the error cause, in LPP
assistance data. -/
@[req "REQ-38305-7.6.2-005"]
def prsAnswer (o : PrsOffer) (r : PrsRequest) : PrsRequest ⊕ String :=
  if o.admits r then .inl r else .inr "request not admitted"

/-- The UE is told either a configuration that the network offers or an error cause. -/
theorem prsAnswer_sound (o : PrsOffer) (r c : PrsRequest) (h : prsAnswer o r = .inl c) :
    o.admits c = true := by
  simp only [prsAnswer] at h
  split at h
  · cases h
    assumption
  · simp at h

end FiveGLean.TS38305.Broadcast
