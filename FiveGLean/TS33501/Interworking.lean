/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.CiotLtm
import FiveGLean.Crypto.KdfEps

/-!
# TS 33.501 clause 8: security of interworking with EPS

Security context mapping between 5GS and EPS: the idle mode and handover
procedures with N26, and the behaviour without it. Keys come from the KDFs of
Annex A; algorithm selection and MACs are parameters.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- Which system a context belongs to. -/
inductive SystemKind where
  | eps
  | fiveGs
  deriving DecidableEq, Repr

/-- In dual registration both contexts are kept side by side; the target system
decides which one is used. -/
structure DualContexts (α : Type) where
  eps : Option α
  fiveGs : Option α
  deriving DecidableEq, Repr

@[req "REQ-33501-8.1-001" "REQ-33501-8.1-002" "REQ-33501-8.1-003"]
def DualContexts.use {α : Type} (c : DualContexts α) : SystemKind → Option α
  | .eps => c.eps
  | .fiveGs => c.fiveGs

/-- After a move from EPS, the UDM may trigger the linking check of clause 6.1.5. -/
@[req "REQ-33501-8.1-004" "REQ-33501-8.2-001"]
def udmChecksAfterEps (localPolicy : Bool) : Bool := localPolicy

/-- Without N26, the UE uses the context of the target system when it has one. -/
@[req "REQ-33501-8.7-001" "REQ-33501-8.7-002"]
def noN26Context {α : Type} (c : DualContexts α) (target : SystemKind) : Option α := c.use target

/-! ## Context mapping (clause 8.6) -/

/-- The NAS COUNTs of a context. -/
structure Counts where
  uplink : Nat
  downlink : Nat
  deriving DecidableEq, Repr

/-- A key set identifier with its type. -/
structure TypedKsi where
  value : Nat
  mapped : Bool
  deriving DecidableEq, Repr

structure MappedContext where
  key : Octets
  ksi : TypedKsi
  counts : Counts
  algs : Nat × Nat
  deriving DecidableEq, Repr

/-- Which 5G COUNT goes into K'_ASME: uplink in idle mode, downlink in handover. -/
inductive Move where
  | idle
  | handover
  deriving DecidableEq, Repr

/-- 5G to EPS: K'_ASME from K_AMF, the eKSI takes the ngKSI value with the mapped
type, the COUNTs carry over and the EPS algorithms are those signalled earlier. -/
@[req "REQ-33501-8.6.1-001" "REQ-33501-8.6.1-002" "REQ-33501-8.6.1-003" "REQ-33501-8.6.1-004"]
def mapToEps (move : Move) (kamf : Octets) (ksi : Nat) (c : Counts) (signalled : Nat × Nat) :
    MappedContext :=
  { key := match move with
      | .idle => kasmeIdle kamf (natBE 4 c.uplink)
      | .handover => kasmeHo kamf (natBE 4 c.downlink)
    ksi := ⟨ksi, true⟩
    counts := c
    algs := signalled }

/-- What the EPS to 5G derivation takes besides K_ASME: the EPS uplink NAS COUNT of the
TAU or Attach request in idle mode, the NH of the EPS context at handover (clause 8.6.2). -/
inductive FromEps where
  | idle (epsUplinkCount : Nat)
  | handover (nh : Octets)
  deriving DecidableEq, Repr

/-- K'_AMF from K_ASME (Annex A.15.1 in idle mode, A.15.2 at handover). -/
def kamfFromEps (kasme : Octets) : FromEps → Octets
  | .idle c => kamfFromKasmeIdle kasme (natBE 4 c)
  | .handover nh => kamfFromKasmeHo kasme nh

/-- EPS to 5G: K'_AMF from K_ASME (A.15), the ngKSI takes the eKSI value with the
mapped type and the 5G COUNTs start at 0. -/
@[req "REQ-33501-8.6.2-001" "REQ-33501-8.6.2-002" "REQ-33501-8.6.2-003"]
def mapTo5gs (kasme : Octets) (eksi : Nat) (input : FromEps) (algs : Nat × Nat) :
    MappedContext :=
  { key := kamfFromEps kasme input, ksi := ⟨eksi, true⟩, counts := ⟨0, 0⟩, algs := algs }

theorem mapped_types (m : Move) (k : Octets) (i : Nat) (c : Counts) (a : Nat × Nat)
    (f : FromEps) :
    (mapToEps m k i c a).ksi.mapped = true ∧ (mapTo5gs k i f a).ksi.mapped = true := ⟨rfl, rfl⟩

/-! ## The 5G contexts of a UE that moves between systems -/

/-- A 5G NAS security context of the UE, native or mapped. -/
structure Ctx5 (α : Type) where
  data : α
  mapped : Bool
  deriving DecidableEq, Repr

/-- The 5G contexts a UE holds: the current one, and a full native non-current one that a
mapped current context may have displaced. -/
structure UeContexts (α : Type) where
  current : Option (Ctx5 α)
  nonCurrent : Option α
  deriving DecidableEq, Repr

/-- Back in 5GS (clauses 8.2, 8.3.2 and 8.5.2): any mapped 5G context is deleted, then a
full native non-current one becomes the current one. A native current context that no
non-current one replaces stays. -/
@[req "REQ-33501-8.2-002" "REQ-33501-8.2-003" "REQ-33501-8.3.2-022" "REQ-33501-8.3.2-023"]
def UeContexts.backIn5gs {α : Type} (u : UeContexts α) : UeContexts α :=
  { current := match u.nonCurrent with
      | some n => some ⟨n, false⟩
      | none => u.current.filter (!·.mapped),
    nonCurrent := none }

/-- No mapped 5G context survives the return to 5GS. -/
theorem UeContexts.backIn5gs_no_mapped {α : Type} (u : UeContexts α) :
    ∀ c ∈ u.backIn5gs.current, c.mapped = false := by
  intro c hc
  unfold UeContexts.backIn5gs at hc
  cases hn : u.nonCurrent with
  | some n => simp [hn] at hc; subst hc; rfl
  | none => simp [hn, Option.mem_def, Option.filter_eq_some_iff] at hc; simpa using hc.2

/-- A native current context stays current when there is no non-current one. -/
theorem UeContexts.backIn5gs_keeps_native {α : Type} (n : α) :
    (UeContexts.backIn5gs ⟨some ⟨n, false⟩, none⟩).current = some ⟨n, false⟩ := rfl

/-- The non-current native context becomes the current one. -/
theorem UeContexts.backIn5gs_promotes {α : Type} (c : Option (Ctx5 α)) (n : α) :
    (UeContexts.backIn5gs ⟨c, some n⟩).current = some ⟨n, false⟩ := rfl

/-- The Registration Request: security capability, mapped 5G-GUTI, the enclosed
EPS protected TAU or Attach, and integrity only with a current 5G context. `epsCount` is the
uplink EPS NAS COUNT that protects the enclosed message. -/
structure EpsRegistration where
  capability : Octets
  mappedGuti : Nat
  nativeGuti : Option (Nat × Nat)
  enclosed : Octets
  epsCount : Nat
  mac : Option Octets
  deriving DecidableEq, Repr

/-- The UE builds the request; its stored EPS uplink COUNT is then incremented by one
(clause 8.2), while the K'_AMF derivation uses the COUNT of the enclosed message. -/
@[req "REQ-33501-8.2-004" "REQ-33501-8.2-005" "REQ-33501-8.2-006" "REQ-33501-8.2-007"]
def ueEpsRegistration (capability : Octets) (mappedGuti : Nat) (enclosed : Octets)
    (epsUplink : Nat) (current : Option (Nat × Nat × (Octets → Octets))) :
    EpsRegistration × Nat :=
  ({ capability, mappedGuti, enclosed, epsCount := epsUplink
     nativeGuti := current.map fun c => (c.1, c.2.1)
     mac := current.map fun c => c.2.2 enclosed }, epsUplink + 1)

theorem unprotected_without_context (c : Octets) (g : Nat) (e : Octets) (n : Nat) :
    (ueEpsRegistration c g e n none).1.mac = none := rfl

/-- The stored COUNT moves on by one, the message keeps the old one. -/
theorem eps_count_increment (c : Octets) (g : Nat) (e : Octets) (n : Nat)
    (cur : Option (Nat × Nat × (Octets → Octets))) :
    (ueEpsRegistration c g e n cur).1.epsCount = n ∧ (ueEpsRegistration c g e n cur).2 = n + 1 :=
  ⟨rfl, rfl⟩

/-- What the AMF does with the request and the MME's answer. -/
inductive EpsOutcome where
  /-- the 5G context verified the request; EPS parameters are dropped -/
  | useNative
  /-- treated as unprotected: derive a mapped context -/
  | mapped
  /-- treated as unprotected: run primary authentication -/
  | authenticate
  /-- the MME rejected the enclosed message -/
  | noContext
  deriving DecidableEq, Repr

/-- The AMF fetches the context from the MME, which verifies the enclosed TAU or
Attach; then the AMF verifies the 5G integrity when it holds the context. -/
@[req "REQ-33501-8.2-008" "REQ-33501-8.2-009" "REQ-33501-8.2-010" "REQ-33501-8.2-011"]
def amfOnEpsRegistration (mmeVerifies : Bool) (nativeCheck : Option Bool) (preferMapped : Bool) :
    EpsOutcome :=
  if nativeCheck = some true then .useNative
  else if !mmeVerifies then .noContext
  else if preferMapped then .mapped else .authenticate

@[req "REQ-33501-8.2-012" "REQ-33501-8.2-013" "REQ-33501-8.2-014"]
theorem native_wins (m p : Bool) : amfOnEpsRegistration m (some true) p = .useNative := by
  simp [amfOnEpsRegistration]

/-- A mapped context uses the COUNT of the enclosed message, identifies the EPS
context by ngKSI, stores the EPS algorithms and is activated by NAS SMC. -/
structure MappedSmc where
  context : MappedContext
  epsAlgs : Nat × Nat
  deriving DecidableEq, Repr

/-- Both sides derive the mapped 5G context from K_ASME and the COUNT of the enclosed TAU
or Attach (idle mode mobility, clause 8.6.2); the AMF puts the ngKSI and the stored EPS
algorithms in the NAS SMC. -/
@[req "REQ-33501-8.2-015" "REQ-33501-8.2-016" "REQ-33501-8.2-018" "REQ-33501-8.2-020"]
def amfMappedSmc (kasme : Octets) (eksi : Nat) (enclosedCount : Nat) (epsAlgs nas : Nat × Nat) :
    MappedSmc :=
  ⟨mapTo5gs kasme eksi (.idle enclosedCount) nas, epsAlgs⟩

/-- The UE derives the mapped context the NAS SMC names (the eKSI is the value field of the
ngKSI) from the EPS context it holds, with the COUNT of the request it sent. -/
def ueMappedFromSmc (kasme : Octets) (smc : MappedSmc) (reg : EpsRegistration) : MappedContext :=
  mapTo5gs kasme smc.context.ksi.value (.idle reg.epsCount) smc.context.algs

/-- UE and AMF derive the same mapped K'_AMF, ngKSI and COUNTs. -/
theorem idle_mapping_agree (kasme : Octets) (eksi : Nat) (reg : EpsRegistration)
    (epsAlgs nas : Nat × Nat) :
    ueMappedFromSmc kasme (amfMappedSmc kasme eksi reg.epsCount epsAlgs nas) reg =
      (amfMappedSmc kasme eksi reg.epsCount epsAlgs nas).context := rfl

/-- A NAS SMC is needed whenever the context changes; an unchanged native context
may be kept and protects the Registration Accept. -/
@[req "REQ-33501-8.2-017" "REQ-33501-8.2-019" "REQ-33501-8.2-022" "REQ-33501-8.2-023"]
def smcNeeded (mappedCreated nativeChanged : Bool) : Bool := mappedCreated || nativeChanged

/-- The UE activates the mapped context to verify the SMC, and derives K_gNB from
the new K_AMF on a later AS SMC. -/
@[req "REQ-33501-8.2-021" "REQ-33501-8.2-024"]
def ueKgnbFrom (kamf : Octets) (count : UInt32) : Octets := kgnb kamf count .threeGpp

/-! ## Handover from 5GS to EPS (clause 8.3) -/

/-- The EPS context the source AMF sends to the MME. -/
structure ForwardedEps where
  kasme : Octets
  eksi : TypedKsi
  counts : Counts
  epsAlgs : Nat × Nat
  initialUplinkCount : Nat
  /-- the initial K_eNB, from K'_ASME and the uplink COUNT 2^32 - 1 -/
  keNb : Octets
  /-- the NH after two derivations, with NCC 2 -/
  nh : Octets
  ncc : Nat
  nrCapabilities : Option Octets := none
  deriving DecidableEq, Repr

/-- The NH of the mapped EPS context: derived twice, the first time from the initial
K_eNB (TS 33.401 Annex A.4), so that it is paired with NCC 2. -/
def epsNhTwice (kasme keNb : Octets) : Octets :=
  Crypto.KdfEps.nextHopEps kasme (Crypto.KdfEps.nextHopEps kasme keNb)

/-- K'_ASME uses the current downlink COUNT; K_eNB uses the uplink value
2^32 - 1; the NH is derived twice; no 5G key leaves the 5G system. -/
@[req "REQ-33501-8.3.2-002" "REQ-33501-8.3.2-003" "REQ-33501-8.3.2-004" "REQ-33501-8.3.2-006"]
def amfForwardEps (kamf : Octets) (ksi : Nat) (c : Counts) (stored : Nat × Nat) : ForwardedEps :=
  let m := mapToEps .handover kamf ksi c stored
  let keNb := Crypto.KdfEps.keNB m.key 0xFFFFFFFF
  { kasme := m.key, eksi := m.ksi, counts := m.counts, epsAlgs := m.algs,
    initialUplinkCount := 2 ^ 32 - 1, keNb, nh := epsNhTwice m.key keNb, ncc := 2 }

/-- The source AMF may add the UE's NR security capabilities. -/
@[req "REQ-33501-8.3.2-007"]
def withNrCapabilities (f : ForwardedEps) (caps : Option Octets) : ForwardedEps :=
  { f with nrCapabilities := caps }

@[req "REQ-33501-8.3.2-001" "REQ-33501-8.3.2-005" "REQ-33501-8.3.2-008"]
theorem forwarded_key (kamf : Octets) (k : Nat) (c : Counts) (a : Nat × Nat) :
    (amfForwardEps kamf k c a).kasme = kasmeHo kamf (natBE 4 c.downlink) ∧
      (amfForwardEps kamf k c a).initialUplinkCount = 2 ^ 32 - 1 ∧
      (amfForwardEps kamf k c a).ncc = 2 := ⟨rfl, rfl, rfl⟩

/-- The handover command carries the 8 low bits of the downlink COUNT used. -/
@[req "REQ-33501-8.3.2-009" "REQ-33501-8.3.2-010" "REQ-33501-8.3.2-011"]
def handoverCount (downlink : Nat) : Nat := downlink % 256

/-- The first value not below the stored COUNT whose 8 low bits are `lsb`. -/
def firstWithLsb (stored lsb : Nat) : Nat :=
  if stored ≤ stored - stored % 256 + lsb then stored - stored % 256 + lsb
  else stored - stored % 256 + lsb + 256

/-- The UE estimates the COUNT from the 8 bits: the first value not below its
stored one with those low bits. It accepts only a strictly greater one. -/
@[req "REQ-33501-8.3.2-012" "REQ-33501-8.3.2-013"]
def ueEstimateCount (stored lsb : Nat) : Option Nat :=
  if stored < firstWithLsb stored lsb then some (firstWithLsb stored lsb) else none

theorem estimate_fresh (s l e : Nat) (h : ueEstimateCount s l = some e) : s < e := by
  unfold ueEstimateCount at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · simp at h

/-- The first value with the 8 bits of `d` is `d` itself when `d` is ahead of the stored
value by 1 to 255. -/
theorem firstWithLsb_window (s d : Nat) (h1 : s < d) (h2 : d < s + 256) :
    firstWithLsb s (handoverCount d) = d := by
  unfold firstWithLsb handoverCount
  split <;> omega

/-- The estimate is the downlink COUNT the AMF used whenever that COUNT is ahead of the
UE's stored one by 1 to 255: the 8 bits are enough inside that window. -/
theorem estimate_correct (s d : Nat) (h1 : s < d) (h2 : d < s + 256) :
    ueEstimateCount s (handoverCount d) = some d := by
  unfold ueEstimateCount
  rw [firstWithLsb_window s d h1 h2]
  simp [h1]

/-- A downlink COUNT 256 or more ahead of the stored one is not estimated correctly: the
UE then derives a key the AMF did not use, so the AMF must not let the gap grow that far. -/
theorem estimate_wrong_outside_window (s : Nat) :
    ueEstimateCount s (handoverCount (s + 256)) ≠ some (s + 256) := by
  have e : firstWithLsb s (handoverCount (s + 256)) = s := by
    unfold firstWithLsb handoverCount
    split <;> omega
  unfold ueEstimateCount
  rw [e]
  simp

/-- The UE derives the same mapped context from the estimate, keeps the received
COUNT, and derives the initial K_eNB and the NH (NCC 2) like the MME. -/
@[req "REQ-33501-8.3.2-014" "REQ-33501-8.3.2-015" "REQ-33501-8.3.2-016" "REQ-33501-8.3.2-017"]
def ueHandoverToEps (kamf : Octets) (ksi : Nat) (c : Counts) (stored lsb : Nat)
    (algs : Nat × Nat) : Option (ForwardedEps × Counts) :=
  (ueEstimateCount stored lsb).map fun e =>
    (amfForwardEps kamf ksi ⟨c.uplink, e⟩ algs, ⟨c.uplink, e⟩)

/-- When the estimate equals the value the AMF used, both sides hold the same K'_ASME,
K_eNB and NH. -/
@[req "REQ-33501-8.3.2-018" "REQ-33501-8.3.2-019" "REQ-33501-8.3.2-020" "REQ-33501-8.3.2-021"]
theorem handover_keys_agree (kamf : Octets) (k : Nat) (c : Counts) (s l : Nat) (a : Nat × Nat)
    (x : ForwardedEps × Counts) (h : ueHandoverToEps kamf k c s l a = some x)
    (e : ueEstimateCount s l = some c.downlink) :
    x.1.kasme = (amfForwardEps kamf k c a).kasme ∧ x.1.keNb = (amfForwardEps kamf k c a).keNb ∧
      x.1.nh = (amfForwardEps kamf k c a).nh := by
  simp [ueHandoverToEps, e] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- Whenever the AMF's COUNT is inside the window, the UE accepts the handover and ends with
the AMF's keys, with no further assumption on the estimate. -/
theorem handover_keys_agree_in_window (kamf : Octets) (k : Nat) (c : Counts) (s : Nat)
    (a : Nat × Nat) (h1 : s < c.downlink) (h2 : c.downlink < s + 256) :
    ∃ x, ueHandoverToEps kamf k c s (handoverCount c.downlink) a = some x ∧
      x.1 = amfForwardEps kamf k c a := by
  refine ⟨(amfForwardEps kamf k c a, c), ?_, rfl⟩
  simp [ueHandoverToEps, estimate_correct s c.downlink h1 h2]

/-- The key the target eNB computes from {NH, NCC = 2} and its cell is the one the UE
derives (TS 33.401 Annex A.5). -/
def epsTargetKey (nh : Octets) (pci earfcn : Nat) : Octets := Crypto.KdfEps.keNBStar nh pci earfcn

theorem eps_target_key_agree (kamf : Octets) (k : Nat) (c : Counts) (a : Nat × Nat)
    (x : ForwardedEps) (hx : x = (amfForwardEps kamf k c a)) (pci earfcn : Nat) :
    epsTargetKey x.nh pci earfcn = epsTargetKey (amfForwardEps kamf k c a).nh pci earfcn := by
  rw [hx]

/-- After the handover the UE drops the mapped 5G context and takes the native one back. -/
@[req "REQ-33501-8.3.2-022" "REQ-33501-8.3.2-023"]
def afterHandoverComplete {α : Type} (u : UeContexts α) : UeContexts α := u.backIn5gs

/-! ## Handover from EPS to 5GS (clause 8.4) -/

/-- Default 5G algorithms assumed when the MME sends no 5G capabilities. -/
def selectByPriority (configured supported : List Nat) : Option Nat :=
  configured.find? (supported.contains ·)

@[req "REQ-33501-8.4.2-004" "REQ-33501-8.4.2-005"]
def amfSelectNas (configured : List Nat) (received : Option (List Nat)) (default : List Nat) :
    Option Nat :=
  selectByPriority configured (received.getD default)

/-- The {NH, NCC} pair of the EPS context the MME sends. -/
structure EpsNhPair where
  nh : Octets
  ncc : Nat
  deriving DecidableEq, Repr

/-- The NAS container of the handover command: the NCC is the one paired with the NH
used for K'_AMF, not the NCC 0 that goes to the target gNB. -/
structure NasContainer where
  algs : Nat × Nat
  ksi : TypedKsi
  ncc : Nat
  mac : Octets
  deriving DecidableEq, Repr

structure TargetAmfState where
  kamf : Octets
  kgnbTemp : Octets
  downlink : Nat
  ncc : Nat
  nh : Octets
  epsAlgs : Nat × Nat
  deriving DecidableEq, Repr

/-- The NAS MAC over the container, with COUNT 2^32 - 1 (clause 6.9.2.3.3). -/
def containerMac (mac : Octets → Nat → NasContainer → Octets) (kamf : Octets)
    (bare : NasContainer) : Octets := mac kamf (2 ^ 32 - 1) { bare with mac := [] }

/-- The target AMF maps the context from K_ASME and the NH, derives the temporary K_gNB with
uplink COUNT 2^32 - 1, builds the container (NCC of the MME's pair, MAC with COUNT 2^32 - 1),
then moves to NCC 1 with a fresh NH and increments the downlink COUNT. -/
@[req "REQ-33501-8.4.2-002" "REQ-33501-8.4.2-003" "REQ-33501-8.4.2-006" "REQ-33501-8.4.2-007"]
def targetAmfFromEps (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (mac : Octets → Nat → NasContainer → Octets) :
    NasContainer × TargetAmfState :=
  let k := (mapTo5gs kasme eksi (.handover mme.nh) nas).key
  let temp := kgnb k 0xFFFFFFFF .threeGpp
  let bare : NasContainer := ⟨nas, ⟨eksi, true⟩, mme.ncc, []⟩
  ({ bare with mac := containerMac mac k bare },
    { kamf := k, kgnbTemp := temp, downlink := 1, ncc := 1, nh := nextHop k temp, epsAlgs })

/-- The pair the target AMF hands to the target gNB: the temporary K_gNB as NH, with NCC 0. -/
def gnbPairFromEps (st : TargetAmfState) : Octets × Nat := (st.kgnbTemp, 0)

@[req "REQ-33501-8.4.2-008" "REQ-33501-8.4.2-009" "REQ-33501-8.4.2-010" "REQ-33501-8.4.2-011"]
theorem target_amf_ncc (k : Octets) (i : Nat) (mme : EpsNhPair) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    (targetAmfFromEps k i mme e n m).1.ncc = mme.ncc ∧
      (targetAmfFromEps k i mme e n m).2.ncc = 1 ∧
      (gnbPairFromEps (targetAmfFromEps k i mme e n m).2).2 = 0 := ⟨rfl, rfl, rfl⟩

@[req "REQ-33501-8.4.2-012" "REQ-33501-8.4.2-013" "REQ-33501-8.4.2-014"]
theorem target_amf_nh (k : Octets) (i : Nat) (mme : EpsNhPair) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    (targetAmfFromEps k i mme e n m).2.nh =
        nextHop (targetAmfFromEps k i mme e n m).2.kamf
          (targetAmfFromEps k i mme e n m).2.kgnbTemp ∧
      (targetAmfFromEps k i mme e n m).2.downlink = 1 := ⟨rfl, rfl⟩

/-- The target gNB derives K_gNB from {NCC, NH} for its cell, keeps the NCC, and
sets keySetChangeIndicator exactly when it received the NSCI. -/
@[req "REQ-33501-8.4.2-015" "REQ-33501-8.4.2-016" "REQ-33501-8.4.2-017" "REQ-33501-8.4.2-018"]
def targetGnbFromEps (nh pci arfcn : Octets) (ncc : Nat) (nsci : Bool) : Octets × Nat × Bool :=
  (kngranStarNr nh pci arfcn, ncc, nsci)

/-- What the UE holds after the handover: the mapped K'_AMF, its K_gNB for the target
cell with NCC 0, the EPS algorithms of the MME. -/
structure UeFromEps where
  kamf : Octets
  kgnb : Octets
  ncc : Nat
  epsAlgs : Nat × Nat
  deriving DecidableEq, Repr

/-- The UE derives the mapped K'_AMF from K_ASME and the NH named by the container's NCC,
the temporary K_gNB with COUNT 2^32 - 1, and from it K_gNB for the target cell: the same
steps as the AMF and the target gNB. -/
@[req "REQ-33501-8.4.2-019" "REQ-33501-8.4.2-020" "REQ-33501-8.4.2-025" "REQ-33501-8.4.2-001"]
def ueKeysFromEps (kasme : Octets) (nh pci arfcn : Octets) (mmeAlgs : Nat × Nat) : UeFromEps :=
  let k := kamfFromKasmeHo kasme nh
  let temp := kgnb k 0xFFFFFFFF .threeGpp
  { kamf := k, kgnb := kngranStarNr temp pci arfcn, ncc := 0, epsAlgs := mmeAlgs }

/-- Network and UE hold the same K_gNB after the handover from EPS: the target gNB
computes it from the pair {temporary K_gNB, NCC 0} it received, the UE from the mapped
K'_AMF. -/
theorem eps_to_5gs_kgnb_agree (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (m : Octets → Nat → NasContainer → Octets) (pci arfcn : Octets) :
    let st := (targetAmfFromEps kasme eksi mme epsAlgs nas m).2
    (targetGnbFromEps (gnbPairFromEps st).1 pci arfcn (gnbPairFromEps st).2 false).1 =
        (ueKeysFromEps kasme mme.nh pci arfcn epsAlgs).kgnb ∧
      (targetGnbFromEps (gnbPairFromEps st).1 pci arfcn (gnbPairFromEps st).2 false).2.1 =
        (ueKeysFromEps kasme mme.nh pci arfcn epsAlgs).ncc := ⟨rfl, rfl⟩

/-- The stored {NCC 1, NH} pair is what the UE computes for the next vertical derivation. -/
theorem eps_to_5gs_nh_agree (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (m : Octets → Nat → NasContainer → Octets) (pci arfcn : Octets) :
    (targetAmfFromEps kasme eksi mme epsAlgs nas m).2.nh =
      nextHop (ueKeysFromEps kasme mme.nh pci arfcn epsAlgs).kamf
        (kgnb (ueKeysFromEps kasme mme.nh pci arfcn epsAlgs).kamf 0xFFFFFFFF .threeGpp) := rfl

/-- The UE accepts the container only when its MAC verifies under the K'_AMF it derived. -/
def ueVerifiesContainer (mac : Octets → Nat → NasContainer → Octets) (kamf : Octets)
    (c : NasContainer) : Bool := c.mac == containerMac mac kamf c

/-- The container the target AMF builds verifies at the UE that holds the same K'_AMF. -/
theorem container_verifies (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (m : Octets → Nat → NasContainer → Octets) :
    ueVerifiesContainer m (kamfFromKasmeHo kasme mme.nh)
      (targetAmfFromEps kasme eksi mme epsAlgs nas m).1 = true := by
  simp [ueVerifiesContainer, containerMac, targetAmfFromEps, mapTo5gs, kamfFromEps]

/-- The UE verifies the NAS MAC; on failure it aborts and keeps the old
contexts. On success the mapped context becomes current and a native current context
becomes the non-current one. -/
@[req "REQ-33501-8.4.2-021" "REQ-33501-8.4.2-022" "REQ-33501-8.4.2-023" "REQ-33501-8.4.2-024"]
def ueHandoverFromEps {α : Type} (u : UeContexts α) (macOk : Bool) (mapped : α) : UeContexts α :=
  if macOk then
    { current := some ⟨mapped, true⟩,
      nonCurrent := match u.current with
        | some c => if c.mapped then u.nonCurrent else some c.data
        | none => u.nonCurrent }
  else u

theorem failed_mac_keeps {α : Type} (u : UeContexts α) (m : α) :
    ueHandoverFromEps u false m = u := rfl

/-- The native context of an earlier visit is not lost when the mapped one takes over. -/
theorem native_kept_after_handover {α : Type} (u : UeContexts α) (n m : α)
    (h : u.current = some ⟨n, false⟩) : (ueHandoverFromEps u true m).nonCurrent = some n := by
  simp [ueHandoverFromEps, h]

/-- The following registration: additional native 5G-GUTI when there is one,
protected with the mapped context. -/
structure PostHandoverRegistration where
  additionalGuti : Option Nat
  protectedByMapped : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-8.4.2-026" "REQ-33501-8.4.2-027"]
def uePostHandoverRegistration (nativeGuti : Option Nat) : PostHandoverRegistration :=
  ⟨nativeGuti, true⟩

/-- A validated request lets the old AMF skip its check and hand over the native
context; activating it deletes the new mapped one. Without a native context a
primary authentication should run. -/
inductive PostHandover (α : Type) where
  | activateNative (ctx : α)
  | keepMapped
  | authenticate
  deriving DecidableEq, Repr

@[req "REQ-33501-8.4.2-028" "REQ-33501-8.4.2-029" "REQ-33501-8.4.2-030" "REQ-33501-8.4.2-031"]
def amfPostHandover {α : Type} (validated : Bool) (native : Option α) (activate policyAuth : Bool) :
    PostHandover α :=
  match validated, native with
  | true, some c => if activate then .activateNative c else .keepMapped
  | true, none => if policyAuth then .authenticate else .keepMapped
  | false, _ => .keepMapped

@[req "REQ-33501-8.4.2-032" "REQ-33501-8.4.2-033"]
theorem no_native_authenticates {α : Type} (a : Bool) :
    amfPostHandover (α := α) true none a true = .authenticate := rfl

/-! ## Idle mode move to EPS (clause 8.5) -/

/-- The TAU request: the 5G uplink COUNT that protects it, its content and the MAC. -/
structure TauRequest where
  count : Nat
  body : Octets
  mac : Octets
  deriving DecidableEq, Repr

/-- The TAU request is protected as a 5G NAS message with the 5G uplink COUNT. -/
@[req "REQ-33501-8.5.2-001" "REQ-33501-8.5.2-002" "REQ-33501-8.5.2-015"]
def ueTauRequest (mac : Nat → Octets → Octets) (uplink5g : Nat) (tau : Octets) : TauRequest :=
  ⟨uplink5g, tau, mac uplink5g tau⟩

/-- The AMF verifies it with the COUNT it estimates for the message, and returns a mapped
EPS context derived with that COUNT only; no 5G parameter leaves the 5G system. -/
@[req "REQ-33501-8.5.2-003" "REQ-33501-8.5.2-004" "REQ-33501-8.5.2-005" "REQ-33501-8.5.2-006"]
def amfOnContextRequest (mac : Nat → Octets → Octets) (kamf : Octets) (ksi : Nat)
    (estimated downlink : Nat) (indicated : Nat × Nat) (r : TauRequest) : Option MappedContext :=
  if mac estimated r.body == r.mac then
    some (mapToEps .idle kamf ksi ⟨estimated, downlink⟩ indicated)
  else none

/-- The UE derives and at once activates the same mapped context from the COUNT of the TAU. -/
@[req "REQ-33501-8.5.2-007" "REQ-33501-8.5.2-008" "REQ-33501-8.5.2-009" "REQ-33501-8.5.2-010"]
def ueMappedEps (kamf : Octets) (ksi : Nat) (c : Counts) (fromSmc : Nat × Nat) : MappedContext :=
  mapToEps .idle kamf ksi c fromSmc

/-- When the AMF accepts a TAU request that the UE built, they hold the same mapped K'_ASME
and eKSI, provided the MAC binds the COUNT (no two COUNTs give the same MAC on a message). -/
theorem tau_contexts_agree (mac : Nat → Octets → Octets)
    (hbind : ∀ a b m, mac a m = mac b m → a = b)
    (k : Octets) (i : Nat) (u e dl dl' : Nat) (a : Nat × Nat) (tau : Octets)
    (x : MappedContext)
    (h : amfOnContextRequest mac k i e dl a (ueTauRequest mac u tau) = some x) :
    x.key = (ueMappedEps k i ⟨u, dl'⟩ a).key ∧ x.ksi = (ueMappedEps k i ⟨u, dl'⟩ a).ksi := by
  simp only [amfOnContextRequest, ueTauRequest, beq_iff_eq] at h
  split at h
  · rename_i hm
    have := hbind _ _ _ hm
    subst this
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  · simp at h

/-- A request whose MAC does not verify yields no context. -/
theorem tau_bad_mac_rejected (mac : Nat → Octets → Octets) (k : Octets) (i e dl : Nat)
    (a : Nat × Nat) (r : TauRequest) (h : (mac e r.body == r.mac) = false) :
    amfOnContextRequest mac k i e dl a r = none := by
  simp [amfOnContextRequest, h]

/-- The MME changes algorithms by NAS SMC only when needed; afterwards the UE
drops the mapped 5G context and makes a full native one current. -/
@[req "REQ-33501-8.5.2-011" "REQ-33501-8.5.2-012" "REQ-33501-8.5.2-013" "REQ-33501-8.5.2-014"]
def mmeSmcNeeded (current selected : Nat × Nat) : Bool := current != selected

end FiveGLean.TS33501
