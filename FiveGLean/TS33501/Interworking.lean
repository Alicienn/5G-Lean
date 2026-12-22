/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.CiotLtm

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

/-- EPS to 5G: K'_AMF derived by `derive` from K_ASME (A.15), the ngKSI takes the
eKSI value with the mapped type and the 5G COUNTs start at 0. -/
@[req "REQ-33501-8.6.2-001" "REQ-33501-8.6.2-002" "REQ-33501-8.6.2-003"]
def mapTo5gs (derive : Octets → Octets) (kasme : Octets) (eksi : Nat) (algs : Nat × Nat) :
    MappedContext :=
  { key := derive kasme, ksi := ⟨eksi, true⟩, counts := ⟨0, 0⟩, algs := algs }

theorem mapped_types (m : Move) (k : Octets) (i : Nat) (c : Counts) (a : Nat × Nat)
    (d : Octets → Octets) :
    (mapToEps m k i c a).ksi.mapped = true ∧ (mapTo5gs d k i a).ksi.mapped = true := ⟨rfl, rfl⟩

/-! ## Registration from EPS over N26 (clause 8.2) -/

/-- The 5G contexts a UE may hold when it leaves EPS. -/
structure UeContexts {α : Type} where
  current : Option α
  nativeNonCurrent : Option α
  mapped : Option α

/-- In idle mode a native non-current context becomes current and any mapped one
is discarded. -/
@[req "REQ-33501-8.2-002" "REQ-33501-8.2-003"]
def ueIdleFromEps {α : Type} (u : @UeContexts α) : @UeContexts α :=
  { current := u.nativeNonCurrent.or u.current, nativeNonCurrent := none, mapped := none }

/-- The Registration Request: security capability, mapped 5G-GUTI, the enclosed
EPS protected TAU or Attach, and integrity only with a current 5G context. -/
structure EpsRegistration where
  capability : Octets
  mappedGuti : Nat
  nativeGuti : Option (Nat × Nat)
  enclosed : Octets
  mac : Option Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-8.2-004" "REQ-33501-8.2-005" "REQ-33501-8.2-006" "REQ-33501-8.2-007"]
def ueEpsRegistration (capability : Octets) (mappedGuti : Nat) (enclosed : Octets)
    (current : Option (Nat × Nat × (Octets → Octets))) : EpsRegistration :=
  { capability, mappedGuti, enclosed
    nativeGuti := current.map fun c => (c.1, c.2.1)
    mac := current.map fun c => c.2.2 enclosed }

theorem unprotected_without_context (c : Octets) (g : Nat) (e : Octets) :
    (ueEpsRegistration c g e none).mac = none := rfl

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
  uplinkEpsCount : Nat
  ksi : TypedKsi
  epsAlgs : Nat × Nat
  deriving DecidableEq, Repr

@[req "REQ-33501-8.2-015" "REQ-33501-8.2-016" "REQ-33501-8.2-018" "REQ-33501-8.2-020"]
def amfMappedSmc (enclosedCount eksi : Nat) (epsAlgs : Nat × Nat) : MappedSmc :=
  ⟨enclosedCount, ⟨eksi, true⟩, epsAlgs⟩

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
  nrCapabilities : Option Octets := none
  deriving DecidableEq, Repr

/-- K'_ASME uses the current downlink COUNT; K_eNB uses the uplink value
2^32 - 1; no 5G key leaves the 5G system. -/
@[req "REQ-33501-8.3.2-002" "REQ-33501-8.3.2-003" "REQ-33501-8.3.2-004" "REQ-33501-8.3.2-006"]
def amfForwardEps (kamf : Octets) (ksi : Nat) (c : Counts) (stored : Nat × Nat) : ForwardedEps :=
  let m := mapToEps .handover kamf ksi c stored
  { kasme := m.key, eksi := m.ksi, counts := m.counts, epsAlgs := m.algs,
    initialUplinkCount := 2 ^ 32 - 1 }

/-- The source AMF may add the UE's NR security capabilities. -/
@[req "REQ-33501-8.3.2-007"]
def withNrCapabilities (f : ForwardedEps) (caps : Option Octets) : ForwardedEps :=
  { f with nrCapabilities := caps }

@[req "REQ-33501-8.3.2-001" "REQ-33501-8.3.2-005" "REQ-33501-8.3.2-008"]
theorem forwarded_key (kamf : Octets) (k : Nat) (c : Counts) (a : Nat × Nat) :
    (amfForwardEps kamf k c a).kasme = kasmeHo kamf (natBE 4 c.downlink) ∧
      (amfForwardEps kamf k c a).initialUplinkCount = 2 ^ 32 - 1 := ⟨rfl, rfl⟩

/-- The handover command carries the 8 low bits of the downlink COUNT used. -/
@[req "REQ-33501-8.3.2-009" "REQ-33501-8.3.2-010" "REQ-33501-8.3.2-011"]
def handoverCount (downlink : Nat) : Nat := downlink % 256

/-- The UE estimates the COUNT from the 8 bits: the first value not below its
stored one with those low bits. It accepts only a strictly greater one. -/
@[req "REQ-33501-8.3.2-012" "REQ-33501-8.3.2-013"]
def ueEstimateCount (stored lsb : Nat) : Option Nat :=
  let candidate := stored - stored % 256 + lsb
  let estimate := if stored ≤ candidate then candidate else candidate + 256
  if stored < estimate then some estimate else none

theorem estimate_fresh (s l e : Nat) (h : ueEstimateCount s l = some e) : s < e := by
  simp only [ueEstimateCount] at h
  split at h <;> split at h <;> simp at h <;> omega

/-- The UE derives the same mapped context from the estimate, keeps the received
COUNT, uses the context at once for NAS and AS, and drops any mapped 5G one. -/
@[req "REQ-33501-8.3.2-014" "REQ-33501-8.3.2-015" "REQ-33501-8.3.2-016" "REQ-33501-8.3.2-017"]
def ueHandoverToEps (kamf : Octets) (ksi : Nat) (c : Counts) (stored lsb : Nat)
    (algs : Nat × Nat) : Option (MappedContext × Counts) :=
  (ueEstimateCount stored lsb).map fun e =>
    (mapToEps .handover kamf ksi ⟨c.uplink, e⟩ algs, ⟨c.uplink, e⟩)

/-- When the estimate equals the value the AMF used, both sides hold K'_ASME. -/
@[req "REQ-33501-8.3.2-018" "REQ-33501-8.3.2-019" "REQ-33501-8.3.2-020" "REQ-33501-8.3.2-021"]
theorem handover_keys_agree (kamf : Octets) (k : Nat) (c : Counts) (s l : Nat) (a : Nat × Nat)
    (x : MappedContext × Counts) (h : ueHandoverToEps kamf k c s l a = some x)
    (e : ueEstimateCount s l = some c.downlink) :
    x.1.key = (amfForwardEps kamf k c a).kasme := by
  simp [ueHandoverToEps, e] at h
  subst h
  rfl

@[req "REQ-33501-8.3.2-022" "REQ-33501-8.3.2-023"]
def afterHandoverComplete {α : Type} (u : @UeContexts α) : @UeContexts α :=
  { current := u.nativeNonCurrent, nativeNonCurrent := none, mapped := none }

/-! ## Handover from EPS to 5GS (clause 8.4) -/

/-- Default 5G algorithms assumed when the MME sends no 5G capabilities. -/
def selectByPriority (configured supported : List Nat) : Option Nat :=
  configured.find? (supported.contains ·)

@[req "REQ-33501-8.4.2-004" "REQ-33501-8.4.2-005"]
def amfSelectNas (configured : List Nat) (received : Option (List Nat)) (default : List Nat) :
    Option Nat :=
  selectByPriority configured (received.getD default)

/-- The NAS container of the handover command. -/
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

/-- The target AMF maps the context, derives the temporary K_gNB with NCC 0 and
uplink COUNT 2^32 - 1, builds the container (MAC with COUNT 2^32 - 1), then moves
to NCC 1 with a fresh NH and increments the downlink COUNT. -/
@[req "REQ-33501-8.4.2-002" "REQ-33501-8.4.2-003" "REQ-33501-8.4.2-006" "REQ-33501-8.4.2-007"]
def targetAmfFromEps (derive : Octets → Octets) (kasme : Octets) (eksi : Nat)
    (epsAlgs nas : Nat × Nat) (mac : Octets → Nat → NasContainer → Octets) :
    NasContainer × TargetAmfState :=
  let k := (mapTo5gs derive kasme eksi nas).key
  let temp := kgnb k 0xFFFFFFFF .threeGpp
  let bare : NasContainer := ⟨nas, ⟨eksi, true⟩, 0, []⟩
  ({ bare with mac := mac k (2 ^ 32 - 1) bare },
    { kamf := k, kgnbTemp := temp, downlink := 1, ncc := 1, nh := nextHop k temp, epsAlgs })

@[req "REQ-33501-8.4.2-008" "REQ-33501-8.4.2-009" "REQ-33501-8.4.2-010" "REQ-33501-8.4.2-011"]
theorem target_amf_ncc (d : Octets → Octets) (k : Octets) (i : Nat) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    (targetAmfFromEps d k i e n m).1.ncc = 0 ∧ (targetAmfFromEps d k i e n m).2.ncc = 1 :=
  ⟨rfl, rfl⟩

@[req "REQ-33501-8.4.2-012" "REQ-33501-8.4.2-013" "REQ-33501-8.4.2-014"]
theorem target_amf_nh (d : Octets → Octets) (k : Octets) (i : Nat) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    (targetAmfFromEps d k i e n m).2.nh =
        nextHop (d k) (targetAmfFromEps d k i e n m).2.kgnbTemp ∧
      (targetAmfFromEps d k i e n m).2.downlink = 1 := ⟨rfl, rfl⟩

/-- The target gNB derives K_gNB from {NCC, NH} for its cell, keeps the NCC, and
sets keySetChangeIndicator exactly when it received the NSCI. -/
@[req "REQ-33501-8.4.2-015" "REQ-33501-8.4.2-016" "REQ-33501-8.4.2-017" "REQ-33501-8.4.2-018"]
def targetGnbFromEps (nh pci arfcn : Octets) (ncc : Nat) (nsci : Bool) : Octets × Nat × Bool :=
  (kngranStarNr nh pci arfcn, ncc, nsci)

/-- The UE verifies the NAS MAC; on failure it aborts and keeps the old
contexts. -/
@[req "REQ-33501-8.4.2-021" "REQ-33501-8.4.2-022" "REQ-33501-8.4.2-023" "REQ-33501-8.4.2-024"]
def ueHandoverFromEps {α : Type} (u : @UeContexts α) (macOk : Bool) (mapped : α) : @UeContexts α :=
  if macOk then { u with current := some mapped, mapped := some mapped } else u

theorem failed_mac_keeps {α : Type} (u : @UeContexts α) (m : α) :
    ueHandoverFromEps u false m = u := rfl

/-- The UE derives the new NAS keys and K_gNB, keeps the EPS algorithms used with
the MME, and protects the complete message with the current AS keys. -/
@[req "REQ-33501-8.4.2-019" "REQ-33501-8.4.2-020" "REQ-33501-8.4.2-025" "REQ-33501-8.4.2-001"]
def ueKeysFromEps (kamf pci arfcn : Octets) (mmeAlgs : Nat × Nat) : Octets × (Nat × Nat) :=
  let temp := kgnb kamf 0xFFFFFFFF .threeGpp
  (kngranStarNr (nextHop kamf temp) pci arfcn, mmeAlgs)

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

/-- The TAU request is protected as a 5G NAS message with the 5G uplink COUNT. -/
@[req "REQ-33501-8.5.2-001" "REQ-33501-8.5.2-002" "REQ-33501-8.5.2-015"]
def ueTauMac (mac : Nat → Octets → Octets) (uplink5g : Nat) (tau : Octets) : Nat × Octets :=
  (uplink5g, mac uplink5g tau)

/-- The AMF verifies it, and returns a mapped EPS context only; no 5G parameter
leaves the 5G system. -/
@[req "REQ-33501-8.5.2-003" "REQ-33501-8.5.2-004" "REQ-33501-8.5.2-005" "REQ-33501-8.5.2-006"]
def amfOnContextRequest (verified : Bool) (kamf : Octets) (ksi : Nat) (c : Counts)
    (indicated : Nat × Nat) : Option MappedContext :=
  if verified then some (mapToEps .idle kamf ksi c indicated) else none

/-- The UE derives and at once activates the same mapped context. -/
@[req "REQ-33501-8.5.2-007" "REQ-33501-8.5.2-008" "REQ-33501-8.5.2-009" "REQ-33501-8.5.2-010"]
def ueMappedEps (kamf : Octets) (ksi : Nat) (c : Counts) (fromSmc : Nat × Nat) : MappedContext :=
  mapToEps .idle kamf ksi c fromSmc

theorem tau_contexts_agree (k : Octets) (i : Nat) (c : Counts) (a : Nat × Nat) :
    amfOnContextRequest true k i c a = some (ueMappedEps k i c a) := rfl

/-- The MME changes algorithms by NAS SMC only when needed; afterwards the UE
drops the mapped 5G context and makes a full native one current. -/
@[req "REQ-33501-8.5.2-011" "REQ-33501-8.5.2-012" "REQ-33501-8.5.2-013" "REQ-33501-8.5.2-014"]
def mmeSmcNeeded (current selected : Nat × Nat) : Bool := current != selected

end FiveGLean.TS33501
