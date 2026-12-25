/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.NextHop

/-!
# TS 33.501 clauses 6.9.2.3.3, 6.9.2.3.4 and 6.9.3: AMF change

The key material the source AMF sends on N2 handover and on mobility
registration update, the NAS Container (NASC) with its MAC at a reserved COUNT,
and the checks of the UE.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS24501.Security

/-- The source AMF's security state for a UE: the currently active K_AMF with its ngKSI and
NAS COUNTs. -/
structure SourceAmf where
  kamf : Octets
  ngKsi : Ksi
  ulCount : UInt32
  dlCount : UInt32
  /-- Uplink NAS COUNT of the last successful NAS SMC. -/
  smcCount : UInt32
  chain : Chain
  /-- A new K_AMF was activated that the AS keys do not use yet. -/
  kamfNotInSync : Bool
  deriving DecidableEq, Repr

/-- Content of Namf_Communication_CreateUEContext that concerns security. It holds one
5G security context only, the current one; nothing of an older context. -/
structure CreateUeContext where
  kamf : Octets
  ngKsi : Ksi
  ulCount : UInt32
  pair : Chain
  keyAmfChangeInd : Bool
  keyAmfHDerivationInd : Bool
  dlCount : UInt32
  deriving DecidableEq, Repr

/-- The uplink NAS COUNT `2^32 - 1` used after a horizontal K_AMF derivation. -/
def reservedCount : UInt32 := 0xFFFFFFFF

/-- The N2 handover of the source AMF, `horizontal` being its local choice to derive a new
K_AMF. The ngKSI of a horizontally derived K_AMF is the one of the current K_AMF. It then
increments its downlink NAS COUNT. -/
@[req "REQ-33501-6.9.2.3.3-002" "REQ-33501-6.9.2.3.3-003" "REQ-33501-6.9.2.3.3-004"]
def sourceHandoverRequired (s : SourceAmf) (horizontal : Bool) : CreateUeContext × SourceAmf :=
  if horizontal then
    let k := kamfPrime s.kamf (.handover s.dlCount)
    ({ kamf := k, ngKsi := s.ngKsi, ulCount := s.ulCount,
       pair := initialChain (kgnb k reservedCount .threeGpp), keyAmfChangeInd := true,
       keyAmfHDerivationInd := true, dlCount := s.dlCount },
     { s with dlCount := s.dlCount + 1 })
  else if s.kamfNotInSync then
    ({ kamf := s.kamf, ngKsi := s.ngKsi, ulCount := s.ulCount,
       pair := initialChain (kgnb s.kamf s.smcCount .threeGpp),
       keyAmfChangeInd := true, keyAmfHDerivationInd := false, dlCount := s.dlCount },
     { s with dlCount := s.dlCount + 1 })
  else
    ({ kamf := s.kamf, ngKsi := s.ngKsi, ulCount := s.ulCount, pair := s.chain.next s.kamf,
       keyAmfChangeInd := false, keyAmfHDerivationInd := false, dlCount := s.dlCount },
     { s with dlCount := s.dlCount + 1, chain := s.chain.next s.kamf })

/-- A K_AMF that the AS does not use yet is flagged, and the pair is a new initial K_gNB from
it and the uplink NAS COUNT of the last NAS SMC, with NCC 0. -/
@[req "REQ-33501-6.9.2.3.3-005"]
theorem out_of_sync_flagged (s : SourceAmf) (h : s.kamfNotInSync = true) :
    let r := (sourceHandoverRequired s false).1
    r.keyAmfChangeInd = true ∧ r.pair = initialChain (kgnb s.kamf s.smcCount .threeGpp) := by
  simp [sourceHandoverRequired, h]

/-- Without a horizontal derivation and without AS re-keying, the source AMF increases its
kept NCC by one and computes the fresh NH from its stored NH (Annex A.10). -/
@[req "REQ-33501-6.9.2.3.3-001"]
theorem source_advances_chain (s : SourceAmf) (h : s.kamfNotInSync = false) :
    (sourceHandoverRequired s false).2.chain =
      { key := nextHop s.kamf s.chain.key, ncc := s.chain.ncc + 1 } := by
  simp [sourceHandoverRequired, h, Chain.next]

/-- With a K_AMF that the AS does not use yet, the pair of the request is a new K_gNB from it
and the uplink NAS COUNT of the last NAS SMC, with NCC 0. -/
@[req "REQ-33501-6.9.2.3.3-006"]
theorem out_of_sync_pair (s : SourceAmf) (h : s.kamfNotInSync = true) :
    (sourceHandoverRequired s false).1.pair =
      { key := kgnb s.kamf s.smcCount .threeGpp, ncc := 0 } := by
  simp [sourceHandoverRequired, h, initialChain]

/-- After a horizontal derivation the request holds a new K_gNB derived from the new K_AMF with
the uplink NAS COUNT `2^32 - 1`, with NCC 0, and the ngKSI of the new K_AMF, which is that of the
current one. -/
@[req "REQ-33501-6.9.2.3.3-008" "REQ-33501-6.9.2.3.3-009"]
theorem horizontal_pair (s : SourceAmf) :
    let r := (sourceHandoverRequired s true).1
    r.pair = { key := kgnb (kamfPrime s.kamf (.handover s.dlCount)) 0xFFFFFFFF .threeGpp,
               ncc := 0 } ∧ r.ngKsi = s.ngKsi :=
  ⟨rfl, rfl⟩

/-- The source AMF increments its downlink NAS COUNT after every request. -/
@[req "REQ-33501-6.9.2.3.3-010"]
theorem dl_count_incremented (s : SourceAmf) (h : Bool) :
    (sourceHandoverRequired s h).2.dlCount = s.dlCount + 1 := by
  unfold sourceHandoverRequired
  cases h
  · simp only [Bool.false_eq_true, ite_false]
    split <;> rfl
  · rfl

@[req "REQ-33501-6.9.2.3.3-007"]
theorem horizontal_contents (s : SourceAmf) :
    let r := (sourceHandoverRequired s true).1
    r.keyAmfHDerivationInd = true ∧ r.keyAmfChangeInd = true ∧ r.dlCount = s.dlCount ∧
      r.kamf = kamfPrime s.kamf (.handover s.dlCount) ∧ r.ngKsi = s.ngKsi ∧
      r.pair = initialChain (kgnb r.kamf reservedCount .threeGpp) := by
  simp [sourceHandoverRequired]

/-- With the current K_AMF and keys in use, the source AMF sends the next {NH, NCC} to the
target AMF. -/
@[req "REQ-33501-6.2.2.1-020"]
theorem target_amf_gets_nh_and_ncc (s : SourceAmf) (h : s.kamfNotInSync = false) :
    (sourceHandoverRequired s false).1.pair = s.chain.next s.kamf := by
  simp [sourceHandoverRequired, h]

/-- The NAS Container of the N2 handover. -/
structure Nasc where
  kamfChangeFlag : Bool
  dlCount : UInt32
  ngKsi : Ksi
  algs : ChosenAlgs
  mac : BitVec 32
  deriving DecidableEq, Repr

/-- The MAC inputs of the NASC: K_NASint, COUNT `2^32 - 1`, DIRECTION 1,
BEARER the 3GPP connection identifier. -/
structure NascMacInput where
  key : Octets
  count : BitVec 32
  direction : Bool
  bearer : Fin 32
  message : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.2.3.3-019" "REQ-33501-6.9.2.3.3-020" "REQ-33501-6.9.2.3.3-022" "REQ-33501-6.9.2.3.3-023"]
def nascMacInput (kNasInt content : Octets) : NascMacInput :=
  { key := kNasInt, count := BitVec.allOnes 32, direction := true,
    bearer := nasConnectionId .threeGpp, message := content }

/-- The reserved COUNT is outside the range of normal NAS COUNT values, so it can
never collide with a protected NAS message. -/
@[req "REQ-33501-6.9.2.3.3-024"]
theorem nasc_count_never_reused (k m : Octets) (c : NasCount) :
    (nascMacInput k m).count ≠ c.toCount32 := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [NasCount.toCount32_toNat] at h'
  have := c.toNat_lt
  simp [nascMacInput] at h'
  omega

/-- The NAS MAC of a NAS Container: the 32-bit output of the selected algorithm `nia` on
these inputs. -/
@[req "REQ-33501-6.9.2.3.3-018"]
def nascMac (nia : NascMacInput → BitVec 32) (kNasInt content : Octets) : BitVec 32 :=
  nia (nascMacInput kNasInt content)

/-- The inputs to the NAS 128-bit integrity algorithm for the NAS MAC of a NAS Container:
K_NASint as key, COUNT `2^32 - 1`, DIRECTION 1, the 3GPP connection identifier as BEARER and the
content of the container as message. -/
@[req "REQ-33501-6.9.2.3.3-017" "REQ-33501-6.9.2.3.3-021"]
theorem nasc_mac_inputs (nia : NascMacInput → BitVec 32) (kNasInt content : Octets) :
    nascMac nia kNasInt content =
      nia { key := kNasInt, count := BitVec.allOnes 32, direction := true,
            bearer := nasConnectionId .threeGpp, message := content } :=
  rfl

/-- What the target AMF holds after receiving the context. -/
structure TargetAmf where
  kamf : Octets
  knasInt : Octets
  knasEnc : Octets
  ulCount : Nat
  dlCount : Nat
  deriving DecidableEq, Repr

/-- The target AMF derives the NAS keys from the received K_AMF. With a horizontal derivation
it sets the NAS COUNTs to zero, otherwise it keeps them (also when it changes the algorithms);
it increments its downlink COUNT after creating a NASC. -/
def targetAmfContext (m : CreateUeContext) (algs : ChosenAlgs) (kept : Nat × Nat)
    (needsContainer : Bool) : TargetAmf :=
  let c := if m.keyAmfHDerivationInd then (0, 0) else kept
  { kamf := m.kamf
    knasInt := algKey m.kamf .nasInt (UInt8.ofNat algs.integrity.val) 128
    knasEnc := algKey m.kamf .nasEnc (UInt8.ofNat algs.ciphering.val) 128
    ulCount := c.1, dlCount := c.2 + (if needsContainer then 1 else 0) }

/-- With the horizontal derivation indication the NAS keys come from the received K_AMF and
the NAS COUNTs are set to zero; the NAS Container that the target then creates advances the
downlink COUNT to one. -/
@[req "REQ-33501-6.9.2.3.3-012"]
theorem target_amf_resets_counts (m : CreateUeContext) (algs : ChosenAlgs) (kept : Nat × Nat)
    (h : m.keyAmfHDerivationInd = true) :
    let t := targetAmfContext m algs kept true
    t.knasInt = algKey m.kamf .nasInt (UInt8.ofNat algs.integrity.val) 128 ∧
      t.knasEnc = algKey m.kamf .nasEnc (UInt8.ofNat algs.ciphering.val) 128 ∧
      t.ulCount = 0 ∧ t.dlCount = 0 + 1 := by
  simp [targetAmfContext, h]

/-- Without it, a change of algorithms keeps the NAS COUNTs. -/
@[req "REQ-33501-6.9.2.3.3-015"]
theorem target_amf_keeps_counts (m : CreateUeContext) (algs : ChosenAlgs) (kept : Nat × Nat)
    (h : m.keyAmfHDerivationInd = false) :
    let t := targetAmfContext m algs kept true
    t.ulCount = kept.1 ∧ t.dlCount = kept.2 + 1 := by
  simp [targetAmfContext, h]

/-- After a horizontal derivation the receiving AMF uses K_AMF' as its K_AMF. -/
@[req "REQ-33501-6.2.2.1-015"]
theorem target_amf_uses_kamf_prime (s : SourceAmf) (algs : ChosenAlgs) (kept : Nat × Nat)
    (needsContainer : Bool) :
    (targetAmfContext (sourceHandoverRequired s true).1 algs kept needsContainer).kamf =
      kamfPrime s.kamf (.handover s.dlCount) := rfl

/-- The NASC is built when K_AMF changed horizontally or the algorithms change, with the
change flag, the received downlink COUNT, ngKSI and the selected algorithms, and a MAC with
K_NASint over these parameters as encoded by `encode` (TS 24.501). -/
@[req "REQ-33501-6.9.2.3.3-013" "REQ-33501-6.9.2.3.3-014" "REQ-33501-6.9.2.3.3-016"]
def buildNasc (m : CreateUeContext) (algs : ChosenAlgs) (algsChanged : Bool)
    (nia : NascMacInput → BitVec 32) (encode : Bool → UInt32 → Ksi → ChosenAlgs → Octets) :
    Option Nasc :=
  if m.keyAmfHDerivationInd || algsChanged then
    some { kamfChangeFlag := m.keyAmfHDerivationInd, dlCount := m.dlCount, ngKsi := m.ngKsi, algs,
           mac := nascMac nia (algKey m.kamf .nasInt (UInt8.ofNat algs.integrity.val) 128)
             (encode m.keyAmfHDerivationInd m.dlCount m.ngKsi algs) }
  else none

/-- Once the target AMF has created a NAS Container, its downlink NAS COUNT is one more than the
one it starts from: 0 after a horizontal derivation, else the received one. -/
@[req "REQ-33501-6.9.2.3.3-026"]
theorem target_amf_counts_container (m : CreateUeContext) (algs : ChosenAlgs)
    (kept : Nat × Nat) (algsChanged : Bool) (nia : NascMacInput → BitVec 32)
    (encode : Bool → UInt32 → Ksi → ChosenAlgs → Octets) (nasc : Nasc)
    (h : buildNasc m algs algsChanged nia encode = some nasc) :
    (targetAmfContext m algs kept (buildNasc m algs algsChanged nia encode).isSome).dlCount =
      (if m.keyAmfHDerivationInd then 0 else kept.2) + 1 := by
  rw [h]
  cases hi : m.keyAmfHDerivationInd <;> simp [targetAmfContext, hi]

/-- With a change indication the target AMF hands the received {NH, NCC} with the
NSCI to the gNB, then moves to NCC 1; otherwise it stores and forwards the pair
unchanged. -/
@[req "REQ-33501-6.9.2.3.3-027"]
def targetAmfHandoverRequest (m : CreateUeContext) : PathSwitchKeys × Chain :=
  ({ pair := m.pair, nsci := m.keyAmfChangeInd },
   if m.keyAmfChangeInd then m.pair.next m.kamf else m.pair)

/-- Without keyAmfChangeInd the target AMF stores the received K_AMF and {NH, NCC} pair and
sends that pair to the target node. The result is what it stores and what it sends. -/
@[req "REQ-33501-6.9.2.3.3-030"]
def targetAmfSameKey (m : CreateUeContext) : Option ((Octets × Chain) × Chain) :=
  if m.keyAmfChangeInd then none else some ((m.kamf, m.pair), m.pair)

/-- When the request of the source AMF carries keyAmfChangeInd, the pair that the target AMF
computes and stores has NCC 1, and its NH follows the received one as in Annex A.10. -/
@[req "REQ-33501-6.9.2.3.3-028" "REQ-33501-6.9.2.3.3-029"]
theorem target_amf_stores_ncc_one (s : SourceAmf) (horizontal : Bool)
    (h : (sourceHandoverRequired s horizontal).1.keyAmfChangeInd = true) :
    let m := (sourceHandoverRequired s horizontal).1
    (targetAmfHandoverRequest m).2.ncc = 1 ∧
      (targetAmfHandoverRequest m).2.key = nextHop m.kamf m.pair.key := by
  cases horizontal
  · cases hs : s.kamfNotInSync
    · simp [sourceHandoverRequired, hs] at h
    · simp [sourceHandoverRequired, targetAmfHandoverRequest, hs, Chain.next, initialChain]
  · simp [sourceHandoverRequired, targetAmfHandoverRequest, Chain.next, initialChain]

theorem change_indication_gives_ncc_one (s : SourceAmf) :
    (targetAmfHandoverRequest (sourceHandoverRequired s true).1).2.ncc = 1 := by
  simp [targetAmfHandoverRequest, sourceHandoverRequired, initialChain, Chain.next]

/-- The target gNB derives K_NG-RAN* from the received pair and puts its NCC (and
the NASC) into the Handover Command, with keySetChangeIndicator when it had the
NSCI. -/
structure HandoverCommand where
  ncc : Fin 8
  nasc : Option Nasc
  keySetChangeIndicator : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.2.3.3-031" "REQ-33501-6.9.2.3.3-032" "REQ-33501-6.9.2.3.3-033" "REQ-33501-6.9.2.3.3-034"]
def targetGnbHandover (r : PathSwitchKeys) (nasc : Option Nasc) (t : TargetCell)
    (store : GnbKeyStore) : Chain × HandoverCommand × GnbKeyStore :=
  ({ key := kngStar r.pair.key t, ncc := r.pair.ncc },
   { ncc := r.pair.ncc, nasc, keySetChangeIndicator := r.nsci },
   { store with unused := none, keySetChange := r.nsci })

/-- In the further handovers the gNB takes keySetChangeIndicator of the Handover Command
from what it stored. -/
def furtherHandoverCommand (store : GnbKeyStore) (ncc : Fin 8) (nasc : Option Nasc) :
    HandoverCommand :=
  { ncc, nasc, keySetChangeIndicator := store.keySetChange }

/-- After an NSCI the gNB sets keySetChangeIndicator to true in further handovers. -/
@[req "REQ-33501-6.9.2.3.2-016"]
theorem key_set_change_after_nsci (old : GnbKeyStore) (r : PathSwitchKeys) (ncc : Fin 8)
    (nasc : Option Nasc) (h : r.nsci = true) :
    (furtherHandoverCommand (targetStorePair old r) ncc nasc).keySetChangeIndicator = true := h

/-! ## UE handling of the NASC (clause 6.9.2.3.4) -/

structure UeNas where
  kamf : Octets
  ksi : Ksi
  algs : ChosenAlgs
  ulCount : Nat
  dlCount : Nat
  /-- Downlink COUNT values already accepted with this K_AMF. -/
  seen : List UInt32
  deriving DecidableEq, Repr

/-- The UE checks the freshness of the downlink COUNT, takes the K_AMF identified by the
ngKSI of the NASC, derives K_AMF' when asked, verifies the MAC with the new keys, and only
then installs them; a failure aborts the handover and keeps the old context. `valid` is the
MAC check. -/
@[req "REQ-33501-6.9.2.3.4-003" "REQ-33501-6.9.2.3.4-004" "REQ-33501-6.9.2.3.4-005"
  "REQ-33501-6.9.2.3.4-012"]
def ueOnNasc (valid : Octets → Nasc → Bool) (n : Nasc) (s : UeNas) : Option UeNas :=
  if s.seen.contains n.dlCount || n.ngKsi != s.ksi then none
  else
    let k := if n.kamfChangeFlag then kamfPrime s.kamf (.handover n.dlCount) else s.kamf
    if valid k n then
      if n.kamfChangeFlag then
        some { kamf := k, ksi := n.ngKsi, algs := n.algs, ulCount := 0, dlCount := 0, seen := [] }
      else
        some { s with algs := n.algs, dlCount := n.dlCount.toNat, seen := n.dlCount :: s.seen }
    else none

/-- With the K_AMF change flag, a fresh container for the current ngKSI is verified with the
horizontally derived K_AMF'; on success the new context takes K_AMF', the ngKSI and the
algorithms of the container and zero NAS COUNTs, and otherwise there is no new context. -/
@[req "REQ-33501-6.9.2.3.4-006" "REQ-33501-6.9.2.3.4-007"]
theorem ueOnNasc_new_kamf (v : Octets → Nasc → Bool) (n : Nasc) (s : UeNas)
    (hf : s.seen.contains n.dlCount = false) (hk : n.ngKsi = s.ksi)
    (h : n.kamfChangeFlag = true) :
    ueOnNasc v n s =
      if v (kamfPrime s.kamf (.handover n.dlCount)) n then
        some { kamf := kamfPrime s.kamf (.handover n.dlCount), ksi := n.ngKsi, algs := n.algs,
               ulCount := 0, dlCount := 0, seen := [] }
      else none := by
  have fresh : n.dlCount ∉ s.seen := by simpa using hf
  simp [ueOnNasc, fresh, hk, h]

/-- The UE verifies the NAS MAC of the container as clause 6.9.2.3.3 describes it: the 32-bit
output of the integrity algorithm `nia` with the K_NASint of K_AMF' over the content of the
container (`encode`). Only when it verifies are the NAS COUNTs set to zero. -/
@[req "REQ-33501-6.9.2.3.4-008"]
theorem ueOnNasc_verifies_mac (nia : NascMacInput → BitVec 32)
    (encode : Bool → UInt32 → Ksi → ChosenAlgs → Octets) (n : Nasc) (s : UeNas)
    (hf : s.seen.contains n.dlCount = false) (hk : n.ngKsi = s.ksi)
    (h : n.kamfChangeFlag = true) :
    let valid := fun (kamf : Octets) (c : Nasc) =>
      nascMac nia (algKey kamf .nasInt (UInt8.ofNat c.algs.integrity.val) 128)
        (encode c.kamfChangeFlag c.dlCount c.ngKsi c.algs) == c.mac
    (ueOnNasc valid n s).map (fun u => (u.ulCount, u.dlCount)) =
      if nascMac nia (algKey (kamfPrime s.kamf (.handover n.dlCount)) .nasInt
            (UInt8.ofNat n.algs.integrity.val) 128)
          (encode n.kamfChangeFlag n.dlCount n.ngKsi n.algs) = n.mac
      then some (0, 0) else none := by
  intro valid
  rw [ueOnNasc_new_kamf valid n s hf hk h]
  simp only [valid, beq_iff_eq]
  split <;> rfl

/-- Without a K_AMF change the UE also verifies the NAS MAC: it takes the container into use
exactly when the MAC in it is the one that the integrity algorithm `nia` gives, with the
K_NASint of its K_AMF, over the content of the container (`encode`). -/
@[req "REQ-33501-6.9.2.3.4-010"]
theorem ueOnNasc_verifies_mac_same_kamf (nia : NascMacInput → BitVec 32)
    (encode : Bool → UInt32 → Ksi → ChosenAlgs → Octets) (n : Nasc) (s : UeNas)
    (hf : s.seen.contains n.dlCount = false) (hk : n.ngKsi = s.ksi)
    (h : n.kamfChangeFlag = false) :
    let valid := fun (kamf : Octets) (c : Nasc) =>
      nascMac nia (algKey kamf .nasInt (UInt8.ofNat c.algs.integrity.val) 128)
        (encode c.kamfChangeFlag c.dlCount c.ngKsi c.algs) == c.mac
    (ueOnNasc valid n s).isSome = true ↔
      nascMac nia (algKey s.kamf .nasInt (UInt8.ofNat n.algs.integrity.val) 128)
        (encode n.kamfChangeFlag n.dlCount n.ngKsi n.algs) = n.mac := by
  intro valid
  have fresh : n.dlCount ∉ s.seen := by simpa using hf
  simp only [ueOnNasc, valid, h, hk]
  simp [fresh]

/-- Without a K_AMF change, a container with a fresh downlink COUNT, the current ngKSI and a
MAC that verifies is taken into use: the NAS security is configured with its parameters, the
downlink COUNT of the context is set to the received one and no COUNT is set to zero. -/
@[req "REQ-33501-6.9.2.3.4-009" "REQ-33501-6.9.2.3.4-011"]
theorem ueOnNasc_same_kamf (v : Octets → Nasc → Bool) (n : Nasc) (s : UeNas)
    (hf : s.seen.contains n.dlCount = false) (hk : n.ngKsi = s.ksi)
    (h : n.kamfChangeFlag = false) (hv : v s.kamf n = true) :
    ueOnNasc v n s =
      some { s with algs := n.algs, dlCount := n.dlCount.toNat, seen := n.dlCount :: s.seen } := by
  have fresh : n.dlCount ∉ s.seen := by simpa using hf
  simp [ueOnNasc, fresh, hk, h, hv]

/-- Once a container without a K_AMF change is accepted, its downlink COUNT and every COUNT
accepted before it are refused: no value is accepted twice with this K_AMF. -/
@[req "REQ-33501-6.9.2.3.3-025"]
theorem accepted_count_refused (v : Octets → Nasc → Bool) (n m : Nasc) (s s' : UeNas)
    (h : n.kamfChangeFlag = false) (e : ueOnNasc v n s = some s')
    (hm : m.dlCount = n.dlCount ∨ m.dlCount ∈ s.seen) : ueOnNasc v m s' = none := by
  have mem : m.dlCount ∈ s'.seen := by
    unfold ueOnNasc at e
    split at e
    · simp at e
    simp only [h, Bool.false_eq_true, ite_false] at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; simpa using hm
    · simp at e
  simp [ueOnNasc, mem]

/-- The temporary K_gNB exists only when the Handover Command has
keySetChangeIndicator true (otherwise the UE derives from the NCC alone). With a
K_AMF_change_flag it is derived from the new K_AMF and COUNT `2^32 - 1`; without,
from the current K_AMF and the uplink COUNT of the last NAS SMC Complete
(clause 6.9.4.4). A failed NASC check leaves the old contexts in place. -/
def ueTemporaryKgnb (result : Option UeNas) (old : UeNas) (keySetChange kamfChangeFlag : Bool)
    (smcCount : UInt32) : UeNas × Option Octets :=
  match result with
  | some s =>
    (s, if keySetChange then
          some (kgnb s.kamf (if kamfChangeFlag then reservedCount else smcCount) .threeGpp)
        else none)
  | none => (old, none)

/-- After a horizontal K_AMF derivation the temporary K_gNB comes from the derived K_AMF and
the NAS COUNT value `2^32 - 1`. -/
@[req "REQ-33501-6.9.2.3.4-014"]
theorem temporary_kgnb_after_horizontal_derivation (derived old : UeNas) (smcCount : UInt32) :
    (ueTemporaryKgnb (some derived) old (keySetChange := true) (kamfChangeFlag := true)
      smcCount).2 = some (kgnb derived.kamf (0xFFFFFFFF : UInt32) .threeGpp) := rfl

/-- Without keySetChangeIndicator no temporary key is derived. -/
theorem no_temporary_without_indicator (r : Option UeNas) (o : UeNas) (f : Bool) (c : UInt32) :
    (ueTemporaryKgnb r o false f c).2 = none := by
  cases r <;> rfl

/-- A failed NASC check never yields a key. -/
theorem no_temporary_on_failure (o : UeNas) (k f : Bool) (c : UInt32) :
    ueTemporaryKgnb none o k f c = (o, none) := rfl

/-- UE and source AMF derive the same temporary K_gNB after a horizontal
derivation. -/
theorem temporary_kgnb_matches (s : SourceAmf) :
    (sourceHandoverRequired s true).1.pair.key =
      kgnb (kamfPrime s.kamf (.handover s.dlCount)) reservedCount .threeGpp := by
  simp [sourceHandoverRequired, initialChain]

end FiveGLean.TS33501
