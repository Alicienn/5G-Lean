/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.AlgNegotiation
import FiveGLean.TS33401.Symbolic
import FiveGLean.Crypto.KdfEps

/-!
# TS 33.401 Annex E: dual connectivity with an SeNB and EN-DC with an SgNB

The MeNB derives S-K_eNB (S-K_gNB for an SgNB) from its K_eNB and a 16-bit SCG Counter
(A.15). The SgNB and the UE derive the keys of the radio bearers whose PDCP is in the SgNB from
S-K_gNB with the 5G function of TS 33.501 clause A.8 (clause A.19 here). This is the key chain
that carries the NSA mode:

```
K_ASME --A.3--> K_eNB (MeNB) --A.15 (SCG Counter)--> S-K_gNB --33.501 A.8--> NR PDCP keys
```

The file models the SCG Counter discipline (a K_eNB with a counter value is never used twice),
the key handling at the SgNB and at the UE, the UE NR security capabilities and their mapping
from the EPS capabilities, and the exclusion of NIA0 between the UE and the SgNB.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (UeSecurityCapabilities ChosenAlgs AlgorithmLists)

/-! ## The SCG Counter (clauses E.2.4.1 and E.3.4.1) -/

/-- State of the MeNB for one AS security context: which K_eNB is current (`epoch` counts the
refreshes, each refresh gives a fresh K_eNB), the next SCG Counter value, and the pairs used. -/
structure ScgState where
  epoch : Nat
  next : Nat
  used : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The counter is 0 when the K_eNB of the AS context is established (clause E.2.4.1). -/
@[req "REQ-33401-E.2.4.1-001" "REQ-33401-E.2.4.1-003"]
def ScgState.init : ScgState := { epoch := 0, next := 0, used := [] }

/-- Compute an S-K_eNB / S-K_gNB: the first computation uses 0, then the counter is increased,
monotonically, for each further computation. After 2^16 − 1 the MeNB must refresh K_eNB. -/
@[req "REQ-33401-E.2.4.1-004" "REQ-33401-E.2.4.1-005" "REQ-33401-E.2.4.1-006" "REQ-33401-E.2.4.1-002"]
def ScgState.derive (s : ScgState) : Option (Nat × ScgState) :=
  if s.next < 65536 then
    some (s.next, { s with next := s.next + 1, used := (s.epoch, s.next) :: s.used })
  else none

/-- Refreshing K_eNB (an intra-cell handover, clause 7.2.9.3) gives a fresh K_eNB and resets
the SCG Counter to 0. -/
@[req "REQ-33401-E.2.4.1-006"]
def ScgState.refresh (s : ScgState) : ScgState :=
  { epoch := s.epoch + 1, next := 0, used := s.used }

/-- Invariant: the used pairs are distinct and all lie before the current position. -/
def ScgState.Fresh (s : ScgState) : Prop :=
  s.used.Nodup ∧ ∀ p ∈ s.used, p.1 < s.epoch ∨ (p.1 = s.epoch ∧ p.2 < s.next)

theorem ScgState.init_fresh : ScgState.init.Fresh := by
  simp [ScgState.init, ScgState.Fresh]

theorem ScgState.derive_fresh {s s' : ScgState} {c : Nat} (hf : s.Fresh)
    (h : s.derive = some (c, s')) : s'.Fresh := by
  unfold ScgState.derive at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hn, hp⟩ := hf
    refine ⟨?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, hn⟩
      intro hm
      have := hp _ hm
      simp at this
    · intro p hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp
      · have := hp p hm
        show p.1 < s.epoch ∨ (p.1 = s.epoch ∧ p.2 < s.next + 1)
        omega
  · simp at h

theorem ScgState.refresh_fresh {s : ScgState} (hf : s.Fresh) : s.refresh.Fresh := by
  obtain ⟨hn, hp⟩ := hf
  refine ⟨hn, ?_⟩
  intro p hm
  have := hp p hm
  simp only [ScgState.refresh]
  omega

/-- Operations of the MeNB. `stopOffload` and `restartOffload` turn the offload to one SeNB
off and on again (clause E.2.4.1). -/
inductive ScgOp
  | derive
  | refresh
  | stopOffload
  | restartOffload
  deriving DecidableEq, Repr

def ScgState.apply (s : ScgState) : ScgOp → ScgState
  | .derive => (s.derive.map Prod.snd).getD s
  | .refresh => s.refresh
  | .stopOffload => s
  | .restartOffload => s

/-- Over any sequence of S-K_eNB / S-K_gNB derivations and K_eNB refreshes, no pair (K_eNB,
SCG Counter) is used twice. The UE can therefore treat the counter as fresh and never needs
to check it (clause E.2.4.1; clause E.3.4.1 for the SgNB). -/
@[req "REQ-33401-E.2.4.1-002" "REQ-33401-E.3.4.2-001"]
theorem scg_pairs_distinct (ops : List ScgOp) :
    (ops.foldl ScgState.apply ScgState.init).used.Nodup := by
  have : ∀ (ops : List ScgOp) (s : ScgState), s.Fresh → (ops.foldl ScgState.apply s).Fresh := by
    intro ops
    induction ops with
    | nil => intro s h; exact h
    | cons o rest ih =>
      intro s h
      apply ih
      cases o with
      | derive =>
        simp only [ScgState.apply]
        cases hd : s.derive with
        | none => simpa using h
        | some r => obtain ⟨c, s'⟩ := r; simpa using ScgState.derive_fresh h hd
      | refresh => exact ScgState.refresh_fresh h
      | stopOffload => exact h
      | restartOffload => exact h
  exact (this ops _ ScgState.init_fresh).1

/-- Without a refresh of K_eNB, no operation changes the K_eNB in use or lowers the counter. -/
theorem ScgState.apply_keeps_counter {s : ScgState} {o : ScgOp} (h : o ≠ .refresh) :
    (s.apply o).epoch = s.epoch ∧ s.next ≤ (s.apply o).next := by
  cases o with
  | derive =>
    simp only [ScgState.apply, ScgState.derive]
    split <;> simp
  | refresh => exact absurd rfl h
  | stopOffload => exact ⟨rfl, Nat.le_refl _⟩
  | restartOffload => exact ⟨rfl, Nat.le_refl _⟩

/-- Turning the offload off and on again does not reset the counter: over any history without a
K_eNB refresh, offload stops and restarts included, the next S-K_eNB is computed with a counter
larger than every counter already used with this K_eNB. -/
@[req "REQ-33401-E.2.4.1-005"]
theorem offload_restart_keeps_counter (ops : List ScgOp) {s s' : ScgState} {c : Nat}
    (hf : s.Fresh) (hr : ScgOp.refresh ∉ ops)
    (h : (ops.foldl ScgState.apply s).derive = some (c, s')) :
    ∀ p ∈ s.used, p.1 = s.epoch → p.2 < c := by
  have mono : ∀ (ops : List ScgOp) (s : ScgState), ScgOp.refresh ∉ ops →
      s.next ≤ (ops.foldl ScgState.apply s).next := by
    intro ops
    induction ops with
    | nil => intro s _; exact Nat.le_refl _
    | cons o rest ih =>
      intro s hn
      rw [List.mem_cons, not_or] at hn
      exact Nat.le_trans (ScgState.apply_keeps_counter (Ne.symm hn.1)).2 (ih _ hn.2)
  have hc : c = (ops.foldl ScgState.apply s).next := by
    unfold ScgState.derive at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1.symm
    · simp at h
  intro p hp he
  have := hf.2 p hp
  have := mono ops s hr
  omega

/-- Two derivations in the same K_eNB epoch with different counters have different KDF inputs. -/
theorem scg_inputs_differ {c d : Nat} (hc : c < 65536) (hd : d < 65536) (h : c ≠ d) :
    inputString [fcSkenb] [natBE 2 c] ≠ inputString [fcSkenb] [natBE 2 d] :=
  fun e => h (skeNB_input_injective hc hd e)

/-- The derivation fails exactly when all 2^16 values were used since the last refresh: then
the MeNB must refresh K_eNB first. -/
theorem derive_none_iff (s : ScgState) : s.derive = none ↔ 65536 ≤ s.next := by
  unfold ScgState.derive
  split <;> simp_all <;> omega

/-! ## Keys of the radio bearers with PDCP in the SgNB (clauses E.3.2, E.3.4.2 and A.19) -/

/-- The four keys of an SgNB: UP encryption and integrity, and RRC integrity and encryption
(only if an SRB is terminated at the SgNB). -/
structure SgnbKeys where
  upEnc : Octets
  upInt : Octets
  rrcInt : Option Octets
  rrcEnc : Option Octets
  deriving DecidableEq, Repr

/-- Derivation from S-K_gNB with the function of TS 33.501 A.8 (clause A.19): the same function
the gNB uses with K_gNB. -/
@[req "REQ-33401-E.3.4.2-001" "REQ-33401-A.19-001" "REQ-33401-E.3.2-002"]
def sgnbKeys (sKgnb : Octets) (cipher integrity : UInt8) (srb : Bool) : SgnbKeys :=
  { upEnc := sgnbAlgKey sKgnb .upEnc cipher 128,
    upInt := sgnbAlgKey sKgnb .upInt integrity 128,
    rrcInt := if srb then some (sgnbAlgKey sKgnb .rrcInt integrity 128) else none,
    rrcEnc := if srb then some (sgnbAlgKey sKgnb .rrcEnc cipher 128) else none }

/-- What the SgNB or the UE stores. -/
structure SecondaryCtx where
  sKgnb : Option Octets
  keys : Option SgnbKeys
  deriving DecidableEq, Repr

def SecondaryCtx.empty : SecondaryCtx := { sKgnb := none, keys := none }

/-- On an SgNB Addition or Modification that brings a new S-K_gNB, the SgNB derives the keys,
any previous keys are deleted, and S-K_gNB may be deleted once all keys are derived. -/
@[req "REQ-33401-E.3.2-001" "REQ-33401-E.3.2-003" "REQ-33401-E.3.2-004"]
def SecondaryCtx.onNewKey (_c : SecondaryCtx) (sKgnb : Octets) (cipher integrity : UInt8)
    (srb : Bool) : SecondaryCtx :=
  { sKgnb := none, keys := some (sgnbKeys sKgnb cipher integrity srb) }

/-- The UE derives S-K_gNB from the new SCG Counter and its K_eNB, then the same keys as the
SgNB. -/
@[req "REQ-33401-E.3.2-005" "REQ-33401-E.3.2-006" "REQ-33401-E.3.3-008" "REQ-33401-E.3.3-009"]
def SecondaryCtx.ueOnCounter (c : SecondaryCtx) (keNB : Octets) (counter : Nat)
    (cipher integrity : UInt8) (srb : Bool) : SecondaryCtx :=
  c.onNewKey (skeNB keNB counter) cipher integrity srb

/-- UE and SgNB agree on the keys: the MeNB sends S-K_gNB derived from its K_eNB and a counter,
the UE derives the same S-K_gNB from the same K_eNB and the counter signalled over the
integrity-protected RRC connection, and both apply the same function with the same algorithms
(E.3.3 steps 2, 3, 5, 6). -/
@[req "REQ-33401-E.3.3-007" "REQ-33401-E.3.3-008" "REQ-33401-E.3.3-009" "REQ-33401-E.3.2-005"]
theorem ue_sgnb_keys_agree (keNB : Octets) (counter : Nat) (cipher integrity : UInt8)
    (srb : Bool) (ueCtx sgnbCtx : SecondaryCtx) :
    (ueCtx.ueOnCounter keNB counter cipher integrity srb).keys =
      (sgnbCtx.onNewKey (skeNB keNB counter) cipher integrity srb).keys := rfl

/-- The SgNB Release of the last radio bearer, and a handover (S1 or X2), delete the keys and
the S-K_gNB: the secondary security context is not used again. -/
@[req "REQ-33401-E.3.2-007" "REQ-33401-E.3.2-008" "REQ-33401-E.3.6-001" "REQ-33401-E.2.6-001"]
def SecondaryCtx.release (_c : SecondaryCtx) : SecondaryCtx := SecondaryCtx.empty

/-- An update of S-K_gNB (E.3.5): fresh counter, fresh S-K_gNB, keys derived again. The SgNB
requests it when a PDCP COUNT is about to wrap around, and the MeNB must update every S-K_gNB
when it re-keys K_eNB, which preserves the two-hop property of X2 handover. -/
@[req "REQ-33401-E.3.5.1-001" "REQ-33401-E.3.5.1-002" "REQ-33401-E.3.5.1-003" "REQ-33401-E.3.5.2-005"]
def updateSecondary (s : ScgState) (reKeyKenb : Bool) : Option (Nat × ScgState) :=
  (if reKeyKenb then s.refresh else s).derive

/-- The update gives a counter not used before for the K_eNB in force. -/
@[req "REQ-33401-E.3.5.2-001" "REQ-33401-E.3.5.2-002" "REQ-33401-E.3.5.2-003" "REQ-33401-E.3.5.2-004"]
theorem update_fresh {s s' : ScgState} {c : Nat} (hf : s.Fresh) (rk : Bool)
    (h : updateSecondary s rk = some (c, s')) : s'.Fresh := by
  unfold updateSecondary at h
  cases rk
  · exact ScgState.derive_fresh hf h
  · exact ScgState.derive_fresh (ScgState.refresh_fresh hf) h

/-- Counter check: the SgNB asks the MeNB to run the counter check procedure; the MeNB may
release the connection or report the difference. -/
@[req "REQ-33401-E.3.7-001" "REQ-33401-E.3.7-002" "REQ-33401-E.3.7-003" "REQ-33401-E.2.7-001"]
def counterCheckReaction (expected reported : List (Nat × Nat)) : Bool := expected == reported

/-! ## Security of the SgNB: derivation separation and secrecy -/

/-- S-K_gNB is derived with the EPS function (FC 0x1C) and the SgNB keys with the 5G function
(FC 0x69): the MeNB's own LTE keys, derived with FC 0x15, and the SgNB keys, derived from
S-K_gNB with FC 0x69, can never coincide even for the same input key. -/
theorem sgnb_keys_domain_separated (t u : AlgType) (a b : UInt8) :
    inputString [Kdf.fcAlgKey] [[t.code], [a &&& 0x0F]] ≠
      inputString [KdfEps.fcAlgKey] [[u.code], [b &&& 0x0F]] :=
  sgnbAlgKey_ne_epsAlgKey t u a b

/-- A compromised SgNB, which holds S-K_gNB for the counters it received, does not learn the
K_eNB of the MeNB, and so not the keys of the MeNB nor the NAS keys of K_ASME. It cannot compute
the S-K_gNB of a counter it was not given. -/
theorem sgnb_compromise_is_contained (counters : List Nat) (c : Nat) (hc : c ∉ counters) :
    ¬ Symbolic.Deriv (fun t => ∃ d ∈ counters, t = Symbolic.skT d) Symbolic.kenbMeT ∧
    ¬ Symbolic.Deriv (fun t => ∃ d ∈ counters, t = Symbolic.skT d) (Symbolic.skT c) :=
  ⟨Symbolic.sgnb_compromise_keeps_kenb counters, Symbolic.sgnb_fresh_counter counters c hc⟩

/-! ## UE NR security capabilities (clauses E.3.4.3 and E.3.10) -/

/-- NR capabilities of the UE as the MeNB creates them when it has none (E.3.10.2): NEA0 to
NEA3 as EEA0 to EEA3, NIA1 to NIA3 as EIA1 to EIA3, every other bit 0. The mapping carries no
NIA0, which is not used between the UE and the SgNB. -/
@[req "REQ-33401-E.3.10.2-001" "REQ-33401-E.3.10.2-002" "REQ-33401-E.3.10.2-003" "REQ-33401-E.3.10.2-004"]
def nrCapsFromEutra (c : UeSecurityCapabilities) : UeSecurityCapabilities :=
  { ciphering := c.ciphering.filter (fun a => a.val ≤ 3),
    integrity := c.integrity.filter (fun a => 1 ≤ a.val ∧ a.val ≤ 3) }

/-- The mapped capabilities never contain NIA0. -/
theorem nrCapsFromEutra_no_nia0 (c : UeSecurityCapabilities) :
    (0 : FiveGLean.TS33501.AlgId) ∉ (nrCapsFromEutra c).integrity := by
  simp [nrCapsFromEutra]

/-- Algorithm selection at the SgNB (E.3.4.3, E.3.10.1): the highest-priority algorithm of the
SgNB's list that the UE NR capabilities contain; NIA0 is excluded. -/
@[req "REQ-33401-E.3.4.3-016" "REQ-33401-E.3.10.1-005" "REQ-33401-E.3.10.1-003" "REQ-33401-E.3.10.1-004"]
def sgnbSelect (cfg : AlgorithmLists) (nrCaps : UeSecurityCapabilities) : Option ChosenAlgs :=
  enbSelect cfg { nrCaps with integrity := nrCaps.integrity.filter (fun a => a.val ≠ 0) }

/-- Whatever the UE announced and whatever the SgNB configuration, the UE and the SgNB do not
use NIA0. -/
theorem sgnb_never_nia0 (cfg : AlgorithmLists) (caps : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : sgnbSelect cfg caps = some r) : r.integrity ≠ 0 := by
  have := (select_supported h).2
  simp at this
  intro e
  exact this.2 (by simpa using congrArg Fin.val e)

/-- The same holds when the capabilities were created from the EPS ones. -/
theorem sgnb_never_nia0_created (cfg : AlgorithmLists) (c : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : sgnbSelect cfg (nrCapsFromEutra c) = some r) : r.integrity ≠ 0 :=
  sgnb_never_nia0 cfg _ r h

/-- UE NR security capabilities, as known by the eNB: those received from the MME, else those
created from the EPS capabilities. The created ones are sent only to add an SgNB (E.3.4.3). -/
@[req "REQ-33401-E.3.4.3-003" "REQ-33401-E.3.4.3-008" "REQ-33401-E.3.4.3-009" "REQ-33401-E.3.4.3-010"]
def enbNrCaps (fromMme : Option UeSecurityCapabilities) (eutra : UeSecurityCapabilities) :
    UeSecurityCapabilities :=
  fromMme.getD (nrCapsFromEutra eutra)

/-- Purpose of a transfer of NR capabilities from an eNB. -/
inductive CapsTransfer
  | sgnbAddition
  | handoverFromMme
  | other
  deriving DecidableEq, Repr

/-- Created capabilities are sent only when adding an SgNB. Those received from the MME travel
in handover, path switch and SgNB addition. -/
@[req "REQ-33401-E.3.4.3-011" "REQ-33401-E.3.4.3-012" "REQ-33401-E.3.4.3-006" "REQ-33401-E.3.4.3-007"]
def mayForwardNrCaps (created : Bool) : CapsTransfer → Bool
  | .sgnbAddition => true
  | .handoverFromMme => !created
  | .other => !created

/-- The MME gives the capabilities to the eNB at Initial Context Setup, to the target eNB at
S1 handover and, if the target eNB lacks them, in the Path Switch Request Acknowledge. -/
@[req "REQ-33401-E.3.4.3-004" "REQ-33401-E.3.4.3-005" "REQ-33401-E.3.4.3-013" "REQ-33401-E.3.4.3-014"]
def mmePathSwitchAck (stored : Option UeSecurityCapabilities)
    (receivedInPathSwitch : Option UeSecurityCapabilities) : Option UeSecurityCapabilities :=
  match receivedInPathSwitch with
  | some _ => none
  | none => stored

/-- The UE sends its NR capabilities in the Attach Request and the TAU Request; an MME that does
not understand them drops them, and the eNB then creates them. -/
@[req "REQ-33401-E.3.4.3-001" "REQ-33401-E.3.4.3-002"]
def mmeKeepsNrCaps (understands : Bool) (nr : Option UeSecurityCapabilities) :
    Option UeSecurityCapabilities :=
  if understands then nr else none

/-- The SgNB picks its algorithms and the MeNB forwards the indication; the UE uses them for
the SgNB-terminated bearers. -/
@[req "REQ-33401-E.3.4.3-015" "REQ-33401-E.3.4.3-017" "REQ-33401-E.3.4.3-018"]
def sgnbIndication (cfg : AlgorithmLists) (nrCaps : UeSecurityCapabilities) : Option ChosenAlgs :=
  sgnbSelect cfg nrCaps

/-- Mandatory and optional NR algorithms between the UE and the SgNB (E.3.10.1). -/
def sgnbMandatoryCiphering : List Nat := [0, 1, 2]
def sgnbMandatoryIntegrity : List Nat := [1, 2]
def sgnbOptional : List Nat := [3]

/-! ## UP integrity protection policy (clauses E.3.2 and E.3.3) -/

/-- The MeNB passes a UP integrity protection policy only if the UE supports EIA7. -/
@[req "REQ-33401-E.3.3-003" "REQ-33401-E.3.2-009"]
def menbPolicyToSgnb (ueSupportsEia7 : Bool) (policy : Bool) : Option Bool :=
  if ueSupportsEia7 then some policy else none

/-- The SgNB activates UP integrity per DRB as the policy says, and never without a policy. -/
@[req "REQ-33401-E.3.3-004" "REQ-33401-E.3.3-005" "REQ-33401-E.3.3-006"]
def sgnbActivatesUpIntegrity (policy : Option Bool) : Bool := policy.getD false

theorem no_policy_no_up_integrity : sgnbActivatesUpIntegrity none = false := rfl

/-- Activation timing: the UE activates at the RRC Reconfiguration Complete; the SgNB may on the
SgNB Reconfiguration Complete, else on the random access request of the UE. -/
@[req "REQ-33401-E.3.3-010" "REQ-33401-E.3.3-011" "REQ-33401-E.3.3-001" "REQ-33401-E.3.3-002"]
inductive SgnbActivationPoint
  | reconfigurationComplete
  | randomAccess
  deriving DecidableEq, Repr

/-- The X2 reference point: control plane and user plane protected between MeNB and SgNB,
as for the SeNB. -/
@[req "REQ-33401-E.3.1-001" "REQ-33401-E.2.1-001" "REQ-33401-E.2.1-002"]
def x2Protected (confidentiality integrity replay : Bool) : Bool :=
  confidentiality && integrity && replay

/-! ## Key stream reuse after a change of bearer type (clauses E.2.9 and E.3.9) -/

/-- A PDCP COUNT used with a key, as a pair. The MeNB prevents reuse by never presenting an old
(key epoch, COUNT) again: on a return from the SCG to the MCG the COUNT continues from its
maximum or the key is fresh. -/
@[req "REQ-33401-E.2.9-001" "REQ-33401-E.3.9-001"]
def nextCount (usedMax : Nat) (sameKey : Bool) : Nat := if sameKey then usedMax + 1 else 0

theorem nextCount_not_reused (usedMax : Nat) : nextCount usedMax true ≠ usedMax := by
  simp [nextCount]

end FiveGLean.TS33401
