/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.KeyUpdates

/-!
# TS 33.501 clause 6.10: security for dual connectivity

The master node (MN) derives K_SN for each secondary node (SN) from its K_gNB and
a 16-bit SN Counter that only increases, so no K_SN is derived twice. Selective
conditional PSCell change hands out lists of counter values in advance.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## The SN Counter (clause 6.10.3.1) -/

/-- The MN's counter: the next unused value. It starts at 0 with a new K_NG-RAN. -/
structure SnCounter where
  next : Nat := 0
  deriving DecidableEq, Repr

/-- A new K_NG-RAN resets the counter. -/
@[req "REQ-33501-6.10.3.1-001" "REQ-33501-6.10.3.1-002"]
def SnCounter.fresh : SnCounter := {}

/-- Take the next value, `none` when the 16 bits are exhausted: then the K_NG-RAN
must be refreshed first. -/
@[req "REQ-33501-6.10.3.1-003" "REQ-33501-6.10.3.1-004" "REQ-33501-6.10.3.1-005" "REQ-33501-6.10.2.4.2-008"]
def SnCounter.take (c : SnCounter) : Option (Nat × SnCounter) :=
  if c.next < 2 ^ 16 then some (c.next, { next := c.next + 1 }) else none

/-- The value taken is below every later one. -/
theorem SnCounter.take_increases {c c' c'' : SnCounter} {a b : Nat}
    (h : c.take = some (a, c')) (h' : c'.take = some (b, c'')) : a < b := by
  unfold SnCounter.take at h h'
  split at h <;> simp at h
  split at h' <;> simp at h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, _⟩ := h'
  simp

/-- `k` consecutive values. -/
def SnCounter.takeMany (c : SnCounter) (k : Nat) : Option (List Nat × SnCounter) :=
  if c.next + k ≤ 2 ^ 16 then
    some ((List.range k).map (c.next + ·), { next := c.next + k })
  else none

/-- The lists handed out to candidate SNs contain distinct values. -/
@[req "REQ-33501-6.10.2.4.2-001" "REQ-33501-6.10.2.4.2-002"]
theorem SnCounter.takeMany_nodup {c c' : SnCounter} {k : Nat} {l : List Nat}
    (h : c.takeMany k = some (l, c')) : l.Nodup := by
  unfold SnCounter.takeMany at h
  split at h <;> simp at h
  obtain ⟨rfl, _⟩ := h
  exact List.Pairwise.map _ (fun a b h => by omega) List.nodup_range

/-- Values from successive allocations never overlap. -/
theorem SnCounter.takeMany_disjoint {c c' c'' : SnCounter} {k j : Nat} {l m : List Nat}
    (h : c.takeMany k = some (l, c')) (h' : c'.takeMany j = some (m, c'')) :
    ∀ x ∈ l, x ∉ m := by
  unfold SnCounter.takeMany at h h'
  split at h <;> simp at h
  split at h' <;> simp at h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, _⟩ := h'
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  rintro ⟨b, _, e⟩
  omega

/-! ## Keys (clauses 6.10.3.2 and 6.10.3.3) -/

/-- K_SN from K_gNB and the counter (Annex A.16). -/
@[req "REQ-33501-6.10.3.2-001" "REQ-33501-6.10.2.2.2-004" "REQ-33501-6.10.2.4.2-005"]
def deriveKsn (kgnbKey : Octets) (counter : Nat) : Octets := ksn kgnbKey (natBE 2 counter)

/-- The KDF of K_SN takes the key of the master node (K_gNB, or K_eNB for an ng-eNB) and as
P0 the SN Counter as a non-negative integer on two octets (L0 = `00 02`). -/
@[req "REQ-33501-A.16-003" "REQ-33501-A.16-004" "REQ-33501-A.16-005"]
theorem deriveKsn_input (masterKey : Octets) (counter : Nat) :
    deriveKsn masterKey counter =
        FiveGLean.Crypto.Kdf.kdf masterKey [FiveGLean.Crypto.Kdf.fcKsn] [natBE 2 counter] ∧
      (natBE 2 counter).length = 2 :=
  ⟨rfl, by simp [natBE]⟩

/-- RRC and UP keys from K_SN for a gNB secondary node (Annex A.8); an ng-eNB
uses TS 33.401 A.7. -/
@[req "REQ-33501-6.10.3.2-002"]
def snKeys (k : Octets) (enc int : UInt8) : Octets × Octets × Octets × Octets :=
  (algKey k .rrcEnc enc 128, algKey k .rrcInt int 128, algKey k .upEnc enc 128,
   algKey k .upInt int 128)

/-- The SN picks its algorithms, from the capabilities the MN got from the AMF. -/
@[req "REQ-33501-6.10.3.3-001" "REQ-33501-6.10.3.3-002" "REQ-33501-6.10.3.3-003" "REQ-33501-6.10.3.3-004"]
def snSelect (snConfig : NodeConfig) (capsFromMn : UeSecurityCapabilities) : Option ChosenAlgs :=
  nodeChooseAs snConfig capsFromMn

/-- UE and SN keys may be dropped once derived, and K_SN with them. -/
structure SnContext where
  ksn : Option Octets
  keys : Option (Octets × Octets × Octets × Octets)
  usedBearerIds : List Nat
  deriving Repr

@[req "REQ-33501-6.10.3.2-003" "REQ-33501-6.10.3.3-005" "REQ-33501-6.10.4-001"]
def activateSnKeys (s : SnContext) (enc int : UInt8) (dropKsn : Bool) : SnContext :=
  { s with keys := s.ksn.map (snKeys · enc int), ksn := if dropKsn then none else s.ksn }

/-! ## Addition, update and release (clause 6.10.2) -/

/-- The content the MN gives the SN in the SN Addition or Modification Request. -/
structure SnRequest where
  ksn : Octets
  snCounter : Nat
  caps : UeSecurityCapabilities
  upPolicy : UpPolicy
  upDecision : Option UpActivation := none
  deriving Repr

/-- The MN derives K_SN with a fresh counter value and sends it with the UE
capabilities and the UP security policy. -/
@[req "REQ-33501-6.10.2.1-001" "REQ-33501-6.10.2.1-002" "REQ-33501-6.10.2.1-006" "REQ-33501-6.10.2.1-007"]
def mnSnRequest (c : SnCounter) (kgnbKey : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (decision : Option UpActivation) : Option (SnRequest × SnCounter) :=
  c.take.map fun (v, c') =>
    ({ ksn := deriveKsn kgnbKey v, snCounter := v, caps, upPolicy := p, upDecision := decision }, c')

/-- Candidate SNs get different counter values, hence different K_SN inputs. -/
@[req "REQ-33501-6.10.2.1-003" "REQ-33501-6.10.2.1-008"]
theorem candidate_requests_differ (c c' c'' : SnCounter) (k : Octets)
    (caps : UeSecurityCapabilities) (p : UpPolicy) (d : Option UpActivation) (r r' : SnRequest)
    (h : mnSnRequest c k caps p d = some (r, c')) (h' : mnSnRequest c' k caps p d = some (r', c'')) :
    r.snCounter ≠ r'.snCounter := by
  unfold mnSnRequest at h h'
  cases hc : c.take with
  | none => simp [hc] at h
  | some x =>
    cases hc' : c'.take with
    | none => simp [hc'] at h'
    | some y =>
      simp [hc] at h; simp [hc'] at h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, _⟩ := h'
      exact Nat.ne_of_lt (SnCounter.take_increases hc hc')

/-- The radio bearer identity of a new bearer must not have been used since the
last K_SN change; with none left the MN moves to a new K_SN. -/
@[req "REQ-33501-6.10.2.1-004" "REQ-33501-6.10.2.1-005"]
def allocateBearer (maxId : Nat) (used : List Nat) : Option Nat :=
  ((List.range maxId).map (· + 1)).find? fun i => !used.contains i

theorem allocated_bearer_unused (m : Nat) (u : List Nat) (i : Nat)
    (h : allocateBearer m u = some i) : i ∉ u := by
  simpa [allocateBearer] using List.find?_some h

/-- The UE computes K_SN and the RRC and UP keys when it gets an SN Counter. -/
@[req "REQ-33501-6.10.2.1-012" "REQ-33501-6.10.2.1-013" "REQ-33501-6.10.2.1-014" "REQ-33501-6.10.2.2.2-003"]
def ueOnSnCounter (kgnbKey : Octets) (counter : Option Nat) (macOk : Bool) (enc int : UInt8) :
    Option (Octets × Octets × Octets × Octets) :=
  if macOk then counter.map fun v => snKeys (deriveKsn kgnbKey v) enc int else none

/-- Reasons for the MN to renew K_SN. -/
inductive KsnRenewal where
  | pdcpCountWrap
  | masterKeyRekeyed
  | mnChoice
  | bearerIdsExhausted
  deriving DecidableEq, Repr

@[req "REQ-33501-6.10.2.2.1-001" "REQ-33501-6.10.2.2.1-002" "REQ-33501-6.10.2.2.2-001" "REQ-33501-6.10.2.2.2-002"]
def mnMustRenew : KsnRenewal → Bool
  | .mnChoice => false
  | _ => true

/-- The SN asks for the update over Xn-C; the MN answers with a fresh K_SN. -/
@[req "REQ-33501-6.10.2.2.3-001" "REQ-33501-6.10.2.2.3-002" "REQ-33501-6.10.2.2.3-003" "REQ-33501-6.10.2.2.1-003"]
def mnOnKsnUpdateRequired (c : SnCounter) (kgnbKey : Octets) : Option (Octets × SnCounter) :=
  c.take.map fun (v, c') => (deriveKsn kgnbKey v, c')

/-- On release, SN change or handover the SN keys and K_SN are deleted. -/
@[req "REQ-33501-6.10.2.3-001" "REQ-33501-6.10.2.3-002" "REQ-33501-6.10.5-001"]
def releaseSn (s : SnContext) : SnContext := { s with ksn := none, keys := none }

theorem released_has_no_keys (s : SnContext) :
    (releaseSn s).ksn = none ∧ (releaseSn s).keys = none := ⟨rfl, rfl⟩

/-! ## Selective conditional PSCell change (clause 6.10.2.4) -/

/-- Counter values configured for a candidate SN, with those already used. -/
structure ScpacList where
  unused : List Nat
  deriving DecidableEq, Repr

/-- The UE takes the first unused value; it is never offered again. -/
@[req "REQ-33501-6.10.2.4.3-001" "REQ-33501-6.10.2.4.3-002" "REQ-33501-6.10.2.4.4-004"]
def ScpacList.select (l : ScpacList) : Option (Nat × ScpacList) :=
  match l.unused with
  | [] => none
  | v :: rest => some (v, ⟨rest⟩)

theorem ScpacList.select_not_again (l l' : ScpacList) (v : Nat) (hn : l.unused.Nodup)
    (h : l.select = some (v, l')) : v ∉ l'.unused := by
  unfold ScpacList.select at h
  split at h
  · simp at h
  · rename_i x rest e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [e] at hn
    exact (List.nodup_cons.mp hn).1

/-- What each side stores for a candidate: K_SN keys with their counter values,
replaced as a whole by a new configuration. -/
@[req "REQ-33501-6.10.2.4.2-006" "REQ-33501-6.10.2.4.2-007" "REQ-33501-6.10.2.4.2-009" "REQ-33501-6.10.2.4.2-010"]
def configureCandidate (kgnbKey : Octets) (values : List Nat) (_old : List (Nat × Octets)) :
    List (Nat × Octets) := values.map fun v => (v, deriveKsn kgnbKey v)

/-- The SN compares the counter value the UE reports with that of the K_SN it
used, and deletes the pair only when they match. -/
@[req "REQ-33501-6.10.2.4.3-007" "REQ-33501-6.10.2.4.4-009" "REQ-33501-6.10.2.4.4-010" "REQ-33501-6.10.2.4.4-008"]
def snCheckCounter (stored : List (Nat × Octets)) (reported : Nat) :
    Option (Octets × List (Nat × Octets)) :=
  match stored with
  | (v, k) :: rest => if v = reported then some (k, rest) else none
  | [] => none

theorem mismatch_keeps_nothing_used (s : List (Nat × Octets)) (r : Nat) (k : Octets)
    (rest : List (Nat × Octets)) (h : snCheckCounter s r = some (k, rest)) :
    ∃ pre, s = (r, k) :: pre ∧ rest = pre := by
  unfold snCheckCounter at h
  split at h
  · split at h
    · rename_i e; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, by rw [e], rfl⟩
    · simp at h
  · simp at h

/-- Without the SN Reconfiguration Complete the SN drops the UE. -/
@[req "REQ-33501-6.10.2.4.4-011" "REQ-33501-6.10.2.4.4-007" "REQ-33501-6.10.2.4.3-004" "REQ-33501-6.10.2.4.4-006"]
def snKeepsUe (reconfigurationComplete : Bool) : Bool := reconfigurationComplete

/-- A single value of a later ordinary CPAC must be unused under this K_gNB. -/
@[req "REQ-33501-6.10.2.4.4-012" "REQ-33501-6.10.2.4.4-013"]
def singleCounterAllowed (v : Nat) (c : SnCounter) : Bool := c.next ≤ v

/-! ## UP protection at the SN (clause 6.10.4) -/

/-- The MR-DC variants. -/
inductive MrDc where
  | ngenDc
  | neDc
  | nrDc
  deriving DecidableEq, Repr

/-- All DRBs of one PDU session get the same activation; the SN follows the MN's
decision for bearers it takes over. -/
@[req "REQ-33501-6.10.4-002" "REQ-33501-6.10.4-003" "REQ-33501-6.10.4-004" "REQ-33501-6.10.4-015"]
def snActivation (mnDecision : UpActivation) : UpActivation := mnDecision

/-- Whether a DRB of a session may move to the SN: in NGEN-DC the integrity of the
ng-eNB MN is off; in NE-DC a session with integrity on stays at the MN. -/
@[req "REQ-33501-6.10.4-006" "REQ-33501-6.10.4-009" "REQ-33501-6.10.4-010" "REQ-33501-6.10.4-011"]
def mayOffload (v : MrDc) (mnIntegrityOn : Bool) : Bool :=
  match v with
  | .neDc => !mnIntegrityOn
  | _ => true

theorem neDc_integrity_stays : mayOffload .neDc true = false := rfl

/-- UP integrity in NGEN-DC (`none` is a rejected PDU session). A UE that does not
indicate support of integrity protection with ng-eNB never gets it; one that does
gets the policy's choice. -/
@[req "REQ-33501-6.10.4-005" "REQ-33501-6.10.4-007" "REQ-33501-6.10.4-008" "REQ-33501-6.10.4-013"]
def ngenDcIntegrity (ueSupportsNgEnbUpIp : Bool) (policy : UpRequirement) (prefer : Bool) :
    Option Bool :=
  if ueSupportsNgEnbUpIp then activate policy true prefer
  else if policy = .required then none else some false

/-- "Not needed" means off, whatever the UE supports. -/
@[req "REQ-33501-6.10.4-012"]
theorem notNeeded_integrity_off (u p : Bool) : ngenDcIntegrity u .notNeeded p = some false := by
  cases u <;> rfl

/-- Ciphering follows the UP security policy at each node. -/
@[req "REQ-33501-6.10.4-014" "REQ-33501-6.10.4-016" "REQ-33501-6.10.4-017"]
def mrDcCiphering (policy : UpRequirement) (prefer rrcSecurityActive : Bool) : Option Bool :=
  if rrcSecurityActive then activate policy true prefer else none

/-! ## Counter check and radio link failure (clauses 6.10.6 and 6.10.7) -/

@[req "REQ-33501-6.10.6-001" "REQ-33501-6.10.6-002" "REQ-33501-6.10.6-003" "REQ-33501-6.10.7-001"]
def mnCounterCheckAction (expected reported : List Nat) : Bool := expected != reported

/-! ## Activation and access at the SN (clauses 6.10.2.1 and 6.10.2.4) -/

/-- The SN activates the policy and reports its indications; it starts protecting
at once or at the latest on the Random Access request or the Reconfiguration
Complete. -/
@[req "REQ-33501-6.10.2.1-010" "REQ-33501-6.10.2.1-011" "REQ-33501-6.10.2.1-015" "REQ-33501-6.10.2.1-016"]
def snProtectionActive (atConfiguration randomAccess reconfigurationComplete : Bool) : Bool :=
  atConfiguration || randomAccess || reconfigurationComplete

/-- In subsequent CPAC the UE picks exactly one of the offered configurations. -/
@[req "REQ-33501-6.10.2.4.1-001" "REQ-33501-6.10.2.4.1-002"]
def ueSelectsCandidate {α : Type} (candidates : List α) (better : α → Bool) : Option α :=
  candidates.find? better

/-- The UE stores the counter sequences the MN gives it, derives the UP keys from
the chosen K_SN and reports the value used to the MN, which relays it. -/
@[req "REQ-33501-6.10.2.4.2-003" "REQ-33501-6.10.2.4.2-004" "REQ-33501-6.10.2.4.3-003" "REQ-33501-6.10.2.4.3-006"]
def ueAccessTarget (kgnbKey : Octets) (l : ScpacList) (enc int : UInt8) :
    Option (Nat × (Octets × Octets × Octets × Octets) × ScpacList) :=
  l.select.map fun (v, l') => (v, snKeys (deriveKsn kgnbKey v) enc int, l')

/-- The UP keys the UE uses at the target are those of the counter value it
reports. -/
@[req "REQ-33501-6.10.2.4.4-005"]
theorem access_keys_match (k : Octets) (l l' : ScpacList) (e i : UInt8) (v : Nat)
    (keys : Octets × Octets × Octets × Octets) (h : ueAccessTarget k l e i = some (v, keys, l')) :
    keys = snKeys (deriveKsn k v) e i := by
  unfold ueAccessTarget at h
  cases hl : l.select with
  | none => simp [hl] at h
  | some x =>
    simp [hl] at h
    obtain ⟨rfl, rfl, _⟩ := h
    rfl

/-- The SN also gets the capabilities and UP policy, possibly the MN's
decision. -/
@[req "REQ-33501-6.10.2.4.4-001" "REQ-33501-6.10.2.4.4-002" "REQ-33501-6.10.2.4.4-003"]
def scpacSnInfo (caps : UeSecurityCapabilities) (p : UpPolicy) (d : Option UpActivation) :
    UeSecurityCapabilities × UpPolicy × Option UpActivation := (caps, p, d)

end FiveGLean.TS33501
