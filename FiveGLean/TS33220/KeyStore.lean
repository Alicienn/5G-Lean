/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Zn

/-!
# TS 33.220: keys held by the ME and the UICC (clauses 4.4.11, 4.4.13, 4.5.3, G.2)

The ME holds at most one `Ks`, at most one NAF key per NAF_Id, and the stored
(TMPI, IMPI) pairs. The operations are the events of clause 4.4.11: derivation,
expiry, power down and up, removal or change of the UICC, termination of a UICC
application. The UICC of GBA_U keeps a bounded list of `Ks_int_NAF` entries in
order of use.
-/

namespace FiveGLean.TS33220

/-- A NAF key in the ME. -/
structure NafEntry where
  naf : NafId
  key : Octets
  impi : Octets
  expiry : Nat
  deriving DecidableEq, Repr

structure Me where
  ks : Option UeKey := none
  nafKeys : List NafEntry := []
  tmpis : List (String × Octets) := []
  /-- Identity of the last inserted UICC, kept in non-volatile memory. -/
  lastUicc : Option Nat := none
  deriving DecidableEq, Repr

/-- A new bootstrapping replaces `Ks` and leaves the NAF keys of earlier runs. -/
@[req "REQ-33220-4.5.3-005" "REQ-33220-I.5.3-005" "REQ-33220-M.6.4-007"]
def Me.bootstrapped (m : Me) (k : UeKey) : Me := { m with ks := some k }

theorem Me.bootstrapped_keeps_naf_keys (m : Me) (k : UeKey) :
    (m.bootstrapped k).nafKeys = m.nafKeys := rfl

/-- Derive `Ks_NAF` for a NAF from the current `Ks`, replacing the previous key of
that NAF_Id. Without a `Ks` the ME bootstraps first. -/
@[req "REQ-33220-4.2.1-003" "REQ-33220-4.5.2-017" "REQ-33220-M.6.3-035" "REQ-33220-I.5.2-021"]
def Me.derive (m : Me) (naf : NafId) : Option Me :=
  m.ks.map fun k =>
    { m with nafKeys := ⟨naf, ksNaf k.ks k.rand k.impi naf, k.impi, k.expiry⟩ ::
        m.nafKeys.filter fun e => e.naf != naf }

theorem Me.derive_none (m : Me) (naf : NafId) (h : m.ks = none) : m.derive naf = none := by
  simp [Me.derive, h]

/-- At most one key is stored per NAF_Id, and deriving for one NAF leaves the keys
of the others as they were. -/
@[req "REQ-33220-5.3.3-008" "REQ-33220-I.5.3-005"]
theorem Me.derive_nodup_other (m m' : Me) (naf : NafId) (h : m.derive naf = some m')
    (hn : (m.nafKeys.map NafEntry.naf).Nodup) :
    (m'.nafKeys.map NafEntry.naf).Nodup ∧
      ∀ e, e.naf ≠ naf → (e ∈ m'.nafKeys ↔ e ∈ m.nafKeys) := by
  unfold Me.derive at h
  cases hk : m.ks with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, Option.map_some, Option.some.injEq] at h
    subst h
    constructor
    · simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter, bne_iff_ne]
      refine ⟨fun ⟨_, ⟨_, he⟩, h'⟩ => he h', ?_⟩
      exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hn
    · intro e he
      have e' : e ≠ ⟨naf, ksNaf k.ks k.rand k.impi naf, k.impi, k.expiry⟩ :=
        fun h => he (by rw [h])
      simp [e', he]

/-- A UE that does not want one `Ks` for several NAF keys bootstraps again before
deriving. -/
@[req "REQ-33220-4.5.3-001" "REQ-33220-5.3.3-004" "REQ-33220-I.5.3-001" "REQ-33220-M.6.4-003"]
def Me.needsNewKs (m : Me) (oneKeyPerKs : Bool) : Bool :=
  m.ks.isNone || (oneKeyPerKs && !m.nafKeys.isEmpty)

/-- All keys and parameters of the ME are deleted (UICC removed, changed or
missing), including the TMPI pairs. -/
@[req "REQ-33220-4.4.11-001" "REQ-33220-4.4.13-004" "REQ-33220-4.4.13-005"]
def Me.wipe (m : Me) : Me := { m with ks := none, nafKeys := [], tmpis := [] }

/-- At power up the ME compares the inserted UICC with the last one. -/
@[req "REQ-33220-4.4.13-006" "REQ-33220-4.4.13-007"]
def Me.powerUp (m : Me) (inserted : Option Nat) : Me :=
  if inserted.isSome && inserted == m.lastUicc then m
  else { m.wipe with lastUicc := inserted }

theorem Me.powerUp_other_uicc (m : Me) (i : Option Nat) (h : i ≠ m.lastUicc) :
    (m.powerUp i).ks = none ∧ (m.powerUp i).nafKeys = [] ∧ (m.powerUp i).tmpis = [] := by
  simp [Me.powerUp, Me.wipe, h]

theorem Me.powerUp_no_uicc (m : Me) :
    (m.powerUp none).ks = none ∧ (m.powerUp none).nafKeys = [] := by
  simp [Me.powerUp, Me.wipe]

/-- With the same UICC the stored pairs survive the power cycle. -/
@[req "REQ-33220-4.4.13-003"]
theorem Me.powerUp_same_uicc (m : Me) (u : Nat) (h : m.lastUicc = some u) :
    (m.powerUp (some u)).tmpis = m.tmpis := by
  simp [Me.powerUp, h]

/-- When the lifetime of a `Ks` expires, `Ks` and every NAF key derived from it (they
carry its expiry time) are deleted. -/
@[req "REQ-33220-4.4.11-002" "REQ-33220-M.5.11-001"]
def Me.expire (m : Me) (now : Nat) : Me :=
  { m with ks := m.ks.filter fun k => now < k.expiry
           nafKeys := m.nafKeys.filter fun e => now < e.expiry }

theorem Me.expire_only_live (m : Me) (now : Nat) (e : NafEntry)
    (h : e ∈ (m.expire now).nafKeys) : now < e.expiry := by
  simp only [Me.expire, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

/-- Power down of a GBA_ME terminal: `Ks` is deleted; the NAF keys may be kept in
non-volatile memory, with their IMPI. -/
@[req "REQ-33220-4.4.11-003" "REQ-33220-4.4.11-004" "REQ-33220-4.4.11-005"]
def Me.powerDown (m : Me) (keepNafKeys : Bool) : Me :=
  { m with ks := none, nafKeys := if keepNafKeys then m.nafKeys else [] }

theorem Me.powerDown_no_ks (m : Me) (k : Bool) : (m.powerDown k).ks = none := rfl

/-- After power up, the stored NAF keys of an IMPI are kept only if the same UICC
application can be selected again for it. -/
@[req "REQ-33220-4.4.11-006" "REQ-33220-4.4.11-007" "REQ-33220-4.4.11-008"]
def Me.reselect (m : Me) (selectable : Octets → Bool) : Me :=
  { m with nafKeys := m.nafKeys.filter fun e => selectable e.impi }

theorem Me.reselect_sound (m : Me) (sel : Octets → Bool) (e : NafEntry)
    (h : e ∈ (m.reselect sel).nafKeys) : sel e.impi = true := by
  simp only [Me.reselect, List.mem_filter] at h
  exact h.2

/-- Terminating a UICC application deletes the `Ks` established from it; NAF keys
may still be used until their lifetime ends. -/
@[req "REQ-33220-4.4.11-009"]
def Me.terminateApp (m : Me) (impi : Octets) : Me :=
  { m with ks := m.ks.filter fun k => k.impi != impi }

theorem Me.terminateApp_keeps_naf_keys (m : Me) (i : Octets) :
    (m.terminateApp i).nafKeys = m.nafKeys := rfl

/-- A TMPI from a 200 OK with the product token overwrites the previous one of the
same IMPI. -/
@[req "REQ-33220-4.5.2-020" "REQ-33220-5.3.2-018" "REQ-33220-M.6.3-030"]
def Me.storeTmpi (m : Me) (t : String) (impi : Octets) : Me :=
  { m with tmpis := (t, impi) :: m.tmpis.filter fun p => p.2 != impi }

theorem Me.storeTmpi_used (m : Me) (t : String) (impi : Octets) :
    ueUsername (m.storeTmpi t impi).tmpis impi = .tmpi t := by
  simp [Me.storeTmpi, ueUsername]

/-! ## The `Ks_int_NAF` entries of the UICC (clause G.2) -/

/-- The entries of the UICC, most recently used first, at most `capacity` of them. -/
structure IntStore where
  capacity : Nat
  entries : List (NafId × Octets)
  deriving Repr

/-- Storing or using an entry moves it to the head of the list; when there is no
free record the last one is overwritten. -/
@[req "REQ-33220-G.2-001" "REQ-33220-G.2-002"]
def IntStore.put (s : IntStore) (naf : NafId) (key : Octets) : IntStore :=
  { s with entries := ((naf, key) :: s.entries.filter fun e => e.1 != naf).take s.capacity }

theorem IntStore.put_bounded (s : IntStore) (n : NafId) (k : Octets) :
    (s.put n k).entries.length ≤ s.capacity := by
  simp only [IntStore.put, List.length_take]
  omega

theorem IntStore.put_head (s : IntStore) (n : NafId) (k : Octets) (h : 0 < s.capacity) :
    (s.put n k).entries.head? = some (n, k) := by
  obtain ⟨c, hc⟩ : ∃ c, s.capacity = c + 1 := ⟨s.capacity - 1, by omega⟩
  simp [IntStore.put, hc]

/-- Keys an application has taken into use (for example an MBMS MUK) are separate
copies: overwriting a `Ks_int_NAF` entry does not change them. -/
@[req "REQ-33220-G.2-003"]
def putKeepingApps (s : IntStore) (apps : List (NafId × Octets)) (naf : NafId) (key : Octets) :
    IntStore × List (NafId × Octets) :=
  (s.put naf key, apps)

theorem apps_unaffected (s : IntStore) (apps : List (NafId × Octets)) (n : NafId) (k : Octets) :
    (putKeepingApps s apps n k).2 = apps := rfl

/-- GBA_U derivation in the UICC: `Ks_int_NAF` stays on the card with its NAF_Id,
`Ks_ext_NAF` is returned to the ME. -/
@[req "REQ-33220-5.2.1-004" "REQ-33220-G.2-004" "REQ-33220-5.2.1-005"]
def uiccDerive (u : UiccGba) (s : IntStore) (impi : Octets) (naf : NafId) : IntStore × Octets :=
  (s.put naf (ksIntNaf u.ks u.rand impi naf), ksExtNaf u.ks u.rand impi naf)

/-- What the ME receives is what the BSF computes as `Ks_ext_NAF`, and what stays on
the card is the BSF's `Ks_int_NAF`. -/
theorem uiccDerive_agrees (u : UiccGba) (st : IntStore) (s : Session) (naf : NafId)
    (hk : u.ks = s.ks) (hr : u.rand = s.rand) (hm : s.method = .gbaU) (hc : 0 < st.capacity) :
    (uiccDerive u st s.impi naf).2 = (s.nafKeys naf).ksNaf ∧
      ((uiccDerive u st s.impi naf).1.entries.head?.map Prod.snd) = (s.nafKeys naf).ksIntNaf := by
  simp [uiccDerive, Session.nafKeys, hm, hk, hr, IntStore.put_head _ _ _ hc]

end FiveGLean.TS33220
