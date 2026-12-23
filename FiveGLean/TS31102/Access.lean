/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.AccessTable
import FiveGLean.TS31102.Coding

/-!
# TS 31.102: who can read and change the files of the card

The access conditions of the 230 file descriptions (`accessTable`), a card that enforces them on
READ, UPDATE, DEACTIVATE and ACTIVATE, and what follows for any sequence of commands:

* without presenting a secret, only the files with read condition ALWAYS are ever read;
* without the administrative key, no command sequence changes a file whose update condition is
  ADM, whatever PIN and PIN2 the user presents: the IMSI, the service table and the SUCI
  calculation information are of this kind;
* without PIN2, a PIN2 protected file is never changed.

The verification commands themselves and the effect of deactivation are those of TS 31.101 and
TS 102 221, written from knowledge (`docs/FROM_MEMORY.md`). Retry counters are not modelled.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core

/-- The secrets a command can present: the PIN, PIN2, an issuer specified PIN and the
administrative key of the card issuer. -/
inductive KeyRef where
  | pin | pin2 | issuerPin | adm
  deriving DecidableEq, Repr

/-- What the card issuer fixes during administrative management for the conditions that offer a
choice: PIN2 instead of PIN, ADM instead of PIN. -/
structure IssuerChoice where
  usesPin2 : EfAccess → Bool
  usesAdm : EfAccess → Bool

/-- The card: the secrets, the issuer's choices, which secrets are currently verified, and the
content and activation state of each file. -/
structure Card where
  secrets : KeyRef → Bytes
  choice : IssuerChoice
  verified : KeyRef → Bool
  data : EfAccess → Bytes
  active : EfAccess → Bool

/-- Is condition `a` of file `f` fulfilled? -/
def Card.granted (c : Card) (f : EfAccess) : Acc → Bool
  | .alw => true
  | .pin => c.verified .pin
  | .pin2 => c.verified .pin2
  | .adm => c.verified .adm
  | .pinOrPin2 => c.verified (if c.choice.usesPin2 f then .pin2 else .pin)
  | .pinOrAdm => c.verified (if c.choice.usesAdm f then .adm else .pin)
  | .pinOrIssuerPin => c.verified .pin || c.verified .issuerPin

/-- The commands of the terminal. -/
inductive FileCmd where
  | verify (ref : KeyRef) (guess : Bytes)
  | reset
  | read (f : EfAccess)
  | update (f : EfAccess) (content : Bytes)
  | deactivate (f : EfAccess)
  | activate (f : EfAccess)

/-- One command: a new card and the data returned, if any. A deactivated file is neither read
nor updated. -/
def Card.step (c : Card) : FileCmd → Card × Option Bytes
  | .verify r g => ({ c with verified := fun x => if x = r then g == c.secrets r
                                                else c.verified x }, none)
  | .reset => ({ c with verified := fun _ => false }, none)
  | .read f => (c, if c.active f && c.granted f f.read then some (c.data f) else none)
  | .update f d =>
    (if c.active f && c.granted f f.update then
        { c with data := fun x => if x = f then d else c.data x }
      else c, none)
  | .deactivate f =>
    (if (f.deactivate.map (c.granted f)).getD false then
        { c with active := fun x => if x = f then false else c.active x }
      else c, none)
  | .activate f =>
    (if (f.activate.map (c.granted f)).getD false then
        { c with active := fun x => if x = f then true else c.active x }
      else c, none)

/-- The card after a sequence of commands. -/
def Card.run (c : Card) (cmds : List FileCmd) : Card := cmds.foldl (fun c x => (c.step x).1) c

theorem Card.step_secrets (c : Card) (x : FileCmd) : (c.step x).1.secrets = c.secrets := by
  cases x <;> simp only [Card.step] <;> split <;> rfl

theorem Card.step_choice (c : Card) (x : FileCmd) : (c.step x).1.choice = c.choice := by
  cases x <;> simp only [Card.step] <;> split <;> rfl

/-- A command does not present the secret `r` of card `c`. -/
def FileCmd.NotPresenting (c : Card) (r : KeyRef) (x : FileCmd) : Prop :=
  x ≠ .verify r (c.secrets r)

theorem Card.step_unverified (c : Card) (x : FileCmd) (r : KeyRef) (h : c.verified r = false)
    (n : x.NotPresenting c r) : (c.step x).1.verified r = false := by
  cases x with
  | verify r' g =>
    simp only [Card.step]
    split
    · rename_i e
      subst e
      cases hg : g == c.secrets r with
      | false => rfl
      | true => exact absurd (by simpa using hg) (fun q => n (by rw [q]))
    · exact h
  | reset => rfl
  | read f => exact h
  | update f d => simp only [Card.step]; split <;> exact h
  | deactivate f => simp only [Card.step]; split <;> exact h
  | activate f => simp only [Card.step]; split <;> exact h

/-- A property kept by every command that does not present the secrets `rs` holds after any such
sequence, as long as those secrets stay unverified. -/
theorem Card.run_invariant (rs : List KeyRef) (I : Card → Prop) (start : Card)
    (keep : ∀ (c : Card) (x : FileCmd), c.secrets = start.secrets → c.choice = start.choice →
      (∀ r ∈ rs, c.verified r = false) → I c → I (c.step x).1)
    (cmds : List FileCmd) (h0 : I start) (v0 : ∀ r ∈ rs, start.verified r = false)
    (n : ∀ x ∈ cmds, ∀ r ∈ rs, x.NotPresenting start r) :
    I (start.run cmds) ∧ (∀ r ∈ rs, (start.run cmds).verified r = false) ∧
      (start.run cmds).choice = start.choice := by
  have gen : ∀ c : Card, c.secrets = start.secrets → c.choice = start.choice →
      (∀ r ∈ rs, c.verified r = false) → I c →
      I (c.run cmds) ∧ (∀ r ∈ rs, (c.run cmds).verified r = false) ∧
        (c.run cmds).choice = start.choice := by
    induction cmds with
    | nil => intro c _ hc hv hi; exact ⟨hi, hv, hc⟩
    | cons x l ih =>
      intro c hs hc hv hi
      have nx := n x List.mem_cons_self
      refine ih (fun y hy => n y (List.mem_cons_of_mem _ hy)) (c.step x).1
        (by rw [c.step_secrets, hs]) (by rw [c.step_choice, hc]) (fun r hr => ?_)
        (keep c x hs hc hv hi)
      refine c.step_unverified x r (hv r hr) ?_
      unfold FileCmd.NotPresenting
      rw [hs]
      exact nx r hr
  exact gen start rfl rfl v0 h0

/-- Whoever never presents a secret only ever reads files whose read condition is ALWAYS. -/
theorem Card.no_secret_reads_only_always (c : Card) (cmds : List FileCmd) (f : EfAccess)
    (d : Bytes) (v0 : ∀ r, c.verified r = false)
    (n : ∀ x ∈ cmds, ∀ r, x.NotPresenting c r)
    (h : ((c.run cmds).step (.read f)).2 = some d) : f.read = .alw := by
  have inv := Card.run_invariant [.pin, .pin2, .issuerPin, .adm] (fun _ => True) c
    (fun _ _ _ _ _ _ => trivial) cmds trivial (fun r _ => v0 r) (fun x hx r _ => n x hx r)
  have none : ∀ r, (c.run cmds).verified r = false := fun r =>
    inv.2.1 r (by cases r <;> simp)
  simp only [Card.step] at h
  cases e : f.read with
  | alw => rfl
  | _ => simp [e, Card.granted, none] at h

/-- The update condition of `f` needs the administrative key. -/
def Card.IssuerOnly (c : Card) (f : EfAccess) : Prop :=
  f.update = .adm ∨ (f.update = .pinOrAdm ∧ c.choice.usesAdm f = true)

/-- Whatever PIN and PIN2 are presented, a file reserved to the issuer keeps its content. -/
theorem Card.user_cannot_update_issuer_file (c : Card) (cmds : List FileCmd) (f : EfAccess)
    (io : c.IssuerOnly f) (v0 : c.verified .adm = false)
    (n : ∀ x ∈ cmds, x.NotPresenting c .adm) : (c.run cmds).data f = c.data f := by
  refine (Card.run_invariant [.adm] (fun k => k.data f = c.data f) c ?_ cmds rfl
    (by simpa using v0) (by simpa using n)).1
  intro k x _ hc hv hi
  have ha : k.verified .adm = false := hv _ List.mem_cons_self
  cases x with
  | update g content =>
    simp only [Card.step]
    split
    · rename_i hg
      by_cases e : f = g
      · subst e
        rcases io with io | ⟨io, iu⟩
        · simp [io, Card.granted, ha] at hg
        · simp [io, Card.granted, hc, iu, ha] at hg
      · simpa [e] using hi
    · exact hi
  | verify r g => exact hi
  | reset => exact hi
  | read g => exact hi
  | deactivate g => simp only [Card.step]; split <;> exact hi
  | activate g => simp only [Card.step]; split <;> exact hi

/-- A file whose update condition is PIN2 keeps its content when PIN2 is never presented. -/
theorem Card.no_pin2_no_update (c : Card) (cmds : List FileCmd) (f : EfAccess)
    (u : f.update = .pin2) (v0 : c.verified .pin2 = false)
    (n : ∀ x ∈ cmds, x.NotPresenting c .pin2) : (c.run cmds).data f = c.data f := by
  refine (Card.run_invariant [.pin2] (fun k => k.data f = c.data f) c ?_ cmds rfl
    (by simpa using v0) (by simpa using n)).1
  intro k x _ _ hv hi
  have ha : k.verified .pin2 = false := hv _ List.mem_cons_self
  cases x with
  | update g content =>
    simp only [Card.step]
    split
    · rename_i hg
      by_cases e : f = g
      · subst e; simp [u, Card.granted, ha] at hg
      · simpa [e] using hi
    · exact hi
  | verify r g => exact hi
  | reset => exact hi
  | read g => exact hi
  | deactivate g => simp only [Card.step]; split <;> exact hi
  | activate g => simp only [Card.step]; split <;> exact hi

/-- With the administrative key verified, as in an over the air update, the content of an
activated ADM file becomes the new one. -/
@[req "REQ-31102-4.2.114-001"]
theorem Card.issuer_updates (c : Card) (f : EfAccess) (d : Bytes) (u : f.update = .adm)
    (a : c.active f = true) (v : c.verified .adm = true) :
    (c.step (.update f d)).1.data f = d := by
  simp [Card.step, a, u, Card.granted, v]

/-- After the user deactivates a file it is no longer read, even though its read condition is
ALWAYS. This is how ICE information is hidden. -/
@[req "REQ-31102-4.5.6-001" "REQ-31102-4.5.7-001" "REQ-31102-4.6.1.3-001"]
theorem Card.deactivated_not_read (c : Card) (f : EfAccess)
    (h : f.deactivate = some .pinOrIssuerPin) (v : c.verified .pin = true) :
    ((c.step (.deactivate f)).1.step (.read f)).2 = none := by
  simp [Card.step, h, Card.granted, v]

/-! ## Facts about the table -/

/-- PIN2 only ever protects files of ADF_USIM. -/
theorem pin2_only_under_adf :
    ∀ f ∈ accessTable,
      f.read = .pin2 ∨ f.update = .pin2 ∨ f.read = .pinOrPin2 ∨ f.update = .pinOrPin2 →
        f.dir.underTelecom = false := by decide +kernel

/-- Below DF_TELECOM every file is read with the PIN, except EF_ARR and the three ICE files,
which are read ALWAYS although clause 6.4 asks for the PIN (see AMB-3110201). -/
@[req "REQ-31102-6.4-002"]
theorem telecom_read_conditions :
    ∀ f ∈ accessTable, f.dir.underTelecom = true →
      f.read = .pin ∨
        (f.read = .alw ∧ (f.fid = some 0x6F06 ∨ f.fid = some 0x6FE0 ∨ f.fid = some 0x6FE1 ∨
          f.fid = some 0x4F21)) := by decide +kernel

/-- The files that define who the subscriber is and how the identity is concealed: IMSI, service
table, SUCI calculation information, routing indicator and SUPI in NAI form. -/
def identityFiles : List (Dir × Nat) :=
  [(.adf, 0x6F07), (.adf, 0x6F38), (.fiveGS, 0x4F07), (.fiveGS, 0x4F0A), (.fiveGS, 0x4F09)]

theorem identityFiles_described :
    ∀ p ∈ identityFiles, ∃ f ∈ accessTable, f.dir = p.1 ∧ f.fid = some p.2 := by decide +kernel

theorem identityFiles_conditions :
    ∀ f ∈ accessTable, (∃ p ∈ identityFiles, f.dir = p.1 ∧ f.fid = some p.2) →
      f.update = .adm ∧ f.read = .pin := by decide +kernel

/-- A terminal that knows PIN and PIN2 but not the administrative key cannot change the IMSI,
the service table or anything the SUCI is computed from. -/
theorem Card.identity_unchangeable (c : Card) (cmds : List FileCmd) (f : EfAccess)
    (hf : f ∈ accessTable) (hi : ∃ p ∈ identityFiles, f.dir = p.1 ∧ f.fid = some p.2)
    (v0 : c.verified .adm = false) (n : ∀ x ∈ cmds, x.NotPresenting c .adm) :
    (c.run cmds).data f = c.data f :=
  c.user_cannot_update_issuer_file cmds f (.inl (identityFiles_conditions f hf hi).1) v0 n

end FiveGLean.TS31102
