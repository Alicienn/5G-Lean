/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.OpenApiRules

/-!
# TS 29.501: version numbers across Releases, discovery and withdrawal (clauses 4.3.1.2, 4.3.1.4 to 4.3.1.6)

Complements `FiveGLean.TS29501.ApiVersion` with the rules that involve several 3GPP Releases, several
APIs in a TS, the discovery of supported versions through the NRF, and the withdrawal of versions.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## Assignment across Releases (clause 4.3.1.2) -/

/-- The version of an API in a 3GPP Release: `(release, major, minor)`. -/
abbrev ReleaseVersion := Nat × Nat × Nat

/-- A new MAJOR version after a backward incompatible change that applies to several Releases,
given the first unassigned MAJOR value, the affected Releases in increasing order, and the
Releases whose other incompatible changes require a MAJOR version of their own:

* different MAJOR versions: a new MAJOR version per Release in the order of the Releases, the lowest
  Release obtaining the first unassigned value;
* the same MAJOR version: a single new MAJOR version for all of them, but for those Releases. -/
@[req "REQ-29501-4.3.1.2-017"]
def assignNewMajor (firstUnassigned : Nat) (rels : List ReleaseVersion)
    (separate : List Nat := []) : List (Nat × Nat) :=
  if rels.all (·.2.1 == (rels.headD (0, 0, 0)).2.1) then
    rels.map (fun r => (r.1,
      if separate.contains r.1 then firstUnassigned + 1 + separate.idxOf r.1 else firstUnassigned))
  else (rels.zipIdx).map (fun (r, i) => (r.1, firstUnassigned + i))

/-- Releases with the same MAJOR version, whether or not their MINOR versions differ, share one
new MAJOR version unless a Release has to have its own. -/
@[req "REQ-29501-4.3.1.2-018" "REQ-29501-4.3.1.2-019"]
theorem same_major_single_new (n : Nat) (rels : List ReleaseVersion) (separate : List Nat)
    (hs : rels.all (·.2.1 == (rels.headD (0, 0, 0)).2.1) = true) (r : ReleaseVersion)
    (hr : r ∈ rels) (hn : r.1 ∉ separate) : (r.1, n) ∈ assignNewMajor n rels separate := by
  simp only [assignNewMajor, hs, ↓reduceIte, List.mem_map]
  exact ⟨r, hr, by simp [hn]⟩

/-- Releases sharing MAJOR and MINOR: a MINOR number is reserved for each intermediate Release and the
MINOR version is incremented by the number `n` of previous Releases. -/
@[req "REQ-29501-4.3.1.2-022"]
def minorAfterSharing (minor n : Nat) : Nat := minor + n

/-- A backward incompatible change applied to several Releases that share the MAJOR version but
have different MINOR versions: one new MAJOR version, and for each Release with its own MINOR
version a new one, `0` for the lowest, numbers being reserved for intermediate Releases. -/
@[req "REQ-29501-4.3.1.2-024"]
def minorsForReleases (newMajor : Nat) (allReleases withOwnMinor : List Nat) :
    List (Nat × Nat × Nat) :=
  let lowest := allReleases.findIdx withOwnMinor.contains
  (allReleases.zipIdx).filterMap (fun (r, i) =>
    if withOwnMinor.contains r then some (r, newMajor, i - lowest) else none)

/-- The OPERATOR-SPECIFIC field after the freeze, read strictly as "shall be present". The text also
says the additional fields "may be supplied" (REQ-29501-4.3.1.2-035), so the model of `ApiVersion`
keeps it optional and this predicate records the strict reading separately. -/
@[req "REQ-29501-4.3.1.2-034"]
def operatorFieldPresentAfterFreeze (frozen : Bool) (v : ApiVersion) : Bool := !frozen || !v.build.isEmpty

/-! ## Several APIs in a TS (clause 4.3.1.4) -/

/-- The APIs of a TS with their versions. -/
abbrev TsApis := List (String × ApiVersion)

/-- Bump the version of one API of the TS. -/
def bumpApi (apis : TsApis) (name : String) (c : Change) : TsApis :=
  apis.map (fun (n, v) => if n == name then (n, applyFrozen v c) else (n, v))

/-- A TS may specify several APIs, with different versions: a change to one API leaves the others. -/
theorem bump_other_apis_unchanged (apis : TsApis) (name other : String) (c : Change) (v : ApiVersion)
    (h : other ≠ name) (hin : (other, v) ∈ apis) : (other, v) ∈ bumpApi apis name c := by
  simp only [bumpApi, List.mem_map]
  refine ⟨(other, v), hin, ?_⟩
  simp [h]

/-! ## Discovery through the NRF (clause 4.3.1.5) -/

/-- The NF profile as far as API versions are concerned: full version numbers of the supported APIs and
the planned retirement date of the old major version. -/
structure NfProfile where
  /-- Full version numbers of the supported APIs. -/
  versions : List ApiVersion
  /-- Planned retirement date of the previous major version. -/
  retirement : Option Nat := none
  deriving DecidableEq, Repr

/-- The NRF: profiles by NF instance, and the consumers subscribed to status changes of each. -/
structure Nrf where
  /-- Profiles. -/
  profiles : List (Nat × NfProfile)
  /-- Subscriptions: `(consumer, instance)`. -/
  subscriptions : List (Nat × Nat)
  deriving Repr

/-- NRF query: the consumer retrieves the profile of a given NF instance, with the full version numbers of
the supported APIs and the planned retirement date. -/
@[req "REQ-29501-4.3.1.5-002"]
def Nrf.query (n : Nrf) (inst : Nat) : Option NfProfile := (n.profiles.find? (·.1 == inst)).map (·.2)

/-- Change a profile; the NRF notifies every consumer subscribed to that instance. -/
@[req "REQ-29501-4.3.1.5-005"]
def Nrf.update (n : Nrf) (inst : Nat) (p : NfProfile) : Nrf × List Nat :=
  ({ n with profiles := (inst, p) :: n.profiles.filter (·.1 != inst) },
   (n.subscriptions.filter (·.2 == inst)).map (·.1))

/-- The consumers notified are exactly the subscribers of the changed instance. -/
@[req "REQ-29501-4.3.1.5-005"]
theorem update_notifies_subscribers (n : Nrf) (inst c : Nat) (p : NfProfile)
    (h : (c, inst) ∈ n.subscriptions) : c ∈ (n.update inst p).2 := by
  simp only [Nrf.update, List.mem_map, List.mem_filter]
  exact ⟨(c, inst), ⟨h, by simp⟩, rfl⟩

/-- A query after an update returns the new profile. -/
theorem query_after_update (n : Nrf) (inst : Nat) (p : NfProfile) :
    (n.update inst p).1.query inst = some p := by
  simp [Nrf.update, Nrf.query]

/-- A consumer subscribes for status changes of an NF instance. -/
def Nrf.subscribe (n : Nrf) (consumer inst : Nat) : Nrf :=
  { n with subscriptions := (consumer, inst) :: n.subscriptions }

/-- A subscribed consumer is told of later changes of that instance. -/
@[req "REQ-29501-4.3.1.5-004"]
theorem subscribe_then_notified (n : Nrf) (consumer inst : Nat) (p : NfProfile) :
    consumer ∈ ((n.subscribe consumer inst).update inst p).2 :=
  update_notifies_subscribers _ inst consumer p List.mem_cons_self

def NfProfile.withRetirement (p : NfProfile) (d : Nat) : NfProfile := { p with retirement := some d }

/-- The producer may update the retirement date: a later query gives the new one. -/
@[req "REQ-29501-4.3.1.5-008"]
theorem retirement_updated (n : Nrf) (inst d : Nat) (p : NfProfile) :
    ((n.update inst (p.withRetirement d)).1.query inst).bind (·.retirement) = some d := by
  simp [query_after_update, NfProfile.withRetirement]

/-! ## Withdrawal (clause 4.3.1.6) -/

/-- API versions that are discovered not to provide the basic mandatory functionality are listed as
withdrawn in subsequent versions of the TS, from the same or previous Releases. -/
@[req "REQ-29501-4.3.1.6-001"]
def withdrawnListed (deficient : List ApiVersion) (listedWithdrawn : List ApiVersion) : Bool :=
  deficient.all listedWithdrawn.contains

end FiveGLean.TS29501
