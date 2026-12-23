/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.518: EBI Assignment service operation (clause 5.2.2.6)

The AMF keeps, for one UE, the EPS bearer identities it has assigned. A request
releases identities first, then updates ARPs, then assigns new ones.
-/

namespace FiveGLean.TS29518.Ebi

open FiveGLean.Spec

/-- What the allocation rules look at in a PDU session. -/
structure Session where
  multiAccess : Bool
  via3gpp : Bool
  sscMode : Nat
  eps : Bool
  withN26 : Bool

/-- A QoS flow of a session. -/
structure Flow where
  gbr : Bool
  onlyNon3gpp : Bool

/-- Whether EBI allocation applies to a flow of a session. -/
@[req "REQ-29518-5.2.2.6.1-001" "REQ-29518-5.2.2.6.1-002" "REQ-29518-5.2.2.6.1-003"]
def applies (s : Session) (f : Flow) : Bool :=
  s.sscMode == 1 && s.eps && s.withN26 &&
    (if s.multiAccess then !f.onlyNon3gpp else s.via3gpp)

@[req "REQ-29518-5.2.2.6.1-004" "REQ-29518-5.2.2.6.1-005" "REQ-29518-5.2.2.6.1-008"]
theorem not_applies_without_n26_or_ssc1 (s : Session) (f : Flow)
    (h : s.withN26 = false ∨ s.sscMode ≠ 1) : applies s f = false := by
  rcases h with h | h <;> simp [applies, h]

@[req "REQ-29518-5.2.2.6.1-006" "REQ-29518-5.2.2.6.1-007"]
theorem not_applies_non3gpp (s : Session) (f : Flow)
    (h : (s.multiAccess = false ∧ s.via3gpp = false) ∨
      (s.multiAccess = true ∧ f.onlyNon3gpp = true)) : applies s f = false := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [applies, h₁, h₂]

/-- An assigned EPS bearer identity. A smaller `arp` is a higher priority. -/
structure Assigned where
  psi : Nat
  ebi : Nat
  arp : Nat
  deriving DecidableEq, Repr

/-- The request of `assign-ebi` on an individual `ueContext` resource. -/
structure Request where
  psi : Nat
  arps : List Nat
  released : List Nat := []
  modified : List (Nat × Nat) := []

structure Response where
  assigned : List (Nat × Nat)
  failed : List Nat
  released : List Nat
  modified : List Nat
  deriving DecidableEq, Repr

/-- Release the requested identities of the session. -/
@[req "REQ-29518-5.2.2.6.1-017"]
def release (r : Request) (s : List Assigned) : List Assigned :=
  s.filter fun a => !(a.psi == r.psi && r.released.contains a.ebi)

/-- Store the new ARP of the modified identities under the session. -/
@[req "REQ-29518-5.2.2.6.1-012" "REQ-29518-5.2.2.6.1-020"]
def modify (r : Request) (s : List Assigned) : List Assigned :=
  s.map fun a =>
    if a.psi == r.psi then
      match r.modified.lookup a.ebi with
      | some arp => { a with arp := arp }
      | none => a
    else a

/-- Identities of the pool not yet in use. -/
def free (pool : List Nat) (s : List Assigned) : List Nat :=
  pool.filter fun e => !s.any (·.ebi == e)

/-- Assign one free identity per ARP, in the order given, while any is left. -/
@[req "REQ-29518-5.2.2.6.1-011" "REQ-29518-5.2.2.6.1-013" "REQ-29518-5.2.2.6.1-015"]
def assign (psi : Nat) : List Nat → List Nat → List (Nat × Nat) × List Nat
  | [], _ => ([], [])
  | arp :: arps, [] => ([], arp :: arps)
  | arp :: arps, e :: free =>
    let r := assign psi arps free
    ((e, arp) :: r.1, r.2)

/-- The operation without revocation: release, then modify, then assign by
priority. Revocation under a local policy (REQ-29518-5.2.2.6.1-014) is left to
`revoke`. -/
@[req "REQ-29518-5.2.2.6.1-016" "REQ-29518-5.2.2.6.1-018" "REQ-29518-5.2.2.6.1-019"
  "REQ-29518-5.2.2.6.1-021"]
def step (pool : List Nat) (s : List Assigned) (r : Request) : List Assigned × Response :=
  let s₁ := modify r (release r s)
  let a := assign r.psi (r.arps.mergeSort (fun x y => x ≤ y)) (free pool s₁)
  (s₁ ++ a.1.map fun p => ⟨r.psi, p.1, p.2⟩,
   { assigned := a.1, failed := a.2,
     released := (s.filter fun x => x.psi == r.psi && r.released.contains x.ebi).map (·.ebi),
     modified := r.modified.map Prod.fst })

/-- The AMF may revoke identities of lower priority than `arp` to make room; the
local policy chooses whether it does. -/
@[req "REQ-29518-5.2.2.6.1-014"]
def revoke (policy : Bool) (arp : Nat) (s : List Assigned) : List Assigned × List Nat :=
  if policy then
    (s.filter (fun a => a.arp ≤ arp), (s.filter (fun a => !(a.arp ≤ arp))).map (·.ebi))
  else (s, [])

/-- The custom operation the consumer invokes, on the UE context identified by
the SUPI or the PEI. -/
@[req "REQ-29518-5.2.2.6.1-009" "REQ-29518-5.2.2.6.1-010"]
def requestPath (ueContextId : String) : String :=
  "/ue-contexts/" ++ ueContextId ++ "/assign-ebi"

@[req "REQ-29518-5.2.2.6.1-010"]
def ueContextIdOk (id : String) : Bool :=
  id.startsWith "imsi-" || id.startsWith "nai-" || id.startsWith "imei-" ||
    id.startsWith "imeisv-"

/-- The body of a 4xx/5xx answer (`AssignEbiError`). -/
@[req "REQ-29518-5.2.2.6.1-023"]
structure AssignEbiError where
  cause : String
  failedArps : List Nat

/-- A failure reports the cause and the ARPs for which assignment failed. -/
@[req "REQ-29518-5.2.2.6.1-022" "REQ-29518-5.2.2.6.1-024" "REQ-29518-5.2.2.6.1-025"]
def failure (cause : String) (r : Request) : AssignEbiError := ⟨cause, r.arps⟩

theorem assign_length (psi : Nat) : ∀ arps free : List Nat,
    (assign psi arps free).1.length + (assign psi arps free).2.length = arps.length
  | [], _ => rfl
  | _ :: _, [] => by simp [assign]
  | _ :: arps, _ :: free => by
    have := assign_length psi arps free
    simp [assign]; omega

theorem assign_sublist (psi : Nat) : ∀ arps free : List Nat,
    ((assign psi arps free).1.map Prod.fst).Sublist free
  | [], _ => by simp [assign]
  | _ :: _, [] => by simp [assign]
  | _ :: arps, e :: free => by
    simpa [assign] using assign_sublist psi arps free

/-- Every assigned identity was free. -/
theorem assigned_were_free (pool : List Nat) (s : List Assigned) (r : Request) (e : Nat)
    (h : e ∈ (step pool s r).2.assigned.map Prod.fst) :
    e ∈ free pool (modify r (release r s)) :=
  (assign_sublist _ _ _).subset h

/-- Each requested ARP is either served or reported as failed. -/
theorem assigned_add_failed (pool : List Nat) (s : List Assigned) (r : Request) :
    (step pool s r).2.assigned.length + (step pool s r).2.failed.length = r.arps.length := by
  simp only [step]
  rw [assign_length, List.length_mergeSort]

end FiveGLean.TS29518.Ebi
