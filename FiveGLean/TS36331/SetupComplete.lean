/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.4: fallback from resume and `RRCConnectionSetupComplete`

What the UE drops when `RRCConnectionSetup` answers a resume request, and the
identities it reports in `RRCConnectionSetupComplete`. Timers and availability
indications are in `ConnectionSetup.lean`.

Not modelled: the RLF report times and the NB-IoT only fields.
-/

namespace FiveGLean.TS36331.SetupComplete

/-- What the request answered by `RRCConnectionSetup` was. -/
inductive Request where
  | connection
  /-- `RRCConnectionResumeRequest` from a suspended connection. -/
  | resumeSuspended
  /-- The same, for a BL UE or a UE in CE connected to 5GC. -/
  | resumeSuspendedCe5gc
  /-- From RRC_INACTIVE. -/
  | resumeInactive
  /-- Early data or transmission using PUR. -/
  | earlyData
  deriving Repr, DecidableEq

/-- The parts of the UE context that a fallback may drop. -/
structure Context where
  securityContext : Bool := true
  /-- Radio resources of the bearers other than SRB0. -/
  radioBearers : Bool := true
  asContext : Bool := true
  nextHopChainingCount : Bool := true
  drbContinueRohc : Bool := true
  inactiveContext : Bool := true
  inactiveConfig : Bool := true
  t380 : Bool := true
  /-- SRB1 uses the default NR PDCP configuration. -/
  nrPdcpSrb1 : Bool := false
  /-- Upper layers were told that the connection fell back. -/
  fallbackIndicated : Bool := false
  deriving Repr, DecidableEq

/-- Fallback of a suspended connection outside 5GC coverage enhancement. -/
@[req "REQ-36331-5.3.3.4-002" "REQ-36331-5.3.3.4-003" "REQ-36331-5.3.3.4-004" "REQ-36331-5.3.3.4-005"]
def fallbackSuspended (c : Context) (earlyReactivation : Bool) : Context :=
  { c with
    securityContext := c.securityContext && !earlyReactivation
    radioBearers := false, asContext := false, nextHopChainingCount := false
    drbContinueRohc := false, fallbackIndicated := true }

/-- From RRC_INACTIVE the Inactive context and T380 go. -/
@[req "REQ-36331-5.3.3.4-006" "REQ-36331-5.3.3.4-007" "REQ-36331-5.3.3.4-008"]
def leaveInactive (c : Context) : Context :=
  { c with t380 := false, inactiveContext := false, inactiveConfig := false }

/-- From RRC_INACTIVE, or a suspended BL or CE UE on 5GC: security, bearers
and configuration are released and SRB1 takes the default NR PDCP. -/
@[req "REQ-36331-5.3.3.4-010" "REQ-36331-5.3.3.4-011" "REQ-36331-5.3.3.4-013"
  "REQ-36331-5.3.3.4-014"]
def releaseAll (c : Context) : Context :=
  { c with securityContext := false, radioBearers := false, nrPdcpSrb1 := true,
           fallbackIndicated := true }

/-- The context after the fallback part of the procedure. -/
@[req "REQ-36331-5.3.3.4-009" "REQ-36331-5.3.3.4-015"]
def fallback (r : Request) (earlyReactivation : Bool) (c : Context) : Context :=
  match r with
  | .connection | .earlyData => c
  | .resumeSuspended => fallbackSuspended c earlyReactivation
  | .resumeSuspendedCe5gc =>
    releaseAll { c with asContext := false, nextHopChainingCount := false,
                        drbContinueRohc := false }
  | .resumeInactive => releaseAll (leaveInactive c)

/-- After a resume from inactive the Inactive context is gone. -/
theorem inactive_discarded (e : Bool) (c : Context) :
    (fallback .resumeInactive e c).inactiveContext = false ∧
      (fallback .resumeInactive e c).securityContext = false := by
  simp [fallback, releaseAll, leaveInactive]

/-- Early data and PUR responses start the time alignment timer. -/
@[req "REQ-36331-5.3.3.4-016"]
def startTimeAlignment (r : Request) : Bool := r == .earlyData

/-- A registered MME or AMF given by upper layers. -/
structure Registered where
  plmn : Nat
  group : Nat
  code : Nat
  guamiType : Nat
  deriving Repr, DecidableEq

/-- What upper layers provide. -/
structure Upper where
  sTmsi : Option Nat := none
  fiveGSTmsi : Option Nat := none
  selectedPlmn : Nat := 0
  mme : Option Registered := none
  amf : Option Registered := none
  slices : List Nat := []
  nas : List UInt8 := []
  deriving Repr, DecidableEq

/-- The identity fields of the complete message. -/
structure Identity where
  sTmsi : Option Nat := none
  /-- `ng-5G-S-TMSI`, sent by an NB-IoT UE answering a resume request. -/
  ng5gSTmsi : Option Nat := none
  /-- `ng-5G-S-TMSI-Bits`: the whole identity, or its 8 leftmost bits. -/
  ng5gSTmsiBits : Option (Nat ⊕ Nat) := none
  deriving Repr, DecidableEq

/-- The 8 leftmost bits of the 48 bit 5G-S-TMSI. -/
def part2 (s : Nat) : Nat := s / 2 ^ 40

/-- After a resume request the S-TMSI is preferred and a 5G-S-TMSI is sent
whole; after a connection request only its second part is sent, which NB-IoT
does not do. -/
@[req "REQ-36331-5.3.3.4-047" "REQ-36331-5.3.3.4-049" "REQ-36331-5.3.3.4-050"]
def identity (afterResume nbIot : Bool) (u : Upper) : Identity :=
  if afterResume then
    match u.sTmsi with
    | some s => { sTmsi := some s }
    | none =>
      if nbIot then { ng5gSTmsi := u.fiveGSTmsi }
      else { ng5gSTmsiBits := u.fiveGSTmsi.map .inl }
  else if nbIot then {}
  else { ng5gSTmsiBits := u.fiveGSTmsi.map fun s => .inr (part2 s) }

/-- `registeredMME` or `registeredAMF`: the PLMN identity only when it differs
from the selected one. -/
structure Report where
  plmn : Option Nat
  group : Nat
  code : Nat
  guamiType : Nat
  deriving Repr, DecidableEq

/-- Build the registration report. -/
@[req "REQ-36331-5.3.3.4-052" "REQ-36331-5.3.3.4-053" "REQ-36331-5.3.3.4-054"]
def registered (selected : Nat) (r : Registered) : Report :=
  ⟨if r.plmn = selected then none else some r.plmn, r.group, r.code, r.guamiType⟩

/-- `registeredAMF`, with the PLMN identity under the same rule. -/
@[req "REQ-36331-5.3.3.4-055" "REQ-36331-5.3.3.4-056" "REQ-36331-5.3.3.4-057"]
def registeredAmf (selected : Nat) (r : Registered) : Report := registered selected r

/-- `RRCConnectionSetupComplete`. -/
structure Complete where
  identity : Identity
  selectedPlmn : Nat
  mme : Option Report
  amf : Option Report
  slices : List Nat
  nas : List UInt8
  deriving Repr, DecidableEq

/-- Assemble the message. An early data request carries the NAS message itself,
so the field is empty. -/
@[req "REQ-36331-5.3.3.4-051" "REQ-36331-5.3.3.4-058" "REQ-36331-5.3.3.4-064"
  "REQ-36331-5.3.3.4-065"]
def complete (r : Request) (nbIot : Bool) (u : Upper) : Complete :=
  { identity := identity (r != .connection && r != .earlyData) nbIot u
    selectedPlmn := u.selectedPlmn
    mme := u.mme.map (registered u.selectedPlmn)
    amf := u.amf.map (registeredAmf u.selectedPlmn)
    slices := u.slices
    nas := if r = .earlyData then [] else u.nas }

/-- The PLMN identity of the registered node is sent only when informative. -/
theorem plmn_informative (s : Nat) (r : Registered) (p : Nat)
    (h : (registered s r).plmn = some p) : p ≠ s := by
  unfold registered at h
  dsimp at h
  split at h
  · cases h
  · next hne => cases h; exact hne

end FiveGLean.TS36331.SetupComplete
