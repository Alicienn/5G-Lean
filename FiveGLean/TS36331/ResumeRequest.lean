/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.3 and 5.3.3.3a: resuming a connection, and early data

The identity carried by `RRCConnectionResumeRequest`, what is restored for user
plane early data, and `RRCEarlyDataRequest`. The causes and the connection
request are in `RequestContents.lean`.

Not modelled: the MAC-I computation and the key derivation functions.
-/

namespace FiveGLean.TS36331.ResumeRequest

/-- `truncatedResumeID`: bits 9 to 20 and 29 to 40 from the left of the 40 bit
`resumeIdentity`. -/
@[req "REQ-36331-5.3.3.3-012"]
def truncated (resumeId : Nat) : Nat :=
  resumeId / 2 ^ 20 % 2 ^ 12 * 2 ^ 12 + resumeId % 2 ^ 12

theorem truncated_fits (i : Nat) : truncated i < 2 ^ 24 := by
  unfold truncated
  omega

/-- The stored identities. -/
structure Stored where
  resumeId : Nat
  fullIRnti : Nat
  shortIRnti : Nat
  deriving Repr, DecidableEq

/-- The identity field of the request. -/
inductive Identity
  | fullIRnti (v : Nat)
  | resumeId (v : Nat)
  | shortIRnti (v : Nat)
  | truncatedResumeId (v : Nat)
  deriving Repr, DecidableEq

/-- From suspension: the long form for NB-IoT, early data, PUR or
`useFullResumeID`; BL and CE UEs on 5GC use I-RNTIs. -/
@[req "REQ-36331-5.3.3.3-009" "REQ-36331-5.3.3.3-010" "REQ-36331-5.3.3.3-011"]
def suspendedIdentity (nbIot upEdt pur useFullResumeId bl5gc : Bool) (s : Stored) : Identity :=
  match nbIot || upEdt || pur || useFullResumeId, bl5gc with
  | true, true => .fullIRnti s.fullIRnti
  | true, false => .resumeId s.resumeId
  | false, true => .shortIRnti s.shortIRnti
  | false, false => .truncatedResumeId (truncated s.resumeId)

/-- From RRC_INACTIVE. -/
@[req "REQ-36331-5.3.3.3-023" "REQ-36331-5.3.3.3-024"]
def inactiveIdentity (useFull : Bool) (s : Stored) : Identity :=
  if useFull then .fullIRnti s.fullIRnti else .shortIRnti s.shortIRnti

/-- What the UE does with the bearers for user plane early data. -/
structure Bearers where
  /-- The PDCP state is restored and PDCP re-established for all SRBs and DRBs. -/
  pdcpReestablished : Bool
  allResumed : Bool
  /-- The header compression context continues, else it is reset. -/
  rohcContinued : Bool
  deriving Repr, DecidableEq

/-- UP-EDT or PUR after early security reactivation restores and resumes all
bearers; the header compression context continues only with `drb-ContinueROHC`
in the same cell. -/
@[req "REQ-36331-5.3.3.3-080" "REQ-36331-5.3.3.3-082" "REQ-36331-5.3.3.3-084"
  "REQ-36331-5.3.3.3-085"]
def restore (upEdt pur continueRohc sameCell : Bool) : Bearers :=
  if upEdt || pur then ⟨true, true, continueRohc && sameCell⟩ else ⟨false, false, false⟩

/-- `RRCEarlyDataRequest`. -/
structure EarlyData where
  sTmsi : Option Nat
  ng5gSTmsi : Option Nat
  cause : Nat
  nas : List UInt8
  deriving Repr, DecidableEq

/-- The S-TMSI is preferred over the 5G one. -/
@[req "REQ-36331-5.3.3.3-043" "REQ-36331-5.3.3.3-044" "REQ-36331-5.3.3.3-045"]
def earlyData (sTmsi ng5g : Option Nat) (cause : Nat) (nas : List UInt8) : EarlyData :=
  ⟨sTmsi, if sTmsi.isSome then none else ng5g, cause, nas⟩

/-- At most one temporary identity is sent. -/
theorem one_identity (a b : Option Nat) (c : Nat) (n : List UInt8) :
    (earlyData a b c n).sTmsi = none ∨ (earlyData a b c n).ng5gSTmsi = none := by
  cases a <;> simp [earlyData]

/-- The request that lower layers cancel early data for. -/
inductive Cancelled
  | earlyDataRequest
  /-- A resume request for early data on EPC; `nonEdtGrant` says that the
  fallback is due to the random access response grant not being for early
  data. -/
  | resumeEpc (nonEdtGrant : Bool)
  deriving Repr, DecidableEq

/-- The next message after a cancellation. -/
inductive Next
  | connectionRequest
  | resumeRequest
  deriving Repr, DecidableEq

/-- What follows a cancellation. -/
structure Fallback where
  /-- T300 is started or restarted. -/
  startT300 : Bool
  /-- The actions of clause 5.3.3.9a are performed. -/
  resumeFallback : Bool
  /-- The message whose transmission is initiated, if any. -/
  next : Option Next
  deriving Repr, DecidableEq

/-- The fallback after lower layers cancel early data. -/
@[req "REQ-36331-5.3.3.3-053" "REQ-36331-5.3.3.3-054" "REQ-36331-5.3.3.3-055"
  "REQ-36331-5.3.3.3-056"]
def onEdtCancelled : Cancelled → Fallback
  | .earlyDataRequest => ⟨true, false, some .connectionRequest⟩
  | .resumeEpc false => ⟨true, true, some .resumeRequest⟩
  | .resumeEpc true => ⟨true, false, none⟩

/-- The stored `pur-Config` updates on indications from lower layers. -/
structure Pur where
  repetitions : Nat
  referenceRsrp : Int
  deriving Repr, DecidableEq

/-- A repetition adjustment updates the count; a timing advance adjustment
moves the reference RSRP when a change threshold is configured. -/
@[req "REQ-36331-5.3.3.3-058" "REQ-36331-5.3.3.3-059"]
def purUpdate (p : Pur) (repetitions : Option Nat) (thresholdConfigured taAdjusted : Bool)
    (servingRsrp : Int) : Pur :=
  { repetitions := repetitions.getD p.repetitions
    referenceRsrp :=
      if thresholdConfigured && taAdjusted then servingRsrp else p.referenceRsrp }

end FiveGLean.TS36331.ResumeRequest
