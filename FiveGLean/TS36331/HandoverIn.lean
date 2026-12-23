/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.4.2.3: handover to E-UTRA

`RRCConnectionReconfiguration` received as a handover into E-UTRA: what happens
to the source configuration, which PDCP the SRBs get and where the keys come from
for each `handoverType`.

Not modelled: the key derivation functions and the default configurations.
-/

namespace FiveGLean.TS36331.HandoverIn

/-- `handoverType` of `securityConfigHO`; `interRat` when it is absent. -/
inductive HandoverType
  | fivegcToEpc
  | intra5gc
  | epcTo5gc
  | interRat
  deriving Repr, DecidableEq

/-- What becomes of the source configuration. -/
structure SourceConfig where
  sdapPdcpKept : Bool
  dedicatedKept : Bool
  commonKept : Bool
  deriving Repr, DecidableEq

/-- The dedicated configurations of the source. -/
inductive Dedicated
  | mcgCRnti
  | sdap
  | pdcp
  | rlc
  | logicalChannels
  | loggedMeasConfig
  deriving Repr, DecidableEq

/-- With `fullConfig` from E-UTRA only the MCG C-RNTI survives. -/
@[req "REQ-36331-5.4.2.3-003"]
def keptDedicated (fullConfig fromEutra : Bool) (d : Dedicated) : Bool :=
  !(fullConfig && fromEutra) || d == .mcgCRnti

/-- Delta signalling on 5GC keeps SDAP and PDCP; `fullConfig` from E-UTRA
releases all dedicated (except the MCG C-RNTI) and common configuration. -/
@[req "REQ-36331-5.4.2.3-002" "REQ-36331-5.4.2.3-004"]
def source (fullConfig on5gc fromEutra : Bool) : SourceConfig :=
  let release := fullConfig && fromEutra
  { sdapPdcpKept := !fullConfig && on5gc, dedicatedKept := !release, commonKept := !release }

/-- The PDCP of an SRB after a `fullConfig` handover. -/
inductive Pdcp
  /-- Released and established with E-UTRA PDCP. -/
  | eutra
  /-- Released and established with NR PDCP with the default configuration of
  TS 38.331 clause 9.2.1. -/
  | nrDefault
  | unchanged
  deriving Repr, DecidableEq

/-- On a `fullConfig` handover from E-UTRA, `fivegc-ToEPC` releases to E-UTRA
PDCP and `epc-To5GC` to NR PDCP. -/
@[req "REQ-36331-5.4.2.3-008" "REQ-36331-5.4.2.3-009"]
def srbPdcp (fullConfig fromEutra : Bool) (t : HandoverType) : Pdcp :=
  if fullConfig && fromEutra then
    match t with
    | .fivegcToEpc => .eutra
    | .epcTo5gc => .nrDefault
    | .intra5gc | .interRat => .unchanged
  else .unchanged

/-- The source of `KeNB`. -/
inductive KeNbSource
  | mappedKasme
  | kamf
  | chaining (ncc : Nat)
  | interworking
  | nasSecurityParam
  deriving Repr, DecidableEq

/-- The key handling and what goes up to NAS. -/
structure Keys where
  source : KeNbSource
  storedNcc : Option Nat := none
  nasToUpper : Bool := false
  cnChangeIndicated : Bool := false
  deriving Repr, DecidableEq

/-- From 5GC to EPC: the mapped `KASME`, the chaining count stored and the core
network change indicated. -/
@[req "REQ-36331-5.4.2.3-021" "REQ-36331-5.4.2.3-022" "REQ-36331-5.4.2.3-023"]
def keysToEpc (t : HandoverType) (ncc : Nat) : Option Keys :=
  if t = .fivegcToEpc then some ⟨.mappedKasme, some ncc, false, true⟩ else none

/-- Within 5GC: `KAMF` and the NAS container with a key change, else chaining;
the chaining count is stored in both cases. -/
@[req "REQ-36331-5.4.2.3-024" "REQ-36331-5.4.2.3-025" "REQ-36331-5.4.2.3-026"
  "REQ-36331-5.4.2.3-027"]
def keysIntra5gc (t : HandoverType) (keyChange nasContainer : Bool) (ncc : Nat) :
    Option Keys :=
  if t ≠ .intra5gc then none
  else if keyChange then some ⟨.kamf, some ncc, nasContainer, false⟩
  else some ⟨.chaining ncc, some ncc, false, false⟩

/-- The keys for each handover type: into 5GC or from another RAT the NAS
container or security parameter goes up. -/
@[req "REQ-36331-5.4.2.3-028" "REQ-36331-5.4.2.3-029" "REQ-36331-5.4.2.3-030"]
def keys (t : HandoverType) (keyChange nasContainer : Bool) (ncc : Nat) : Keys :=
  match t with
  | .fivegcToEpc => (keysToEpc t ncc).getD ⟨.mappedKasme, some ncc, false, true⟩
  | .intra5gc =>
    (keysIntra5gc t keyChange nasContainer ncc).getD ⟨.chaining ncc, some ncc, false, false⟩
  | .epcTo5gc => ⟨.interworking, none, true, false⟩
  | .interRat => ⟨.nasSecurityParam, none, true, false⟩

/-- Intra 5GC the chaining count is stored whichever key is used, and a key
change takes `KAMF`. -/
theorem intra5gc_stores (b c : Bool) (n : Nat) :
    (keys .intra5gc b c n).storedNcc = some n ∧
      ((keys .intra5gc b c n).source = if b then .kamf else .chaining n) := by
  cases b <;> simp [keys, keysIntra5gc]

/-- Into EPC or 5GC the NAS container or security parameter goes up. -/
theorem nas_forwarded (b c : Bool) (n : Nat) :
    (keys .epcTo5gc b c n).nasToUpper = true ∧ (keys .interRat b c n).nasToUpper = true :=
  ⟨rfl, rfl⟩

/-- An access stratum key. -/
inductive AsKey
  | rrcInt
  | rrcEnc
  | upEnc
  | upInt
  deriving Repr, DecidableEq

/-- The keys derived from `KeNB`; `KUPint` only when the UE has user plane
integrity protection. -/
@[req "REQ-36331-5.4.2.3-034" "REQ-36331-5.4.2.3-032" "REQ-36331-5.4.2.3-033"]
def derived (upIntegrity : Bool) : List AsKey :=
  [.rrcInt, .rrcEnc, .upEnc] ++ (if upIntegrity then [.upInt] else [])

/-- Integrity and ciphering start at once for `fivegc-ToEPC` and inter-RAT. -/
@[req "REQ-36331-5.4.2.3-039" "REQ-36331-5.4.2.3-040"]
def startAsImmediately : HandoverType → Bool
  | .fivegcToEpc | .interRat => true
  | .intra5gc | .epcTo5gc => false

/-- State at the end of the random access. -/
structure Done where
  running : List Nat
  appliedSfnParts : Bool
  connected : Bool
  deriving Repr, DecidableEq

/-- Random access success stops T304 and ends the procedure connected. -/
@[req "REQ-36331-5.4.2.3-058" "REQ-36331-5.4.2.3-060" "REQ-36331-5.4.2.3-061"]
def onRandomAccess (running : List Nat) (sfnKnown : Bool) : Done :=
  ⟨running.filter (· != 304), sfnKnown, true⟩

theorem t304_stopped (r : List Nat) (b : Bool) : 304 ∉ (onRandomAccess r b).running := by
  simp [onRandomAccess]

end FiveGLean.TS36331.HandoverIn
