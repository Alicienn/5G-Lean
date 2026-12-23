/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Transparent containers of S1 handover and SRVCC (clause 8.4.1.2)

Which encoding the Source to Target and Target to Source containers use depends on the target
system and on the SRVCC HO Indication.
-/

namespace FiveGLean.TS36413

/-- The target system of a handover from E-UTRAN. -/
inductive TargetSystem where
  | eutran
  | utran
  /-- GERAN (A/Gb mode), with or without DTM handover support. -/
  | geran (dtmHo : Bool)
  | ngran
  deriving DecidableEq, Repr

/-- The `SRVCC HO Indication` IE. -/
inductive SrvccIndication where
  | csOnly
  | psAndCs
  deriving DecidableEq, Repr

/-- The definition by which a container is encoded. -/
inductive ContainerFormat where
  | sourceEnbToTargetEnb
  | sourceRncToTargetRnc
  | sourceBssToTargetBss
  | oldBssToNewBss
  | sourceNgranToTargetNgran
  | targetEnbToSourceEnb
  | targetRncToSourceRnc
  | targetBssToSourceBss
  | targetNgranToSourceNgran
  | layer3Information
  deriving DecidableEq, Repr

/-- The containers of a HANDOVER REQUIRED or HANDOVER COMMAND message. -/
structure Containers where
  primary : ContainerFormat
  secondary : Option ContainerFormat := none
  /-- The `UE History Information` IE is included in the RNC container. -/
  ueHistoryInRncContainer : Bool := false
  deriving DecidableEq, Repr

/-- The containers of HANDOVER REQUIRED without SRVCC. -/
@[req "REQ-36413-8.4.1.2-004" "REQ-36413-8.4.1.2-006" "REQ-36413-8.4.1.2-007"]
def requiredContainers : TargetSystem → Containers
  | .eutran => { primary := .sourceEnbToTargetEnb }
  | .utran => { primary := .sourceRncToTargetRnc, ueHistoryInRncContainer := true }
  | .geran _ => { primary := .sourceBssToTargetBss }
  | .ngran => { primary := .sourceNgranToTargetNgran }

@[req "REQ-36413-8.4.1.2-005" "REQ-36413-8.4.1.2-003"]
theorem utran_history_included :
    (requiredContainers .utran).primary = .sourceRncToTargetRnc ∧
      (requiredContainers .utran).ueHistoryInRncContainer = true := ⟨rfl, rfl⟩

/-- The containers of HANDOVER REQUIRED when SRVCC is performed (`none`: the target system is
not reachable by SRVCC in this mode). -/
@[req "REQ-36413-8.4.1.2-028" "REQ-36413-8.4.1.2-034"]
def requiredSrvccContainers : SrvccIndication → TargetSystem → Option Containers
  | .csOnly, .geran _ => some { primary := .oldBssToNewBss }
  | .csOnly, .utran =>
    some { primary := .sourceRncToTargetRnc, ueHistoryInRncContainer := true }
  | .psAndCs, .geran true =>
    some { primary := .sourceBssToTargetBss, secondary := some .oldBssToNewBss }
  | .psAndCs, .utran =>
    some { primary := .sourceRncToTargetRnc, ueHistoryInRncContainer := true }
  | _, _ => none

/-- Circuit switched only: GERAN uses the old BSS to new BSS information and UTRAN the RNC
container with the UE history; no secondary container. -/
@[req "REQ-36413-8.4.1.2-029" "REQ-36413-8.4.1.2-030"
  "REQ-36413-8.4.1.2-031" "REQ-36413-8.4.1.2-032"]
theorem cs_only_containers (d : Bool) :
    requiredSrvccContainers .csOnly (.geran d) = some { primary := .oldBssToNewBss } ∧
    requiredSrvccContainers .csOnly .utran =
      some { primary := .sourceRncToTargetRnc, ueHistoryInRncContainer := true } := ⟨rfl, rfl⟩

/-- PS and CS: GERAN with DTM handover support uses both containers, UTRAN only the RNC one. -/
@[req "REQ-36413-8.4.1.2-035" "REQ-36413-8.4.1.2-036"
  "REQ-36413-8.4.1.2-037" "REQ-36413-8.4.1.2-038"]
theorem ps_cs_containers :
    requiredSrvccContainers .psAndCs (.geran true) =
      some { primary := .sourceBssToTargetBss, secondary := some .oldBssToNewBss } ∧
    requiredSrvccContainers .psAndCs .utran =
      some { primary := .sourceRncToTargetRnc, ueHistoryInRncContainer := true } := ⟨rfl, rfl⟩

/-- A secondary container is used exactly for PS and CS towards GERAN. -/
@[req "REQ-36413-8.4.1.2-033" "REQ-36413-8.4.1.2-039"]
theorem secondary_iff (i : SrvccIndication) (t : TargetSystem) (c : Containers)
    (h : requiredSrvccContainers i t = some c) :
    c.secondary.isSome ↔ i = .psAndCs ∧ t = .geran true := by
  cases i <;> cases t with
  | geran d => cases d <;> simp [requiredSrvccContainers] at h ⊢ <;> subst h <;> simp
  | eutran => simp [requiredSrvccContainers] at h
  | ngran => simp [requiredSrvccContainers] at h
  | utran => simp [requiredSrvccContainers] at h; subst h; simp

/-- The containers of HANDOVER COMMAND without SRVCC. -/
@[req "REQ-36413-8.4.1.2-010" "REQ-36413-8.4.1.2-011"
  "REQ-36413-8.4.1.2-012" "REQ-36413-8.4.1.2-013"]
def commandContainers : TargetSystem → Containers
  | .eutran => { primary := .targetEnbToSourceEnb }
  | .utran => { primary := .targetRncToSourceRnc }
  | .geran _ => { primary := .targetBssToSourceBss }
  | .ngran => { primary := .targetNgranToSourceNgran }

/-- The domains in which the preparation succeeded. -/
structure PreparationSuccess where
  cs : Bool
  ps : Bool
  deriving DecidableEq, Repr

/-- The containers the MME puts into HANDOVER COMMAND when SRVCC is performed. `none`: the
preparation is not successful. -/
@[req "REQ-36413-8.4.1.2-040" "REQ-36413-8.4.1.2-045" "REQ-36413-8.4.1.2-050"]
def commandSrvccContainers (i : SrvccIndication) (t : TargetSystem) (s : PreparationSuccess) :
    Option Containers :=
  if !s.cs then none
  else match i, t with
    | .csOnly, .geran _ => some { primary := .layer3Information }
    | .csOnly, .utran => some { primary := .targetRncToSourceRnc }
    | .psAndCs, .geran true =>
      some { primary := .layer3Information,
             secondary := if s.ps then some .targetBssToSourceBss else none }
    | .psAndCs, .utran => some { primary := .targetRncToSourceRnc }
    | _, _ => none

@[req "REQ-36413-8.4.1.2-041" "REQ-36413-8.4.1.2-042"
  "REQ-36413-8.4.1.2-043" "REQ-36413-8.4.1.2-044"]
theorem cs_only_command (d ps : Bool) :
    commandSrvccContainers .csOnly (.geran d) ⟨true, ps⟩ =
      some { primary := .layer3Information } ∧
    commandSrvccContainers .csOnly .utran ⟨true, ps⟩ =
      some { primary := .targetRncToSourceRnc } := ⟨rfl, rfl⟩

@[req "REQ-36413-8.4.1.2-046" "REQ-36413-8.4.1.2-047"
  "REQ-36413-8.4.1.2-048" "REQ-36413-8.4.1.2-049"]
theorem ps_cs_geran_command :
    commandSrvccContainers .psAndCs (.geran true) ⟨true, true⟩ =
      some { primary := .layer3Information, secondary := some .targetBssToSourceBss } ∧
    commandSrvccContainers .psAndCs (.geran true) ⟨true, false⟩ =
      some { primary := .layer3Information } := ⟨rfl, rfl⟩

/-- Towards UTRAN the preparation is successful as soon as the CS domain succeeded. -/
@[req "REQ-36413-8.4.1.2-051" "REQ-36413-8.4.1.2-052"]
theorem ps_cs_utran_command (ps : Bool) :
    commandSrvccContainers .psAndCs .utran ⟨true, ps⟩ =
      some { primary := .targetRncToSourceRnc } := rfl

/-! ## The SRVCC HO Indication chosen by the source eNB -/

/-- The radio capabilities that decide the indication. -/
structure SrvccSupport where
  targetDtm : Bool := true
  targetDtmHo : Bool := true
  targetPsHo : Bool := true
  ueDtm : Bool := true
  deriving DecidableEq, Repr

/-- The indication and whether `PS Service Not Available` is set. -/
@[req "REQ-36413-8.4.1.2-022" "REQ-36413-8.4.1.2-023"
  "REQ-36413-8.4.1.2-024" "REQ-36413-8.4.1.2-025"]
def srvccIndication (geranTarget : Bool) (s : SrvccSupport) : SrvccIndication × Bool :=
  if geranTarget then
    if !s.targetDtm || !s.ueDtm then (.csOnly, true)
    else if !s.targetDtmHo then (.csOnly, false)
    else (.psAndCs, false)
  else if !s.targetPsHo then (.csOnly, false)
  else (.psAndCs, false)

theorem ps_and_cs_iff (g : Bool) (s : SrvccSupport) :
    (srvccIndication g s).1 = .psAndCs ↔
      (g = true ∧ s.targetDtm = true ∧ s.ueDtm = true ∧ s.targetDtmHo = true) ∨
      (g = false ∧ s.targetPsHo = true) := by
  rcases s with ⟨a, b, c, d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [srvccIndication]

/-- The SRVCC HO Indication is included when SRVCC is needed. -/
@[req "REQ-36413-8.4.1.2-021"]
def includedSrvcc (needed : Bool) (i : SrvccIndication) : Option SrvccIndication :=
  if needed then some i else none

/-! ## The Target ID -/

/-- What identifies the target in the `Target ID` IE. -/
inductive TargetId where
  | enb (globalEnbId : Nat)
  | rnc (rncId : Nat) (routingAreaCode : Option Nat)
  | cgi (cellId : Nat) (routingAreaCode : Option Nat)
  | ngranNode (nodeId : Nat)
  deriving DecidableEq, Repr

/-- The Routing Area Code is included only when the PS domain is involved. -/
@[req "REQ-36413-8.4.1.2-026"]
def targetId (t : TargetSystem) (ident rac : Nat) (psInvolved : Bool) : TargetId :=
  let code := if psInvolved then some rac else none
  match t with
  | .eutran => .enb ident
  | .utran => .rnc ident code
  | .geran _ => .cgi ident code
  | .ngran => .ngranNode ident

/-- Inter-system handover to UTRAN adds the HO Cause Value to the UE History Information. -/
@[req "REQ-36413-8.4.1.2-027"]
def historyWithCause (t : TargetSystem) (supported : Bool) (cause : Nat) : Option Nat :=
  if t = .utran ∧ supported then some cause else none

end FiveGLean.TS36413
