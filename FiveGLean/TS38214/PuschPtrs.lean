/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.DmrsPtrs
import FiveGLean.TS38214.Pusch

/-!
# TS 38.214 clause 6.2.3: UE PT-RS transmission procedure

The number of uplink PT-RS ports, their association with DM-RS ports and layers,
and the PT-RS scaling with transform precoding. Densities are in `DmrsPtrs`.
-/

namespace FiveGLean.TS38214

/-- The procedures apply when `phaseTrackingRS` is configured for the DCI format's
DM-RS mapping; it excludes the DM-RS OCC parameters. -/
@[req "REQ-38214-6.2.3-001" "REQ-38214-6.2.3-003"]
def puschPtrsConfigOk (phaseTrackingRs occConfigured : Bool) : Bool :=
  !(phaseTrackingRs && occConfigured)

/-- With type B the PT-RS is per actual repetition. -/
@[req "REQ-38214-6.2.3-005"]
def typeBPtrsDurations (actual : List (List Nat)) : List Nat := actual.map (·.length)

/-- With two ports and two codewords the time density uses the higher MCS. -/
@[req "REQ-38214-6.2.3.1-006"]
def ptrsTimeDensityMcs (mcs0 mcs1 : Nat) : Nat := max mcs0 mcs1

/-- The bandwidth thresholds `N_RB0`, `N_RB1` are in 1 to 276. -/
@[req "REQ-38214-6.2.3.1-020"]
def ptrsNrbOk (n : Nat) : Bool := decide (1 ≤ n ∧ n ≤ 276)

/-- The configured maximum of UL PT-RS ports is not above the reported need; full
coherent UEs have one port without SDM, two with it. -/
@[req "REQ-38214-6.2.3.1-027" "REQ-38214-6.2.3.1-028" "REQ-38214-6.2.3.1-029"
  "REQ-38214-6.2.3.1-030"]
def ptrsMaxPortsOk (configured reportedNeed : Nat) (fullCoherent sdm : Bool) : Bool :=
  decide (configured ≤ reportedNeed) && (!fullCoherent || sdm || decide (configured = 1))

/-- The association with DM-RS ports is signalled by DCI 0_1, 0_2, 0_3; a Type 1 grant
uses value 0 and DCI 0_0 port 0. -/
@[req "REQ-38214-6.2.3.1-031" "REQ-38214-6.2.3.1-032" "REQ-38214-6.2.3.1-033"]
def ptrsAssociation (dciField : Option Nat) : Nat := dciField.getD 0

/-- Non-codebook: each SRS resource has a `ptrs-PortIndex`; the ports used are the
distinct indices of the indicated SRIs, over both SRS sets. -/
@[req "REQ-38214-6.2.3.1-034" "REQ-38214-6.2.3.1-035" "REQ-38214-6.2.3.1-036"
  "REQ-38214-6.2.3.1-037"]
def ptrsPortsOfSri (portIndexOfSri : Nat → Fin 2) (sris : List Nat) : List (Fin 2) :=
  [0, 1].filter fun p => sris.any fun s => portIndexOfSri s == p

theorem ptrsPortsOfSri_same (p : Nat → Fin 2) (a b : Nat) (h : p a = p b) :
    (ptrsPortsOfSri p [a, b]).length = 1 := by
  unfold ptrsPortsOfSri
  simp only [List.any_cons, List.any_nil, Bool.or_false, ← h, Bool.or_self]
  generalize p a = x
  revert x
  decide

/-- SDM and SFN use one PT-RS port per SRS set; three port non-codebook tables apply
with `fourPortSRS-3Tx`. -/
@[req "REQ-38214-6.2.3.1-038" "REQ-38214-6.2.3.1-039" "REQ-38214-6.2.3.1-040"
  "REQ-38214-6.2.3.1-041"]
def ptrsPortsPerSet (sdmOrSfn : Bool) (maxPorts : Nat) : Nat := if sdmOrSfn then 1 else maxPorts

/-- The PT-RS port of an indicated antenna port: with 2 to 4 ports 1000 and 1002 use
port 0, 1001 and 1003 port 1; with 8 ports 1000, 1001, 1004, 1005 use port 0. -/
def ptrsPortOfAntenna (eightPorts : Bool) (port : Nat) : Fin 2 :=
  if eightPorts then (if (port - 1000) % 4 < 2 then 0 else 1)
  else (if (port - 1000) % 2 = 0 then 0 else 1)

/-- SFN and partial or non coherent codebooks: the TPMI gives the ports and layers. -/
@[req "REQ-38214-6.2.3.1-042" "REQ-38214-6.2.3.1-043" "REQ-38214-6.2.3.1-044"
  "REQ-38214-6.2.3.1-045"]
theorem ptrsPortOfAntenna_four :
    [1000, 1001, 1002, 1003].map (ptrsPortOfAntenna false) = [0, 1, 0, 1] := rfl

@[req "REQ-38214-6.2.3.1-047" "REQ-38214-6.2.3.1-048"]
theorem ptrsPortOfAntenna_eight :
    [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007].map (ptrsPortOfAntenna true) =
      [0, 0, 1, 1, 0, 0, 1, 1] := rfl

/-- PT-RS port `p` goes with a layer sent on antenna ports of its group: the layer
indicated by the association field, the only one with one port. -/
@[req "REQ-38214-6.2.3.1-046" "REQ-38214-6.2.3.1-050"]
def ptrsLayerOfPort (eightPorts : Bool) (layerPorts : List (List Nat)) (p : Fin 2) : List Nat :=
  (List.range layerPorts.length).filter fun l =>
    (layerPorts.getD l []).any fun a => ptrsPortOfAntenna eightPorts a == p

/-- A retransmitted codeword is compared with the MCS of its initial transmission. -/
@[req "REQ-38214-6.2.3.1-052"]
def ptrsCodewordMcs (retx : Bool) (initialMcs currentMcs : Nat) : Nat :=
  if retx then initialMcs else currentMcs

/-- Coherently precoded layers `L_x` of an antenna port group (8 ports). -/
@[req "REQ-38214-6.2.3.1-056" "REQ-38214-6.2.3.1-057"]
def ptrsCoherentLayers (groupOfLayer : List Nat) (group : Nat) : Nat := groupOfLayer.count group

/-- Equal sample thresholds `N_RB,i = N_RB,i+1` disable that row. -/
@[req "REQ-38214-6.2.3.2-006"]
def ptrsTpRowDisabled (lower upper : Nat) : Bool := lower == upper

/-- Modulations of Table 6.2.3.2-2. -/
inductive PuschModulation where
  | piHalfBpsk
  | qpsk
  | qam16
  | qam64
  | qam256
  deriving DecidableEq, Repr

/-- Table 6.2.3.2-2: the square of the PT-RS scaling `β'` as a fraction. -/
@[req "REQ-38214-6.2.3.2-017" "REQ-38214-6.2.3.2-018" "REQ-38214-6.2.3.2-020"
  "REQ-38214-6.2.3.2-021"]
def ptrsBetaSq : PuschModulation → Nat × Nat
  | .piHalfBpsk | .qpsk => (1, 1)
  | .qam16 => (9, 5)
  | .qam64 => (49, 21)
  | .qam256 => (225, 85)

/-- `β'² ≥ 1` and grows with the modulation order. -/
@[req "REQ-38214-6.2.3.2-022"]
theorem ptrsBetaSq_mono :
    (ptrsBetaSq .qam16).1 * (ptrsBetaSq .qam64).2 <
      (ptrsBetaSq .qam64).1 * (ptrsBetaSq .qam16).2 ∧
    (ptrsBetaSq .qam64).1 * (ptrsBetaSq .qam256).2 <
      (ptrsBetaSq .qam256).1 * (ptrsBetaSq .qam64).2 := by decide

/-! ### Checks -/

#guard ptrsPortsOfSri (fun s => if s == 0 then 0 else 1) [0, 1] = [0, 1]
#guard ptrsLayerOfPort false [[1000], [1001]] 1 = [1]

end FiveGLean.TS38214
