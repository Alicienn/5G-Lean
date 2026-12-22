/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# NG-RAN architecture (TS 38.401 clauses 4 and 6.1)

Logical nodes, the interfaces between them, and the connectivity rules of the
gNB-CU-CP / gNB-CU-UP / gNB-DU split. The model is executable: a topology is
built link by link and the builders refuse any link the specification forbids.
-/

namespace FiveGLean.TS38401

/-- A transport layer address. Radio network layer protocols carry it as an
opaque octet string (its format is defined by the transport specifications). -/
structure TransportAddress where
  bytes : List UInt8
  deriving DecidableEq, Repr

/-- A radio network layer element (a node, an AMF...) together with the address
of the transport function that currently reaches it. The address type is a
parameter: the radio network layer cannot depend on it. -/
structure Hosted (ν α : Type) where
  node : ν
  address : α

/-- The logical topology forgets transport addresses. -/
def logicalNodes {ν α : Type} (l : List (Hosted ν α)) : List ν := l.map (·.node)

/-- NG-RAN addressing is not tied to transport addressing: renumbering the
transport network, with any new address type, leaves the logical topology
unchanged. -/
@[req "REQ-38401-4-001"]
theorem logicalNodes_renumber {ν α β : Type} (f : α → β) (l : List (Hosted ν α)) :
    logicalNodes (l.map fun h => { node := h.node, address := f h.address }) = logicalNodes l := by
  simp [logicalNodes, Function.comp_def]

/-- The radio network layer forwards a transport address without interpreting
it: a relaying function is generic in the content of the address. -/
@[req "REQ-38401-6.3-001"]
def relayAddress {μ : Type} (wrap : TransportAddress → μ) (a : TransportAddress) : μ := wrap a

/-- Relaying through any message constructor preserves the address octets. -/
theorem relayAddress_preserves {μ : Type} (wrap : TransportAddress → μ)
    (unwrap : μ → TransportAddress) (h : ∀ a, unwrap (wrap a) = a) (a : TransportAddress) :
    (unwrap (relayAddress wrap a)).bytes = a.bytes := by
  simp [relayAddress, h]

/-- Protection applied to the transport layer of an NG-RAN interface. -/
inductive TnlProtection where
  | ndsIp
  deriving DecidableEq, Repr

/-- When control plane or user plane transport has to be protected, NDS/IP
(TS 33.501) is applied. Whether it has to be is a deployment choice. -/
@[req "REQ-38401-6.1.1-004"]
def tnlProtection (required : Bool) : Option TnlProtection :=
  if required then some .ndsIp else none

/-! ## Nodes and interfaces -/

/-- Logical interfaces of clause 6.1. All are logical: one physical element can
implement several logical nodes. -/
inductive Interface where
  | ng | xnC | xnU | f1C | f1U | e1 | w1 | s1U | x2C | x2U
  deriving DecidableEq, Repr

/-- Parts of a gNB. -/
inductive GnbPart where
  | cuCp | cuUp | du
  deriving DecidableEq, Repr

/-- The part of a split gNB that terminates an interface towards other nodes:
NG-C and Xn-C (and, in EN-DC, X2-C) terminate in the gNB-CU control plane, their
user plane counterparts in the gNB-CU user plane. F1, E1 and W1 are internal. -/
def externalTermination : Interface → Option GnbPart
  | .ng | .xnC | .x2C => some .cuCp
  | .s1U | .xnU | .x2U => some .cuUp
  | .f1C | .f1U | .e1 | .w1 => none

/-- A gNB-DU never terminates an interface towards the outside of the gNB. -/
theorem du_not_external (i : Interface) : externalTermination i ≠ some .du := by
  cases i <;> decide

/-- A gNB-CU-UP with its E1 association. -/
structure CuUp where
  id : Nat
  cuCp : Nat
  deriving DecidableEq, Repr

/-- A gNB-DU with its F1-C association. -/
structure Du where
  id : Nat
  cuCp : Nat
  deriving DecidableEq, Repr

/-- The split architecture: CU-CPs, CU-UPs, DUs and F1-U links. -/
structure Topology where
  cuCps : List Nat := []
  cuUps : List CuUp := []
  dus : List Du := []
  /-- F1-U links as (gNB-DU ID, gNB-CU-UP ID). -/
  f1U : List (Nat × Nat) := []
  deriving DecidableEq, Repr

namespace Topology

/-- Well-formedness: one gNB-DU and one gNB-CU-UP are each connected to exactly
one gNB-CU-CP, and an F1-U link joins a DU and a CU-UP under the same CU-CP. A
DU or CU-UP may have any number of F1-U links, and a CU-CP any number of DUs
and CU-UPs. -/
structure Wf (t : Topology) : Prop where
  duUnique : (t.dus.map (·.id)).Nodup
  cuUpUnique : (t.cuUps.map (·.id)).Nodup
  duCp : ∀ d ∈ t.dus, d.cuCp ∈ t.cuCps
  cuUpCp : ∀ u ∈ t.cuUps, u.cuCp ∈ t.cuCps
  sameCp : ∀ l ∈ t.f1U, ∃ d ∈ t.dus, ∃ u ∈ t.cuUps,
    d.id = l.1 ∧ u.id = l.2 ∧ d.cuCp = u.cuCp

theorem wf_empty : Wf {} := by
  constructor <;> simp

def addCuCp (t : Topology) (c : Nat) : Topology := { t with cuCps := c :: t.cuCps }

/-- F1-C: connects a gNB-DU to a gNB-CU-CP. Refused if the DU is already
connected. -/
@[req "REQ-38401-6.1.1-001"]
def addDu (t : Topology) (d : Du) : Option Topology :=
  if d.cuCp ∈ t.cuCps ∧ d.id ∉ t.dus.map (·.id) then
    some { t with dus := d :: t.dus }
  else none

/-- E1: connects a gNB-CU-UP to a gNB-CU-CP. Refused if already connected. -/
@[req "REQ-38401-6.1.2-001"]
def addCuUp (t : Topology) (u : CuUp) : Option Topology :=
  if u.cuCp ∈ t.cuCps ∧ u.id ∉ t.cuUps.map (·.id) then
    some { t with cuUps := u :: t.cuUps }
  else none

/-- F1-U: joins a DU and a CU-UP controlled by the same CU-CP. -/
def addF1U (t : Topology) (du cuUp : Nat) : Option Topology :=
  if ∃ d ∈ t.dus, ∃ u ∈ t.cuUps, d.id = du ∧ u.id = cuUp ∧ d.cuCp = u.cuCp then
    some { t with f1U := (du, cuUp) :: t.f1U }
  else none

theorem wf_addCuCp {t : Topology} (h : Wf t) (c : Nat) : Wf (t.addCuCp c) := by
  refine ⟨h.duUnique, h.cuUpUnique, fun d hd => ?_, fun u hu => ?_, h.sameCp⟩
  · exact List.mem_cons_of_mem _ (h.duCp d hd)
  · exact List.mem_cons_of_mem _ (h.cuUpCp u hu)

theorem wf_addDu {t t' : Topology} (h : Wf t) {d : Du} (e : t.addDu d = some t') : Wf t' := by
  unfold addDu at e
  split at e
  · next c =>
    obtain rfl := Option.some.inj e
    refine ⟨?_, h.cuUpUnique, ?_, h.cuUpCp, ?_⟩
    · exact List.nodup_cons.2 ⟨c.2, h.duUnique⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact c.1
      · exact h.duCp x hx
    · intro l hl
      obtain ⟨d', hd', u, hu, hh⟩ := h.sameCp l hl
      exact ⟨d', List.mem_cons_of_mem _ hd', u, hu, hh⟩
  · simp at e

theorem wf_addCuUp {t t' : Topology} (h : Wf t) {u : CuUp} (e : t.addCuUp u = some t') :
    Wf t' := by
  unfold addCuUp at e
  split at e
  · next c =>
    obtain rfl := Option.some.inj e
    refine ⟨h.duUnique, ?_, h.duCp, ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨c.2, h.cuUpUnique⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact c.1
      · exact h.cuUpCp x hx
    · intro l hl
      obtain ⟨d', hd', u', hu', hh⟩ := h.sameCp l hl
      exact ⟨d', hd', u', List.mem_cons_of_mem _ hu', hh⟩
  · simp at e

theorem wf_addF1U {t t' : Topology} (h : Wf t) {du cuUp : Nat}
    (e : t.addF1U du cuUp = some t') : Wf t' := by
  unfold addF1U at e
  split at e
  · next c =>
    obtain rfl := Option.some.inj e
    refine ⟨h.duUnique, h.cuUpUnique, h.duCp, h.cuUpCp, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact c
    · exact h.sameCp l hl
  · simp at e

end Topology

/-- What a neighbouring gNB or the 5GC sees of a split gNB: its identity only. -/
structure SplitGnb where
  gnbId : Nat
  topology : Topology

def externalView (g : SplitGnb) : Nat := g.gnbId

/-- The split is invisible from outside: two gNBs with the same identity look
the same whatever their internal CU and DU structure. -/
theorem externalView_hides_split (i : Nat) (t t' : Topology) :
    externalView ⟨i, t⟩ = externalView ⟨i, t'⟩ := rfl

/-- IAB-donor with separated CU: one CU-CP, any number of CU-UPs and donor-DUs,
all under that CU-CP. -/
@[req "REQ-38401-6.1.3-001"]
def isIabDonor (t : Topology) (cp : Nat) : Bool :=
  cp ∈ t.cuCps && t.dus.any (·.cuCp == cp)

/-! ## NG-Flex -/

/-- An AMF with its AMF Set and supported slices. -/
structure Amf where
  id : Nat
  set : Nat
  region : Nat
  slices : List Nat
  aiot : Bool
  deriving DecidableEq, Repr

/-- The AMFs an NG-RAN node connects to in NG-Flex: all the AMFs of each AMF Set
of its region that supports at least one of its slices. An NG-RAN node that only
supports A-IoT connects to the A-IoT enabled AMF Sets instead. -/
def ngFlex (region : Nat) (slices : List Nat) (aiotOnly : Bool) (amfs : List Amf) : List Amf :=
  let good (a : Amf) : Bool :=
    a.region == region &&
      if aiotOnly then a.aiot else a.slices.any (slices.contains ·)
  amfs.filter fun a => amfs.any fun b => good b && b.set == a.set && a.region == region

/-- Every AMF of a selected set is connected. -/
theorem ngFlex_whole_sets {r : Nat} {s : List Nat} {o : Bool} {l : List Amf} {a b : Amf}
    (ha : a ∈ ngFlex r s o l) (hb : b ∈ l) (hs : b.set = a.set) (hr : b.region = r) :
    b ∈ ngFlex r s o l := by
  simp only [ngFlex, List.mem_filter, List.any_eq_true] at ha ⊢
  obtain ⟨_, c, hc, h⟩ := ha
  refine ⟨hb, c, hc, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.trans hs.symm⟩, hr⟩

/-! ## Inactivity monitoring -/

/-- Nodes that may monitor user inactivity, with the node they inform. -/
inductive Monitor where
  /-- The node hosting the user plane part of NR PDCP. -/
  | pdcpUserPlaneHost
  /-- The node hosting NR RLC, for example a gNB-DU. -/
  | rlcHost
  deriving DecidableEq, Repr

/-- The destination of an inactivity (or reactivation) report. -/
inductive ControlHost where
  | cPlaneToCore | gnbCu
  deriving DecidableEq, Repr

@[req "REQ-38401-6.1.1-002" "REQ-38401-6.1.1-003"]
def inactivityReportTo : Monitor → ControlHost
  | .pdcpUserPlaneHost => .cPlaneToCore
  | .rlcHost => .gnbCu

/-! ## WAB -/

/-- A network: PLMN, or SNPN. -/
inductive Network where
  | plmn (mcc mnc : Nat)
  | snpn (mcc mnc nid : Nat)
  deriving DecidableEq, Repr

/-- A WAB-node: the gNB and the MT each connect to their own network, which may
differ. -/
@[req "REQ-38401-6.1.7-001" "REQ-38401-6.1.7-002" "REQ-38401-6.1.7-003"]
structure WabNode where
  mt : Network
  gnb : Network
  deriving DecidableEq, Repr

end FiveGLean.TS38401
