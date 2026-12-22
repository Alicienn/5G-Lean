/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.SelectionProofs

/-!
# TS 23.122 clause 4.4.3.1.1: disaster roaming (bullets v-a to vii, q1, q2, r)

Minimization of service interruption (MINT in N1 mode, MINT-EPS in E-UTRAN). When
the normal bullets offer nothing, an MS with disaster roaming enabled determines
the PLMN with disaster condition from what cells broadcast, and tries the PLMNs
that offer disaster roaming services for it.

The random orders of bullets vi-a and vii are the `random` field of `Choices`.

Status: formalized. Level target: N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-- The MS settings and state that decide whether disaster roaming applies. -/
structure DisasterConfig where
  /-- MINT supported and "Disaster roaming is enabled in the UE". -/
  mint : Bool := false
  /-- MINT-EPS supported and "Disaster roaming in EPS is enabled in the UE". -/
  mintEps : Bool := false
  /-- 5GMM-REGISTERED or 5GMM-CONNECTED over non-3GPP access, or a PDN connection
  via an ePDG. -/
  servedByNon3gpp : Bool := false
  rplmn : Option PlmnId := none
  /-- "Applicability of lists of PLMN(s) to be used in disaster condition provided
  by a VPLMN". -/
  vplmnListsApplicable : Bool := false
  /-- The stored "list of PLMN(s) to be used in disaster condition" per PLMN ID. -/
  lists : List (PlmnId × List PlmnId) := []
  deriving Repr

namespace DisasterConfig

/-- MINT or MINT-EPS is enabled for the access technology. -/
@[req "REQ-23122-4.4.3.1.1-034" "REQ-23122-4.4.3.0-013"]
def enabledFor (d : DisasterConfig) (t : AccessTech) : Bool :=
  (d.mint && t.isNgRan) || (d.mintEps && (t == .eutranWb || t == .eutranNb))

/-- The stored list for a PLMN. -/
def listFor (d : DisasterConfig) (p : PlmnId) : List PlmnId :=
  ((d.lists.find? (·.1 == p)).map (·.2)).getD []

end DisasterConfig

namespace SelContext

variable (X : SelContext) (d : DisasterConfig)

/-- Cells of the technologies for which MINT is enabled. -/
def disasterCells : List Detection :=
  X.scan.filter fun c => d.enabledFor c.combo.rat && X.cfg.supported.contains c.combo.rat

/-- A PLMN is allowable for disaster purposes (not forbidden). -/
def allowablePlmn (p : PlmnId) : Bool :=
  !X.lists.forbidden.contains p && !X.lists.extension.contains p &&
  !(X.cfg.modeC && X.lists.forbiddenGprs.contains p)

/-- The order in which q1 and q2 consider PLMNs: home, user controlled list,
operator controlled list. -/
def listedPlmns : List PlmnId :=
  X.sim.homeList ++ (X.sim.userEntries.map (·.plmn)) ++
    ((X.sim.operatorEntries X.me).map (·.plmn))

/-- The PLMNs of the lists of PLMN(s) with disaster condition broadcast. -/
def broadcastDisasterPlmns : List PlmnId :=
  (X.disasterCells d).flatMap (·.disasterList)

/-- The order of q1: listed PLMNs, then the others, then those of the lower
selection-priority list. -/
def q1Order (cands : List PlmnId) : List PlmnId :=
  let lower := X.lowerCombos.map (·.plmn)
  X.listedPlmns ++ cands.filter (!lower.contains ·) ++ lower

/-- q1: the determined PLMN with disaster condition from the broadcast lists. The
registered PLMN if listed and allowable, otherwise the first listed and allowable
PLMN in the priority order. -/
@[req "REQ-23122-4.4.3.1.1-022" "REQ-23122-4.4.3.1.1-023" "REQ-23122-4.4.3.1.1-024"
  "REQ-23122-4.4.3.1.1-025"]
def determineQ1 : Option PlmnId :=
  let cands := (X.broadcastDisasterPlmns d).filter X.allowablePlmn
  match d.rplmn with
  | some r =>
    if cands.contains r then some r else (X.q1Order cands).find? cands.contains
  | none => (X.q1Order cands).find? cands.contains

/-- Countries of the PLMNs for which a disaster related indication is broadcast. -/
def indicationCountries : List Nat :=
  ((X.disasterCells d).filter (·.disasterIndication)).map (countryOf ·.combo.plmn)

/-- q2: the determined PLMN with disaster condition from the disaster related
indication. The registered PLMN if its country matches and it is allowable,
otherwise the first home, user or operator listed allowable PLMN of a matching
country. -/
@[req "REQ-23122-4.4.3.1.1-027" "REQ-23122-4.4.3.1.1-028" "REQ-23122-4.4.3.1.1-029"
  "REQ-23122-4.4.3.1.1-030"]
def determineQ2 : Option PlmnId :=
  let ok (p : PlmnId) := (X.indicationCountries d).contains (countryOf p) && X.allowablePlmn p
  match d.rplmn with
  | some r => if ok r then some r else X.listedPlmns.find? ok
  | none => X.listedPlmns.find? ok

/-- The determined PLMN with disaster condition: q1 if a list is broadcast, else
q2 if an indication is broadcast. -/
@[req "REQ-23122-4.4.3.1.1-031" "REQ-23122-4.4.3.1.1-032" "REQ-23122-4.4.3.1.1-026"]
def determinedPlmn : Option PlmnId :=
  (X.determineQ1 d).orElse fun _ => X.determineQ2 d

/-- The cell offers disaster roaming services for the determined PLMN: it
broadcasts the disaster related indication, or a list that includes it. -/
def offers (c : Detection) (p : PlmnId) : Bool :=
  c.disasterIndication || c.disasterList.contains p

/-- Condition r): disaster roaming bullets are only used when MINT or MINT-EPS is
enabled for the technology and the MS is not served through non-3GPP access. -/
@[req "REQ-23122-4.4.3.1.1-033"]
def disasterCandidates (p : PlmnId) : List Detection :=
  if d.servedByNon3gpp then []
  else (X.disasterCells d).filter (offers · p)

/-- Bullet v-a: an E-UTRAN combination of the registered PLMN. -/
def catVa (p : PlmnId) : List Combo :=
  ((X.disasterCandidates d p).filter fun c =>
    d.rplmn == some c.combo.plmn && c.combo.rat.isEutran).map (·.combo)

/-- The stored list used by bullet vi. -/
def viList (p : PlmnId) : List PlmnId :=
  if d.vplmnListsApplicable then
    if (d.listFor p).isEmpty then d.listFor X.sim.imsiHplmn else d.listFor p
  else d.listFor X.sim.imsiHplmn

/-- Bullet vi: allowable PLMNs of the stored list, in the order of the list. -/
def catVi (p : PlmnId) : List Combo :=
  (X.viList d p).flatMap fun q =>
    ((X.disasterCandidates d p).filter fun c => c.combo.plmn == q && X.allowablePlmn q).map (·.combo)

/-- Bullet vi-a: other allowable E-UTRAN combinations, in random order. -/
def catVia (p : PlmnId) (ch : Choices) : List Combo :=
  ch.random (((X.disasterCandidates d p).filter fun c =>
    c.combo.rat.isEutran && X.allowablePlmn c.combo.plmn).map (·.combo))

/-- Bullet vii: the remaining NG-RAN combinations, and forbidden E-UTRAN ones,
in random order. -/
def catVii (p : PlmnId) (ch : Choices) : List Combo :=
  ch.random (((X.disasterCandidates d p).filter fun c =>
    c.combo.rat.isNgRan || !X.allowablePlmn c.combo.plmn).map (·.combo))

/-- The disaster roaming bullets in order. -/
def disasterOrder (ch : Choices) : List Combo :=
  match X.determinedPlmn d with
  | none => []
  | some p => X.catVa d p ++ X.catVi d p ++ X.catVia d p ch ++ X.catVii d p ch

/-- Automatic selection including disaster roaming: the normal bullets come
first. -/
def selectWithDisaster (ch : Choices := {}) : Option Combo :=
  (X.select ch).orElse fun _ => (X.disasterOrder d ch).head?

/-- A normal candidate is always preferred to disaster roaming. -/
theorem selectWithDisaster_normal (ch : Choices) {c : Combo} (h : X.select ch = some c) :
    X.selectWithDisaster d ch = some c := by
  simp [selectWithDisaster, h]

/-- Without MINT, selection with disaster roaming is normal selection. -/
theorem selectWithDisaster_disabled (ch : Choices) (h1 : d.mint = false) (h2 : d.mintEps = false) :
    X.selectWithDisaster d ch = X.select ch := by
  have hc : X.disasterCells d = [] := by
    simp [disasterCells, DisasterConfig.enabledFor, h1, h2]
  have hp : X.determinedPlmn d = none := by
    have hb : X.broadcastDisasterPlmns d = [] := by simp [broadcastDisasterPlmns, hc]
    have hq1 : X.determineQ1 d = none := by
      unfold determineQ1
      rw [hb]
      split <;> simp
    have hq2 : X.determineQ2 d = none := by
      unfold determineQ2 indicationCountries
      rw [hc]
      split <;> simp
    simp [determinedPlmn, hq1, hq2]
  unfold selectWithDisaster disasterOrder
  rw [hp]
  cases X.select ch <;> rfl

/-! ## Effects of selecting a PLMN for disaster roaming -/

/-- Selecting an allowable PLMN for disaster roaming: its NG-RAN or E-UTRAN
combination leaves the restriction list, the tracking areas of the cell leave the
forbidden lists, and (MINT-EPS) the PLMN leaves "PLMNs with E-UTRAN not
allowed". -/
@[req "REQ-23122-4.4.3.1.1-040" "REQ-23122-4.4.3.1.1-041" "REQ-23122-4.4.3.1.1-042"
  "REQ-23122-4.4.3.1.1-043"]
def onDisasterSelected (s : Lists) (c : Combo) (areas : List Area) : Lists :=
  let drop (r : RestrictionEntry) : RestrictionEntry :=
    if r.plmn == c.plmn then { r with restricted := r.restricted.filter (· != c.rat) } else r
  let lists : List AreaList :=
    if c.rat.isNgRan then [.ta5gsRoaming, .ta5gsRegional] else [.taRoaming, .taRegional]
  let s := { s with restrictions := s.restrictions.map drop }
  let s := { s with areas := s.areas.filter fun (l, a) => !(lists.contains l && areas.contains a) }
  if c.rat.isEutran then s.removeSoft .eutranNotAllowed c.plmn else s

@[req "REQ-23122-4.4.3.1.1-044"]
theorem onDisasterSelected_eutran_allowed (s : Lists) (c : Combo) (areas : List Area)
    (h : c.rat.isEutran = true) :
    (SoftList.eutranNotAllowed, c.plmn) ∉ (onDisasterSelected s c areas).soft := by
  simp [onDisasterSelected, h, Lists.removeSoft]

/-- For the disaster roaming bullets the MS disregards the restriction list, the
forbidden tracking areas and "PLMNs with E-UTRAN not allowed" of an allowable
PLMN that offers disaster roaming: those lists are not consulted by
`disasterCandidates`. -/
@[req "REQ-23122-4.4.3.1.1-035" "REQ-23122-4.4.3.1.1-036" "REQ-23122-4.4.3.1.1-037"
  "REQ-23122-4.4.3.1.1-038"]
theorem disasterCandidates_ignores (p : PlmnId) (r : List RestrictionEntry)
    (a : List (AreaList × Area)) :
    ({ X with lists := { X.lists with restrictions := r, areas := a } } :
      SelContext).disasterCandidates d p = X.disasterCandidates d p := rfl

@[req "REQ-23122-4.4.3.1.1-039"]
theorem disasterCandidates_ignores_eutran_not_allowed (p : PlmnId)
    (l : List (SoftList × PlmnId)) :
    ({ X with lists := { X.lists with soft := l } } : SelContext).disasterCandidates d p
      = X.disasterCandidates d p := rfl

end SelContext

end FiveGLean.TS23122
