/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Lists

/-!
# TS 23.122 clause 4.4.3.1: automatic PLMN selection

The model of the automatic network selection mode. The MS scans (`SelContext.scan`
holds what it detected), discards what it may not select, and tries the remaining
PLMN/access technology combinations in the order of the bullets of clause
4.4.3.1.1:

* i: the HPLMN, or the highest priority available EHPLMN;
* ii and iii: the user and then the operator controlled selector lists;
* iv: other combinations received with high quality, in random order;
* v: other combinations, in decreasing signal quality;
* v-0: the lower selection-priority list.

The points that the specification leaves to the implementation (order of the
access technologies of one entry, the random order, ties of signal quality) are
the fields of `Choices`, constrained to be permutations: every theorem holds for
all of them.

Disaster roaming (bullets v-a to vii) is in `FiveGLean.TS23122.Disaster`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-- Idle mode (clause 2): 5GMM-IDLE or EMM-IDLE with suspend indication counts as
idle. -/
@[req "REQ-23122-2-003"]
def considersIdle (idle idleWithSuspend : Bool) : Bool := idle || idleWithSuspend

/-- In A/Gb mode the initial CTS fixed part selection needs an enrolment on at
least one fixed part. -/
@[req "REQ-23122-2-002"]
def ctsSelectionPossible (enrolled : List Nat) : Bool := !enrolled.isEmpty

/-! ## Inputs -/

/-- One detected cell of a PLMN/access technology combination, with what it
broadcasts. -/
structure Detection where
  combo : Combo
  /-- Received with high quality signal (threshold defined by the AS). -/
  highQuality : Bool := false
  quality : Int := 0
  /-- `some ids` for a CAG cell broadcasting these CAG-IDs, `none` otherwise. -/
  cagIds : Option (List Nat) := none
  /-- The cell is an E-UTRA cell (a ng-eNB when the access technology is NG-RAN). -/
  eutraCell : Bool := false
  nbIot : Bool := false
  /-- Advertises EMM-REGISTERED without PDN connection. -/
  emmNoPdn : Bool := false
  /-- Advertises EPS services with control plane CIoT EPS optimization. -/
  cpCiotEps : Bool := false
  /-- Advertises eCall over IMS. -/
  eCallIms : Bool := false
  /-- Advertises 5GS services with control plane CIoT 5GS optimization. -/
  cp5gs : Bool := false
  /-- The preferred CIoT network behaviour of the MS is advertised as supported. -/
  ciotPreferred : Bool := true
  redCap : Bool := false
  eRedCap : Bool := false
  /-- "List of one or more PLMN(s) with disaster condition for which disaster
  roaming services is offered by the available PLMN". -/
  disasterList : List PlmnId := []
  /-- The "disaster related indication". -/
  disasterIndication : Bool := false
  deriving DecidableEq, Repr

/-- Capabilities and settings of the MS that matter for selection. -/
structure MsConfig where
  supported : List AccessTech
  voiceCapable : Bool := true
  /-- MS operation mode C, or an MS supporting neither A/Gb nor Iu mode. -/
  modeC : Bool := false
  /-- Supports PCS1900 for North America (Annex A). -/
  pcs1900na : Bool := false
  emmNoPdnOnly : Bool := false
  cpCiotOnly : Bool := false
  eCallOnly : Bool := false
  cagSupported : Bool := false
  cp5gsOnly : Bool := false
  ciot5gs : Bool := false
  redCap : Bool := false
  eRedCap : Bool := false
  lowerListSupported : Bool := true
  deriving Repr

/-- An entry of the "CAG information list". -/
structure CagEntry where
  plmn : PlmnId
  /-- The authorized CAG-IDs of the "Allowed CAG list" (time validity applied). -/
  allowed : List Nat := []
  onlyViaCag : Bool := false
  deriving DecidableEq, Repr

/-- Everything the automatic selection looks at. -/
structure SelContext where
  sim : Sim
  me : MeStore := {}
  cfg : MsConfig
  lists : Lists := {}
  cag : List CagEntry := []
  dist : Distance := fun _ _ => 0
  here : Option Location := none
  /-- The "Operator controlled signal threshold per access technology", when
  signal level enhanced network selection is applicable. -/
  threshold : Option (AccessTech → Int) := none
  scan : List Detection

/-- The choices left to the implementation. -/
structure Choices where
  /-- Order of the access technologies of one PLMN. -/
  atOrder : List Combo → List Combo := id
  atOrder_perm : ∀ l, (atOrder l).Perm l := by intro l; exact List.Perm.refl l
  /-- "In random order". -/
  random : List Combo → List Combo := id
  random_perm : ∀ l, (random l).Perm l := by intro l; exact List.Perm.refl l
  /-- Order of decreasing signal quality within an access technology. -/
  byQuality : (Combo → Int) → List Combo → List Combo :=
    fun q l => l.mergeSort (fun a b => decide (q b ≤ q a))
  byQuality_perm : ∀ q l, (byQuality q l).Perm l := by
    intro q l; exact List.mergeSort_perm _ _

/-- The implementation that keeps every list order and sorts by quality. -/
def Choices.default : Choices := {}

namespace SelContext

variable (X : SelContext)

/-! ## The exclusions -/

/-- The PLMN is allowable for this combination: it is not in "forbidden PLMNs"
(including the extension stored in the ME), and, for access technologies that
only support GPRS services (and for an MS in operation mode C), not in
"forbidden PLMNs for GPRS service". -/
@[req "REQ-23122-4.4.3.0-001" "REQ-23122-4.4.3.0-002"]
def allowable (c : Combo) : Bool :=
  !X.lists.forbidden.contains c.plmn && !X.lists.extension.contains c.plmn &&
  !((X.cfg.modeC || c.rat.gprsOnly) && X.lists.forbiddenGprs.contains c.plmn)

/-- The MS has identified at least one GSM COMPACT of the PLMN. -/
def seenCompact (p : PlmnId) : Bool :=
  X.scan.any fun d => d.combo.plmn == p && d.combo.rat == .gsmCompact

/-- Bullet a): an MS with voice capability ignores PLMNs for which it has
identified a GSM COMPACT. -/
@[req "REQ-23122-4.4.3.1.1-001"]
def compactIgnored (p : PlmnId) : Bool := X.cfg.voiceCapable && X.seenCompact p

/-- The PLMN is available in GERAN or UTRAN. -/
def availableGeranUtran (p : PlmnId) : Bool :=
  X.scan.any fun d => d.combo.plmn == p && (d.combo.rat.isGeran || d.combo.rat == .utran)

/-- Bullets j) and k): what a limited MS requires the PLMN to advertise. -/
@[req "REQ-23122-4.4.3.1.1-013" "REQ-23122-4.4.3.1.1-014"]
def epsOk (d : Detection) : Bool :=
  (!X.cfg.emmNoPdnOnly || d.emmNoPdn) &&
  (!(X.cfg.cpCiotOnly && d.combo.rat.isEutran && !d.nbIot) || d.cpCiotEps)

/-- Bullet l): an MS in eCall only mode requires eCall over IMS, unless the PLMN
is available in GERAN or UTRAN. -/
@[req "REQ-23122-4.4.3.1.1-015"]
def eCallOk (d : Detection) : Bool :=
  !X.cfg.eCallOnly || d.eCallIms || X.availableGeranUtran d.combo.plmn

/-- The CAG conditions of bullet m) for a cell of NG-RAN. -/
@[req "REQ-23122-4.4.3.1.1-016" "REQ-23122-4.4.3.1.1-017"]
def cagOk (d : Detection) : Bool :=
  if !(X.cfg.cagSupported && d.combo.rat.isNgRan) then true
  else if X.cag.isEmpty then d.cagIds.isNone
  else
    let entry := X.cag.find? (·.plmn == d.combo.plmn)
    match d.cagIds with
    | some ids => entry.any fun e => ids.any (e.allowed.contains ·)
    | none => entry.all (!·.onlyViaCag)

/-- Bullets n) and o): control plane CIoT 5GS optimizations. -/
@[req "REQ-23122-4.4.3.1.1-018" "REQ-23122-4.4.3.1.1-019"]
def ciot5gsOk (d : Detection) : Bool :=
  (!(X.cfg.cp5gsOnly && d.combo.rat.isNgRan && d.eutraCell && !d.nbIot) || d.cp5gs) &&
  (!X.cfg.ciot5gs || !d.combo.rat.isNgRan || d.ciotPreferred)

/-- Bullets s) and s1): RedCap and eRedCap UEs on an NR cell. -/
@[req "REQ-23122-4.4.3.1.1-045" "REQ-23122-4.4.3.1.1-046"]
def redCapOk (d : Detection) : Bool :=
  let nr := d.combo.rat.isNgRan && !d.eutraCell
  (!(X.cfg.redCap && nr) || d.redCap) && (!(X.cfg.eRedCap && nr) || d.eRedCap)

/-- Restriction of access technology utilization control (bullet 3.1 and 4.4.3.1.1):
a restricted combination is not a candidate. -/
@[req "REQ-23122-3.1-077" "REQ-23122-3.1-078"]
def restricted (c : Combo) : Bool := X.lists.restrictions.any (·.restricts c)

/-- Bullets t) and u): the combination is blocked by the location lists. -/
@[req "REQ-23122-4.4.3.1.1-047" "REQ-23122-4.4.3.1.1-048" "REQ-23122-4.4.3.1.1-049"
  "REQ-23122-4.4.3.1.1-050"]
def locationExcluded (c : Combo) : Bool :=
  locationBlocks X.dist X.here X.lists.located c

/-- A detected cell makes its combination a selection candidate. -/
def eligible (d : Detection) : Bool :=
  X.cfg.supported.contains d.combo.rat && !X.compactIgnored d.combo.plmn && X.allowable d.combo &&
  X.epsOk d && X.eCallOk d && X.cagOk d && X.ciot5gsOk d && X.redCapOk d &&
  !X.restricted d.combo && !X.locationExcluded d.combo

/-- The combination is available and may be selected. -/
def seen (c : Combo) : Bool := X.scan.any fun d => d.combo == c && X.eligible d

/-- Some eligible cell of the combination reaches the signal threshold (always
true when signal level enhanced network selection does not apply). -/
def strong (c : Combo) : Bool :=
  match X.threshold with
  | none => true
  | some t => X.scan.any fun d => d.combo == c && X.eligible d && decide (t c.rat ≤ d.quality)

/-- Some eligible cell of the combination is received with high quality. -/
def highQ (c : Combo) : Bool := X.scan.any fun d => d.combo == c && X.eligible d && d.highQuality

/-- The best quality of the eligible cells of the combination. -/
def quality (c : Combo) : Int :=
  ((X.scan.filter fun d => d.combo == c && X.eligible d).map (·.quality)).max?.getD 0

/-! ## The bullets -/

/-- The combinations detected. -/
def detected : List Combo := X.scan.map (·.combo)

/-- The combinations of the lower selection-priority list. -/
def lowerCombos : List Combo :=
  fileCombos X.cfg.supported (X.sim.lowerEntries X.me X.cfg.lowerListSupported)

/-- Candidate and, for bullets i, ii, iii, v and v-0, above the signal threshold. -/
@[req "REQ-23122-4.4.3.1.1-051" "REQ-23122-4.4.3.1.0-006"]
def usable (c : Combo) : Bool := X.seen c && X.strong c

/-- The highest priority home PLMN that is available (HPLMN, or EHPLMN in the
priority order of the list). -/
def homeAvailable : Option PlmnId :=
  X.sim.homeList.find? fun h =>
    X.detected.any fun c => hplmnMatch X.cfg.pcs1900na h c.plmn && X.usable c

/-- Bullet i: all access technologies of the home PLMN found (no priority is
defined between them). -/
@[req "REQ-23122-4.4.3.1.1-007" "REQ-23122-4.4.3.1.1-008" "REQ-23122-4.4.3.1.1-009"
  "REQ-23122-4.4.3.1.1-010"]
def catI (ch : Choices) : List Combo :=
  match X.homeAvailable with
  | none => []
  | some h => ch.atOrder
      (X.detected.filter fun c => hplmnMatch X.cfg.pcs1900na h c.plmn && X.usable c)

/-- Bullet ii: the user controlled selector, in priority order. -/
@[req "REQ-23122-4.4.3.1.1-003" "REQ-23122-4.4.3.1.1-006"]
def catII : List Combo :=
  (fileCombos X.cfg.supported X.sim.userEntries).filter X.usable

/-- Bullet iii: the operator controlled selector, in priority order. -/
def catIII : List Combo :=
  (fileCombos X.cfg.supported (X.sim.operatorEntries X.me)).filter X.usable

/-- The "other" combinations: not in the lower selection-priority list. -/
def others : List Combo :=
  X.detected.filter fun c => X.seen c && !X.lowerCombos.contains c

/-- Bullet iv: high quality, in random order. -/
@[req "REQ-23122-4.4.3.1.1-005"]
def catIV (ch : Choices) : List Combo := ch.random (X.others.filter X.highQ)

/-- Bullet v: the remaining ones, in order of decreasing signal quality. -/
@[req "REQ-23122-4.4.3.1.1-011"]
def catV (ch : Choices) : List Combo :=
  ch.byQuality X.quality (X.others.filter fun c => !X.highQ c && X.strong c)

/-- Bullet v-0: the lower selection-priority list. -/
def catV0 (ch : Choices) : List Combo :=
  let l := X.lowerCombos.filter X.usable
  if X.sim.lowerDescending then l else ch.random l

/-- The bullets i to v-0 in order. -/
def base (ch : Choices) : List Combo :=
  X.catI ch ++ X.catII ++ X.catIII ++ X.catIV ch ++ X.catV ch ++ X.catV0 ch

/-! ## "Unless no other PLMN is available" -/

/-- The combination is one that the MS avoids as long as another is available:
its PLMN is in a temporary list covering the access technology, or (bullet i)
voice service was not possible on the PLMN and it is not available in GERAN or
UTRAN. -/
@[req "REQ-23122-3.1-026" "REQ-23122-3.1-033" "REQ-23122-3.1-041" "REQ-23122-3.1-049"]
def avoided (c : Combo) : Bool :=
  X.lists.soft.any fun (l, p) =>
    p == c.plmn && (l.covers c.rat || (l.isVoice && !X.availableGeranUtran c.plmn))

/-- The order in which the MS tries the combinations: the avoided ones are left
out as long as another candidate remains. -/
@[req "REQ-23122-3.1-055" "REQ-23122-3.1-060" "REQ-23122-3.1-066" "REQ-23122-3.1-072"]
def preferred (ch : Choices) : List Combo :=
  let p := (X.base ch).filter fun c => !X.avoided c
  if p.isEmpty then X.base ch else p

/-- No candidate reaches the signal threshold. -/
def noneStrong (ch : Choices) : Bool :=
  ({ X with threshold := none }.base ch).all fun c => !X.strong c

/-- The order of attempts. When no candidate reaches the threshold, the MS stops
applying signal level enhanced network selection and repeats the procedure. -/
@[req "REQ-23122-4.4.3.1.1-052"]
def order (ch : Choices) : List Combo :=
  if X.threshold.isSome && X.noneStrong ch then { X with threshold := none }.preferred ch
  else X.preferred ch

/-- The combination that automatic selection tries first. `none` is "no
service" or limited service (clause 3.5). -/
def select (ch : Choices := {}) : Option Combo := (X.order ch).head?

/-- Bullet i): a PLMN where voice service was not possible is avoided on every
access technology, unless it is available in GERAN or UTRAN. -/
@[req "REQ-23122-4.4.3.1.1-012"]
theorem avoided_voice {c : Combo} {l : SoftList} (h : (l, c.plmn) ∈ X.lists.soft)
    (hv : l.isVoice = true) (hg : X.availableGeranUtran c.plmn = false) : X.avoided c = true := by
  unfold avoided
  rw [List.any_eq_true]
  exact ⟨(l, c.plmn), h, by simp [hv, hg]⟩

/-- Access technology utilization control: the access technologies of a PLMN
that the lower layers are told to exclude from cell selection. -/
@[req "REQ-23122-3.1-079"]
def excludedAccess (p : PlmnId) : List AccessTech :=
  AccessTech.all.filter fun t => X.restricted ⟨p, t⟩

end SelContext

/-! ## Return to the registered PLMN (clause 4.4.3.1.0) -/

/-- What the MS remembers from its last registration. -/
structure Registered where
  rplmn : Option PlmnId := none
  equivalents : List PlmnId := []

/-- The permitted alternatives to returning to the registered PLMN, all optional. -/
structure ReturnOptions where
  /-- Register on an available EHPLMN or HPLMN instead. -/
  preferHome : Bool := false
  /-- The operator permits it (SIM configuration). -/
  operatorPermitsHome : Bool := false
  /-- Manual mode at switch on: register on the highest priority EHPLMN or the
  HPLMN when neither the registered PLMN nor an equivalent one is available. -/
  manualHome : Bool := false
  /-- Recovery from lack of coverage: the MS keeps looking for the registered
  PLMN for an implementation dependent time (its PDP contexts, PDN connections
  or PDU sessions are active). -/
  keepLooking : Bool := false
  /-- "PLMNs where registration was aborted due to SOR", when the MS chooses to
  leave such a registered PLMN. -/
  sorAborted : List PlmnId := []
  /-- The registered PLMN is in the lower selection-priority list and the MS
  chooses not to return. -/
  leaveLowerPriority : Bool := false
  /-- eCall only mode, or a request to start an eCall: proceed with automatic
  selection. -/
  eCall : Bool := false

/-- The PLMN selection operating mode. -/
inductive SelMode where
  | automatic
  | manual
  deriving DecidableEq, Repr

/-- The operating mode at switch on: the user preferred mode when the MS offers
that feature, otherwise the mode used before switching off. -/
@[req "REQ-23122-4.4.3.1.0-013" "REQ-23122-4.4.3.1.0-014" "REQ-23122-2-001"]
def switchOnMode (userPreferred : Option SelMode) (before : SelMode) : SelMode :=
  userPreferred.getD before

namespace SelContext

variable (X : SelContext)

/-- The combinations of the registered PLMN or an equivalent PLMN that are
available. -/
def registeredCombos (st : Registered) : List Combo :=
  X.detected.filter fun c =>
    (st.rplmn == some c.plmn || st.equivalents.contains c.plmn) && X.usable c

/-- The MS leaves the registered PLMN (one of the exceptions of clause 4.4.3.1.0). -/
@[req "REQ-23122-4.4.3.1.0-007" "REQ-23122-4.4.3.1.0-008" "REQ-23122-4.4.3.1.0-011"
  "REQ-23122-4.4.3.1.0-012"]
def leavesRegistered (st : Registered) (o : ReturnOptions) : Bool :=
  o.eCall || st.rplmn.any o.sorAborted.contains ||
    (o.leaveLowerPriority && st.rplmn.any fun p => X.lowerCombos.any (·.plmn == p))

/-- The selection at switch on or recovery from lack of coverage: the registered
or equivalent PLMN if available, else (in automatic mode) the procedure of clause
4.4.3.1.1. `none` in manual mode means the manual procedure follows. -/
@[req "REQ-23122-4.4.3.1.0-001" "REQ-23122-4.4.3.1.0-002" "REQ-23122-4.4.3.1.0-003"
  "REQ-23122-4.4.3.1.0-004"]
def switchOn (ch : Choices) (mode : SelMode) (st : Registered) (o : ReturnOptions) :
    Option Combo :=
  if mode == .automatic && o.preferHome && o.operatorPermitsHome && X.homeAvailable.isSome then
    (X.catI ch).head?
  else if mode == .automatic && X.leavesRegistered st o then X.select ch
  else
    match (ch.atOrder (X.registeredCombos st)).head? with
    | some c => some c
    | none =>
      match mode with
      | .automatic => X.select ch
      | .manual => none

/-- In manual mode at switch on, the MS may select the highest priority EHPLMN
(or the HPLMN) instead of the manual procedure when the registered PLMN is not
available, and remains in manual mode. -/
@[req "REQ-23122-4.4.3.1.0-015" "REQ-23122-4.4.3.1.0-016" "REQ-23122-4.4.3.1.0-017"]
def manualHomeException (ch : Choices) (st : Registered) (o : ReturnOptions) :
    Option (Combo × SelMode) :=
  if o.manualHome && (X.registeredCombos st).isEmpty then
    (X.catI ch).head?.map (·, .manual)
  else none

theorem manualHomeException_stays_manual (ch : Choices) (st : Registered) (o : ReturnOptions)
    (c : Combo) (m : SelMode) (h : X.manualHomeException ch st o = some (c, m)) : m = .manual := by
  unfold manualHomeException at h
  split at h
  · cases hc : (X.catI ch).head? with
    | none => rw [hc] at h; simp at h
    | some x => rw [hc] at h; simp at h; exact h.2.symm
  · simp at h

/-- While it may keep looking for the registered PLMN, the MS does not start the
procedure of clause 4.4.3.1.1. -/
@[req "REQ-23122-4.4.3.1.0-018"]
def keepsLooking (st : Registered) (o : ReturnOptions) : Bool :=
  o.keepLooking && (X.registeredCombos st).isEmpty

/-- The operator controls, through the SIM configuration, whether an MS may
return to the home PLMN instead of the registered one. -/
@[req "REQ-23122-4.4.3.1.0-005"]
theorem switchOn_home_needs_permission (ch : Choices) (st : Registered) (o : ReturnOptions)
    (mode : SelMode) (h : o.operatorPermitsHome = false) :
    X.switchOn ch mode st o = X.switchOn ch mode st { o with preferHome := false } := by
  simp [switchOn, leavesRegistered, h]

end SelContext

/-- An MS in A/Gb mode that has voice capability, or does not support packet
services, does not search for CPBCCH carriers. -/
@[req "REQ-23122-4.4.3.1.0-009" "REQ-23122-4.4.3.1.0-010" "REQ-23122-4.4.3.1.1-002"]
def searchesCpbcch (agbOrGsmCompact voiceCapable packetService : Bool) : Bool :=
  !(agbOrGsmCompact && (voiceCapable || !packetService))

/-- An MS that does not support E-UTRA or other restriction may treat a cell with
the SoLSA escape PLMN code as belonging to a forbidden PLMN. -/
@[req "REQ-23122-3.1-013"]
def escapeCellForbidden (supportsSolsa agbMode : Bool) (isEscapeCell treatAsForbidden : Bool) : Bool :=
  !supportsSolsa && agbMode && isEscapeCell && treatAsForbidden

/-- In GAN mode, after "Location not allowed" the MS may select another PLMN so
that GAN registration can be attempted again. -/
@[req "REQ-23122-3.1-022"]
def ganRetry (ganMode locationNotAllowed reselect : Bool) : Bool :=
  ganMode && locationNotAllowed && reselect

/-- In a shared network, among the PLMN identities of one suitable cell the MS
keeps the registered PLMN when it is among them. -/
@[req "REQ-23122-4.4.3.0-009" "REQ-23122-4.4.3.0-010" "REQ-23122-4.4.3.0-011"]
def chooseSharedPlmn (rplmn : Option PlmnId) (broadcast : List PlmnId)
    (other : List PlmnId → Option PlmnId) : Option PlmnId :=
  match rplmn with
  | some r => if broadcast.contains r then some r else other broadcast
  | none => other broadcast

theorem chooseSharedPlmn_registered (r : PlmnId) (l : List PlmnId)
    (other : List PlmnId → Option PlmnId) (h : r ∈ l) :
    chooseSharedPlmn (some r) l other = some r := by
  simp [chooseSharedPlmn, h]

end FiveGLean.TS23122
