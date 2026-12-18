/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Msg.Tables

/-!
# Positional views of every message

`View s` is the content of a message with description `s` read by position: the
imperative values and, for each IE of the non-imperative part in table order,
`none` (absent) or its value. `View.toBody` and `View.ofBody` convert to and from
the generic `Body`; `ofBody_toBody` is proved once for every message whose IEs have
pairwise distinct IEIs (`Disjoint`, checked by `decide` for the 56 messages).
Typed IE codecs of `IE/*.lean` are applied on top of these values.
-/

namespace FiveGLean.TS24501.Msg

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007

/-- The value of an IE of the non-imperative part. -/
inductive IEVal where
  | half (v : Fin 16)
  | flag
  | octets (v : Bytes)
  deriving Repr, DecidableEq

namespace IEVal

/-- The RawIE for a shape and a value, if they fit. -/
def mk : IEShape → IEVal → Option RawIE
  | .tv1 i, .half v => some (.t1 i v)
  | .t2 i, .flag => some (.t2 i)
  | .tv3 i _, .octets v => some (.t3 i v)
  | .tlv i, .octets v => some (.t4 i v)
  | .tlve i, .octets v => some (.t6 i v)
  | _, _ => none

def extract : IEShape → RawIE → Option IEVal
  | .tv1 _, .t1 _ v => some (.half v)
  | .t2 _, .t2 _ => some .flag
  | .tv3 _ _, .t3 _ v => some (.octets v)
  | .tlv _, .t4 _ v => some (.octets v)
  | .tlve _, .t6 _ v => some (.octets v)
  | _, _ => none

/-- The value fits the shape (kind and length bounds). -/
def WellTyped (sh : IEShape) (v : IEVal) : Prop :=
  match sh, v with
  | .tv1 _, .half _ => True
  | .t2 _, .flag => True
  | .tv3 _ len, .octets v => v.length = len ∧ 1 ≤ len
  | .tlv _, .octets v => v.length ≤ 255
  | .tlve _, .octets v => v.length ≤ 65535
  | _, _ => False

theorem extract_mk {sh : IEShape} {v : IEVal} {ie : RawIE} (h : mk sh v = some ie) :
    extract sh ie = some v := by
  cases sh <;> cases v <;> simp_all [mk, extract] <;> subst h <;> rfl

end IEVal

/-- Two shapes never match the same first octet. -/
def ShapesDisjoint (a b : IEShape) : Prop := ∀ o : UInt8, ¬(a.matchesIEI o = true ∧ b.matchesIEI o = true)

instance (a b : IEShape) : Decidable (ShapesDisjoint a b) := by unfold ShapesDisjoint; infer_instance

/-- Looks the IE of a shape up in a list of received IEs. -/
def lookupIE (sh : IEShape) (ies : List RawIE) : Option IEVal :=
  ies.findSome? fun ie => if sh.matchesIEI ie.firstOctet then IEVal.extract sh ie else none

/-- The IEs of the non-imperative part for the given values (absent values give none). -/
def mkIEs : List IEShape → List (Option IEVal) → List RawIE
  | sh :: shs, v :: vs => (v.bind (IEVal.mk sh)).toList ++ mkIEs shs vs
  | _, _ => []

/-- The content of a message of description `s`, by position. -/
structure View (s : MsgSpec) where
  imp : List ImpValue
  opt : List (Option IEVal)

namespace View

def toBody {s : MsgSpec} (v : View s) : Body := ⟨v.imp, mkIEs s.knownShapes v.opt⟩

def ofBody (s : MsgSpec) (b : Body) : View s := ⟨b.imp, s.knownShapes.map (lookupIE · b.ies)⟩

/-- One value per IE, of the right kind and length, over IEs with pairwise distinct IEIs. -/
@[req "REQ-24501-9.1.1-002"]
def WellFormed {s : MsgSpec} (v : View s) : Prop :=
  s.knownShapes.Pairwise ShapesDisjoint ∧ v.opt.length = s.knownShapes.length ∧
  (∀ p ∈ s.knownShapes.zip v.opt, ∀ x, p.2 = some x → IEVal.WellTyped p.1 x)

end View

theorem lookupIE_nil (sh : IEShape) : lookupIE sh [] = none := rfl

theorem lookupIE_of_forall (sh : IEShape) (ies : List RawIE)
    (h : ∀ ie ∈ ies, sh.matchesIEI ie.firstOctet = false) : lookupIE sh ies = none := by
  induction ies with
  | nil => rfl
  | cons ie r ih =>
    simp only [lookupIE, List.findSome?_cons, h ie (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

theorem mk_matches {sh : IEShape} {v : IEVal} {ie : RawIE} (h : IEVal.mk sh v = some ie) :
    sh.matchesIEI ie.firstOctet = true := by
  cases sh <;> cases v <;> simp_all [IEVal.mk] <;> subst h <;>
    simp [IEShape.matchesIEI, RawIE.firstOctet]

theorem mkIEs_matches_other (shs : List IEShape) (vs : List (Option IEVal)) (sh : IEShape)
    (h : ∀ sh' ∈ shs, ShapesDisjoint sh sh') :
    ∀ ie ∈ mkIEs shs vs, sh.matchesIEI ie.firstOctet = false := by
  induction shs generalizing vs with
  | nil => intro ie hie; simp [mkIEs] at hie
  | cons s' shs ih =>
    cases vs with
    | nil => intro ie hie; simp [mkIEs] at hie
    | cons v vs =>
      intro ie hie
      simp only [mkIEs, List.mem_append, Option.mem_toList] at hie
      rcases hie with hie | hie
      · obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.mp hie
        have := mk_matches hm
        have hd := h s' (by simp) ie.firstOctet
        cases hb : sh.matchesIEI ie.firstOctet
        · rfl
        · exact (hd ⟨hb, this⟩).elim
      · exact ih vs (fun a ha => h a (by simp [ha])) ie hie

theorem mk_of_wellTyped {sh : IEShape} {x : IEVal} (h : IEVal.WellTyped sh x) :
    ∃ ie, IEVal.mk sh x = some ie := by
  cases sh <;> cases x <;> simp_all [IEVal.WellTyped, IEVal.mk]

theorem lookupIE_cons_match {sh : IEShape} {ie : RawIE} {x : IEVal} (rest : List RawIE)
    (hm : sh.matchesIEI ie.firstOctet = true) (hx : IEVal.extract sh ie = some x) :
    lookupIE sh (ie :: rest) = some x := by
  simp [lookupIE, List.findSome?_cons, hm, hx]

theorem lookupIE_cons_nomatch {sh : IEShape} {ie : RawIE} (rest : List RawIE)
    (hm : sh.matchesIEI ie.firstOctet = false) :
    lookupIE sh (ie :: rest) = lookupIE sh rest := by
  simp [lookupIE, List.findSome?_cons, hm]

theorem opt_roundtrip : ∀ (shs : List IEShape) (vs : List (Option IEVal)),
    shs.Pairwise ShapesDisjoint → vs.length = shs.length →
    (∀ p ∈ shs.zip vs, ∀ x, p.2 = some x → IEVal.WellTyped p.1 x) →
    shs.map (lookupIE · (mkIEs shs vs)) = vs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | sh :: shs, v :: vs, hp, hl, hw => by
    have hp' := List.pairwise_cons.mp hp
    have hl' : vs.length = shs.length := by simpa using hl
    have ih := opt_roundtrip shs vs hp'.2 hl' (fun p hp x hx => hw p (by simp [hp]) x hx)
    simp only [List.map_cons, mkIEs]
    cases v with
    | none =>
      simp only [Option.bind_none, Option.toList_none, List.nil_append]
      rw [lookupIE_of_forall sh _ (mkIEs_matches_other shs vs sh hp'.1), ih]
    | some x =>
      obtain ⟨ie, hie⟩ := mk_of_wellTyped (hw (sh, some x) (by simp) x rfl)
      simp only [Option.bind_some, hie, Option.toList_some, List.singleton_append]
      rw [lookupIE_cons_match _ (mk_matches hie) (IEVal.extract_mk hie)]
      refine congrArg (some x :: ·) (Eq.trans ?_ ih)
      refine List.map_congr_left fun sh' hsh' => ?_
      apply lookupIE_cons_nomatch
      cases hb : sh'.matchesIEI ie.firstOctet
      · rfl
      · exact ((hp'.1 sh' hsh') ie.firstOctet ⟨mk_matches hie, hb⟩).elim

theorem View.ofBody_toBody {s : MsgSpec} (v : View s) (h : v.WellFormed) :
    View.ofBody s v.toBody = v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨imp, opt⟩ := v
  simp only [View.ofBody, View.toBody]
  rw [opt_roundtrip _ _ h1 h2 h3]

theorem find_of_mem : ∀ (S : List IEShape) (sh : IEShape) (b : UInt8),
    S.Pairwise ShapesDisjoint → sh ∈ S → sh.matchesIEI b = true →
    S.find? (·.matchesIEI b) = some sh
  | [], sh, b, _, h, _ => by simp at h
  | s' :: S, sh, b, hp, hmem, hm => by
    have hp' := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [List.find?_cons, hm]
    · have hn : s'.matchesIEI b = false := by
        cases hb : s'.matchesIEI b
        · rfl
        · exact ((hp'.1 sh hmem) b ⟨hb, hm⟩).elim
      simp [List.find?_cons, hn]
      exact find_of_mem S sh b hp'.2 hmem hm

theorem mk_consistent {S : List IEShape} {sh : IEShape} {x : IEVal} {ie : RawIE}
    (hp : S.Pairwise ShapesDisjoint) (hs : sh ∈ S) (hw : IEVal.WellTyped sh x)
    (hie : IEVal.mk sh x = some ie) :
    ie.Consistent (classify .fiveGS S) := by
  have hf := find_of_mem S sh ie.firstOctet hp hs (mk_matches hie)
  cases sh <;> cases x <;> simp_all [IEVal.mk, IEVal.WellTyped] <;> subst hie <;>
    simp_all [RawIE.Consistent, classify, IEShape.kind?, RawIE.firstOctet]

theorem mkIEs_mem : ∀ (shs : List IEShape) (vs : List (Option IEVal)) (ie : RawIE),
    ie ∈ mkIEs shs vs → ∃ sh x, (sh, some x) ∈ shs.zip vs ∧ IEVal.mk sh x = some ie
  | [], _, ie, h => by cases ‹List (Option IEVal)› <;> simp [mkIEs] at h
  | sh :: shs, [], ie, h => by simp [mkIEs] at h
  | sh :: shs, v :: vs, ie, h => by
    simp only [mkIEs, List.mem_append, Option.mem_toList] at h
    rcases h with h | h
    · obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨sh, x, by simp [hx], hm⟩
    · obtain ⟨sh', x, hz, hm⟩ := mkIEs_mem shs vs ie h
      exact ⟨sh', x, by simp [hz], hm⟩

/-- Well-formed views give well-formed bodies. -/
theorem View.toBody_wellFormed {s : MsgSpec} (v : View s) (h : v.WellFormed)
    (himp : ImpMatches s.impShapes v.imp) : v.toBody.WellFormed s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨himp, ?_⟩
  intro ie hie
  obtain ⟨sh, x, hz, hm⟩ := mkIEs_mem _ _ ie hie
  have hw := h3 (sh, some x) hz x rfl
  exact mk_consistent h1 (List.of_mem_zip hz).1 hw hm

/-- Boolean check of `ShapesDisjoint` over the 256 octet values. -/
def shapesDisjointB (a b : IEShape) : Bool :=
  (List.range 256).all fun n => !(a.matchesIEI (UInt8.ofNat n) && b.matchesIEI (UInt8.ofNat n))

theorem shapesDisjointB_sound {a b : IEShape} (h : shapesDisjointB a b = true) :
    ShapesDisjoint a b := by
  intro o ⟨ha, hb⟩
  have := List.all_eq_true.mp h o.toNat (List.mem_range.mpr o.toNat_lt)
  simp [UInt8.ofNat_toNat, ha, hb] at this

/-- Boolean check that the IEIs of the non-imperative part of a message are pairwise disjoint. -/
def MsgSpec.disjointB (s : MsgSpec) : Bool :=
  let rec go : List IEShape → Bool
    | [] => true
    | a :: r => r.all (shapesDisjointB a) && go r
  go s.knownShapes

theorem MsgSpec.disjointB_sound (s : MsgSpec) (h : s.disjointB = true) :
    s.knownShapes.Pairwise ShapesDisjoint := by
  unfold MsgSpec.disjointB at h
  generalize s.knownShapes = l at h ⊢
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a r ih =>
    simp only [MsgSpec.disjointB.go, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun b hb => shapesDisjointB_sound (h.1 b hb), ih h.2⟩

-- The IEs of the non-imperative part of every message of clause 8 have pairwise disjoint
-- IEIs (computed), so `View.ofBody_toBody` and `View.toBody_wellFormed` apply to all 56.
#guard allMessages.all MsgSpec.disjointB

/-- The value of the IE called `name` (as in the message table) in a view. -/
def View.get {s : MsgSpec} (v : View s) (name : String) : Option IEVal :=
  match (s.nonImperative.zip v.opt).find? (·.1.name == name) with
  | some (_, x) => x
  | none => none

end FiveGLean.TS24501.Msg
