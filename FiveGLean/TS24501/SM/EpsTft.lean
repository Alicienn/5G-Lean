import FiveGLean.TS24501.SM.EstAccept

/-!
# TFT errors of a mapped EPS bearer context (TS 24.501 clause 6.4.1.3 b)

The traffic flow template is EPS parameter 03H of the context; TS 24.301 codes it as the Traffic
flow template IE of TS 24.008 clause 10.5.6.12. `tftCheck` reads its value and returns the error
of the clause, and `mappedTftErr` is that check on a mapped EPS bearer context. The only error it
cannot determine is that the components of a packet filter conflict, which the specification
leaves outside its scope (`MappedTftCtx.ineffective`).
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE.Sm

/-- A packet filter of the TFT. -/
structure TftFilter where
  /-- Packet filter identifier, bits 4 to 1 of the first octet. -/
  id : Nat
  /-- Packet filter direction, bits 6 and 5: 2 is uplink only, 3 is bidirectional. -/
  direction : Nat
  precedence : UInt8
  contents : Bytes
  deriving DecidableEq, Repr

/-- `n` packet filters read from the octets, with the octets left after them. -/
def tftFilters : Nat → Bytes → Option (List TftFilter × Bytes)
  | 0, b => some ([], b)
  | n + 1, h :: p :: l :: b =>
    if l.toNat ≤ b.length then
      (tftFilters n (b.drop l.toNat)).map fun r =>
        (⟨h.toNat % 16, h.toNat / 16 % 4, p, b.take l.toNat⟩ :: r.1, r.2)
    else none
  | _ + 1, _ => none

/-- The length of the value field of a packet filter component type; `none` for a reserved
type. -/
def tftComponentLength : Nat → Option Nat
  | 0x10 | 0x11 => some 8
  | 0x20 => some 32
  | 0x21 | 0x23 => some 17
  | 0x30 => some 1
  | 0x40 | 0x50 | 0x70 | 0x83 | 0x84 | 0x87 => some 2
  | 0x41 | 0x51 | 0x60 => some 4
  | 0x80 => some 3
  | 0x81 | 0x82 => some 6
  | 0x85 | 0x86 => some 1
  | _ => none

/-- The component types of the contents of a packet filter; `none` when a type is reserved or a
value field is cut short. -/
def tftComponentTypes : Nat → Bytes → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, t :: b =>
    match tftComponentLength t.toNat with
    | some n =>
      if n ≤ b.length then (tftComponentTypes fuel (b.drop n)).map (t.toNat :: ·) else none
    | none => none

/-- The coding of a packet filter is correct: at least one component, no reserved component type,
no type twice, and one only of the remote addresses, of the local addresses, of the local ports
and of the remote ports. -/
def TftFilter.wellFormed (f : TftFilter) : Bool :=
  match tftComponentTypes f.contents.length f.contents with
  | some ts =>
    !ts.isEmpty && decide ts.Nodup &&
    [[0x10, 0x20, 0x21], [0x11, 0x23], [0x40, 0x41], [0x50, 0x51]].all fun g =>
      decide ((ts.filter fun t => g.contains t).length ≤ 1)
  | none => false

/-- What the check of a TFT needs besides the TFT. -/
structure MappedTftCtx where
  /-- The packet filters of the other TFTs of the PDN connection: the evaluation precedence and
  whether the filter belongs to the default EPS bearer context. -/
  old : List (UInt8 × Bool) := []
  /-- The TFT is assigned to a dedicated EPS bearer context. -/
  dedicated : Bool := false
  /-- The components of the filter conflict, so that no IP packet ever fits it; how the UE
  determines this is outside the scope of TS 24.501. -/
  ineffective : TftFilter → Bool := fun _ => false

/-- The errors of the packet filters of a "Create new TFT" operation. -/
def tftFilterErr (x : MappedTftCtx) (fs : List TftFilter) : Option TftErr :=
  if fs.any x.ineffective || (x.dedicated && !fs.any fun f => decide (2 ≤ f.direction)) then
    some .pfSemantic
  else if !decide (fs.map (·.id)).Nodup then some .pfDuplicateIds
  else if fs.any fun f => x.old.any fun p => p.1 == f.precedence && p.2 then
    some .pfDuplicatePrecedenceOldDefault
  else if !decide (fs.map (·.precedence)).Nodup || !fs.all TftFilter.wellFormed then some .pfOther
  else if fs.any fun f => x.old.any fun p => p.1 == f.precedence then
    some .pfDuplicatePrecedenceOldNonDefault
  else none

/-- The error of the value of a Traffic flow template IE: octet 3 has the TFT operation code
(bits 8 to 6, 1 is "Create new TFT"), the E bit and the number of packet filters. -/
def tftCheck (x : MappedTftCtx) : Bytes → Option TftErr
  | [] => some .syntacticalOperation
  | o :: b =>
    if o.toNat / 32 != 1 then some .semanticOperation
    else if o.toNat % 16 == 0 then some .syntacticalOperation
    else match tftFilters (o.toNat % 16) b with
      | none => some .syntacticalOperation
      | some (fs, rest) =>
        -- without the E bit no parameters list follows the packet filter list
        if o.toNat / 16 % 2 == 0 && !rest.isEmpty then some .syntacticalOperation
        else tftFilterErr x fs

/-- The check of the traffic flow template of a mapped EPS bearer context, when the context
includes one. -/
@[req "REQ-24501-6.4.1.3-099"]
def mappedTftErr (x : MappedTftCtx) (c : MappedEpsBearerContext) : Option TftErr :=
  (c.params.find? (·.id == 3)).bind fun p => tftCheck x p.val

/-- A context for which the TFT check finds an error is deleted with the cause of that error,
unless the context already has an error in the mapped EPS bearer operation. -/
theorem epsActions_tftErr {cfg : AccCfg} {others : List Nat} {ms : List MappedEpsBearerContext}
    {c : MappedEpsBearerContext} {e : TftErr} {cause : Nat} (hc : c ∈ ms) (hop : c.op = .create)
    (hebi : others.contains c.ebi.val = false) (hp : cfg.epsParamsInvalid c = false)
    (he : cfg.tftErr c = some e)
    (hcause : (e = .semanticOperation ∧ cause = 41) ∨ (e = .syntacticalOperation ∧ cause = 42) ∨
      (e = .pfSemantic ∧ cause = 44) ∨ (e = .pfDuplicateIds ∧ cause = 45) ∨
      (e = .pfDuplicatePrecedenceOldDefault ∧ cause = 45) ∨ (e = .pfOther ∧ cause = 45)) :
    .deleteEps c.ebi.val cause ∈ epsActions cfg others ms := by
  refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
  have h1 : (c.op != .create) = false := by simp [hop]
  rcases hcause with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    subst h h' <;> simp only [h1, hebi, hp, he, Bool.or_self] <;> simp

/-- A TFT operation other than "Create new TFT" deletes the mapped EPS bearer context with 5GSM
cause #41. -/
@[req "REQ-24501-6.4.1.3-100"]
theorem epsActions_tftOperation {cfg : AccCfg} {others : List Nat}
    {ms : List MappedEpsBearerContext} {c : MappedEpsBearerContext} {x : MappedTftCtx} {p : Tlv}
    {o : UInt8} {b : Bytes} (hc : c ∈ ms) (hop : c.op = .create)
    (hebi : others.contains c.ebi.val = false) (hp : cfg.epsParamsInvalid c = false)
    (hcheck : cfg.tftErr c = mappedTftErr x c)
    (htft : c.params.find? (·.id == 3) = some p) (hv : p.val = o :: b)
    (ho : o.toNat / 32 ≠ 1) : .deleteEps c.ebi.val 41 ∈ epsActions cfg others ms := by
  refine epsActions_tftErr (e := .semanticOperation) hc hop hebi hp ?_ (Or.inl ⟨rfl, rfl⟩)
  simp [hcheck, mappedTftErr, htft, hv, tftCheck, ho]

/-- "Create new TFT" with an empty packet filter list, or with fewer packet filters in the list
than the number of packet filters says (or more octets after them), deletes the mapped EPS bearer
context with 5GSM cause #42. -/
@[req "REQ-24501-6.4.1.3-101"]
theorem epsActions_tftSyntax {cfg : AccCfg} {others : List Nat}
    {ms : List MappedEpsBearerContext} {c : MappedEpsBearerContext} {x : MappedTftCtx} {p : Tlv}
    {o : UInt8} {b : Bytes} (hc : c ∈ ms) (hop : c.op = .create)
    (hebi : others.contains c.ebi.val = false) (hp : cfg.epsParamsInvalid c = false)
    (hcheck : cfg.tftErr c = mappedTftErr x c)
    (htft : c.params.find? (·.id == 3) = some p) (hv : p.val = o :: b)
    (ho : o.toNat / 32 = 1)
    (hs : o.toNat % 16 = 0 ∨ tftFilters (o.toNat % 16) b = none ∨
      (∃ fs rest, tftFilters (o.toNat % 16) b = some (fs, rest) ∧ o.toNat / 16 % 2 = 0 ∧
        rest ≠ [])) :
    .deleteEps c.ebi.val 42 ∈ epsActions cfg others ms := by
  refine epsActions_tftErr (e := .syntacticalOperation) hc hop hebi hp ?_
    (Or.inr (Or.inl ⟨rfl, rfl⟩))
  simp only [hcheck, mappedTftErr, htft, Option.bind_some, hv, tftCheck, ho]
  rcases hs with h | h | ⟨fs, rest, h, he, hr⟩
  · simp [h]
  · by_cases h0 : o.toNat % 16 = 0
    · simp [h0]
    · simp [h0, h]
  · by_cases h0 : o.toNat % 16 = 0
    · simp [h0]
    · simp [h0, h, he, hr]

/-- The octets of a "Create new TFT" operation whose packet filter list reads as `fs`. -/
structure CreatesTft (c : MappedEpsBearerContext) (fs : List TftFilter) : Prop where
  intro ::
  reads : ∃ p o b rest, c.params.find? (·.id == 3) = some p ∧ p.val = o :: b ∧
    o.toNat / 32 = 1 ∧ o.toNat % 16 ≠ 0 ∧ tftFilters (o.toNat % 16) b = some (fs, rest) ∧
    (o.toNat / 16 % 2 = 0 → rest = [])

theorem mappedTftErr_creates {x : MappedTftCtx} {c : MappedEpsBearerContext}
    {fs : List TftFilter} (h : CreatesTft c fs) : mappedTftErr x c = tftFilterErr x fs := by
  obtain ⟨p, o, b, rest, htft, hv, ho, h0, hf, hr⟩ := h.reads
  simp only [mappedTftErr, htft, Option.bind_some, hv, tftCheck, ho, hf]
  by_cases he : o.toNat / 16 % 2 = 0
  · simp [h0, he, hr he]
  · simp [h0, he]

/-- A packet filter whose components conflict, or a dedicated EPS bearer context whose TFT has no
packet filter applicable for the uplink direction, deletes the mapped EPS bearer context with
5GSM cause #44. -/
@[req "REQ-24501-6.4.1.3-102"]
theorem epsActions_tftFilterSemantic {cfg : AccCfg} {others : List Nat}
    {ms : List MappedEpsBearerContext} {c : MappedEpsBearerContext} {x : MappedTftCtx}
    {fs : List TftFilter} (hc : c ∈ ms) (hop : c.op = .create)
    (hebi : others.contains c.ebi.val = false) (hp : cfg.epsParamsInvalid c = false)
    (hcheck : cfg.tftErr c = mappedTftErr x c) (hfs : CreatesTft c fs)
    (hs : (∃ f ∈ fs, x.ineffective f = true) ∨
      (x.dedicated = true ∧ ∀ f ∈ fs, f.direction ≠ 2 ∧ f.direction < 3)) :
    .deleteEps c.ebi.val 44 ∈ epsActions cfg others ms := by
  refine epsActions_tftErr (e := .pfSemantic) hc hop hebi hp ?_
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hcond : (fs.any x.ineffective ||
      (x.dedicated && !fs.any fun f => decide (2 ≤ f.direction))) = true := by
    rcases hs with ⟨f, hf, hi⟩ | ⟨hd, hu⟩
    · simp [List.any_eq_true.mpr ⟨f, hf, hi⟩]
    · have : (fs.any fun f => decide (2 ≤ f.direction)) = false := by
        rw [List.any_eq_false]
        intro f hf
        have := hu f hf
        simp; omega
      simp [hd, this]
  rw [hcheck, mappedTftErr_creates hfs, tftFilterErr, ite_eq_left hcond]

/-- Identical packet filter identifiers, a precedence value of a packet filter of the default EPS
bearer context, or another coding error of a packet filter delete the mapped EPS bearer context
with 5GSM cause #45. -/
@[req "REQ-24501-6.4.1.3-104" "REQ-24501-6.4.1.3-105"]
theorem epsActions_tftFilterSyntax {cfg : AccCfg} {others : List Nat}
    {ms : List MappedEpsBearerContext} {c : MappedEpsBearerContext} {x : MappedTftCtx}
    {fs : List TftFilter} (hc : c ∈ ms) (hop : c.op = .create)
    (hebi : others.contains c.ebi.val = false) (hp : cfg.epsParamsInvalid c = false)
    (hcheck : cfg.tftErr c = mappedTftErr x c) (hfs : CreatesTft c fs)
    (hsem : ∀ f ∈ fs, x.ineffective f = false)
    (hup : x.dedicated = true → ∃ f ∈ fs, 2 ≤ f.direction)
    (hs : ¬ (fs.map (·.id)).Nodup ∨
      (∃ f ∈ fs, ∃ q ∈ x.old, q.1 = f.precedence ∧ q.2 = true) ∨
      (∃ f ∈ fs, f.wellFormed = false)) :
    .deleteEps c.ebi.val 45 ∈ epsActions cfg others ms := by
  have hno : (fs.any x.ineffective ||
      (x.dedicated && !fs.any fun f => decide (2 ≤ f.direction))) = false := by
    have h1 : fs.any x.ineffective = false := by
      rw [List.any_eq_false]
      intro f hf
      simp [hsem f hf]
    rcases hd : x.dedicated
    · simp [h1]
    · obtain ⟨f, hf, h2⟩ := hup hd
      have : (fs.any fun f => decide (2 ≤ f.direction)) = true :=
        List.any_eq_true.mpr ⟨f, hf, by simpa using h2⟩
      simp [h1, this]
  have herr : ∃ e, mappedTftErr x c = some e ∧ (e = .pfDuplicateIds ∨
      e = .pfDuplicatePrecedenceOldDefault ∨ e = .pfOther) := by
    rw [mappedTftErr_creates hfs, tftFilterErr, ite_eq_right (by simp [hno])]
    split
    · exact ⟨_, rfl, Or.inl rfl⟩
    · rename_i hid
      split
      · exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
      · rename_i hold
        split
        · exact ⟨_, rfl, Or.inr (Or.inr rfl)⟩
        · rename_i hbad
          exfalso
          rcases hs with h | ⟨f, hf, q, hq, h1, h2⟩ | ⟨f, hf, h⟩
          · exact hid (by simpa using h)
          · exact hold (List.any_eq_true.mpr ⟨f, hf, List.any_eq_true.mpr ⟨q, hq, by simp [h1, h2]⟩⟩)
          · apply hbad
            have : fs.all TftFilter.wellFormed = false := by
              rw [List.all_eq_false]
              exact ⟨f, hf, by simp [h]⟩
            simp [this]
  obtain ⟨e, he, hcases⟩ := herr
  refine epsActions_tftErr (e := e) hc hop hebi hp (hcheck.trans he) ?_
  rcases hcases with h | h | h <;> simp [h]

end FiveGLean.TS24501.SM.Est
