/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.PERPrims

/-!
# The generic PER round-trip theorem

For every environment, schema, variant (ALIGNED or UNALIGNED), fuel, start
position and value: if the encoder produces bits, the decoder reads the same
value back from those bits followed by anything, and stops exactly at their
end (`roundTrip`). For complete encodings in octets, decoding the encoding
gives the value back (`roundTrip_bytes`).

The proof is by induction on the fuel; one level (`rt_step`) is proved from
the primitive lemmas of `PERPrims.lean` and the lemmas below for SEQUENCE
(X.691 clause 19) and CHOICE (clause 23).
-/

namespace FiveGLean.ASN1.PER

open FiveGLean.ASN1

section Structured

variable (al : Bool) (g : Nat) {rec : Ty → Val → Enc} {drec : Ty → Dec Val}
  (hrec : ∀ t v, RT (rec t v) (drec t) v)
include hrec

/-- Root components (X.691 clause 19.4), given the preamble. -/
theorem rt_comps : ∀ (fs : Comps) (vs : List (Option Val)),
    RT (encComps rec fs vs) (decComps drec fs (preamble fs vs)) vs
  | [], [] => by simpa [encComps, preamble, decComps] using RT.pure ([] : List (Option Val))
  | [], _ :: _ => by simpa [encComps] using RT.fail
  | (_, _, _) :: _, [] => by simpa [encComps] using RT.fail
  | (_, t, pr) :: fs, some v :: vs => by
    have ih := rt_comps fs vs
    cases h : pr.isOpt
    · simp only [encComps, preamble, decComps, h]
      exact RT.guard fun _ => RT.seq (hrec t v) (RT.map (some v :: ·) ih)
    · simp only [encComps, preamble, decComps, h]
      exact RT.guard fun _ => RT.seq (hrec t v) (RT.map (some v :: ·) ih)
  | (_, t, pr) :: fs, none :: vs => by
    have ih := rt_comps fs vs
    cases h : pr.isOpt
    · simpa [encComps, h, Enc.guard] using RT.fail
    · simp only [encComps, preamble, decComps, h, Enc.guard, ite_true]
      exact RT.map (none :: ·) ih

/-- Preamble and root components (X.691 clauses 19.2 to 19.4). -/
theorem rt_root (fs : Comps) (vs : List (Option Val)) :
    RT (encRoot rec fs vs) (decRoot drec fs) vs := by
  unfold encRoot decRoot
  refine RT.guard fun h => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hb := RT.bits (preamble fs vs)
  rw [h.1] at hb
  exact RT.seq hb (rt_comps hrec fs vs)

/-- One extension addition (X.691 clause 19.9). -/
theorem rt_add (adds : List ExtAdd) (i : Nat) (v : Val) :
    RT (encAdd al g rec adds i v) (decAdd al g drec adds i) v := by
  unfold encAdd decAdd
  rcases hi : adds[i]? with _ | ⟨_, t, _⟩ | comps
  · cases v <;> try exact RT.fail
    exact RT.map Val.open (rt_octetsU al g _)
  · exact rt_open al g _ _ _ (hrec t v)
  · cases v with
    | seq vs ext =>
      cases ext with
      | nil =>
        refine RT.guard fun _ => ?_
        exact rt_open al g _ _ _ (RT.map (fun r => Val.seq r []) (rt_root hrec comps vs))
      | cons _ _ => exact RT.fail
    | _ => exact RT.fail

/-- The present extension additions, given the bitmap. -/
theorem rt_adds (adds : List ExtAdd) : ∀ (i : Nat) (ext : List (Option Val)),
    RT (encAdds al g rec adds i ext) (decAdds al g drec adds i (ext.map Option.isSome)) ext
  | _, [] => by simpa [encAdds, decAdds] using RT.pure ([] : List (Option Val))
  | i, some v :: ext => by
    simp only [encAdds, decAdds, List.map_cons, Option.isSome_some]
    exact RT.seq (rt_add al g hrec adds i v) (RT.map (some v :: ·) (rt_adds adds (i + 1) ext))
  | i, none :: ext => by
    simp only [encAdds, decAdds, List.map_cons, Option.isSome_none]
    exact RT.map (none :: ·) (rt_adds adds (i + 1) ext)

/-- SEQUENCE (X.691 clause 19). -/
theorem rt_seq (fs : Comps) (ext : Option (List ExtAdd)) (root extv : List (Option Val)) :
    RT (encSeq al g rec fs ext root extv) (decSeq al g drec fs ext) (Val.seq root extv) := by
  cases ext with
  | none =>
    unfold encSeq decSeq
    refine RT.guard fun h => ?_
    have : extv = [] := by simpa using h
    subst this
    exact RT.map (fun r => Val.seq r []) (rt_root hrec fs root)
  | some adds =>
    unfold encSeq decSeq
    refine RT.guard fun h => ?_
    cases heb : extv.any Option.isSome
    · have : extv = [] := by simp [heb] at h; simpa using h
      subst this
      exact RT.seq (RT.bit false) (RT.seq (rt_root hrec fs root) (RT.pure _))
    · refine RT.seq (RT.bit true) (RT.seq (rt_root hrec fs root) ?_)
      have hbm := rt_nslen al g Enc.emit Dec.bits (extv.map Option.isSome)
        (fun ys _ => RT.bits ys)
      exact RT.seq hbm (RT.map (Val.seq root) (rt_adds al g hrec adds 0 extv))

/-- CHOICE (X.691 clause 23). -/
theorem rt_choice (root : List (String × Ty)) (ext : Option (List (String × Ty)))
    (idx : Nat) (v : Val) :
    RT (encChoice al g rec root ext idx v) (decChoice al g drec root ext)
      (Val.choice idx v) := by
  unfold encChoice decChoice
  refine RT.seq (rt_index al g _ _ idx) ?_
  by_cases hidx : idx < root.length
  · simp only [hidx, ite_true]
    cases hr : root[idx]? with
    | none => exact RT.fail
    | some a => exact RT.map (Val.choice idx) (hrec a.2 v)
  · simp only [hidx, ite_false]
    cases hr : (ext.getD [])[idx - root.length]? with
    | some a => exact RT.map (Val.choice idx) (rt_open al g _ _ _ (hrec a.2 v))
    | none =>
      cases v with
      | «open» os => exact RT.map (fun o => Val.choice idx (Val.open o)) (rt_octetsU al g os)
      | _ => exact RT.fail

end Structured

/-- One level of the codec. -/
theorem rt_step (env : Env) (al : Bool) (g : Nat) {rec : Ty → Val → Enc}
    {drec : Ty → Dec Val} (hrec : ∀ t v, RT (rec t v) (drec t) v) :
    ∀ t v, RT (encodeStep env al g rec t v) (decodeStep env al g drec t) v := by
  intro t v
  cases t with
  | boolean => cases v <;> first | exact RT.fail | exact RT.map Val.bool (RT.bit _)
  | null => cases v <;> first | exact RT.fail | exact RT.pure _
  | integer c => cases v <;> first | exact RT.fail | exact RT.map Val.int (rt_int al g c _)
  | enumerated r e =>
    cases v <;> first | exact RT.fail | exact RT.map Val.enum (rt_index al g _ _ _)
  | bitString sz =>
    cases v <;> first | exact RT.fail | exact RT.map Val.bits (rt_sized al g sz _ _ _ _ _ (fun ys _ => RT.bits ys))
  | octetString sz =>
    cases v <;> first | exact RT.fail | exact RT.map Val.octets (rt_sized al g sz _ _ _ _ _ (fun ys _ => RT.octets ys))
  | charString k a sz =>
    cases v <;> first | exact RT.fail | exact RT.map Val.chars (rt_sized al g sz _ _ _ _ _
          (fun ys _ => RT.list ys (fun c _ => rt_char al a c)))
  | utf8String => cases v <;> first | exact RT.fail | exact RT.map Val.octets (rt_octetsU al g _)
  | sequence fs ext => cases v <;> first | exact RT.fail | exact rt_seq al g hrec fs ext _ _
  | sequenceOf t sz =>
    cases v <;> first | exact RT.fail | exact RT.map Val.seqOf (rt_sized al g sz _ _ _ _ _
          (fun ys _ => RT.list ys (fun x _ => hrec t x)))
  | choice root ext => cases v <;> first | exact RT.fail | exact rt_choice al g hrec root ext _ _
  | openType => cases v <;> first | exact RT.fail | exact RT.map Val.open (rt_octetsU al g _)
  | ref i =>
    simp only [encodeStep, decodeStep]
    cases env.get? i with
    | none => exact RT.fail
    | some t => exact hrec t v

/-- **Round trip of the generic PER codec.** For every environment, variant,
fuel, schema and value: whatever bits `encode` produces at position `p`,
`decode` reads the value back from them followed by any bits `s`, consuming
exactly the encoding. -/
theorem roundTrip (env : Env) (al : Bool) :
    ∀ (fuel : Nat) (t : Ty) (v : Val), RT (encode env al fuel t v) (decode env al fuel t) v
  | 0, _, _ => RT.fail
  | f + 1, t, v => rt_step env al (f + 1) (roundTrip env al f) t v

/-- Same statement, unfolded. -/
theorem roundTrip' (env : Env) (al : Bool) (fuel : Nat) (t : Ty) (v : Val) (p : Nat)
    (bs : Bits) (h : encode env al fuel t v p = some bs) (s : Bits) :
    (decode env al fuel t).run p (bs ++ s) = some (v, p + bs.length, s) :=
  roundTrip env al fuel t v p bs h s

/-- **Round trip of complete encodings** (X.691 clause 11.1): decoding the
octets produced by `encodeBytes` gives the value back. -/
theorem roundTrip_bytes (env : Env) (al : Bool) (fuel : Nat) (t : Ty) (v : Val)
    (os : List UInt8) (h : encodeBytes env al fuel t v = some os) :
    decodeBytes env al fuel t os = some v := by
  unfold encodeBytes at h
  split at h
  · cases h
  · rename_i bs hbs
    simp only at h
    split at h
    · rename_i hcb
      cases h
      have hcb' : octetsToBits (bitsToOctets (bs ++ padZeros bs)) = bs ++ padZeros bs := by
        simpa using hcb
      unfold decodeBytes
      rw [hcb', roundTrip env al fuel t v 0 bs hbs (padZeros bs)]
      simp only [padZeros_all, ite_true]
    · cases h

/-- UNALIGNED PER round trip (RRC). -/
theorem uper_roundTrip (env : Env) (t : Ty) (v : Val) (os : List UInt8)
    (h : uperEncode env t v = some os) : uperDecode env t os = some v :=
  roundTrip_bytes env false defaultFuel t v os h

/-- ALIGNED PER round trip (NGAP, F1AP, E1AP, XnAP). -/
theorem aper_roundTrip (env : Env) (t : Ty) (v : Val) (os : List UInt8)
    (h : aperEncode env t v = some os) : aperDecode env t os = some v :=
  roundTrip_bytes env true defaultFuel t v os h

end FiveGLean.ASN1.PER
