/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Gaps

/-!
# Properties of the NAS security decisions of `Gaps`

* `attach_keeps_five`, `initialReg_keeps_eps`: the EPS and 5G NAS security
  contexts of a UE in dual-registration mode are maintained independently.
* `ueMapped_macFail`: a container whose MAC fails is invalid.
* `wrap_null`: with 5G-IA0 the NAS COUNT wrap-around changes nothing.
* `wrap_authenticate`: close to wrap around with no non-current context, the AMF
  authenticates.
* `failure_serviceReject`: a failed service request with only non-emergency
  PDU sessions is rejected with cause #9 and the store is unchanged.
* `rinmr_of_smc`: every failure handled by a security mode control procedure
  sets RINMR.
* `otherAccessCounts_fresh`: a new K_AMF resets the counts of the other access.
-/

namespace FiveGLean.TS24501.Security.Gaps

open FiveGLean.Core FiveGLean.TS24501.Security

theorem attach_keeps_five {E : Type} (d : Dual E) (e : E) : (d.attach e).five = d.five := rfl

theorem initialReg_keeps_eps {E : Type} (d : Dual E) (s : Store) :
    (d.initialReg s).eps = d.eps := rfl

theorem replaceFirst_head (r : Records) (h : r.multi = true) (a b : Bool) (n : SecCtx) :
    (r.replaceFirst a b n).recs.head? = some n := by
  unfold Records.replaceFirst
  simp only [h]
  by_cases h1 : (a || !b) = true <;> simp [h1]

theorem ueMapped_macFail (kdf : Bytes → Bytes) (k l : Bytes) (c : S1N1Container)
    (h : (c.algs == Algs.null) = false) : ueMapped kdf k l false false c = .invalid := by
  simp [ueMapped, h]

theorem ueMapped_macFail_noEmergency (kdf : Bytes → Bytes) (k l : Bytes) (c : S1N1Container) :
    ueMapped kdf k l false false c = .invalid := by
  simp [ueMapped]

theorem wrap_null (m : Nat) (st : Store) (dl ul : NasCount) :
    amfWrapAction m true st dl ul = .continueCurrent := by
  unfold amfWrapAction
  by_cases h : (closeToWrap m dl || closeToWrap m ul) = true <;> simp_all

theorem wrap_authenticate (m : Nat) (dl ul : NasCount) (h : closeToWrap m dl = true)
    (st : Store) (hn : st.nonCurrent = none) : amfWrapAction m false st dl ul = .authenticate := by
  simp [amfWrapAction, h, hn]

/-- Either count close to wrap around triggers the action (F12). -/
theorem wrap_authenticate_ul (m : Nat) (dl ul : NasCount) (h : closeToWrap m ul = true)
    (st : Store) (hn : st.nonCurrent = none) : amfWrapAction m false st dl ul = .authenticate := by
  simp [amfWrapAction, h, hn]

theorem failure_serviceReject (a b c d : Bool) :
    onIntegrityFailure a b c d (.serviceRequest true) = .serviceReject9 := rfl

theorem afterFailedAuthentication_id (st : Store) : afterFailedAuthentication st = st := rfl

theorem rinmr_of_smc : rinmrSet .authenticateThenSmc = true ∧ rinmrSet .mappedThenSmc = true ∧
    rinmrSet .smcOnly = true ∧ rinmrSet .serviceReject9 = false := ⟨rfl, rfl, rfl, rfl⟩

theorem otherAccessCounts_fresh (c : SecCtx) : otherAccessCounts true c = c.resetCounts := rfl

theorem otherAccessCounts_same (c : SecCtx) : otherAccessCounts false c = c := rfl

theorem releaseAfterService_emergency {P : Type} (e : P → Bool) (l : List P) :
    ∀ p ∈ releaseAfterService true e l, e p = true := by
  intro p hp
  simpa [releaseAfterService] using (List.mem_filter.mp hp).2

theorem abortSmc_registration : abortSmc .registration = .reinitiateRegistration := rfl

theorem abortSmc_tai : abortSmc (.serviceRequest false) = .registrationProcedure := rfl

theorem mayCreate_mapped (a : Bool) : mayCreate false a .s1ToN1Mapped = false := by
  simp [mayCreate]

/-- Only the downlink NAS COUNT is reset (F20). -/
theorem amfInitialSmc_counts (m : SecCtx) (a : Algs) (r : Bytes) :
    (amfInitialSmc m a r).2.tx = Tx.fresh ∧ (amfInitialSmc m a r).2.rx = m.rx := ⟨rfl, rfl⟩

/-- The initial SECURITY MODE COMMAND carries the replayed capabilities (F2). -/
theorem amfInitialSmc_replayed (m : SecCtx) (a : Algs) (r : Bytes) :
    (amfInitialSmc m a r).1.replayedCaps = r := rfl

/-- A valid current context always gives an integrity protected initial message (F1). -/
theorem splitInitial_protected (cipher : Bytes → Bytes) (k : InitialKind) (c w n : Bytes)
    (o : Option Bytes) (h : Bool) :
    (splitInitial cipher true k c w n o h).integrityProtected = true := by
  cases k <;> cases o <;> cases h <;> simp [splitInitial]

/-- The MAC input of a container starts at octet 7 of the IE (F11). -/
theorem containerIntegrityInput_length (v : Bytes) :
    (containerIntegrityInput v).length = v.length - 4 := by
  simp [containerIntegrityInput]

/-- The uplink count of the mapped EPS context is that of the AMF receiver (F7). -/
theorem amfMappedEps_ul (kdf : Bytes → NasCount → Bytes) (c : SecCtx) :
    (amfMappedEps kdf c).2.1 = c.rx.largest.getD NasCount.zero := rfl

theorem amfMappedEps_dl (kdf : Bytes → NasCount → Bytes) (c : SecCtx) :
    (amfMappedEps kdf c).2.2 = c.tx.next := rfl

theorem nullAllowed_needs_emergency (a b c d : Bool) :
    nullAllowed a b c d (.initialRegistration false) = false := by
  simp [nullAllowed]

theorem setEpsAlgs_keeps (s i : Bool) (c : SecCtx) : setEpsAlgs s i c none none = c := by
  unfold setEpsAlgs; cases s <;> simp

theorem reestablish_fails (ch : Reestablish) (t n : Bool) :
    reestablish .macFailed ch t n = none := rfl

end FiveGLean.TS24501.Security.Gaps
