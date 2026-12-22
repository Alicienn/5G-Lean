/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Requests

/-!
# TS 29.531 clause 6.1.6.2.2: presence of the attributes of the slice information

The inclusion conditions of `AuthorizedNetworkSliceInfo`, proved on the replies
of the NSSF of `FiveGLean.TS29531.Selection`.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

/-- A successful registration reply carries the Allowed NSSAI of the access type
of the current Allowed NSSAI. -/
@[req "REQ-29531-6.1.6.2.2-001" "REQ-29531-6.1.6.2.2-002"]
theorem registrationReply_allowed (n : Nssf) (q : SelectionQuery) (r : SliceInfoForRegistration)
    (i : AuthorizedNetworkSliceInfo) (h : registrationReply n q r = .ok i) :
    i.allowedNssaiList ≠ [] := by
  unfold registrationReply mappingReply at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | cases h
    | (injection h with h; subst h)
  all_goals simp [withAmfs]
  all_goals repeat' split
  all_goals simp

/-- The NSSF leaves overloaded slices out of the Allowed NSSAI. -/
@[req "REQ-29531-6.1.6.2.2-003"]
theorem allowed_not_overloaded (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (req : List Snssai) (s : Snssai) (h : s ∈ allowedSnssais n t sub req) :
    n.overloaded.contains s = false := by
  have := (allowedSnssais_sound n t sub req s h).2
  simp only [Nssf.usable, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.2

/-- The Configured NSSAI is included without a Requested NSSAI, with an S-NSSAI
not valid in the PLMN, or with the Default Configured NSSAI indication. -/
@[req "REQ-29531-6.1.6.2.2-004"]
theorem needsConfigured_iff (n : Nssf) (req : List Snssai) (dflt : Bool) :
    needsConfigured n req dflt = true ↔
      req = [] ∨ (∃ s ∈ req, n.inPlmn s = false) ∨ dflt = true := by
  cases req <;> simp [needsConfigured, List.any_eq_true, or_assoc]

/-- The configured S-NSSAIs are offered by the serving PLMN and not overloaded. -/
@[req "REQ-29531-6.1.6.2.2-005" "REQ-29531-6.1.6.2.2-006"]
theorem configured_usable (n : Nssf) (sub : List SubscribedSnssai) (a b : Option Bool)
    (s : Snssai) (h : s ∈ configuredSnssais n sub a b) : n.usable none s = true := by
  unfold configuredSnssais at h
  dsimp only at h
  split at h
  · exact (List.mem_filter.mp h).2
  · exact (List.mem_filter.mp (compatible_subset _ _ _ s h)).2

/-- AMF attributes need both a Requested NSSAI and subscribed S-NSSAIs. -/
@[req "REQ-29531-6.1.6.2.2-007" "REQ-29531-6.1.6.2.2-010" "REQ-29531-6.1.6.2.2-011"]
theorem registrationReply_noAmf (n : Nssf) (q : SelectionQuery) (r : SliceInfoForRegistration)
    (i : AuthorizedNetworkSliceInfo) (h : registrationReply n q r = .ok i)
    (hr : r.requestedNssai = []) : i.targetAmfSet = none ∧ i.candidateAmfList = [] := by
  unfold registrationReply at h
  dsimp only at h
  split at h
  · have := mappingReply_plain n q r i h
    exact ⟨this.1, this.2.1⟩
  · split at h
    · cases h
    · rw [hr] at h
      simp only [List.isEmpty_nil, Bool.true_or, ite_true] at h
      injection h with h
      subst h
      exact ⟨rfl, rfl⟩

/-- The rejected NSSAI in the PLMN holds only requested S-NSSAIs that the PLMN
does not offer to the UE. -/
@[req "REQ-29531-6.1.6.2.2-013" "REQ-29531-6.1.6.2.2-014"]
theorem mem_rejectedInPlmn (n : Nssf) (sub : List SubscribedSnssai) (req : List Snssai)
    (s : Snssai) :
    s ∈ rejectedInPlmn n sub req ↔
      s ∈ req ∧ (n.inPlmn s = false ∨ (snssais sub).contains s = false) := by
  simp only [rejectedInPlmn, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff]

/-- Overloaded slices are reported in the rejected NSSAI. -/
@[req "REQ-29531-6.1.6.2.2-015" "REQ-29531-6.1.6.2.2-016" "REQ-29531-6.1.6.2.2-019" "REQ-29531-6.1.6.2.2-020"]
theorem overloaded_rejected (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (req : List Snssai) (s : Snssai) (hr : s ∈ req) (hp : n.inPlmn s = true)
    (hs : (snssais sub).contains s = true) (ho : n.overloaded.contains s = true) :
    s ∈ rejectedInTa n t sub req := by
  simp only [rejectedInTa, List.mem_filter, hp, hs, Bool.true_and, Bool.not_eq_true']
  exact ⟨hr, by simp only [Nssf.usable, ho, Bool.not_true, Bool.and_false]⟩

/-- The rejected NSSAI in the TA holds requested S-NSSAIs of the PLMN that are not
usable where the UE is. -/
@[req "REQ-29531-6.1.6.2.2-017" "REQ-29531-6.1.6.2.2-018"]
theorem mem_rejectedInTa (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (req : List Snssai) (s : Snssai) (h : s ∈ rejectedInTa n t sub req) :
    s ∈ req ∧ n.inPlmn s = true ∧ n.usable t s = false := by
  simp only [rejectedInTa, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, h.2.1.1, h.2.2⟩

/-- A PDU session reply carries the NSI information. -/
@[req "REQ-29531-6.1.6.2.2-021"]
theorem pduSessionReply_nsi (n : Nssf) (r : SliceInfoForPduSession)
    (i : AuthorizedNetworkSliceInfo) (h : pduSessionReply n r = .ok i) :
    i.nsiInformation.isSome = true := by
  unfold pduSessionReply notSupported at h
  repeat' split at h
  all_goals cases h
  rfl

/-- A reply carries `supportedFeatures` when the request did. -/
@[req "REQ-29531-6.1.6.2.2-024"]
theorem get_supportedFeatures (n : Nssf) (q : SelectionQuery) (i : AuthorizedNetworkSliceInfo)
    (h : get n q = .ok i) :
    i.supportedFeatures = selectionSupported q.supportedFeatures n.features := by
  unfold get at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · injection h with h
        subst h
        rfl
      · rename_i hp
        exact absurd h (hp i)

/-- With a target AMF set come the NRF to discover its AMFs and the NRF management
URI. -/
@[req "REQ-29531-6.1.6.2.2-025" "REQ-29531-6.1.6.2.2-026" "REQ-29531-6.1.6.2.2-027" "REQ-29531-6.1.6.2.2-028"]
theorem withAmfs_nrf (n : Nssf) (i : AuthorizedNetworkSliceInfo) (s : String)
    (ht : i.targetNssai = []) (h : n.amfSet = some s) :
    (withAmfs n i).targetAmfSet = some s ∧ (withAmfs n i).nrfAmfSet = n.nrfAmfSet ∧
      (withAmfs n i).nrfAmfSetNfMgtUri = n.nrfAmfSetNfMgtUri := by
  simp [withAmfs, ht, h]

/-- The AccessToken URI and the OAuth2 flags of the NRF. -/
@[req "REQ-29531-6.1.6.2.2-029" "REQ-29531-6.1.6.2.2-030" "REQ-29531-6.1.6.2.2-031"]
theorem withAmfs_token (n : Nssf) (i : AuthorizedNetworkSliceInfo) (s : String)
    (ht : i.targetNssai = []) (h : n.amfSet = some s) :
    (withAmfs n i).nrfAmfSetAccessTokenUri = n.nrfAmfSetAccessTokenUri ∧
      (withAmfs n i).nrfOauth2Required =
        oauth2Consistent n.nrfOauth2Required n.nrfAmfSetAccessTokenUri := by
  simp [withAmfs, ht, h]

/-- A `true` flag (keyed by NRF service name) is only sent together with the
AccessToken URI. -/
@[req "REQ-29531-6.1.6.2.2-032" "REQ-29531-6.1.6.2.2-033" "REQ-29531-6.1.6.2.2-034"]
theorem oauth2_needs_token (flags : List (String × Bool)) (token : Option Uri) (svc : String)
    (h : (svc, true) ∈ oauth2Consistent flags token) : token.isSome = true := by
  unfold oauth2Consistent at h
  split at h
  · cases h
  · rename_i hc
    cases token with
    | some _ => rfl
    | none =>
      exfalso
      apply hc
      simp only [Option.isNone_none, Bool.and_true, List.any_eq_true]
      exact ⟨(svc, true), h, rfl⟩

@[req "REQ-29531-6.1.6.2.2-035"]
theorem withAmfs_serviceSet (n : Nssf) (i : AuthorizedNetworkSliceInfo) (s : String)
    (ht : i.targetNssai = []) (h : n.amfSet = some s) :
    (withAmfs n i).targetAmfServiceSet = n.amfServiceSet := by
  simp [withAmfs, ht, h]

/-- A Target NSSAI holds S-NSSAIs the UE asked for or had rejected, subscribed,
and needs a TAI. -/
@[req "REQ-29531-6.1.6.2.2-036" "REQ-29531-6.1.6.2.2-037"]
theorem targetOf_sound (n : Nssf) (q : SelectionQuery) (sub : List SubscribedSnssai)
    (asked : List Snssai) (s : Snssai) (h : s ∈ targetOf n q sub asked) :
    q.tai.isSome = true ∧ s ∈ asked ∧ (snssais sub).contains s = true := by
  unfold targetOf at h
  split at h
  · rename_i t ht
    split at h
    · have := compatible_subset _ _ _ s h
      simp only [targetCandidates, List.mem_filter, Bool.and_eq_true] at this
      exact ⟨by simp [ht], this.1, this.2.1.1.1⟩
    · cases h
  · cases h

/-- NSAG information is only sent when the UE supports NSAG. -/
@[req "REQ-29531-6.1.6.2.2-038"]
theorem nsagFor_unsupported (n : Nssf) (l : List Snssai) : nsagFor n false l = [] := rfl

/-- The reply to a PDN connection request is the mapping of the HPLMN S-NSSAIs. -/
@[req "REQ-29531-6.1.6.2.2-039" "REQ-29531-6.1.6.2.2-040"]
theorem pdnReply_mapping (n : Nssf) (home : Option PlmnId) (l : List Snssai)
    (i : AuthorizedNetworkSliceInfo) (h : pdnReply n home l = .ok i) :
    i.mappingOfNssai ≠ [] ∧ ∀ m ∈ i.mappingOfNssai, m.homeSnssai ∈ l := by
  unfold pdnReply notSupported at h
  dsimp only at h
  split at h
  · cases h
  · rename_i he
    injection h with h
    subst h
    refine ⟨by simpa using he, ?_⟩
    intro m hm
    simp only [List.mem_filterMap, Option.bind_eq_some_iff] at hm
    obtain ⟨x, hx, v, -, hv⟩ := hm
    split at hv
    · injection hv with hv
      subst hv
      exact hx
    · cases hv

/-- The reply to an NWDAF request maps each S-NSSAI to its NSI identifiers. -/
@[req "REQ-29531-6.1.6.2.2-041"]
theorem otherPurposeReply_data (n : Nssf) (l : List Snssai) (i : AuthorizedNetworkSliceInfo)
    (h : otherPurposeReply n l = .ok i) : i.snssaiInfoRspData ≠ [] := by
  unfold otherPurposeReply notSupported at h
  dsimp only at h
  split at h
  · cases h
  · rename_i he
    injection h with h
    subst h
    simpa using he

/-! ## Content of the 200 responses (clauses 5.2.2.2.2 to 5.2.2.2.4) -/

/-- The method of the service operation. -/
@[req "REQ-29531-5.2.2.2.2-002"]
def getMethod : String := "GET"

/-- The mapping of VPLMN S-NSSAIs to HPLMN ones is returned in the Allowed NSSAI
list, for Indirect Network Sharing and mobility from EPS or within 5GS. -/
@[req "REQ-29531-5.2.2.2.2-001" "REQ-29531-5.2.2.2.2-022"]
theorem mappedEntries_home (n : Nssf) (home : Option PlmnId) (l : List Snssai)
    (e : AllowedSnssai) (h : e ∈ mappedEntries n home l) :
    ∃ x ∈ l, e.mappedHomeSnssai = some x ∧ n.toServing home x = some e.allowedSnssai := by
  simp only [mappedEntries, List.mem_filterMap, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, v, hv, hs⟩ := h
  split at hs
  · injection hs with hs
    subst hs
    exact ⟨x, hx, rfl, hv⟩
  · cases hs

/-- With AMF information and no Target NSSAI, the response names the target AMF
set (and its service set) or the candidate AMFs. -/
@[req "REQ-29531-5.2.2.2.2-017" "REQ-29531-5.2.2.2.2-018" "REQ-29531-5.2.2.2.2-019" "REQ-29531-5.2.2.2.2-020"]
theorem withAmfs_content (n : Nssf) (i : AuthorizedNetworkSliceInfo) (ht : i.targetNssai = []) :
    (∃ s, n.amfSet = some s ∧ (withAmfs n i).targetAmfSet = some s ∧
        (withAmfs n i).targetAmfServiceSet = n.amfServiceSet) ∨
      (n.amfSet = none ∧ (withAmfs n i).candidateAmfList = n.candidateAmfs) := by
  cases h : n.amfSet with
  | some s => exact .inl ⟨s, rfl, (withAmfs_nrf n i s ht h).1, withAmfs_serviceSet n i s ht h⟩
  | none => exact .inr ⟨rfl, by simp [withAmfs, ht, h]⟩

/-- The content may also carry the Target NSSAI, kept by the AMF attributes
logic. -/
@[req "REQ-29531-5.2.2.2.2-021"]
theorem withAmfs_keeps_target (n : Nssf) (i : AuthorizedNetworkSliceInfo) :
    (withAmfs n i).targetNssai = i.targetNssai := by
  unfold withAmfs
  repeat' split
  all_goals rfl

/-- When nothing is allowed during a UE configuration update, the answer is 403
`SNSSAI_NOT_SUPPORTED`. -/
@[req "REQ-29531-5.2.2.2.4-019"]
theorem ueCuReply_empty (n : Nssf) (q : SelectionQuery) (r : SliceInfoForUeCu)
    (h : allowedSnssais n q.tai (servingSubscribed n q.homePlmnId r.subscribedNssai)
      r.requestedNssai = []) : ueCuReply n q r = notSupported := by
  simp [ueCuReply, h]

/-- Likewise for a registration that is not a mapping request. -/
@[req "REQ-29531-5.2.2.2.2-028"]
theorem registrationReply_empty (n : Nssf) (q : SelectionQuery) (r : SliceInfoForRegistration)
    (hm : r.requestMapping = false)
    (h : allowedSnssais n q.tai (servingSubscribed n q.homePlmnId r.subscribedNssai)
      r.requestedNssai = []) : registrationReply n q r = notSupported := by
  simp [registrationReply, hm, h]

/-- And for a PDU session without any slice instance. -/
@[req "REQ-29531-5.2.2.2.3-010"]
theorem pduSessionReply_empty (n : Nssf) (r : SliceInfoForPduSession)
    (h : n.instancesOf r.sNssai = []) : pduSessionReply n r = notSupported := by
  simp [pduSessionReply, h]

end FiveGLean.TS29531
