/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Notifications

/-!
# TS 29.531 clause 6.2.8: what each availability feature asks of an implementation
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec

/-- ONSSAI: data per list or ranges of TAIs, lists of home PLMNs or all of them,
and ranges in event subscriptions. -/
@[req "REQ-29531-6.2.8-004" "REQ-29531-6.2.8-005" "REQ-29531-6.2.8-006"]
def onssaiEncodingOk (features : List AvFeature) (d : SupportedData) (r : RestrictedSnssai)
    (s : SubscriptionData) : Bool :=
  features.contains .onssai ||
    (d.taiList.isEmpty && d.taiRangeList.isEmpty && r.homePlmnIdList.isEmpty &&
      !r.roamingRestriction && s.taiRangeList.isEmpty)

/-- SATAS: subscribing to all TAIs of an AMF set. -/
@[req "REQ-29531-6.2.8-010"]
theorem satas_allTais (features : List AvFeature) (d : SubscriptionData)
    (h : allAmfSetOk features d = true) (ha : d.allAmfSetTaiInd = true) :
    features.contains .satas = true := by
  simp only [allAmfSetOk, ha, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

/-- NSIUN: only an NSSF with the feature sends instance notifications. -/
@[req "REQ-29531-6.2.8-011"]
theorem nsiun_needed (st : SubState) (now : Nat)
    (x : FiveGLean.TS29571.Part2.Sub2Deps.Snssai) (ids : List NsiId) (i : Option String)
    (h : st.av.features.contains .nsiun = false) : nsiNotifications st now x ids i = [] := by
  have : ∀ s, nsiSubscriber st s x ids = false := fun s => by simp only [nsiSubscriber, h,
    Bool.false_and]
  simp [nsiNotifications, this]

/-- NSRP: only an NSSF with the feature notifies a replacement. -/
@[req "REQ-29531-6.2.8-012"]
theorem nsrp_needed (st : SubState) (now : Nat) (x alt : FiveGLean.TS29571.Part2.Sub2Deps.Snssai)
    (p : Option FiveGLean.TS29571.Part2.Sub2Deps.PlmnId) (i : Option String)
    (h : st.av.features.contains .nsrp = false) : replacementStart st now x alt p i = [] := by
  have : replacementSubscribers st now x = [] := by
    simp only [replacementSubscribers, h, Bool.false_and, List.filter_eq_nil_iff]
    exact fun _ _ => Bool.false_ne_true
  simp [replacementStart, this]

end FiveGLean.TS29531
