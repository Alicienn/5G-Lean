/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.ResetNotify

/-!
# TS 29.272: the S7a/S7d procedures with the CSG Subscriber Server (CSS)

The procedures of clause 5.2 between the MME or SGSN and the CSS, on the visited side.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## Update VCSG Location -/

/-- The CSG data held in the node from the CSS (and the CSS identity). -/
structure VcsgStore where
  fromCss : List CsgSubscription := []
  cssIdentity : Option String := none
  registered : Bool := false
  confirmed : Bool := true
  deriving Repr

/-- Update VCSG Location updates the location in the CSS or gets CSG data; used between MME or
SGSN and CSS. -/
@[req "REQ-29272-5.2.5.1.3-017" "REQ-29272-5.2.5.1.3-018" "REQ-29272-5.2.5.1.3-019"
  "REQ-29272-7.3.155-001"]
def uvrImsiPresent : Bool := true

/-- MSISDN when available; SGSN-Number on S7d, optional on S7a for a combined node. -/
@[req "REQ-29272-5.2.5.1.3-020" "REQ-29272-5.2.5.1.3-021" "REQ-29272-5.2.5.1.3-022"
  "REQ-29272-5.2.5.1.3-023"]
def uvrSgsnNumber (i : Interface) (combined : Bool) : Option Bool :=
  match i with | .s6d => some true | .s6a => if combined then none else some false

/-- The answer: result (experimental for S7a/S7d errors), CSG identities with expiry dates from
the CSS unless skipped or the data are temporarily empty. -/
@[req "REQ-29272-5.2.5.1.3-024" "REQ-29272-5.2.5.1.3-025" "REQ-29272-5.2.5.1.3-026"
  "REQ-29272-5.2.5.1.3-027"]
def uvaResult (c : ResultCode) : ResultAvps := c.avps

/-- The VPLMN CSG data are included on success unless skipped or "temporary empty". -/
@[req "REQ-29272-5.2.5.1.3-028" "REQ-29272-5.2.5.1.3-029" "REQ-29272-5.2.5.1.3-030"]
def uvaCarriesData (c : ResultCode) (skip temporaryEmpty : Bool) : Bool :=
  c == .success && !skip && !temporaryEmpty

/-- The node registers in the CSS when the VPLMN supports Autonomous CSG Roaming, the HPLMN
allows it, the UE attaches or updates its area on a CSG cell and no registration exists. -/
@[req "REQ-29272-5.2.5.1.3-031" "REQ-29272-5.2.5.1.3-032" "REQ-29272-5.2.5.1.3-033"
  "REQ-29272-5.2.5.1.3-034"]
def mustRegister (vplmnSupports hplmnEnables csgCellRequest registered : Bool) : Bool :=
  vplmnSupports && hplmnEnables && csgCellRequest && !registered

/-- It is not used otherwise, nor for unauthenticated emergency UEs. -/
@[req "REQ-29272-5.2.5.1.3-035" "REQ-29272-5.2.5.1.3-036" "REQ-29272-5.2.5.1.3-037"]
def mayRegister (vplmnSupports hplmnEnables emergencyUnauthenticated : Bool) : Bool :=
  vplmnSupports && hplmnEnables && !emergencyUnauthenticated

theorem mayRegister_needs_roaming (h e : Bool) : mayRegister false h e = false := rfl

/-- A combined node skips the data when it already has them, and accepts one CSG update when it
chose to give an SGSN number over S7a. -/
@[req "REQ-29272-5.2.5.1.3-038" "REQ-29272-5.2.5.1.3-039"]
def uvrSkipFlag (combined havePreviousData : Bool) : Bool := combined && havePreviousData

/-- On success the received CSS data replace the stored ones and the CSS identity is kept. -/
@[req "REQ-29272-5.2.5.1.3-040" "REQ-29272-5.2.5.1.3-041"]
def applyUva (s : VcsgStore) (c : ResultCode) (css : String) (data : List CsgSubscription) :
    VcsgStore :=
  if c == .success then
    { fromCss := data, cssIdentity := some css, registered := true, confirmed := true }
  else s

theorem applyUva_success (s css d) :
    (applyUva s .success css d).fromCss = d ∧ (applyUva s .success css d).cssIdentity = some css :=
  ⟨rfl, rfl⟩

/-- The CSG ids used: those of the HSS win over those of the CSS for the same id. -/
@[req "REQ-29272-5.2.5.1.3-042"]
def mergedCsg (hss css : List CsgSubscription) : List CsgSubscription :=
  hss ++ css.filter (fun c => hss.all (·.csgId != c.csgId))

theorem mergedCsg_hss_wins (hss css : List CsgSubscription) (c : CsgSubscription)
    (hc : c ∈ mergedCsg hss css) (h : ∃ d ∈ hss, d.csgId = c.csgId) : c ∈ hss := by
  rcases List.mem_append.mp hc with m | m
  · exact m
  · obtain ⟨d, hd, e⟩ := h
    have := List.all_eq_true.mp (List.mem_filter.mp m).2 d hd
    simp [e] at this

/-- An error from the CSS: a normal cell attach goes on; a CSG cell needs the CSG from the HSS,
otherwise the UE is rejected. -/
@[req "REQ-29272-5.2.5.1.3-043" "REQ-29272-5.2.5.1.3-044" "REQ-29272-5.2.5.1.3-045"]
def acceptedAfterCssError (csgCell : Bool) (cellCsg : Nat) (fromHss : List CsgSubscription) :
    Bool := !csgCell || fromHss.any (·.csgId == cellCsg)

theorem normal_cell_accepted (c : Nat) (l : List CsgSubscription) :
    acceptedAfterCssError false c l = true := rfl

/-! ## The CSS -/

/-- The record of a user in the CSS. -/
structure CssRecord where
  mme : Option String := none
  sgsn : Option String := none
  csg : List CsgSubscription := []
  changed : Bool := false
  deriving Repr

/-- The CSS processing of an Update VCSG Location: an unknown user either gets an empty
temporary success (identity stored) or "user unknown"; otherwise the identity is replaced and
the data included unless skipped. -/
@[req "REQ-29272-5.2.5.1.3-046" "REQ-29272-5.2.5.1.3-047" "REQ-29272-5.2.5.1.3-048"
  "REQ-29272-5.2.5.1.3-049"]
def updateVcsg (record : Option CssRecord) (temporaryForUnknown : Bool) (i : Interface)
    (node : String) (skip : Bool) : ResultCode × Option CssRecord × List CsgSubscription × Bool :=
  match record with
  | none =>
    if temporaryForUnknown then
      (.success, some (match i with | .s6a => { mme := some node } | .s6d => { sgsn := some node }),
        [], true)
    else (.userUnknown, none, [], false)
  | some r =>
    let r' := match i with
      | .s6a => { r with mme := some node }
      | .s6d => { r with sgsn := some node }
    (.success, some r', if skip && !r.changed then [] else r.csg, false)

/-- A known user's serving node identity is replaced by the received one, and the CSS returns
its CSG data unless asked to skip and nothing changed. -/
@[req "REQ-29272-5.2.5.1.3-050" "REQ-29272-5.2.5.1.3-051"]
theorem updateVcsg_stores (r : CssRecord) (t : Bool) (n : String) (s : Bool) :
    ((updateVcsg (some r) t .s6a n s).2.1.map (·.mme)) = some (some n) := rfl

/-! ## Cancel VCSG Location and Insert / Delete VCSG data -/

/-- Cancel VCSG Location is used by the CSS on withdrawal of the CSG subscription. -/
@[req "REQ-29272-5.2.5.1.3-052" "REQ-29272-5.2.5.1.3-053" "REQ-29272-5.2.5.1.3-054"
  "REQ-29272-5.2.5.1.3-055"]
def cvrInvoker : String := "CSS"

/-- The CSS sends it with Cancellation-Type "Subscription Withdrawal". -/
@[req "REQ-29272-5.2.5.1.3-056" "REQ-29272-5.2.5.1.3-057" "REQ-29272-5.2.5.1.3-058"
  "REQ-29272-5.2.5.1.3-063"]
def cvrType : CancellationType := .subscriptionWithdrawal

/-- The node checks the IMSI and the type, then drops the CSS registration and data; a combined
node likewise. -/
@[req "REQ-29272-5.2.5.1.3-059" "REQ-29272-5.2.5.1.3-060" "REQ-29272-5.2.5.1.3-061"
  "REQ-29272-5.2.5.1.3-062"]
def applyCvr (known : Bool) (t : CancellationType) (s : VcsgStore) : ResultCode × VcsgStore :=
  if !known then (.userUnknown, s)
  else if t == .subscriptionWithdrawal then
    (.success, { s with fromCss := [], cssIdentity := none, registered := false })
  else (.unableToComply, s)

theorem applyCvr_withdraws (s : VcsgStore) :
    (applyCvr true .subscriptionWithdrawal s).2.fromCss = [] := rfl

/-- Insert VCSG data: CSS to MME or SGSN, after a change of CSG data; once for a combined node
registered over both interfaces with one SGSN number. -/
@[req "REQ-29272-5.2.5.1.3-064" "REQ-29272-5.2.5.1.3-065" "REQ-29272-5.2.5.1.3-066"
  "REQ-29272-5.2.5.1.3-067"]
def vcsgCopies (sameSgsnNumberBoth : Bool) : Nat := if sameSgsnNumberBoth then 1 else 2

/-- The request holds IMSI, CSG ids with expiry dates; the answer a result, Experimental-Result
for S7a/S7d errors (grouped, 3GPP vendor). -/
@[req "REQ-29272-5.2.5.1.3-068" "REQ-29272-5.2.5.1.3-069" "REQ-29272-5.2.5.1.3-070"
  "REQ-29272-5.2.5.1.3-071"]
def ivrAnswer (c : ResultCode) : ResultAvps := c.avps

/-- The answer's Result-Code or Experimental-Result. -/
@[req "REQ-29272-5.2.5.1.3-072" "REQ-29272-5.2.5.1.3-073"]
theorem ivrError_vendor : (ResultCode.subsDataAbsent).avps.experimental = some (10415, 5106) := rfl

/-- The node checks the IMSI; without CSG data it answers DIAMETER_ERROR_SUBS_DATA_ABSENT, with
data it replaces the CSS data; a database error gives DIAMETER_UNABLE_TO_COMPLY. -/
@[req "REQ-29272-5.2.5.1.3-074" "REQ-29272-5.2.5.1.3-075" "REQ-29272-5.2.5.1.3-076"
  "REQ-29272-5.2.5.1.3-077"]
def applyIvr (known : Bool) (data : List CsgSubscription) (s : VcsgStore) :
    ResultCode × VcsgStore :=
  if !known then (.userUnknown, s)
  else if data.isEmpty then (.subsDataAbsent, s)
  else (.success, { s with fromCss := data })

theorem applyIvr_empty (s : VcsgStore) : applyIvr true [] s = (.subsDataAbsent, s) := rfl

/-- The CSS uses it to replace the CSS data in the node; on "user unknown" it clears the stored
node identity. -/
@[req "REQ-29272-5.2.5.1.3-078" "REQ-29272-5.2.5.1.3-079" "REQ-29272-5.2.5.1.3-080"
  "REQ-29272-5.2.5.1.3-081"]
def cssAfterAnswer (c : ResultCode) (r : CssRecord) : CssRecord :=
  if c == .userUnknown then { r with mme := none, sgsn := none } else r

/-- Delete VCSG data: CSS to MME or SGSN, once for a combined node, removes all CSS data. -/
@[req "REQ-29272-5.2.5.1.3-082" "REQ-29272-5.2.5.1.3-083" "REQ-29272-5.2.5.1.3-084"
  "REQ-29272-5.2.5.1.3-085"]
def dvrCopies (sameSgsnNumberBoth : Bool) : Nat := vcsgCopies sameSgsnNumberBoth

/-- The request and answer: IMSI, result and Experimental-Result for S7a/S7d errors. -/
@[req "REQ-29272-5.2.5.1.3-086" "REQ-29272-5.2.5.1.3-087" "REQ-29272-5.2.5.1.3-088"
  "REQ-29272-5.2.5.1.3-089"]
def dvaResultAvps (c : ResultCode) : ResultAvps := c.avps

/-- The errors are carried in the grouped Experimental-Result. -/
@[req "REQ-29272-5.2.5.1.3-090" "REQ-29272-5.2.5.1.3-091" "REQ-29272-5.2.5.1.3-092"]
theorem dvaError_vendor : (ResultCode.userUnknown).avps.resultCode = none := rfl

/-- The node checks the IMSI, then deletes all CSS data, answering success. -/
@[req "REQ-29272-5.2.5.1.3-093" "REQ-29272-5.2.5.1.3-094" "REQ-29272-5.2.5.1.3-095"
  "REQ-29272-5.2.5.1.3-096"]
def applyDvr (known : Bool) (s : VcsgStore) : ResultCode × VcsgStore :=
  if !known then (.userUnknown, s) else (.success, { s with fromCss := [] })

theorem applyDvr_clears (s : VcsgStore) : (applyDvr true s).2.fromCss = [] := rfl

/-- Other failures: DIAMETER_UNABLE_TO_COMPLY; the CSS removes the data with this procedure and
clears the stored node identity when the node does not know the user. -/
@[req "REQ-29272-5.2.5.1.3-097" "REQ-29272-5.2.5.1.3-098" "REQ-29272-5.2.5.1.3-099"]
def cssAfterDelete (c : ResultCode) (r : CssRecord) : CssRecord := cssAfterAnswer c r

/-! ## VCSG Reset -/

/-- VCSG Reset: used by the CSS after a restart, towards MME and SGSN. -/
@[req "REQ-29272-5.2.5.1.3-100" "REQ-29272-5.2.5.1.3-101" "REQ-29272-5.2.5.1.3-102"
  "REQ-29272-5.2.5.1.3-103"]
def vrrInvoker : String := "CSS"

/-- The request and the answer carry results, Experimental-Result for S7a/S7d errors. -/
@[req "REQ-29272-5.2.5.1.3-104" "REQ-29272-5.2.5.1.3-105" "REQ-29272-5.2.5.1.3-106"]
def vraResultAvps (c : ResultCode) : ResultAvps := c.avps

/-- On a VCSG Reset the node marks the registrations of its roaming users with that CSS "Not
Confirmed", identified by the CSS identity. -/
@[req "REQ-29272-5.2.5.1.3-107" "REQ-29272-5.2.5.1.3-108"]
def applyVrr (css : String) (s : VcsgStore) : VcsgStore :=
  if s.registered && s.cssIdentity == some css then { s with confirmed := false } else s

theorem applyVrr_other (css : String) (s : VcsgStore) (h : s.cssIdentity ≠ some css) :
    applyVrr css s = s := by simp [applyVrr, h]

/-- A "Not Confirmed" record triggers the restoration of TS 23.007 when an event needs the CSG
data. -/
@[req "REQ-29272-5.2.5.1.3-109"]
def vcsgRestorationDue (event : Bool) (s : VcsgStore) : Bool := event && !s.confirmed

/-- The CSS uses the procedure after a restart, once towards a combined node. -/
@[req "REQ-29272-5.2.5.1.3-110" "REQ-29272-5.2.5.1.3-111"]
def vcsgResetTargets (nodes : List String) : List String := nodes.eraseDups

end FiveGLean.TS29272
