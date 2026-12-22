/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Capability

/-!
# TS 23.401 clauses 5.1, 5.2 and 5.12 to 5.18

User plane protocol stacks, identities, warning messages, DRX, information transfer between
RAN nodes, CSG membership changes, multicast over LIPA and MME causes.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Protocol stacks and identities (clauses 5.1 and 5.2) -/

/-- A GTP tunnelled user packet. -/
structure GtpPacket where
  teid : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- GTP encapsulates all end user packets, IP or not, on every stack. -/
@[req "REQ-23401-5.1.2.1-001" "REQ-23401-5.1.2.3-001" "REQ-23401-5.1.2.4-001"
  "REQ-23401-5.1.2.5-001"]
def gtpEncapsulate (teid : Nat) (packet : List UInt8) : GtpPacket := ⟨teid, packet⟩

def gtpDecapsulate (p : GtpPacket) : List UInt8 := p.payload

@[req "REQ-23401-5.1.2.6-001"]
theorem gtp_round_trip (t : Nat) (b : List UInt8) : gtpDecapsulate (gtpEncapsulate t b) = b := rfl

/-- The NAS layer may compress headers and protect user plane data between UE and MME; whether
a convergence sublayer is needed is a stage 3 matter. -/
@[req "REQ-23401-5.1.2.6-002" "REQ-23401-5.1.2.6-003"]
def nasUserDataFunctions : List String := ["header compression", "security"]

/-- The MME allocates the GUTI. -/
@[req "REQ-23401-5.2.2-001"]
def allocateGuti (used : List Nat) : Nat := used.foldl max 0 + 1

theorem allocateGuti_fresh (used : List Nat) : allocateGuti used ∉ used := by
  have le_foldl : ∀ (l : List Nat) (a x : Nat), x ∈ l ∨ x ≤ a → x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a x h; simpa using h
    | cons y l ih =>
      intro a x h
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Nat.le_max_right _ _)
        · exact Or.inl h
      · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))
  intro h
  have := le_foldl used 0 _ (Or.inl h)
  unfold allocateGuti at this
  omega

/-- A TAI should belong to one time zone and all TAIs of an eNodeB share it. -/
@[req "REQ-23401-5.2.3-001" "REQ-23401-5.2.3-002"]
def enbTimeZoneConsistent (zones : List Nat) : Bool := zones.all fun z => zones.head? == some z

#guard enbTimeZoneConsistent [1, 1]
#guard !enbTimeZoneConsistent [1, 2]

/-- A UE Radio Capability ID assigned by the manufacturer carries a Vendor ID; the PLMN may
assign IDs, one per set of capabilities, when none is used or recognised. -/
inductive RadioCapabilityId where
  | manufacturer (vendor id : Nat)
  | plmn (id : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.2.7-001" "REQ-23401-5.2.7-002"]
def chooseRadioId (manufacturer : Option (Nat × Nat)) (recognised : Bool) (allocated : Nat) :
    RadioCapabilityId :=
  match manufacturer with
  | some (v, i) => if recognised then .manufacturer v i else .plmn allocated
  | none => .plmn allocated

/-! ## Warning messages, information transfer (clauses 5.12, 5.14 and 5.15) -/

/-- With S1-flex the eNodeB may get a Warning message several times and keeps one copy. -/
@[req "REQ-23401-5.12.1-001"]
def dedupWarnings (ids : List Nat) : List Nat := ids.eraseDups

#guard dedupWarnings [1, 2, 1] = [1, 2]

/-- With EN-DC, information to an en-gNB goes through the target eNodeB, which forwards the
container unchanged; the request names the candidate en-gNB, maybe a target eNodeB, and the
en-gNB TAI. -/
structure EnGnbTransfer where
  enGnb : Nat
  viaEnb : Option Nat
  tai : Nat
  container : List UInt8
  deriving DecidableEq, Repr

@[req "REQ-23401-5.14.1-001" "REQ-23401-5.14.2.1-001"]
def forwardToEnGnb (t : EnGnbTransfer) : Nat × List UInt8 := (t.enGnb, t.container)

theorem container_transparent (t : EnGnbTransfer) : (forwardToEnGnb t).2 = t.container := rfl

/-- The core network does not interpret the RIM container. -/
@[req "REQ-23401-5.15.1-001" "REQ-23401-5.15.1-002"]
def relayRim (container : List UInt8) : List UInt8 := container

/-! ## DRX (clause 5.13) -/

/-- RAT categories for UE specific DRX parameters. -/
inductive DrxRat where
  | wbEutran | nbIot | utranGeran
  deriving DecidableEq, Repr

/-- The MME accepts the UE value for WB-E-UTRAN and for NB-IoT should, but policy may change
it; the accepted value is returned for NB-IoT. A UE without its own value uses the
broadcast one. -/
@[req "REQ-23401-5.13-001" "REQ-23401-5.13-002" "REQ-23401-5.13-003" "REQ-23401-5.13-004"]
def acceptedDrx (rat : DrxRat) (proposed : Option Nat) (policy : Option Nat) (broadcast : Nat) :
    Nat :=
  match rat, proposed with
  | _, none => broadcast
  | .nbIot, some v => policy.getD v
  | _, some v => v

theorem wb_accepts_proposed (v b : Nat) (p : Option Nat) :
    acceptedDrx .wbEutran (some v) p b = v := rfl

/-- The S1 Paging message carries the UE specific DRX of the current RAT and information from
the IMSI. -/
@[req "REQ-23401-5.13-005"]
def pagingDrx (drx imsi : Nat) : Nat × Nat := (drx, imsi % 1024)

/-- DRX parameters, except NB-IoT ones, move between CN nodes in the MM context. -/
@[req "REQ-23401-5.13-006"]
def mmContextDrx (params : List (DrxRat × Nat)) : List (DrxRat × Nat) :=
  params.filter fun p => p.1 != .nbIot

/-- On NB-IoT the UE provides the NB-IoT DRX and may add the WB-E-UTRAN one at attach and non
periodic TAU. -/
@[req "REQ-23401-5.13-007"]
def nbIotAttachDrx (nb : Nat) (wb : Option Nat) : List (DrxRat × Nat) :=
  (.nbIot, nb) :: (wb.map fun w => (.wbEutran, w)).toList

/-- A UE changing DRX parameters in E-UTRAN sends a TAU and, with ISR, deactivates it by
setting TIN to "GUTI"; the SGSN gets the parameters from the MM context at the next RAU, where
the UE does not repeat them. In GERAN/UTRAN it sends a RAU and sets TIN to "P-TMSI". -/
structure DrxChange where
  message : String
  tin : Option String
  deriving DecidableEq, Repr

@[req "REQ-23401-5.13-008" "REQ-23401-5.13-009" "REQ-23401-5.13-011" "REQ-23401-5.13-012"]
def drxChange (inEutran isr : Bool) : DrxChange :=
  if inEutran then ⟨"TAU Request", if isr then some "GUTI" else none⟩
  else ⟨"RAU Request", if isr then some "P-TMSI" else none⟩

@[req "REQ-23401-5.13-010" "REQ-23401-5.13-013"]
def repeatDrxAtNextUpdate (receivedInContext : Bool) : Bool := !receivedInContext

/-- On NB-IoT the UE uses the broadcast cycle, or also the accepted one where the cell
supports it. -/
@[req "REQ-23401-5.13-014"]
def nbIotCycle (broadcast : Nat) (accepted : Option Nat) (cellSupports : Bool) : List Nat :=
  broadcast :: (if cellSupports then accepted.toList else [])

/-! ## Extended idle mode DRX (clause 5.13a) -/

/-- Negotiation of extended idle mode DRX; 5.12 s follows regular paging. -/
@[req "REQ-23401-5.13-015" "REQ-23401-5.13-016"]
def edrxPagingStrategy (cycleMs : Nat) : String := if cycleMs = 5120 then "regular" else "eDRX"

/-- The request may also carry regular DRX parameters; the MME may return other values from
policy and subscription. -/
@[req "REQ-23401-5.13-017" "REQ-23401-5.13-018"]
def mmeEdrxValue (requested : Nat) (subscription policy : Option Nat) : Nat :=
  policy.getD (subscription.getD requested)

/-- The UE state relevant to extended idle mode DRX. -/
structure EdrxUe where
  accepted : Option (Nat × Nat)
  emergency : Bool
  rlos : Bool
  deriving DecidableEq, Repr

/-- The UE applies the received length and paging time window; without them, or with emergency
or RLOS services, it uses regular DRX. -/
@[req "REQ-23401-5.13-019" "REQ-23401-5.13-020" "REQ-23401-5.13-021" "REQ-23401-5.13-024"]
def activeEdrx (u : EdrxUe) : Option (Nat × Nat) := if u.emergency || u.rlos then none else u.accepted

theorem no_edrx_in_emergency (a : Option (Nat × Nat)) (r : Bool) :
    activeEdrx ⟨a, true, r⟩ = none := rfl

/-- Parameters may be negotiated during emergency bearers and apply again once they are
released. -/
@[req "REQ-23401-5.13-022" "REQ-23401-5.13-023"]
def afterEmergencyRelease (u : EdrxUe) : Option (Nat × Nat) := activeEdrx { u with emergency := false }

/-- A UE still wanting extended idle mode DRX includes the parameters in every TAU. -/
@[req "REQ-23401-5.13-025"]
def tauEdrxIE (wants : Bool) (params : Nat × Nat) : Option (Nat × Nat) :=
  if wants then some params else none

/-! ## CSG membership changes (clause 5.16) -/

/-- What the MME does when CSG membership expires in ECM-CONNECTED. -/
@[req "REQ-23401-5.16-001" "REQ-23401-5.16-004" "REQ-23401-5.16-007"]
def csgExpiryIndication (emergency hybrid member : Bool) : Option String :=
  if hybrid then some (if member then "member" else "non member")
  else if emergency then none else some "CSG membership expired"

#guard csgExpiryIndication true false false = none

/-- On expiry with emergency bearers the MME deactivates the other PDN connections. -/
def keptOnExpiry (emergency : Bool) (conns : List (Nat × Bool)) : List Nat :=
  if emergency then (conns.filter fun c => c.2).map (·.1) else []

/-- The eNodeB may hand over or else release the S1 connection, and may treat members and non
members differently. -/
@[req "REQ-23401-5.16-002" "REQ-23401-5.16-003" "REQ-23401-5.16-008"]
def enbOnCsgExpiry (handoverPossible : Bool) : String :=
  if handoverPossible then "handover" else "S1 release"

/-- With CSG information reporting the MME updates membership and notifies through the Serving
GW to the PDN GW; LIPA connections lose authorisation. -/
@[req "REQ-23401-5.16-005" "REQ-23401-5.16-006"]
def csgChangeNotify (reporting : Bool) (csg member : Nat) : Option (Nat × Nat) :=
  if reporting then some (csg, member) else none

@[req "REQ-23401-5.16-009"]
def releaseLipa (lipaAuthorised_ : Bool) (conns : List Nat) : List Nat :=
  if lipaAuthorised_ then [] else conns

/-! ## Multicast over LIPA (clause 5.17) -/

/-- The Home eNodeB L-GW processes group membership reports from both sides and forwards the
group traffic to members. -/
@[req "REQ-23401-5.17-001" "REQ-23401-5.17-002" "REQ-23401-5.17-003"]
def forwardMulticast (members : List (Nat × Nat)) (group : Nat) : List Nat :=
  (members.filter fun m => m.1 = group).map (·.2)

/-- A proxy may repeat TTL 1 advertisements, except packets with a link-local source. -/
@[req "REQ-23401-5.17-004" "REQ-23401-5.17-005"]
def proxyAdvertisement (linkLocalSource : Bool) (packet : List UInt8) : Option (List UInt8) :=
  if linkLocalSource then none else some packet

/-! ## Delete Session cause (clause 5.18) -/

/-- The MME adds a cause to Delete Session Request so that the operator can act. -/
@[req "REQ-23401-5.18-001"]
def deleteSessionCause (alarm : Bool) : String := if alarm then "network failure" else "normal"

end FiveGLean.TS23401
