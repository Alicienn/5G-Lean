/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Transport

/-!
# TS 29.274: interfaces and procedures named by the presence conditions

The condition cells of the message tables are written in terms of the interface
a message is on and of the procedure that sends it.
-/

namespace FiveGLean.TS29274.Conditions

open FiveGLean.TS29274.Transport (Interface)

/-- S11 and S4, between the MME or SGSN and the SGW. -/
def fromCore (i : Interface) : Bool := i == .s11 || i == .s4

/-- S5 and S8, between the SGW and the PGW. -/
def toPgw (i : Interface) : Bool := i == .s5 || i == .s8

/-- S2a and S2b, from the TWAN or the ePDG to the PGW. -/
def fromAccess (i : Interface) : Bool := i == .s2a || i == .s2b

/-- A mobility in which a session is created on a new SGW. -/
inductive Mobility where
  | tau | rau | x2Handover | s1Handover | enhancedSrns | mmeTriggered | gnGp
  deriving DecidableEq, Repr

/-- The procedure that leads to the message. -/
inductive Procedure where
  | eutranAttach
  | handoverNon3gppToEutran
  | pdpContextActivation
  | handoverNon3gppToUtran
  | ueRequestedPdn
  | attachS2b
  | additionalPdnS2b
  | handoverToUntrusted
  | emergencyAttachS2b
  | attachWlan
  | emergencyAttachWlan
  | additionalPdnS2a
  | handoverToTwan
  | relocation (m : Mobility)
  | fiveGsToEpsHandover (n26 : Bool)
  | nbifomAdd3gpp
  | nbifomAddS2b
  | nbifomAddS2a
  | pgwRestoration (newSgw : Bool)
  | mmeRestoration
  | epdgRestoration
  deriving DecidableEq, Repr

/-- The connection set ups over 3GPP access. -/
def threeGppSetups : List Procedure :=
  [.eutranAttach, .handoverNon3gppToEutran, .pdpContextActivation, .handoverNon3gppToUtran,
    .ueRequestedPdn]

/-- The connection set ups with GTP on S2b. -/
def s2bSetups : List Procedure :=
  [.attachS2b, .additionalPdnS2b, .handoverToUntrusted, .emergencyAttachS2b]

/-- The connection set ups with GTP on S2a. -/
def s2aSetups : List Procedure :=
  [.attachWlan, .emergencyAttachWlan, .additionalPdnS2a, .handoverToTwan]

/-- Whether the procedure is a TAU, RAU or handover that relocates the SGW. -/
def isRelocation : Procedure → Bool
  | .relocation _ => true
  | _ => false

/-- Whether the relocation is a TAU, RAU or handover, rather than one the MME
triggers on its own. -/
def isTauRauHandover : Procedure → Bool
  | .relocation m => m != .mmeTriggered
  | _ => false

/-- What a condition says about an element. -/
inductive Presence where
  | shall | should | may | none
  deriving DecidableEq, Repr

end FiveGLean.TS29274.Conditions
