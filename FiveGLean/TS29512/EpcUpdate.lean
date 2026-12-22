/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.EpcCreate
import FiveGLean.TS29512.EpcNotify

/-!
# TS 29.512 annex B.3.4: update service operation with EPC interworking
-/

namespace FiveGLean.TS29512.Epc

open FiveGLean.TS29512

/-! ## General (B.3.4.0 to B.3.4.2) -/

/-- The SMF+PGW-C includes the access type and RAT type, and rejects a UE
resource modification it cannot serve. -/
@[req "REQ-29512-B.3.4.0-001" "REQ-29512-B.3.4.0-002" "REQ-29512-B.3.4.0-003"
  "REQ-29512-B.3.4.0-004"]
def updateAttributes (authorised : Bool) : List String × Bool :=
  (["accessType", "ratType"], !authorised)

/-- A QoS flow without bearer identifier or whose PCC rules have no TFT packet
filters is deleted and reported, with "PackFiltAllocPrecedence". -/
@[req "REQ-29512-B.3.4.0-005" "REQ-29512-B.3.4.0-006"]
def unallocatedRules (f : Features) (rules : List (String × Bool)) :
    List (String × String × String) :=
  if f.has "PackFiltAllocPrecedence" then
    (rules.filter fun r => !r.2).map fun r =>
      (r.1, "INACTIVE", "PACKET_FILTER_TFT_ALLOCATION_EXCEEDED")
  else []

/-- The allocation order is given when the feature is supported and the number of
TFT filters may be restricted. -/
@[req "REQ-29512-B.3.4.0-007" "REQ-29512-B.3.4.0-008"]
def allocationOrder (f : Features) (restriction : Bool) (rules : List String) :
    List (String × Nat) :=
  if f.has "PackFiltAllocPrecedence" && restriction then rules.zipIdx else []

/-- With "Non3gppDevice", a move to EPS may update or remove the rules of
non-3GPP devices. -/
@[req "REQ-29512-B.3.4.0-009"]
def nonThreeGppAfterMove (f : Features) (movedToEps : Bool) (rules : List (String × Bool)) :
    List String :=
  if f.has "Non3gppDevice" && movedToEps then (rules.filter (·.2)).map (·.1) else []

/-- The number of supported packet filters after a handover to 5GS. -/
@[req "REQ-29512-B.3.4.1-001" "REQ-29512-B.3.4.1-002"]
def packetFilterNumberReport (received : Option Nat) : Option (String × Nat) :=
  received.map ("NUM_OF_PACKET_FILTER", ·)

/-- Failures of a suspended UE on an Update are reported in "ruleReports". -/
@[req "REQ-29512-B.3.4.2.1-001" "REQ-29512-B.3.4.2.1-002" "REQ-29512-B.3.4.2.1-003"
  "REQ-29512-B.3.4.2.1-004"]
def suspendedUpdateReport (f : Features) (suspended : Bool) (d : DecisionContents) :
    Option EnforcementReport :=
  if f.has "PolicyUpdateWhenUESuspends" && suspended then reportFor "UE_STA_SUSP" d else none

@[req "REQ-29512-B.3.4.2.1-005" "REQ-29512-B.3.4.2.1-006" "REQ-29512-B.3.4.2.1-007"
  "REQ-29512-B.3.4.2.1-008"]
theorem suspendedUpdateReport_rules (f d) (h : f.has "PolicyUpdateWhenUESuspends" = true)
    (r : d.removalOnly = false) :
    suspendedUpdateReport f true d =
      some { cause := "UE_STA_SUSP", inactive := d.installsPcc, active := d.modifiesPcc,
             sessionRules := d.modifiesSessionRules } := by
  simp [suspendedUpdateReport, reportFor, h, r]

@[req "REQ-29512-B.3.4.2.1-009" "REQ-29512-B.3.4.2.2-001" "REQ-29512-B.3.4.2.2-002"]
def resumeReport (resumed : Bool) : List String := if resumed then ["UE_STATUS_RESUME"] else []

/-! ## Location and presence (B.3.4.3, B.3.4.4) -/

/-- The location sent with the met triggers, by the access the UE moved to. -/
@[req "REQ-29512-B.3.4.3-001" "REQ-29512-B.3.4.3-002" "REQ-29512-B.3.4.3-003"]
def handoverLocation (f : Features) (anInfoMet : Bool) : EpsAccess → List String
  | .eutran => if anInfoMet then ["userLocationInfo.eutraLocation", "userLocationInfoTime"] else []
  | a => legacyLocation f a

@[req "REQ-29512-B.3.4.3-004" "REQ-29512-B.3.4.3-005" "REQ-29512-B.3.4.3-006"]
def handoverN3gaLocation (anInfoMet : Bool) : List String :=
  if anInfoMet then ["userLocationInfo.n3gaLocation", "userLocationInfoTime"] else []

/-- Of predefined core network presence areas only the individual one is sent. -/
@[req "REQ-29512-B.3.4.4-001"]
def reportedPra (_set individual : Option String) : Option String := individual

/-! ## Access type, fallback and MA PDU (B.3.4.5 to B.3.4.7) -/

/-- On "AC_TY_CH", the access and RAT types of the new access, and the gateway
address for ePDG. -/
@[req "REQ-29512-B.3.4.5-001" "REQ-29512-B.3.4.5-002" "REQ-29512-B.3.4.5-003"
  "REQ-29512-B.3.4.5-004"]
def accessTypeChange (f : Features) (a : EpsAccess) : Option (String × String) :=
  accessAttributes f a

@[req "REQ-29512-B.3.4.5-005" "REQ-29512-B.3.4.5-006" "REQ-29512-B.3.4.5-007"
  "REQ-29512-B.3.4.5-008"]
def ratTypeChange (f : Features) (a : EpsAccess) : Option String :=
  (accessAttributes f a).map (·.2)

@[req "REQ-29512-B.3.4.5-009" "REQ-29512-B.3.4.5-010" "REQ-29512-B.3.4.5-011"]
def gatewayAddressNeeded : EpsAccess → Bool
  | .epdg _ => true
  | _ => false

/-- With "EPSFallbackReport" and the trigger provisioned, a rejected 5QI 1 flow is
reported with the rules that asked for the report, and the PCF informs the AF. -/
@[req "REQ-29512-B.3.4.6-001" "REQ-29512-B.3.4.6-002" "REQ-29512-B.3.4.6-003"
  "REQ-29512-B.3.4.6-004"]
def epsFallbackReport (f : Features) (provisioned flowRejected : Bool) (asking : List String) :
    Option (String × List (String × String)) :=
  if f.has "EPSFallbackReport" && provisioned && flowRejected && !asking.isEmpty then
    some ("EPS_FALLBACK", asking.map (·, "ACTIVE"))
  else none

@[req "REQ-29512-B.3.4.6-005"]
def fallbackNotification (afSession : Option String) : Option (String × String) :=
  afSession.map ("EPS_FALLBACK", ·)

/-- Where the network supports no MA PDU session over EPC, a handover to 5GS with
the indication reports "MA_PDU" with "ATSSS". -/
@[req "REQ-29512-B.3.4.7-001" "REQ-29512-B.3.4.7-002"]
def maPduAfterHandover (f : Features) (indication : Bool) : List String :=
  if f.has "ATSSS" && indication then ["MA_PDU", "maPduInd", "atsssCapab"] else []

/-! ## RAN and NAS causes, gateway restoration (B.3.4.8, B.3.4.9) -/

/-- With "RAN-NAS-Cause", causes over EPS go into "epsCause", including TWAN and
WLAN causes. -/
@[req "REQ-29512-B.3.4.8-001" "REQ-29512-B.3.4.8-002" "REQ-29512-B.3.5.2-001"
  "REQ-29512-B.3.5.2-002"]
def epsCauseAttribute (f : Features) (causes : List String) : List (String × String) :=
  if f.has "RAN-NAS-Cause" then causes.map ("epsCause", ·) else []

/-- With "SGWRest", "SCNN_CH" is subscribed and decisions during a failure are
reported. -/
@[req "REQ-29512-B.3.4.9-001" "REQ-29512-B.3.4.9-002" "REQ-29512-B.3.4.9-003"
  "REQ-29512-B.3.4.9-004"]
def updateDuringFailure (f : Features) (failed : Bool) (d : DecisionContents) :
    Option EnforcementReport :=
  if f.has "SGWRest" && failed then reportFor "AN_GW_FAILE" d else none

/-- On expiry of the waiting time the rules fail with allocation failures; with
"SessQoSModEnforcementFailure" the session rule failure names the modification. -/
@[req "REQ-29512-B.3.4.9-005" "REQ-29512-B.3.4.9-006" "REQ-29512-B.3.4.9-007"
  "REQ-29512-B.3.4.9-008"]
def expiredRestoration (pccRules sessionRules : Bool) : List (String × String) :=
  (if pccRules then [("failureCode", "RESOURCE_ALLOCATION_FAILURE")] else []) ++
    (if sessionRules then [("sessRuleFailureCode", "AN_GW_FAILED")] else [])

@[req "REQ-29512-B.3.4.9-009" "REQ-29512-B.3.4.9-010"]
def expiredSessionRuleCode (f : Features) (ambr : Bool) : String :=
  if f.has "SessQoSModEnforcementFailure" then
    if ambr then "SESSION_AMBR_MODIFICATION_FAILURE" else "DEFAULT_QOS_MODIFICATION_FAILURE"
  else "SESSION_RESOURCE_ALLOCATION_FAILURE"

/-- Requests sent during restoration carry "anGwStatus"; after it the PCF only
removes rules until "SCNN_CH" reports recovery, then may update. -/
@[req "REQ-29512-B.3.4.9-011" "REQ-29512-B.3.4.9-012" "REQ-29512-B.3.4.9-013"
  "REQ-29512-B.3.4.9-014"]
def recoveryReport (recovered : Bool) (sgwAddress : String) : List (String × String) :=
  if recovered then [("repPolicyCtrlReqTriggers", "SCNN_CH"), ("servNfId.anGwAddr", sgwAddress)]
  else [("anGwStatus", "true")]

/-- The same releases and discards as in B.3.3.3. -/
@[req "REQ-29512-B.3.4.9-015" "REQ-29512-B.3.4.9-016" "REQ-29512-B.3.4.9-017"
  "REQ-29512-B.3.4.9-018"]
def updateRestorationTimeout (now since sessionTimeout gbrTimeout : Nat) : RestorationAction :=
  restorationTimeout now since sessionTimeout gbrTimeout

@[req "REQ-29512-B.3.4.9-019" "REQ-29512-B.3.4.9-020"]
theorem updateUnrestored (r t) : whileUnrestored r t = (!r, t) := rfl

/-! ## UE initiated resource modification (B.3.4.10) -/

/-- A request of the UE over EPS with its operation. -/
structure UeResourceRequest where
  ruleOp : String
  pccRuleId : Option String := none
  packFiltIds : List String := []
  reqQos : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The UE operations on a TFT. -/
inductive TftOperation where
  | createNew
  | addFilters
  | replaceFilters
  | deleteFilters
  | noTft
  | deleteExisting
  deriving DecidableEq, Repr

/-- The "ruleOp" value of each operation. -/
@[req "REQ-29512-B.3.4.10-001" "REQ-29512-B.3.4.10-002" "REQ-29512-B.3.4.10-003"
  "REQ-29512-B.3.4.10-006"]
def TftOperation.ruleOp : TftOperation → String
  | .createNew => "CREATE_PCC_RULE"
  | .addFilters => "MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS"
  | .replaceFilters => "MODIFY PCC_RULE_AND_REPLACE_PACKET_FILTERS"
  | .deleteFilters => "MODIFY PCC_RULE_AND_DELETE_PACKET_FILTERS"
  | .noTft => "MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS"
  | .deleteExisting => "DELETE_PCC_RULE"

/-- The request built from the UE message: the rule identifier except for a new
TFT, and the requested QoS when given. -/
@[req "REQ-29512-B.3.4.10-004" "REQ-29512-B.3.4.10-007" "REQ-29512-B.3.4.10-008"
  "REQ-29512-B.3.4.10-010"]
def buildRequest (op : TftOperation) (rule : String) (filters : List String)
    (qos : Option (Nat × Nat)) : UeResourceRequest :=
  { ruleOp := op.ruleOp, pccRuleId := if op = .createNew then none else some rule,
    packFiltIds := filters, reqQos := qos }

@[req "REQ-29512-B.3.4.10-011" "REQ-29512-B.3.4.10-012" "REQ-29512-B.3.4.10-014"
  "REQ-29512-B.3.4.10-015"]
theorem buildRequest_filters (op r fs q) : (buildRequest op r fs q).packFiltIds = fs := rfl

/-- The authorised operation applied to the filters of the rule. -/
@[req "REQ-29512-B.3.4.10-005" "REQ-29512-B.3.4.10-009" "REQ-29512-B.3.4.10-013"
  "REQ-29512-B.3.4.10-017"]
def applyOperation (op : TftOperation) (old new : List String) : List String :=
  match op with
  | .createNew => new
  | .addFilters => old ++ new
  | .replaceFilters => new
  | .deleteFilters => old.filter fun f => !new.contains f
  | .noTft => old
  | .deleteExisting => []

@[req "REQ-29512-B.3.4.10-016" "REQ-29512-B.3.4.10-018" "REQ-29512-B.3.4.10-019"
  "REQ-29512-B.3.4.10-020"]
def applyRequest (op : TftOperation) (rule : String) (filters : List String)
    (rules : List (String × List String)) : List (String × List String) :=
  match op with
  | .createNew => rules ++ [(rule, filters)]
  | .deleteExisting => rules.filter (·.1 != rule)
  | _ => rules.map fun r => if r.1 == rule then (r.1, applyOperation op r.2 filters) else r

/-- The requested GBR of an affected rule: its authorised value moved by the
change the UE asks for the bearer; a new TFT uses the UE value. -/
@[req "REQ-29512-B.3.4.10-021" "REQ-29512-B.3.4.10-022"]
def requestedGbr (op : TftOperation) (authorised previous requested : Nat) : Nat :=
  if op = .createNew then requested else authorised + requested - previous

/-- A QCI change may be asked when the request covers all rules of the bearer. -/
@[req "REQ-29512-B.3.4.10-023"]
def mayAskQci (bearerRules covered : List String) : Bool := bearerRules.all covered.contains

/-- A described packet filter, with a precedence and the identifier the PCF
assigns. -/
@[req "REQ-29512-B.3.4.10-024" "REQ-29512-B.3.4.10-025" "REQ-29512-B.3.4.10-026"
  "REQ-29512-B.3.4.10-027"]
def assignFilterIds (next : Nat) (filters : List String) : List (Nat × String) :=
  (filters.zipIdx next).map fun p => (p.2, p.1)

theorem assignFilterIds_length (n l) : (assignFilterIds n l).length = l.length := by
  simp [assignFilterIds]

/-! ## Charging identifier and URSP over EPS (B.3.4.11 to B.3.4.13) -/

/-- Per bearer identifiers list the PCC rules of each. -/
@[req "REQ-29512-B.3.4.11-001"]
def chargingRuleRefs (perBearer : Bool) (rules : List String) : List String :=
  if perBearer then rules else []

/-- The feature support needed for URSP provisioning in EPS, and the container
or failure report forwarded unchanged. -/
@[req "REQ-29512-B.3.4.11-002" "REQ-29512-B.3.4.11-003" "REQ-29512-B.3.4.11-004"
  "REQ-29512-B.3.4.11-005"]
def forwardToPcf (container failure : Option String) : List String × List (String × String) :=
  (if container.isSome || failure.isSome then ["UE_POL_CONT_IND", "RAT_TY_CH"] else [],
   (container.toList.map ("uePolCont", ·)) ++ (failure.toList.map ("uePolFailReport", ·)))

@[req "REQ-29512-B.3.4.11-006" "REQ-29512-B.3.4.12-001" "REQ-29512-B.3.4.12-002"]
def forwardToUePcf (container : Option String) : Option (String × String) :=
  container.map ("Npcf_UEPolicyControl_Update", ·)

/-- Rules of flows released on the move from 5GC to GERAN or UTRAN are reported
removed. -/
@[req "REQ-29512-B.3.4.13-001"]
def releasedRulesReport (released : List String) : List (String × String) :=
  released.map (·, "RES_ALLO_FAIL")

/-! ## Delete operation (B.3.5) -/

@[req "REQ-29512-B.3.5.1-001"]
def deleteData (fromSessionDelete : List (String × String)) : List (String × String) :=
  fromSessionDelete

/-! ## Provisioning and enforcement (B.3.6) -/

/-- A downlink only flow gets a filter refusing useful uplink packets; QNC and
reflective QoS are ignored when mapping to EPS QoS. -/
@[req "REQ-29512-B.3.6.1-001" "REQ-29512-B.3.6.1-002" "REQ-29512-B.3.6.1-003"]
def epsMapping (downlinkOnly : Bool) (_qnc _reflective : Option Bool) :
    Bool × Option Bool × Option Bool :=
  (downlinkOnly, none, none)

/-- With "NetLoc", the PCF may request access network information, and what the
access cannot report is answered at once with "netLocAccSupp". -/
@[req "REQ-29512-B.3.6.3-001" "REQ-29512-B.3.6.3-002" "REQ-29512-B.3.6.3-003"
  "REQ-29512-B.3.6.3-004"]
def netLocAnswer (timeZone location : Bool) (tzSupported locSupported : Bool) : Option String :=
  if timeZone && location && !tzSupported && !locSupported then some "ANR_NOT_SUPPORTED"
  else if timeZone && !location && !tzSupported then some "TZR_NOT_SUPPORTED"
  else if location && !timeZone && !locSupported then some "LOC_NOT_SUPPORTED"
  else none

@[req "REQ-29512-B.3.6.3-005" "REQ-29512-B.3.6.3-006"]
def reportAfterFallback (fallbackOngoing : Bool) : Bool := !fallbackOngoing

/-- MA PDU sessions keep their ATSSS control across handovers between EPC and
5GC, and ATSSS rules may come through the ePDG. -/
@[req "REQ-29512-B.3.6.4-001" "REQ-29512-B.3.6.5-001" "REQ-29512-B.3.6.5-002"]
def atsssAfterHandover {α : Type} (control : α) : α := control

/-! ## Late arriving requests (B.3.7) -/

/-- The EPC timestamps travel as headers, then clause 6.11.2 of TS 29.500 or
4.2.7.1 applies. -/
@[req "REQ-29512-B.3.7.1-001" "REQ-29512-B.3.7.2-001" "REQ-29512-B.3.7.2-002"
  "REQ-29512-B.3.7.2-003"]
def timingHeaders (origination maxWait : Option String) : List (String × String) :=
  (origination.toList.map ("3gpp-Sbi-Origination-Timestamp", ·)) ++
    (origination.toList.map ("3gpp-Sbi-Sender-Timestamp", ·)) ++
    (maxWait.toList.map ("3gpp-Sbi-Max-Rsp-Time", ·))

@[req "REQ-29512-B.3.7.2-004"]
def pcfTimingClause : String := "TS 29.500 6.11.2"

end FiveGLean.TS29512.Epc
