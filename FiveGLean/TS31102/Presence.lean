/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.ServiceTable

/-!
# TS 31.102: which files a USIM holds

Every "if service n°X is available, this file shall be present" rule of clause 4 (and the
ProSe, 5G ProSe, V2X, A2X, MCS tables and annex L) as data, one rule per specification
sentence. A card conforms when it satisfies every rule; `minimalCard` builds the smallest set
of files that conforms to all of them for any service configuration, which shows that the rules
never contradict each other (a forbidding rule never collides with a mandating one).

"Not available to the ME" (clause 4.4.11.8) is modelled by the file not being visible, whatever
the card does to hide it. "May be present" rules never force a file.
-/

namespace FiveGLean.TS31102

/-- The service tables that rules refer to. -/
inductive Table where
  | ust | prose | prose5g | v2x | a2x | mcs | isim
  deriving DecidableEq, Repr

/-- The configuration of a card: service availability and the options of the specification. -/
structure Config where
  /-- Is service `n` of a table available? -/
  svc : Table → Nat → Bool
  /-- USAT application pairing is supported. -/
  pairing : Bool
  /-- The USIM is a relay node USIM (annex L). -/
  usimRn : Bool
  /-- A directory (DF) is present on the card. -/
  df : String → Bool

/-- Condition of a presence rule. -/
inductive Cond where
  | svc (t : Table) (n : Nat)
  | and (a b : Cond)
  | or (a b : Cond)
  | neg (a : Cond)
  | pairing
  | usimRn
  | has (name : String)
  deriving DecidableEq, Repr

/-- Truth of a condition in a configuration. -/
def Cond.eval (c : Config) : Cond → Bool
  | .svc t n => c.svc t n
  | .and a b => a.eval c && b.eval c
  | .or a b => a.eval c || b.eval c
  | .neg a => !a.eval c
  | .pairing => c.pairing
  | .usimRn => c.usimRn
  | .has name => c.df name

/-- What a rule demands when its condition holds. -/
inductive Kind where
  | must | mustNot | may
  deriving DecidableEq, Repr

/-- A presence rule. -/
structure Rule where
  kind : Kind
  file : String
  cond : Cond
  deriving Repr

/-- A card, seen by the files that are visible to the ME, satisfies a rule. -/
def Rule.holds (c : Config) (present : String → Bool) (r : Rule) : Bool :=
  !r.cond.eval c ||
    match r.kind with
    | .must => present r.file
    | .mustNot => !present r.file
    | .may => true

@[req "REQ-31102-4.2.2-001"]
def presIMSI : Rule := ⟨.mustNot, "EF_IMSI", .svc .ust 130⟩

@[req "REQ-31102-4.2.5-001"]
def presPLMNwAcT : Rule := ⟨.must, "EF_PLMNwAcT", .svc .ust 20⟩

@[req "REQ-31102-4.2.7-001"]
def presACMmax : Rule := ⟨.must, "EF_ACMmax", .svc .ust 13⟩

@[req "REQ-31102-4.2.9-001"]
def presACM : Rule := ⟨.must, "EF_ACM", .svc .ust 13⟩

@[req "REQ-31102-4.2.10-001"]
def presGID1 : Rule := ⟨.must, "EF_GID1", .svc .ust 17⟩

@[req "REQ-31102-4.2.11-001"]
def presGID2 : Rule := ⟨.must, "EF_GID2", .svc .ust 18⟩

@[req "REQ-31102-4.2.12-001"]
def presSPN : Rule := ⟨.must, "EF_SPN", .svc .ust 19⟩

@[req "REQ-31102-4.2.13-001"]
def presPUCT : Rule := ⟨.must, "EF_PUCT", .svc .ust 13⟩

@[req "REQ-31102-4.2.14-001"]
def presCBMI : Rule := ⟨.must, "EF_CBMI", .svc .ust 15⟩

@[req "REQ-31102-4.2.20-001"]
def presCBMID : Rule := ⟨.must, "EF_CBMID", .svc .ust 29⟩

@[req "REQ-31102-4.2.22-001"]
def presCBMIR : Rule := ⟨.must, "EF_CBMIR", .svc .ust 16⟩

@[req "REQ-31102-4.2.24-001"]
def presFDN : Rule := ⟨.must, "EF_FDN", .or (.svc .ust 2) (.svc .ust 89)⟩

@[req "REQ-31102-4.2.25-001"]
def presSMS : Rule := ⟨.must, "EF_SMS", .svc .ust 10⟩

@[req "REQ-31102-4.2.26-001"]
def presMSISDN : Rule := ⟨.must, "EF_MSISDN", .svc .ust 21⟩

@[req "REQ-31102-4.2.27-001"]
def presSMSP : Rule := ⟨.must, "EF_SMSP", .svc .ust 12⟩

@[req "REQ-31102-4.2.28-001"]
def presSMSS : Rule := ⟨.must, "EF_SMSS", .svc .ust 10⟩

@[req "REQ-31102-4.2.29-001"]
def presSDN : Rule := ⟨.must, "EF_SDN", .or (.svc .ust 4) (.svc .ust 89)⟩

@[req "REQ-31102-4.2.30-001"]
def presEXT2 : Rule := ⟨.must, "EF_EXT2", .svc .ust 3⟩

@[req "REQ-31102-4.2.31-001"]
def presEXT3 : Rule := ⟨.must, "EF_EXT3", .svc .ust 5⟩

@[req "REQ-31102-4.2.32-001"]
def presSMSR : Rule := ⟨.must, "EF_SMSR", .svc .ust 11⟩

@[req "REQ-31102-4.2.33-001"]
def presICI : Rule := ⟨.must, "EF_ICI", .svc .ust 9⟩

@[req "REQ-31102-4.2.34-001"]
def presOCI : Rule := ⟨.must, "EF_OCI", .svc .ust 8⟩

@[req "REQ-31102-4.2.35-001"]
def presICT : Rule := ⟨.must, "EF_ICT", .svc .ust 9⟩

@[req "REQ-31102-4.2.36-001"]
def presOCT : Rule := ⟨.must, "EF_OCT", .svc .ust 8⟩

@[req "REQ-31102-4.2.37-001"]
def presEXT5 : Rule := ⟨.must, "EF_EXT5", .svc .ust 44⟩

@[req "REQ-31102-4.2.38-001"]
def presCCP2 : Rule := ⟨.must, "EF_CCP2", .svc .ust 14⟩

@[req "REQ-31102-4.2.39-001"]
def presEMLPP : Rule := ⟨.must, "EF_eMLPP", .svc .ust 24⟩

@[req "REQ-31102-4.2.40-001"]
def presAaeM : Rule := ⟨.must, "EF_AaeM", .svc .ust 25⟩

@[req "REQ-31102-4.2.44-001"]
def presBDN : Rule := ⟨.must, "EF_BDN", .svc .ust 6⟩

@[req "REQ-31102-4.2.45-001"]
def presEXT4 : Rule := ⟨.must, "EF_EXT4", .svc .ust 7⟩

@[req "REQ-31102-4.2.46-001"]
def presCMI : Rule := ⟨.must, "EF_CMI", .svc .ust 6⟩

@[req "REQ-31102-4.2.47-001"]
def presEST : Rule := ⟨.must, "EF_EST",
  .or (.or (.or (.svc .ust 2) (.svc .ust 6)) (.svc .ust 34)) (.svc .ust 35)⟩

@[req "REQ-31102-4.2.48-001"]
def presACL : Rule := ⟨.must, "EF_ACL", .svc .ust 35⟩

@[req "REQ-31102-4.2.49-001"]
def presDCK : Rule := ⟨.must, "EF_DCK", .svc .ust 36⟩

@[req "REQ-31102-4.2.50-001"]
def presCNL : Rule := ⟨.must, "EF_CNL", .svc .ust 37⟩

@[req "REQ-31102-4.2.53-001"]
def presOPLMNwACT : Rule := ⟨.must, "EF_OPLMNwACT", .svc .ust 42⟩

@[req "REQ-31102-4.2.54-001"]
def presHPLMNwAcT : Rule := ⟨.must, "EF_HPLMNwAcT", .svc .ust 43⟩

@[req "REQ-31102-4.2.58-001"]
def presPNN : Rule := ⟨.must, "EF_PNN", .svc .ust 45⟩

@[req "REQ-31102-4.2.59-001"]
def presOPL : Rule := ⟨.must, "EF_OPL", .svc .ust 46⟩

@[req "REQ-31102-4.2.60-001"]
def presMBDN : Rule := ⟨.must, "EF_MBDN", .svc .ust 47⟩

@[req "REQ-31102-4.2.62-001"]
def presMBI : Rule := ⟨.must, "EF_MBI", .svc .ust 47⟩

@[req "REQ-31102-4.2.63-001"]
def presMWIS : Rule := ⟨.must, "EF_MWIS", .svc .ust 48⟩

@[req "REQ-31102-4.2.64-001"]
def presCFIS : Rule := ⟨.must, "EF_CFIS", .svc .ust 49⟩

@[req "REQ-31102-4.2.66-001"]
def presSPDI : Rule := ⟨.must, "EF_SPDI", .svc .ust 51⟩

@[req "REQ-31102-4.2.67-001"]
def presMMSN : Rule := ⟨.must, "EF_MMSN", .svc .ust 52⟩

@[req "REQ-31102-4.2.68-001"]
def presEXT8 : Rule := ⟨.must, "EF_EXT8", .svc .ust 53⟩

@[req "REQ-31102-4.2.69-001"]
def presMMSICP : Rule := ⟨.must, "EF_MMSICP", .svc .ust 52⟩

@[req "REQ-31102-4.2.70-001"]
def presMMSUP : Rule := ⟨.must, "EF_MMSUP", .svc .ust 52⟩

@[req "REQ-31102-4.2.71-001"]
def presMMSUCP : Rule := ⟨.must, "EF_MMSUCP", .and (.svc .ust 52) (.svc .ust 55)⟩

@[req "REQ-31102-4.2.72-001"]
def presNIA : Rule := ⟨.must, "EF_NIA", .svc .ust 56⟩

@[req "REQ-31102-4.2.73-001"]
def presVGCS : Rule := ⟨.must, "EF_VGCS", .svc .ust 57⟩

@[req "REQ-31102-4.2.74-001"]
def presVGCSS : Rule := ⟨.must, "EF_VGCSS", .svc .ust 57⟩

@[req "REQ-31102-4.2.75-001"]
def presVBS : Rule := ⟨.must, "EF_VBS", .svc .ust 58⟩

@[req "REQ-31102-4.2.76-001"]
def presVBSS : Rule := ⟨.must, "EF_VBSS", .svc .ust 58⟩

@[req "REQ-31102-4.2.77-001"]
def presVGCSCA : Rule := ⟨.must, "EF_VGCSCA", .svc .ust 64⟩

@[req "REQ-31102-4.2.78-001"]
def presVBSCA : Rule := ⟨.must, "EF_VBSCA", .svc .ust 65⟩

@[req "REQ-31102-4.2.79-001"]
def presGBABP : Rule := ⟨.must, "EF_GBABP", .svc .ust 68⟩

@[req "REQ-31102-4.2.80-001"]
def presMSK : Rule := ⟨.must, "EF_MSK", .svc .ust 69⟩

@[req "REQ-31102-4.2.81-001"]
def presMUK : Rule := ⟨.must, "EF_MUK", .svc .ust 69⟩

@[req "REQ-31102-4.2.83-001"]
def presGBANL : Rule := ⟨.must, "EF_GBANL", .svc .ust 68⟩

@[req "REQ-31102-4.2.84-001"]
def presEHPLMN : Rule := ⟨.must, "EF_EHPLMN", .svc .ust 71⟩

@[req "REQ-31102-4.2.85-001"]
def presEHPLMNPI : Rule := ⟨.must, "EF_EHPLMNPI", .and (.svc .ust 71) (.svc .ust 73)⟩

@[req "REQ-31102-4.2.86-001"]
def presLRPLMNSI : Rule := ⟨.must, "EF_LRPLMNSI", .svc .ust 74⟩

@[req "REQ-31102-4.2.87-001"]
def presNAFKCA : Rule := ⟨.must, "EF_NAFKCA", .and (.svc .ust 68) (.svc .ust 76)⟩

@[req "REQ-31102-4.2.88-001"]
def presSPNI : Rule := ⟨.must, "EF_SPNI", .svc .ust 78⟩

@[req "REQ-31102-4.2.89-001"]
def presPNNI : Rule := ⟨.must, "EF_PNNI", .svc .ust 79⟩

@[req "REQ-31102-4.2.90-001"]
def presNCPIP : Rule := ⟨.must, "EF_NCP_IP", .svc .ust 80⟩

@[req "REQ-31102-4.2.91-001"]
def presEPSLOCI : Rule := ⟨.must, "EF_EPSLOCI", .svc .ust 85⟩

@[req "REQ-31102-4.2.92-001"]
def presEPSNSC : Rule := ⟨.must, "EF_EPSNSC", .svc .ust 85⟩

@[req "REQ-31102-4.2.94-001"]
def presNASCONFIG : Rule := ⟨.must, "EF_NASCONFIG", .svc .ust 96⟩

@[req "REQ-31102-4.2.95-001"]
def presUICCIARI : Rule := ⟨.must, "EF_UICCIARI", .svc .ust 95⟩

@[req "REQ-31102-4.2.96-001"]
def presPWS : Rule := ⟨.must, "EF_PWS", .svc .ust 97⟩

@[req "REQ-31102-4.2.97-001"]
def presFDNURI : Rule := ⟨.may, "EF_FDNURI", .and (.svc .ust 2) (.svc .ust 99)⟩

@[req "REQ-31102-4.2.98-001"]
def presBDNURI : Rule := ⟨.may, "EF_BDNURI", .and (.svc .ust 6) (.svc .ust 99)⟩

@[req "REQ-31102-4.2.99-001"]
def presSDNURI : Rule := ⟨.may, "EF_SDNURI", .and (.svc .ust 4) (.svc .ust 99)⟩

@[req "REQ-31102-4.2.100-001"]
def presIAL : Rule := ⟨.must, "EF_IAL", .pairing⟩

@[req "REQ-31102-4.2.101-001"]
def presIPS : Rule := ⟨.must, "EF_IPS", .pairing⟩

@[req "REQ-31102-4.2.102-001"]
def presIPD : Rule := ⟨.must, "EF_IPD", .pairing⟩

@[req "REQ-31102-4.2.103-001"]
def presEPDGId : Rule := ⟨.must, "EF_ePDGId", .and (.svc .ust 106) (.svc .ust 107)⟩

@[req "REQ-31102-4.2.104-001"]
def presEPDGSelection : Rule := ⟨.must, "EF_ePDGSelection", .and (.svc .ust 106) (.svc .ust 107)⟩

@[req "REQ-31102-4.2.104-008"]
def presEPDGIdEm : Rule := ⟨.must, "EF_ePDGIdEm", .and (.svc .ust 111) (.svc .ust 110)⟩

@[req "REQ-31102-4.2.105-001"]
def presEPDGSelectionEm : Rule := ⟨.must, "EF_ePDGSelectionEm",
  .and (.svc .ust 111) (.svc .ust 110)⟩

@[req "REQ-31102-4.2.106-001"]
def presFromPreferred : Rule := ⟨.must, "EF_FromPreferred", .svc .ust 114⟩

@[req "REQ-31102-4.2.107-001"]
def presIMSConfigData : Rule := ⟨.must, "EF_IMSConfigData", .svc .ust 115⟩

@[req "REQ-31102-4.2.108-001"]
def presTVCONFIG : Rule := ⟨.must, "EF_TVCONFIG", .svc .ust 116⟩

@[req "REQ-31102-4.2.109-001"]
def pres3GPPPSDATAOFF : Rule := ⟨.must, "EF_3GPPPSDATAOFF", .svc .ust 117⟩

@[req "REQ-31102-4.2.110-001"]
def pres3GPPPSDATAOFFservicelist : Rule := ⟨.must, "EF_3GPPPSDATAOFFservicelist", .svc .ust 118⟩

@[req "REQ-31102-4.2.111-001"]
def presXCAPConfigData : Rule := ⟨.must, "EF_XCAPConfigData", .svc .ust 120⟩

@[req "REQ-31102-4.2.112-001"]
def presEARFCNList : Rule := ⟨.must, "EF_EARFCNList", .svc .ust 121⟩

@[req "REQ-31102-4.2.113-001"]
def presMuDMiDConfigData : Rule := ⟨.must, "EF_MuDMiDConfigData", .svc .ust 134⟩

@[req "REQ-31102-4.2.115-001"]
def presOCST : Rule := ⟨.must, "EF_OCST", .svc .ust 148⟩

@[req "REQ-31102-4.2.116-001"]
def presACGBAUAPI : Rule := ⟨.must, "EF_ACGBAUAPI", .svc .ust 68⟩

@[req "REQ-31102-4.2.117-001"]
def presIMSDCI : Rule := ⟨.must, "EF_IMSDCI", .svc .ust 150⟩

@[req "REQ-31102-4.2.118-001"]
def presOPLMNwACTLSP : Rule := ⟨.must, "EF_OPLMNwACT_LSP", .svc .ust 151⟩

@[req "REQ-31102-4.2.119-001"]
def presLSPPLMN : Rule := ⟨.must, "EF_LSPPLMN", .svc .ust 152⟩

@[req "REQ-31102-4.4.1.1-001"]
def presSAI : Rule := ⟨.must, "EF_SAI", .has "DF_SoLSA"⟩

@[req "REQ-31102-4.4.1.2-001"]
def presSLL : Rule := ⟨.must, "EF_SLL", .has "DF_SoLSA"⟩

@[req "REQ-31102-4.4.2-005"]
def presPhonebookAdn : Rule := ⟨.must, "EF_ADN", .has "DF_PHONEBOOK"⟩

@[req "REQ-31102-4.4.2-005"]
def presPhonebookPbr : Rule := ⟨.must, "EF_PBR", .has "DF_PHONEBOOK"⟩

@[req "REQ-31102-4.4.3.1-001"]
def presKc : Rule := ⟨.must, "EF_Kc", .svc .ust 27⟩

@[req "REQ-31102-4.4.3.2-001"]
def presKcGPRS : Rule := ⟨.must, "EF_KcGPRS", .svc .ust 27⟩

@[req "REQ-31102-4.4.3.4-001"]
def presCPBCCH : Rule := ⟨.must, "EF_CPBCCH", .svc .ust 39⟩

@[req "REQ-31102-4.4.3.5-001"]
def presInvScan : Rule := ⟨.must, "EF_InvScan", .svc .ust 40⟩

@[req "REQ-31102-4.4.4.1-001"]
def presMexEST : Rule := ⟨.must, "EF_MexE_ST", .svc .ust 41⟩

@[req "REQ-31102-4.4.4.2-001"]
def presORPK : Rule := ⟨.must, "EF_ORPK", .svc .ust 41⟩

@[req "REQ-31102-4.4.4.3-001"]
def presARPK : Rule := ⟨.must, "EF_ARPK", .svc .ust 41⟩

@[req "REQ-31102-4.4.4.4-001"]
def presTPRPK : Rule := ⟨.must, "EF_TPRPK", .svc .ust 41⟩

@[req "REQ-31102-4.4.5-001"]
def dfWLAN : Rule := ⟨.must, "DF_WLAN",
  .or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.svc .ust 59) (.svc .ust 60)) (.svc .ust
  61)) (.svc .ust 62)) (.svc .ust 63)) (.svc .ust 66)) (.svc .ust 81)) (.svc .ust 82)) (.svc
  .ust 83)) (.svc .ust 84)) (.svc .ust 88)⟩

@[req "REQ-31102-4.4.5.1-001"]
def presPseudo : Rule := ⟨.must, "EF_Pseudo", .svc .ust 59⟩

@[req "REQ-31102-4.4.5.2-001"]
def presUPLMNWLAN : Rule := ⟨.must, "EF_UPLMNWLAN", .svc .ust 60⟩

@[req "REQ-31102-4.4.5.3-001"]
def presOPLMNWLAN : Rule := ⟨.must, "EF_OPLMNWLAN", .svc .ust 61⟩

@[req "REQ-31102-4.4.5.4-001"]
def presUWSIDL : Rule := ⟨.must, "EF_UWSIDL", .svc .ust 62⟩

@[req "REQ-31102-4.4.5.5-001"]
def presOWSIDL : Rule := ⟨.must, "EF_OWSIDL", .svc .ust 63⟩

@[req "REQ-31102-4.4.5.6-001"]
def presWRI : Rule := ⟨.must, "EF_WRI", .svc .ust 66⟩

@[req "REQ-31102-4.4.5.7-001"]
def presHWSIDL : Rule := ⟨.must, "EF_HWSIDL", .svc .ust 81⟩

@[req "REQ-31102-4.4.5.8-001"]
def presWEHPLMNPI : Rule := ⟨.must, "EF_WEHPLMNPI", .svc .ust 82⟩

@[req "REQ-31102-4.4.5.9-001"]
def presWHPI : Rule := ⟨.must, "EF_WHPI", .svc .ust 83⟩

@[req "REQ-31102-4.4.5.10-001"]
def presWLRPLMN : Rule := ⟨.must, "EF_WLRPLMN", .svc .ust 84⟩

@[req "REQ-31102-4.4.5.11-001"]
def presHPLMNDAI : Rule := ⟨.must, "EF_HPLMNDAI", .svc .ust 88⟩

@[req "REQ-31102-4.4.6.1-001"]
def dfHNB : Rule := ⟨.must, "DF_HNB", .or (.svc .ust 86) (.svc .ust 90)⟩

@[req "REQ-31102-4.4.6.2-001"]
def presACSGL : Rule := ⟨.must, "EF_ACSGL", .svc .ust 86⟩

@[req "REQ-31102-4.4.6.3-001"]
def presCSGT : Rule := ⟨.must, "EF_CSGT", .svc .ust 86⟩

@[req "REQ-31102-4.4.6.4-001"]
def presHNBN : Rule := ⟨.must, "EF_HNBN", .svc .ust 86⟩

@[req "REQ-31102-4.4.6.5-001"]
def presOCSGL : Rule := ⟨.must, "EF_OCSGL", .svc .ust 90⟩

@[req "REQ-31102-4.4.6.6-001"]
def presOCSGT : Rule := ⟨.must, "EF_OCSGT", .svc .ust 90⟩

@[req "REQ-31102-4.4.6.7-001"]
def presOHNBN : Rule := ⟨.must, "EF_OHNBN", .svc .ust 90⟩

@[req "REQ-31102-4.4.8.1-001"]
def dfProSe : Rule := ⟨.must, "DF_ProSe", .svc .ust 101⟩

@[req "REQ-31102-4.4.8.2-001"]
def presPROSEMON : Rule := ⟨.must, "EF_PROSEMON", .svc .prose 1⟩

@[req "REQ-31102-4.4.8.3-001"]
def presPROSEANN : Rule := ⟨.must, "EF_PROSEANN", .svc .prose 1⟩

@[req "REQ-31102-4.4.8.4-001"]
def presPROSEFUNC : Rule := ⟨.must, "EF_PROSEFUNC", .svc .prose 2⟩

@[req "REQ-31102-4.4.8.5-001"]
def presPROSERADIOCOM : Rule := ⟨.must, "EF_PROSERADIOCOM", .svc .prose 3⟩

@[req "REQ-31102-4.4.8.6-001"]
def presPROSERADIOMON : Rule := ⟨.must, "EF_PROSERADIOMON", .svc .prose 4⟩

@[req "REQ-31102-4.4.8.7-001"]
def presPROSERADIOANN : Rule := ⟨.must, "EF_PROSERADIOANN", .svc .prose 5⟩

@[req "REQ-31102-4.4.8.8-001"]
def presPROSEPOLICY : Rule := ⟨.must, "EF_PROSEPOLICY", .svc .prose 6⟩

@[req "REQ-31102-4.4.8.9-001"]
def presPROSEPLMN : Rule := ⟨.must, "EF_PROSEPLMN", .svc .prose 3⟩

@[req "REQ-31102-4.4.8.10-001"]
def presPROSEGC : Rule := ⟨.must, "EF_PROSEGC", .svc .prose 7⟩

@[req "REQ-31102-4.4.8.11-001"]
def presPST : Rule := ⟨.must, "EF_PST", .svc .ust 101⟩

@[req "REQ-31102-4.4.8.12-001"]
def presPROSEUIRC : Rule := ⟨.must, "EF_PROSEUIRC", .svc .prose 8⟩

@[req "REQ-31102-4.4.8.13-001"]
def presPROSEGMDISCOVERY : Rule := ⟨.must, "EF_PROSEGMDISCOVERY", .svc .prose 10⟩

@[req "REQ-31102-4.4.8.14-001"]
def presPROSERELAY : Rule := ⟨.must, "EF_PROSERELAY", .svc .prose 11⟩

@[req "REQ-31102-4.4.8.15-001"]
def presPROSERELAYDISCOVERY : Rule := ⟨.must, "EF_PROSERELAYDISCOVERY", .svc .prose 11⟩

@[req "REQ-31102-4.4.9.1-001"]
def dfACDC : Rule := ⟨.must, "DF_ACDC", .svc .ust 108⟩

@[req "REQ-31102-4.4.9.2-001"]
def presACDCLIST : Rule := ⟨.must, "EF_ACDCLIST", .svc .ust 108⟩

@[req "REQ-31102-4.4.10.1-001"]
def dfTV : Rule := ⟨.must, "DF_TV", .svc .ust 116⟩

@[req "REQ-31102-4.4.11.1-001"]
def df5GS : Rule := ⟨.must, "DF_5GS",
  .or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or
  (.or (.svc .ust 122) (.svc .ust 123)) (.svc .ust 124)) (.svc .ust 125)) (.svc .ust 126)) (.svc
  .ust 127)) (.svc .ust 128)) (.svc .ust 129)) (.svc .ust 130)) (.svc .ust 132)) (.svc .ust
  133)) (.svc .ust 134)) (.svc .ust 135)) (.svc .ust 136)) (.svc .ust 137)) (.svc .ust 138))
  (.svc .ust 140)) (.svc .ust 141)) (.svc .ust 142)) (.svc .ust 144)) (.svc .ust 145)⟩

@[req "REQ-31102-4.4.11.2-001"]
def pres5GS3GPPLOCI : Rule := ⟨.must, "EF_5GS3GPPLOCI", .svc .ust 122⟩

@[req "REQ-31102-4.4.11.3-001"]
def pres5GSN3GPPLOCI : Rule := ⟨.must, "EF_5GSN3GPPLOCI", .svc .ust 122⟩

@[req "REQ-31102-4.4.11.4-001"]
def pres5GS3GPPNSC : Rule := ⟨.must, "EF_5GS3GPPNSC", .svc .ust 122⟩

@[req "REQ-31102-4.4.11.5-001"]
def pres5GSN3GPPNSC : Rule := ⟨.must, "EF_5GSN3GPPNSC", .svc .ust 122⟩

@[req "REQ-31102-4.4.11.6-001"]
def pres5GAUTHKEYS : Rule := ⟨.must, "EF_5GAUTHKEYS", .and (.svc .ust 123) (.svc .ust 133)⟩

@[req "REQ-31102-4.4.11.7-001"]
def presUACAIC : Rule := ⟨.must, "EF_UACAIC", .svc .ust 126⟩

@[req "REQ-31102-4.4.11.8-001"]
def presSUCICalcInfo : Rule := ⟨.must, "EF_SUCICalcInfo",
  .and (.svc .ust 124) (.neg (.svc .ust 125))⟩

@[req "REQ-31102-4.4.11.9-001"]
def presOPL5G : Rule := ⟨.must, "EF_OPL5G", .svc .ust 129⟩

@[req "REQ-31102-4.4.11.10-001"]
def presSUPINAI : Rule := ⟨.must, "EF_SUPINAI", .svc .ust 130⟩

@[req "REQ-31102-4.4.11.11-001"]
def presRoutingIndicator : Rule := ⟨.must, "EF_RoutingIndicator", .svc .ust 124⟩

@[req "REQ-31102-4.4.11.12-001"]
def presURSP : Rule := ⟨.must, "EF_URSP", .svc .ust 132⟩

@[req "REQ-31102-4.4.11.13-001"]
def presTN3GPPSNN : Rule := ⟨.must, "EF_TN3GPPSNN", .svc .ust 135⟩

@[req "REQ-31102-4.4.11.14-001"]
def presCAG : Rule := ⟨.must, "EF_CAG", .svc .ust 137⟩

@[req "REQ-31102-4.4.11.15-001"]
def presSORCMCI : Rule := ⟨.must, "EF_SOR_CMCI", .svc .ust 138⟩

@[req "REQ-31102-4.4.11.17-001"]
def presDRI : Rule := ⟨.must, "EF_DRI", .svc .ust 140⟩

@[req "REQ-31102-4.4.11.18-001"]
def pres5GSEDRX : Rule := ⟨.must, "EF_5GSEDRX", .svc .ust 141⟩

@[req "REQ-31102-4.4.11.19-001"]
def pres5GNSWOCONF : Rule := ⟨.must, "EF_5GNSWOCONF", .svc .ust 142⟩

@[req "REQ-31102-4.4.11.20-001"]
def presMCHPPLMN : Rule := ⟨.must, "EF_MCHPPLMN", .svc .ust 144⟩

@[req "REQ-31102-4.4.11.21-001"]
def presKAUSFDERIVATION : Rule := ⟨.must, "EF_KAUSFDERIVATION", .svc .ust 145⟩

@[req "REQ-31102-4.4.11.8-002"]
def hideSuciCalcInfoUsim : Rule := ⟨.mustNot, "EF_SUCICalcInfo",
  .and (.svc .ust 124) (.svc .ust 125)⟩

@[req "REQ-31102-4.4.11.8-003"]
def hideSuciCalcInfoNoPrivacy : Rule := ⟨.mustNot, "EF_SUCICalcInfo", .neg (.svc .ust 124)⟩

@[req "REQ-31102-4.4.12.1-001"]
def dfSNPN : Rule := ⟨.must, "DF_SNPN", .or (.svc .ust 143) (.svc .ust 146)⟩

@[req "REQ-31102-4.4.12.2-001"]
def presPWSSNPN : Rule := ⟨.must, "EF_PWSSNPN", .svc .ust 143⟩

@[req "REQ-31102-4.4.12.3-001"]
def presNID : Rule := ⟨.must, "EF_NID", .svc .ust 146⟩

@[req "REQ-31102-4.4.13.1-001"]
def df5GProSe : Rule := ⟨.must, "DF_5G_ProSe", .svc .ust 139⟩

@[req "REQ-31102-4.4.13.2-001"]
def pres5GPROSEST : Rule := ⟨.must, "EF_5GPROSEST", .svc .ust 139⟩

@[req "REQ-31102-4.4.13.3-001"]
def pres5GPROSEDD : Rule := ⟨.must, "EF_5GPROSEDD", .and (.svc .ust 139) (.svc .prose5g 1)⟩

@[req "REQ-31102-4.4.13.4-001"]
def pres5GPROSEDC : Rule := ⟨.must, "EF_5GPROSEDC", .and (.svc .ust 139) (.svc .prose5g 2)⟩

@[req "REQ-31102-4.4.13.5-001"]
def pres5GPROSEU2NRU : Rule := ⟨.must, "EF_5GPROSEU2NRU", .and (.svc .ust 139) (.svc .prose5g 3)⟩

@[req "REQ-31102-4.4.13.6-001"]
def pres5GPROSERU : Rule := ⟨.must, "EF_5GPROSERU", .and (.svc .ust 139) (.svc .prose5g 4)⟩

@[req "REQ-31102-4.4.13.7-001"]
def pres5GPROSEUIR : Rule := ⟨.must, "EF_5GPROSEUIR", .and (.svc .ust 139) (.svc .prose5g 5)⟩

@[req "REQ-31102-4.4.13.8-001"]
def pres5GPROSEU2URU : Rule := ⟨.must, "EF_5GPROSEU2URU", .and (.svc .ust 139) (.svc .prose5g 6)⟩

@[req "REQ-31102-4.4.13.9-001"]
def pres5GPROSEEU : Rule := ⟨.must, "EF_5GPROSEEU", .and (.svc .ust 139) (.svc .prose5g 7)⟩

@[req "REQ-31102-4.4.13.10-001"]
def pres5GPROSEMU2NRU : Rule := ⟨.must, "EF_5GPROSEMU2NRU", .and (.svc .ust 139) (.svc .prose5g 9)⟩

@[req "REQ-31102-4.4.13.11-001"]
def pres5GPROSEIMU2NRU : Rule := ⟨.must, "EF_5GPROSEIMU2NRU",
  .and (.svc .ust 139) (.svc .prose5g 10)⟩

@[req "REQ-31102-4.4.13.12-001"]
def pres5GPROSEMRU : Rule := ⟨.must, "EF_5GPROSEMRU", .and (.svc .ust 139) (.svc .prose5g 11)⟩

@[req "REQ-31102-4.4.13.13-001"]
def pres5GPROSEMU2URU : Rule := ⟨.must, "EF_5GPROSEMU2URU", .and (.svc .ust 139) (.svc .prose5g 12)⟩

@[req "REQ-31102-4.4.13.14-001"]
def pres5GPROSEMEU : Rule := ⟨.must, "EF_5GPROSEMEU", .and (.svc .ust 139) (.svc .prose5g 13)⟩

@[req "REQ-31102-4.4.14.1-001"]
def df5MBSUECONFIG : Rule := ⟨.must, "DF_5MBSUECONFIG", .svc .ust 147⟩

@[req "REQ-31102-4.4.14.2-001"]
def pres5MBSUECONFIG : Rule := ⟨.must, "EF_5MBSUECONFIG", .svc .ust 147⟩

@[req "REQ-31102-4.5.9-001"]
def presPSISMSC : Rule := ⟨.must, "EF_PSISMSC", .and (.svc .ust 12) (.svc .ust 91)⟩

@[req "REQ-31102-4.5.9-001"]
def hidePsismsc : Rule := ⟨.mustNot, "EF_PSISMSC", .neg (.and (.svc .ust 12) (.svc .ust 91))⟩

@[req "REQ-31102-4.6.3-001"]
def dfMULTIMEDIA : Rule := ⟨.must, "DF_MULTIMEDIA", .svc .ust 67⟩

@[req "REQ-31102-4.6.3.1-001"]
def presMML : Rule := ⟨.must, "EF_MML", .svc .ust 67⟩

@[req "REQ-31102-4.6.3.2-001"]
def presMMDF : Rule := ⟨.must, "EF_MMDF", .svc .ust 67⟩

@[req "REQ-31102-4.6.4.1-001"]
def presMST : Rule := ⟨.must, "EF_MST", .or (.svc .ust 109) (.svc .isim 15)⟩

@[req "REQ-31102-4.6.4.2-001"]
def presMCSCONFIG : Rule := ⟨.must, "EF_MCS_CONFIG",
  .or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.svc .mcs 1) (.svc .mcs 2)) (.svc .mcs 3))
  (.svc .mcs 4)) (.svc .mcs 5)) (.svc .mcs 6)) (.svc .mcs 7)) (.svc .mcs 8)) (.svc .mcs 9))
  (.svc .mcs 10)) (.svc .mcs 11)⟩

@[req "REQ-31102-4.6.4.2-003"]
def presMcsData1 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV1", .svc .mcs 1⟩

@[req "REQ-31102-4.6.4.2-004"]
def presMcsData2 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV2", .svc .mcs 2⟩

@[req "REQ-31102-4.6.4.2-005"]
def presMcsData3 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV3", .svc .mcs 3⟩

@[req "REQ-31102-4.6.4.2-006"]
def presMcsData4 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV4", .svc .mcs 4⟩

@[req "REQ-31102-4.6.4.2-007"]
def presMcsData5 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV5", .svc .mcs 5⟩

@[req "REQ-31102-4.6.4.2-008"]
def presMcsData6 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV6", .svc .mcs 6⟩

@[req "REQ-31102-4.6.4.2-009"]
def presMcsData7 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV7", .svc .mcs 7⟩

@[req "REQ-31102-4.6.4.2-010"]
def presMcsData8 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV8", .svc .mcs 8⟩

@[req "REQ-31102-4.6.4.2-011"]
def presMcsData9 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV9", .svc .mcs 9⟩

@[req "REQ-31102-4.6.4.2-012"]
def presMcsData10 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV10", .svc .mcs 10⟩

@[req "REQ-31102-4.6.4.2-013"]
def presMcsData11 : Rule := ⟨.must, "EF_MCS_CONFIG.TLV11", .svc .mcs 11⟩

@[req "REQ-31102-4.6.5.2-001"]
def presVST : Rule := ⟨.must, "EF_VST", .svc .ust 119⟩

@[req "REQ-31102-4.6.5.3-002"]
def presV2XCONFIG : Rule := ⟨.must, "EF_V2XCONFIG", .svc .v2x 1⟩

@[req "REQ-31102-4.6.5.4-001" "REQ-31102-4.6.5.4-002"]
def presV2XPPC5 : Rule := ⟨.must, "EF_V2XPPC5", .svc .v2x 2⟩

@[req "REQ-31102-4.6.5.5-001" "REQ-31102-4.6.5.5-002"]
def presV2XPUu : Rule := ⟨.must, "EF_V2XPUu", .svc .v2x 3⟩

@[req "REQ-31102-4.6.6.2-001"]
def presAST : Rule := ⟨.must, "EF_AST", .svc .ust 149⟩

@[req "REQ-31102-4.6.6.3-001" "REQ-31102-4.6.6.3-003"]
def presA2XCONFIG : Rule := ⟨.must, "EF_A2XCONFIG", .svc .a2x 1⟩

@[req "REQ-31102-4.6.6.4-001" "REQ-31102-4.6.6.4-002"]
def presA2XPPC5 : Rule := ⟨.must, "EF_A2XPPC5", .svc .a2x 2⟩

@[req "REQ-31102-4.6.6.5-001" "REQ-31102-4.6.6.5-002"]
def presA2XDDAAPPC5 : Rule := ⟨.must, "EF_A2XDDAAPPC5", .svc .a2x 3⟩

@[req "REQ-31102-4.6.6.6-001" "REQ-31102-4.6.6.6-002"]
def presA2XDC2PPC5 : Rule := ⟨.must, "EF_A2XDC2PPC5", .svc .a2x 4⟩

@[req "REQ-31102-4.6.6.7-001" "REQ-31102-4.6.6.7-002"]
def presA2XPUu : Rule := ⟨.must, "EF_A2XPUu", .svc .a2x 5⟩

@[req "REQ-31102-L.6.2.1-001"]
def presRNid : Rule := ⟨.must, "EF_RNid", .usimRn⟩

@[req "REQ-31102-L.6.2.2-002"]
def presSCCmax : Rule := ⟨.must, "EF_SCCmax", .usimRn⟩

/-- All the presence rules of the specification. -/
def presenceRules : List Rule :=
  [presIMSI, presPLMNwAcT, presACMmax, presACM, presGID1, presGID2, presSPN, presPUCT, presCBMI,
   presCBMID, presCBMIR, presFDN, presSMS, presMSISDN, presSMSP, presSMSS, presSDN, presEXT2,
   presEXT3, presSMSR, presICI, presOCI, presICT, presOCT, presEXT5, presCCP2, presEMLPP,
   presAaeM, presBDN, presEXT4, presCMI, presEST, presACL, presDCK, presCNL, presOPLMNwACT,
   presHPLMNwAcT, presPNN, presOPL, presMBDN, presMBI, presMWIS, presCFIS, presSPDI, presMMSN,
   presEXT8, presMMSICP, presMMSUP, presMMSUCP, presNIA, presVGCS, presVGCSS, presVBS, presVBSS,
   presVGCSCA, presVBSCA, presGBABP, presMSK, presMUK, presGBANL, presEHPLMN, presEHPLMNPI,
   presLRPLMNSI, presNAFKCA, presSPNI, presPNNI, presNCPIP, presEPSLOCI, presEPSNSC,
   presNASCONFIG, presUICCIARI, presPWS, presFDNURI, presBDNURI, presSDNURI, presIAL, presIPS,
   presIPD, presEPDGId, presEPDGSelection, presEPDGIdEm, presEPDGSelectionEm, presFromPreferred,
   presIMSConfigData, presTVCONFIG, pres3GPPPSDATAOFF, pres3GPPPSDATAOFFservicelist,
   presXCAPConfigData, presEARFCNList, presMuDMiDConfigData, presOCST, presACGBAUAPI, presIMSDCI,
   presOPLMNwACTLSP, presLSPPLMN, presSAI, presSLL, presPhonebookAdn, presPhonebookPbr, presKc,
   presKcGPRS, presCPBCCH, presInvScan, presMexEST, presORPK, presARPK, presTPRPK, dfWLAN,
   presPseudo, presUPLMNWLAN, presOPLMNWLAN, presUWSIDL, presOWSIDL, presWRI, presHWSIDL,
   presWEHPLMNPI, presWHPI, presWLRPLMN, presHPLMNDAI, dfHNB, presACSGL, presCSGT, presHNBN,
   presOCSGL, presOCSGT, presOHNBN, dfProSe, presPROSEMON, presPROSEANN, presPROSEFUNC,
   presPROSERADIOCOM, presPROSERADIOMON, presPROSERADIOANN, presPROSEPOLICY, presPROSEPLMN,
   presPROSEGC, presPST, presPROSEUIRC, presPROSEGMDISCOVERY, presPROSERELAY,
   presPROSERELAYDISCOVERY, dfACDC, presACDCLIST, dfTV, df5GS, pres5GS3GPPLOCI, pres5GSN3GPPLOCI,
   pres5GS3GPPNSC, pres5GSN3GPPNSC, pres5GAUTHKEYS, presUACAIC, presSUCICalcInfo, presOPL5G,
   presSUPINAI, presRoutingIndicator, presURSP, presTN3GPPSNN, presCAG, presSORCMCI, presDRI,
   pres5GSEDRX, pres5GNSWOCONF, presMCHPPLMN, presKAUSFDERIVATION, hideSuciCalcInfoUsim,
   hideSuciCalcInfoNoPrivacy, dfSNPN, presPWSSNPN, presNID, df5GProSe, pres5GPROSEST,
   pres5GPROSEDD, pres5GPROSEDC, pres5GPROSEU2NRU, pres5GPROSERU, pres5GPROSEUIR,
   pres5GPROSEU2URU, pres5GPROSEEU, pres5GPROSEMU2NRU, pres5GPROSEIMU2NRU, pres5GPROSEMRU,
   pres5GPROSEMU2URU, pres5GPROSEMEU, df5MBSUECONFIG, pres5MBSUECONFIG, presPSISMSC, hidePsismsc,
   dfMULTIMEDIA, presMML, presMMDF, presMST, presMCSCONFIG, presMcsData1, presMcsData2,
   presMcsData3, presMcsData4, presMcsData5, presMcsData6, presMcsData7, presMcsData8,
   presMcsData9, presMcsData10, presMcsData11, presVST, presV2XCONFIG, presV2XPPC5, presV2XPUu,
   presAST, presA2XCONFIG, presA2XPPC5, presA2XDDAAPPC5, presA2XDC2PPC5, presA2XPUu, presRNid,
   presSCCmax]

/-- A card conforms when every presence rule holds. -/
def conforms (c : Config) (present : String → Bool) : Bool :=
  presenceRules.all (Rule.holds c present)

theorem conforms_must {c : Config} {present : String → Bool} (h : conforms c present = true)
    {r : Rule} (hr : r ∈ presenceRules) (hk : r.kind = .must) (hc : r.cond.eval c = true) :
    present r.file = true := by
  have := List.all_eq_true.mp h r hr
  simpa [Rule.holds, hk, hc] using this

theorem conforms_mustNot {c : Config} {present : String → Bool} (h : conforms c present = true)
    {r : Rule} (hr : r ∈ presenceRules) (hk : r.kind = .mustNot) (hc : r.cond.eval c = true) :
    present r.file = false := by
  have := List.all_eq_true.mp h r hr
  simpa [Rule.holds, hk, hc] using this

/-- The files that some mandating rule requires in a configuration, and nothing else. -/
def minimalCard (c : Config) (file : String) : Bool :=
  presenceRules.any fun r => r.kind == .must && r.file == file && r.cond.eval c

/-- A "may be present" rule never forces the file. -/
theorem minimalCard_eq (c : Config) (file : String) :
    minimalCard c file = (presenceRules.filter fun r => r.kind == .must && r.file == file).any
      fun r => r.cond.eval c := by
  unfold minimalCard
  rw [List.any_filter]

theorem mustNot_rules : presenceRules.filter (fun r => r.kind == .mustNot) =
    [presIMSI, hideSuciCalcInfoUsim, hideSuciCalcInfoNoPrivacy, hidePsismsc] := by rfl

/-- The rules never contradict each other: for every configuration, the minimal card satisfies
all of them, including the forbidding ones. -/
theorem minimalCard_conforms (c : Config) : conforms c (minimalCard c) = true := by
  refine List.all_eq_true.mpr fun r hr => ?_
  cases hk : r.kind with
  | may => simp [Rule.holds, hk]
  | must =>
    cases hc : r.cond.eval c with
    | false => simp [Rule.holds, hc]
    | true =>
      have : minimalCard c r.file = true :=
        List.any_eq_true.mpr ⟨r, hr, by simp [hk, hc]⟩
      simp [Rule.holds, hk, this]
  | mustNot =>
    have hm : r ∈ presenceRules.filter (fun r => r.kind == .mustNot) :=
      List.mem_filter.mpr ⟨hr, by simp [hk]⟩
    rw [mustNot_rules] at hm
    have imsi : presenceRules.filter (fun r => r.kind == .must && r.file == "EF_IMSI") = [] := by
      rfl
    have suci : presenceRules.filter (fun r => r.kind == .must && r.file == "EF_SUCICalcInfo") =
        [presSUCICalcInfo] := by rfl
    have psi : presenceRules.filter (fun r => r.kind == .must && r.file == "EF_PSISMSC") =
        [presPSISMSC] := by rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have : minimalCard c "EF_IMSI" = false := by rw [minimalCard_eq, imsi]; rfl
      simp [Rule.holds, presIMSI, this]
    · have : minimalCard c "EF_SUCICalcInfo" = (c.svc .ust 124 && !c.svc .ust 125) := by
        rw [minimalCard_eq, suci]; simp [presSUCICalcInfo, Cond.eval]
      cases h4 : c.svc .ust 124 <;> cases h5 : c.svc .ust 125 <;>
        simp [Rule.holds, hideSuciCalcInfoUsim, Cond.eval, this, h4, h5]
    · have : minimalCard c "EF_SUCICalcInfo" = (c.svc .ust 124 && !c.svc .ust 125) := by
        rw [minimalCard_eq, suci]; simp [presSUCICalcInfo, Cond.eval]
      cases h4 : c.svc .ust 124 <;>
        simp [Rule.holds, hideSuciCalcInfoNoPrivacy, Cond.eval, this, h4]
    · have : minimalCard c "EF_PSISMSC" = (c.svc .ust 12 && c.svc .ust 91) := by
        rw [minimalCard_eq, psi]; simp [presPSISMSC, Cond.eval]
      cases h1 : c.svc .ust 12 <;> cases h2 : c.svc .ust 91 <;>
        simp [Rule.holds, hidePsismsc, Cond.eval, this, h1, h2]

theorem may_never_forces (c : Config) (present : String → Bool) (r : Rule) (h : r.kind = .may) :
    r.holds c present = true := by
  simp [Rule.holds, h]

end FiveGLean.TS31102
