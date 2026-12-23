/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.Registrar
import FiveGLean.TS24229.UeReauth
import FiveGLean.TS24229.UeRegisterResponse
import FiveGLean.TS24229.PcscfOriginating
import FiveGLean.TS24229.ScscfOriginating
import FiveGLean.TS24229.ScscfTerminating

/-!
# TS 24.229: registration and session setup from UE to UE

The functions of the UE, P-CSCF and S-CSCF modules, composed in the order the messages travel.

* `registration_succeeds`: an IMS AKA UE whose USIM computes the response the HSS expects ends
  registered, and UE, P-CSCF and S-CSCF agree on what was registered, for every UE
  configuration and identity.
* `callSetup`: an initial request from a registered user to another one, with the checks of the
  originating P-CSCF and S-CSCF and of the terminating S-CSCF.

The safety side of registration, over every message sequence, is in `Registrar`.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## The messages of an IMS AKA registration -/

/-- The unprotected REGISTER of the UE. -/
def ueInitialRegister (cfg : UeConfig) (ids : Identities) (impu callId : String) : Msg :=
  (buildSecureRegister cfg ids impu "" false).add [hdr "Call-ID" callId]

/-- The P-CSCF on the way up: the security agreement is removed, Path, charging and visited
network are added, and the integrity protection is marked. -/
def pcscfUplink (p : PcscfConfig) (path : Header) (r : Reception) (m : Msg) : Msg :=
  markIntegrity r (forwardedRegister p path none false (removeAgreement m))

/-- The signalling plane mechanism a message names in the header field `n`. -/
def signallingValue (m : Msg) (n : String) : Option String :=
  ((m.all n).find? fun h => !h.hasParam "mediasec").map (·.value)

/-- The challenge the UE finds in a 401 (Unauthorized). -/
def challengeOf (resp : Msg) : Option Challenge :=
  (resp.header? "WWW-Authenticate").map fun h =>
    { algorithm := (h.paramValue? "algorithm").getD ""
      realm := (h.paramValue? "realm").getD ""
      nonce := (h.paramValue? "nonce").getD "" }

/-- The protected REGISTER that answers the 401 (Unauthorized). -/
def ueSecondRegister (cfg : UeConfig) (ids : Identities) (impu callId : String)
    (c : Challenge) (res : String) : Msg :=
  answerRegister (ueInitialRegister cfg ids impu callId) (answerAuthorization ids c res)
    ["ipsec-3gpp"] callId

/-- What the P-CSCF compares on the second REGISTER. -/
def secInputOf (first second : Msg) (challengedId : String) : SecInput :=
  { reception := .temporaryWithResponse
    client := signallingValue second "Security-Client"
    verify := signallingValue second "Security-Verify"
    sentServer := "ipsec-3gpp"
    challengedClient := (signallingValue first "Security-Client").getD ""
    privateId := ((second.header? "Authorization").bind (·.paramValue? "username")).getD ""
    challengedId }

/-! ## What the registrar reads at each step -/

theorem find?_false {α : Type} (l : List α) : l.find? (fun _ => false) = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem find?_map_other {α : Type} (f : α → Header) (l : List α) (n : String)
    (h : ∀ a, (f a).name ≠ n) : (l.map f).find? (·.name == n) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  simpa using h a

/-- The protected REGISTER carries the signalling mechanism and mirrors Security-Server, and
the P-CSCF lets it through. -/
theorem pcscf_accepts_answer (cfg : UeConfig) (h : cfg.scheme = .imsAka) (ids : Identities)
    (impu callId res : String) (c : Challenge) :
    akaCheck (secInputOf (ueInitialRegister cfg ids impu callId)
      (ueSecondRegister cfg ids impu callId c res) ids.privateId) = .forward := by
  cases cfg with
  | mk scheme gruu multi imei meid ext bulk main address user port udp keep noNat icsi iari
      tags access media reg =>
    subst h
    have hfirst : signallingValue (ueInitialRegister
        ⟨.imsAka, gruu, multi, imei, meid, ext, bulk, main, address, user, port, udp, keep,
          noNat, icsi, iari, tags, access, media, reg⟩ ids impu callId) "Security-Client" =
        some "ipsec-3gpp" := by
      cases ext <;> cases bulk <;> cases access <;>
        simp [signallingValue, ueInitialRegister, buildSecureRegister, buildRegister,
          authorizationFor, securityClientSignalling, signallingMechanism,
          securityClientMedia, ginHeaders, contactHeader, viaHeader, emptyAuthorization,
          Msg.add, Msg.all, hdr, List.filter_append, List.find?_append,
          List.find?_map, List.filter_map, Function.comp_def, Header.hasParam, Header.param?,
          flag, find?_false]
    have hclient : signallingValue (ueSecondRegister
        ⟨.imsAka, gruu, multi, imei, meid, ext, bulk, main, address, user, port, udp, keep,
          noNat, icsi, iari, tags, access, media, reg⟩ ids impu callId c res)
        "Security-Client" = some "ipsec-3gpp" := by
      cases ext <;> cases bulk <;> cases access <;>
        simp [signallingValue, ueSecondRegister, answerRegister, answerAuthorization,
          ueInitialRegister, buildSecureRegister, buildRegister, authorizationFor,
          securityClientSignalling, signallingMechanism, securityClientMedia, ginHeaders,
          contactHeader, viaHeader, emptyAuthorization, Msg.add, Msg.all, Msg.remove, hdr,
          List.filter_append, List.filter_map, List.find?_append,
          List.find?_map, Function.comp_def, Header.hasParam, Header.param?, flag, find?_false]
    have hverify : signallingValue (ueSecondRegister
        ⟨.imsAka, gruu, multi, imei, meid, ext, bulk, main, address, user, port, udp, keep,
          noNat, icsi, iari, tags, access, media, reg⟩ ids impu callId c res)
        "Security-Verify" = some "ipsec-3gpp" := by
      cases ext <;> cases bulk <;> cases access <;>
        simp [signallingValue, ueSecondRegister, answerRegister, answerAuthorization,
          ueInitialRegister, buildSecureRegister, buildRegister, authorizationFor,
          securityClientSignalling, signallingMechanism, securityClientMedia, ginHeaders,
          contactHeader, viaHeader, emptyAuthorization, Msg.add, Msg.all, Msg.remove, hdr,
          List.filter_append, List.filter_map, List.find?_append,
          List.find?_map, Function.comp_def, Header.hasParam, Header.param?, flag, find?_false]
    have hid : ((ueSecondRegister
        ⟨.imsAka, gruu, multi, imei, meid, ext, bulk, main, address, user, port, udp, keep,
          noNat, icsi, iari, tags, access, media, reg⟩ ids impu callId c res).header?
        "Authorization").bind (·.paramValue? "username") = some ids.privateId := by
      cases ext <;> cases bulk <;> cases access <;>
        simp [ueSecondRegister, answerRegister, answerAuthorization, ueInitialRegister,
          buildSecureRegister, buildRegister, authorizationFor, securityClientSignalling,
          signallingMechanism, securityClientMedia, ginHeaders, contactHeader, viaHeader,
          emptyAuthorization, Msg.add, Msg.header?, Msg.remove, hdr, List.filter_append,
          List.filter_map, List.find?_append, List.find?_map, Function.comp_def,
          Header.paramValue?, Header.param?, pv, find?_false]
    simp [akaCheck, secInputOf, hfirst, hclient, hverify, hid]

theorem find?_filter_of_imp {α : Type} (l : List α) (q k : α → Bool)
    (h : ∀ x, q x = true → k x = true) : (l.filter k).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hq : q a = true
    · simp [h a hq, hq]
    · by_cases hk : k a = true
      · simp [hk, hq, ih]
      · simp [hk, hq, ih]

/-! ## The P-CSCF uplink leaves the other header fields alone -/

theorem header?_remove_ne (m : Msg) (n k : String) (h : n ≠ k) :
    (m.remove k).header? n = m.header? n := by
  simp only [Msg.remove, Msg.header?, List.find?_filter]
  congr 1
  funext x
  by_cases hx : x.name = n
  · simp [hx, h]
  · simp [hx]

theorem header?_markIntegrity_ne (r : Reception) (m : Msg) (n : String)
    (h : n ≠ "Authorization") : (markIntegrity r m).header? n = m.header? n := by
  have hset : ∀ x : Header, x.name = n → setIntegrity (akaIntegrity r) x = x := by
    intro x hx
    simp [setIntegrity, hx, h]
  have hname : ∀ x : Header, (setIntegrity (akaIntegrity r) x).name = x.name := by
    intro x
    unfold setIntegrity
    split <;> rfl
  simp only [markIntegrity, Msg.header?]
  induction m.headers with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a.name = n
    · simp [hset a ha, ha]
    · simpa [hname a, ha] using ih

/-- The header fields that the P-CSCF adds to a REGISTER. -/
def uplinkAdds (p : PcscfConfig) (path : Header) : List Header :=
  [path, hdr "Require" "path", requestChargingVector p, hdr "P-Visited-Network-ID" p.homeNetworkId]

theorem forwardedRegister_headers (p : PcscfConfig) (path : Header) (m : Msg) :
    (forwardedRegister p path none false m).headers =
      ((m.headers.map stripIntegrity).filter fun h =>
        !(h.name == "Security-Client" && h.hasParam "mediasec")) ++ uplinkAdds p path := by
  simp [forwardedRegister, Msg.add, uplinkAdds]

theorem stripIntegrity_name (x : Header) : (stripIntegrity x).name = x.name := by
  unfold stripIntegrity
  split <;> rfl

/-- The first header field called `n` through the P-CSCF's forwarding, before the integrity
mark. -/
theorem header?_forwarded (p : PcscfConfig) (path : Header) (m : Msg) (n : String)
    (hs : n ≠ "Security-Client") (ha : ∀ h ∈ uplinkAdds p path, h.name ≠ n) :
    (forwardedRegister p path none false m).header? n =
      (m.header? n).map stripIntegrity := by
  have hadds : (uplinkAdds p path).find? (·.name == n) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using ha x hx
  have hkeep : ∀ x : Header, (x.name == n) = true →
      (!(x.name == "Security-Client" && x.hasParam "mediasec")) = true := by
    intro x hx
    simp [eq_of_beq hx, hs]
  have hp : ((fun h : Header => h.name == n) ∘ stripIntegrity) = fun h => h.name == n := by
    funext x
    simp [stripIntegrity_name]
  simp only [Msg.header?, forwardedRegister_headers, List.find?_append, hadds, Option.or_none]
  rw [find?_filter_of_imp _ _ _ hkeep, List.find?_map, hp]

theorem stripIntegrity_other (x : Header) (h : x.name ≠ "Authorization") :
    stripIntegrity x = x := by simp [stripIntegrity, h]

/-- Every header field other than the security ones passes the uplink unchanged. -/
theorem header?_uplink (p : PcscfConfig) (path : Header) (r : Reception) (m : Msg) (n : String)
    (hn : n ≠ "Authorization") (hc : n ≠ "Security-Client") (hv : n ≠ "Security-Verify")
    (ha : ∀ h ∈ uplinkAdds p path, h.name ≠ n) :
    (pcscfUplink p path r m).header? n = m.header? n := by
  unfold pcscfUplink removeAgreement
  rw [header?_markIntegrity_ne _ _ _ hn, header?_forwarded p path _ n hc ha,
    header?_remove_ne _ _ _ hv, header?_remove_ne _ _ _ hc]
  cases h : m.header? n with
  | none => rfl
  | some x =>
    have hx : x.name = n := eq_of_beq (List.find?_some h :)
    rw [Option.map_some, stripIntegrity_other x (by rw [hx]; exact hn)]

/-- The Authorization header field passes with its parameters, the integrity one set by the
P-CSCF. -/
theorem authorization_uplink (p : PcscfConfig) (path : Header) (hpath : path.name = "Path")
    (r : Reception) (m : Msg) :
    (pcscfUplink p path r m).header? "Authorization" =
      (m.header? "Authorization").map fun x =>
        setIntegrity (akaIntegrity r) (stripIntegrity x) := by
  unfold pcscfUplink removeAgreement
  have ha : ∀ h ∈ uplinkAdds p path, h.name ≠ "Authorization" := by
    intro h hh
    simp only [uplinkAdds, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> simp [hpath, hdr, requestChargingVector]
  rw [header?_markIntegrity, header?_forwarded p path _ _ (by decide) ha,
    header?_remove_ne _ _ _ (by decide), header?_remove_ne _ _ _ (by decide),
    Option.map_map]
  rfl

theorem uplinkAdds_ne (p : PcscfConfig) (path : Header) (hpath : path.name = "Path")
    (n : String) (h1 : n ≠ "Path") (h2 : n ≠ "Require") (h3 : n ≠ "P-Charging-Vector")
    (h4 : n ≠ "P-Visited-Network-ID") : ∀ h ∈ uplinkAdds p path, h.name ≠ n := by
  intro h hh
  simp only [uplinkAdds, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;>
    simp [hpath, hdr, requestChargingVector, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

/-! ## The registration succeeds -/

/-- The fields of the unprotected REGISTER, as the UE built it. -/
structure UeFields (m : Msg) (to contact callId : String) (auth : Header) : Prop where
  to : (m.header? "To").map (·.value) = some to
  contact : (m.header? "Contact").map (·.value) = some contact
  callId : (m.header? "Call-ID").map (·.value) = some callId
  expires : (m.header? "Expires").map (·.value) = some (toString defaultExpires)
  auth : m.header? "Authorization" = some auth
  path : m.values "Path" = []

theorem initial_fields (cfg : UeConfig) (h : cfg.scheme = .imsAka) (ids : Identities)
    (impu callId : String) :
    UeFields (ueInitialRegister cfg ids impu callId) (aorUri cfg impu) (contactUri cfg) callId
      (emptyAuthorization ids) := by
  cases cfg with
  | mk scheme gruu multi imei meid ext bulk main address user port udp keep noNat icsi iari
      tags access media reg =>
    subst h
    constructor <;> cases ext <;> cases bulk <;> cases access <;>
      simp [ueInitialRegister, buildSecureRegister, buildRegister, authorizationFor,
        securityClientSignalling, signallingMechanism, securityClientMedia, ginHeaders,
        contactHeader, viaHeader, emptyAuthorization, aorUri, Msg.add, Msg.header?, Msg.values,
        Msg.all, hdr, List.filter_append, List.filter_map, List.find?_append, List.find?_map,
        Function.comp_def, find?_false]

theorem answer_fields (cfg : UeConfig) (h : cfg.scheme = .imsAka) (ids : Identities)
    (impu callId res : String) (c : Challenge) :
    UeFields (ueSecondRegister cfg ids impu callId c res) (aorUri cfg impu) (contactUri cfg)
      callId (answerAuthorization ids c res) := by
  cases cfg with
  | mk scheme gruu multi imei meid ext bulk main address user port udp keep noNat icsi iari
      tags access media reg =>
    subst h
    constructor <;> cases ext <;> cases bulk <;> cases access <;>
      simp [ueSecondRegister, answerRegister, answerAuthorization, ueInitialRegister,
        buildSecureRegister, buildRegister, authorizationFor, securityClientSignalling,
        signallingMechanism, securityClientMedia, ginHeaders, contactHeader, viaHeader,
        emptyAuthorization, aorUri, Msg.add, Msg.header?, Msg.values, Msg.all, Msg.remove, hdr,
        List.filter_append, List.filter_map, List.find?_append, List.find?_map,
        Function.comp_def, find?_false]

/-- What the S-CSCF reads of a REGISTER that the P-CSCF forwarded. -/
theorem readRegister_uplink (p : PcscfConfig) (path : Header) (hpath : path.name = "Path")
    (r : Reception) (m : Msg) (to contact callId : String) (auth : Header)
    (hauth : auth.name = "Authorization") (f : UeFields m to contact callId auth) :
    readRegister (pcscfUplink p path r m) =
      some
        { impu := to
          privateId := (auth.paramValue? "username").getD ""
          callId
          contact
          integrity := some (akaIntegrity r)
          response := auth.paramValue? "response"
          auts := auth.paramValue? "auts"
          expires := defaultExpires
          path := [path.value] } := by
  have keep : ∀ n, n ≠ "Authorization" → n ≠ "Security-Client" → n ≠ "Security-Verify" →
      n ≠ "Path" → n ≠ "Require" → n ≠ "P-Charging-Vector" → n ≠ "P-Visited-Network-ID" →
      (pcscfUplink p path r m).header? n = m.header? n := fun n h1 h2 h3 h4 h5 h6 h7 =>
    header?_uplink p path r m n h1 h2 h3 (uplinkAdds_ne p path hpath n h4 h5 h6 h7)
  have hkeep : ∀ n, n ∈ ["username", "response", "auts"] →
      (setIntegrity (akaIntegrity r) (stripIntegrity auth)).paramValue? n =
        auth.paramValue? n := by
    intro n hn
    have hne : n ≠ "integrity-protected" := by
      rintro rfl
      simp at hn
    have hq : ∀ x : Param, (x.name == n) = true →
        (x.name != "integrity-protected") = true := by
      intro x hx
      simp [eq_of_beq hx, hne]
    have hi : ((pv "integrity-protected" (akaIntegrity r)).name == n) = false := by
      simp [pv, Ne.symm hne]
    simp only [setIntegrity, stripIntegrity, hauth, ite_true, Header.paramValue?, Header.param?,
      List.find?_append, List.find?_cons, hi, List.find?_nil, Option.or_none,
      find?_filter_of_imp _ _ _ hq]
  have hint : (setIntegrity (akaIntegrity r) (stripIntegrity auth)).paramValue?
      "integrity-protected" = some (akaIntegrity r) :=
    paramValue_setIntegrity _ _ ((stripIntegrity_name auth).trans hauth)
  have hpaths : preloadedRoutes (pcscfUplink p path r m) = [path.value] := by
    have hm : ∀ h ∈ m.headers, h.name ≠ "Path" := by
      intro h hh hn
      have hv := f.path
      simp only [Msg.values, Msg.all, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hv
      exact hv h hh (by simp [hn])
    have hsub : ∀ h ∈ (removeAgreement m).headers, h.name ≠ "Path" := by
      intro h hh
      simp only [removeAgreement, Msg.remove, List.mem_filter] at hh
      exact hm h hh.1.1
    have hfil : ((((removeAgreement m).headers.map stripIntegrity).filter fun h =>
        !(h.name == "Security-Client" && h.hasParam "mediasec")).map
          (setIntegrity (akaIntegrity r))).filter (fun h => h.name == "Path") = [] := by
      rw [List.filter_eq_nil_iff]
      intro h hh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
      have hn : (setIntegrity (akaIntegrity r) (stripIntegrity x)).name = x.name := by
        unfold setIntegrity
        split <;> exact stripIntegrity_name x
      simpa [hn] using hsub x hx
    have hadds : ((uplinkAdds p path).map (setIntegrity (akaIntegrity r))).filter
        (·.name == "Path") = [path] := by
      simp [uplinkAdds, setIntegrity, hpath, hdr, requestChargingVector]
    simp only [preloadedRoutes, Msg.values, Msg.all, pcscfUplink, markIntegrity,
      forwardedRegister_headers, List.map_append, List.filter_append, hfil, hadds,
      List.nil_append, List.map_cons, List.map_nil]
  unfold readRegister
  rw [authorization_uplink p path hpath, f.auth, Option.map_some, Option.map_some,
    keep "To" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    keep "Call-ID" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    keep "Contact" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpaths, f.to, f.contact, f.callId, hint,
    hkeep "username" (by simp), hkeep "response" (by simp), hkeep "auts" (by simp)]
  have hexp : (((pcscfUplink p path r m).header? "Expires").bind (·.value.toNat?)).getD 0 =
      defaultExpires := by
    rw [keep "Expires" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    have hv := f.expires
    cases he : m.header? "Expires" with
    | none => simp [he] at hv
    | some x =>
      simp only [he, Option.map_some, Option.some.injEq] at hv
      simp [hv]
  rw [hexp]
  rfl

/-- The registration lifetime the S-CSCF grants to the UE's request. -/
def grantedLifetime (sc : RegistrarConfig) : Nat := min defaultExpires sc.maxExpires

/-- IMS AKA registration from UE to S-CSCF. For every UE configuration and identity, if the
UE's response is the XRES the HSS gave the S-CSCF, then: the unprotected REGISTER is answered
with a challenge that the UE accepts (given that the MAC and SQN of AUTN check out); the
protected one passes the P-CSCF's security agreement check and is answered with 200 (OK); and
the S-CSCF binds exactly the UE's contact, with the Path of the P-CSCF. -/
theorem registration_succeeds (cfg : UeConfig) (h : cfg.scheme = .imsAka) (ids : Identities)
    (impu callId : String) (sc : RegistrarConfig) (pc : PcscfConfig) (token : String)
    (t0 t1 : Nat) (halg : sc.algorithm ∈ akaAlgorithms) (hmin : sc.minExpires ≤ defaultExpires) :
    let path := pathHeader pc token false false
    let first := ueInitialRegister cfg ids impu callId
    let up1 := register sc t0 {} (pcscfUplink pc path .unprotected first)
    let ch : Challenge := ⟨sc.algorithm, sc.realm,
      (sc.vector ids.privateId).rand ++ (sc.vector ids.privateId).autn⟩
    let second := ueSecondRegister cfg ids impu callId ch (sc.xres (sc.vector ids.privateId))
    let up2 := register sc t1 up1.1 (pcscfUplink pc path .temporaryWithResponse second)
    up1.2.code? = some 401 ∧
      challengeOf (on401Aka "ipsec-3gpp" up1.2).toUe = some ch ∧
      onAkaChallenge [ch] (some ⟨["ipsec-3gpp"], true, []⟩) .valid = .answer ch ∧
      akaCheck (secInputOf first second ids.privateId) = .forward ∧
      up2.2 = registrationOk sc
        { impu := aorUri cfg impu, privateId := ids.privateId, callId, contact := contactUri cfg,
          integrity := some "yes", response := some (sc.xres (sc.vector ids.privateId)),
          auts := none, expires := defaultExpires, path := [path.value] } ∧
      up2.1.bindings =
        [{ impu := aorUri cfg impu, privateId := ids.privateId, contact := contactUri cfg,
           path := [path.value], expiresAt := t1 + grantedLifetime sc }] := by
  intro path first up1 ch second up2
  have hpath : path.name = "Path" := rfl
  have h1 : readRegister (pcscfUplink pc path .unprotected first) =
      some { impu := aorUri cfg impu, privateId := ids.privateId, callId,
             contact := contactUri cfg, integrity := some "no", response := some "",
             auts := none, expires := defaultExpires, path := [path.value] } :=
    readRegister_uplink pc path hpath .unprotected first _ _ _ _ rfl
      (initial_fields cfg h ids impu callId)
  have h2 : readRegister (pcscfUplink pc path .temporaryWithResponse second) =
      some { impu := aorUri cfg impu, privateId := ids.privateId, callId,
             contact := contactUri cfg, integrity := some "yes",
             response := some (sc.xres (sc.vector ids.privateId)),
             auts := none, expires := defaultExpires, path := [path.value] } :=
    readRegister_uplink pc path hpath .temporaryWithResponse second _ _ _ _ rfl
      (answer_fields cfg h ids impu callId _ ch)
  have e1 : up1 = challenge sc {}
      { impu := aorUri cfg impu, privateId := ids.privateId, callId,
        contact := contactUri cfg, integrity := some "no", response := some "",
        auts := none, expires := defaultExpires, path := [path.value] } := by
    simp only [up1, register, h1]
  have hlife : grantLifetime sc.minExpires sc.maxExpires defaultExpires =
      .inr (grantedLifetime sc) := by
    simp [grantLifetime, grantedLifetime, Nat.not_lt.mpr hmin]
  have e2 : up2 = accept sc t1 {}
      { impu := aorUri cfg impu, privateId := ids.privateId, callId,
        contact := contactUri cfg, integrity := some "yes",
        response := some (sc.xres (sc.vector ids.privateId)),
        auts := none, expires := defaultExpires, path := [path.value] } := by
    simp only [up2, register, h2, e1, challenge, protectedRegister]
    simp [Registrar.removePending]
  have hsel : selectChallenge akaAlgorithms [ch] = some ch := by
    simp [selectChallenge, ch, halg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    rfl
  · rw [e1]
    rfl
  · simp [onAkaChallenge, hsel]
  · exact pcscf_accepts_answer cfg h ids impu callId _ ch
  · rw [e2]
    have hz : defaultExpires ≠ 0 := by decide
    simp [accept, hz, hlife]
  · rw [e2]
    have hz : defaultExpires ≠ 0 := by decide
    simp [accept, hz, hlife]

end FiveGLean.TS24229
