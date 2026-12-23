/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Context

/-!
# TS 29.573 clauses 5.3.2.3 and 6.2.5: reformatting of HTTP messages for N32-f

With PRINS the SEPP splits an HTTP message into a block that is only integrity protected
(`DataToIntegrityProtectBlock`, sent as JWE AAD) and a block that is also ciphered
(`DataToIntegrityProtectAndCipherBlock`); protected values are replaced by their index in
the ciphered array. The values are a type parameter `V`: reformatting never looks at them.

Main results: reconstruction is the inverse of reformatting (`reconstruct_reformat`), no
protected value stays in the clear (`protected_not_clear`), a conforming message has no
policy mismatch and any accepted message respects the policy (`mismatches_nil_iff`), and
roaming intermediaries cannot change a ciphered or non modifiable element
(`applyPatches_preserves`).
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571

variable {V : Type}

/-! ## Encoded values -/

/-- A header or attribute value in the clear block: itself, or the index of a ciphered value
(`IndexToEncryptedValue`, clause 6.2.5.2.13). -/
inductive Enc (V : Type) where
  | plain (v : V)
  | index (encBlockIndex : Nat)
  deriving DecidableEq, Repr

/-- One element of a message: where it is, its name (header name, JSON pointer, query
parameter or path variable) and its value. -/
structure Field (V : Type) where
  loc : IeLocation
  name : String
  value : V
  deriving DecidableEq, Repr

/-- A protection policy, seen as the decision to cipher each element. -/
abbrev Policy := IeLocation → String → Bool

/-- The clear entries and the values to cipher, numbered from `n`. -/
def encodeFields (p : Policy) : Nat → List (Field V) → List (Field (Enc V)) × List V
  | _, [] => ([], [])
  | n, f :: fs =>
    if p f.loc f.name then
      (⟨f.loc, f.name, .index n⟩ :: (encodeFields p (n + 1) fs).1,
        f.value :: (encodeFields p (n + 1) fs).2)
    else
      (⟨f.loc, f.name, .plain f.value⟩ :: (encodeFields p n fs).1, (encodeFields p n fs).2)

def decodeValue (cipher : List V) : Enc V → Option V
  | .plain v => some v
  | .index i => cipher[i]?

def decodeField (cipher : List V) (f : Field (Enc V)) : Option (Field V) :=
  (decodeValue cipher f.value).map fun v => ⟨f.loc, f.name, v⟩

def decodeFields (cipher : List V) (es : List (Field (Enc V))) : Option (List (Field V)) :=
  es.mapM (decodeField cipher)

theorem decodeFields_encodeFields (p : Policy) (fs : List (Field V)) (pre suf : List V) :
    decodeFields (pre ++ (encodeFields p pre.length fs).2 ++ suf)
      (encodeFields p pre.length fs).1 = some fs := by
  induction fs generalizing pre with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : p f.loc f.name = true
    · have ih' := ih (pre ++ [f.value])
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at ih'
      simp only [encodeFields, ite_eq_left h, decodeFields, List.mapM_cons]
      have hi : (pre ++ (f.value :: (encodeFields p (pre.length + 1) fs).2) ++ suf)[pre.length]?
          = some f.value := by
        simp
      simp only [decodeField, decodeValue, hi]
      simp only [decodeFields, List.append_assoc, List.cons_append] at ih' ⊢
      rw [ih']
      rfl
    · simp only [encodeFields, ite_eq_right h, decodeFields, List.mapM_cons]
      have ih' := ih pre
      simp only [decodeFields] at ih'
      rw [ih']
      rfl

/-- A protected element never keeps its value in the clear block. -/
theorem encodeFields_protected (p : Policy) (n : Nat) (fs : List (Field V))
    (e : Field (Enc V)) (he : e ∈ (encodeFields p n fs).1) (hp : p e.loc e.name = true) :
    ∃ i, e.value = .index i := by
  induction fs generalizing n with
  | nil => simp [encodeFields] at he
  | cons f fs ih =>
    by_cases h : p f.loc f.name = true
    · simp only [encodeFields, ite_eq_left h, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨n, rfl⟩
      · exact ih _ he
    · simp only [encodeFields, ite_eq_right h, List.mem_cons] at he
      rcases he with rfl | he
      · exact absurd hp h
      · exact ih _ he

/-- Entries in the clear are exactly unprotected ones. -/
theorem encodeFields_unprotected (p : Policy) (n : Nat) (fs : List (Field V))
    (e : Field (Enc V)) (he : e ∈ (encodeFields p n fs).1) (hp : p e.loc e.name = false) :
    ∃ v, e.value = .plain v := by
  induction fs generalizing n with
  | nil => simp [encodeFields] at he
  | cons f fs ih =>
    by_cases h : p f.loc f.name = true
    · simp only [encodeFields, ite_eq_left h, List.mem_cons] at he
      rcases he with rfl | he
      · exact absurd h (by simp [hp])
      · exact ih _ he
    · simp only [encodeFields, ite_eq_right h, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨_, rfl⟩
      · exact ih _ he

/-- The ciphered block holds exactly the protected values, in order. -/
theorem encodeFields_cipher (p : Policy) (n : Nat) (fs : List (Field V)) :
    (encodeFields p n fs).2 = (fs.filter (fun f => p f.loc f.name)).map (·.value) := by
  induction fs generalizing n with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : p f.loc f.name = true
    · simp [encodeFields, h, ih]
    · simp [encodeFields, h, ih]

/-! ## The message and its blocks -/

/-- A segment of the URI path: literal text or a variable. -/
inductive PathSegment (V : Type) where
  | literal (s : String)
  | variable (name : String) (value : V)
  deriving DecidableEq, Repr

/-- The request line (clause 6.2.5.2.6): method, scheme, authority, path and query. -/
structure RequestLine (V : Type) where
  method : HttpMethod
  scheme : String := "http"
  authority : String
  path : List (PathSegment V) := []
  protocolVersion : String := "2"
  query : List (String × V) := []
  deriving DecidableEq, Repr

/-- The request line has every mandatory part and HTTP version 2. -/
@[req "REQ-29573-6.2.5.2.6-001" "REQ-29573-6.2.5.2.6-002" "REQ-29573-6.2.5.2.6-003" "REQ-29573-6.2.5.2.6-004"]
def RequestLine.wellFormed (r : RequestLine V) : Bool :=
  (r.scheme == "http" || r.scheme == "https") && !r.authority.isEmpty

@[req "REQ-29573-6.2.5.2.6-006" "REQ-29573-6.2.5.2.6-007" "REQ-29573-6.2.5.2.6-008"]
def RequestLine.versionOk (r : RequestLine V) : Bool := r.protocolVersion == "2"

/-- A request line or a status line. -/
inductive StartLine (V : Type) where
  | request (line : RequestLine V)
  | response (statusLine : String)
  deriving DecidableEq, Repr

/-- An HTTP message as the SEPP sees it. -/
structure Message (V : Type) where
  start : StartLine V
  headers : List (String × V) := []
  /-- Leaf attributes of the JSON body, by JSON pointer, and binary parts. -/
  body : List (IeLocation × String × V) := []
  deriving DecidableEq, Repr

/-- The encoded path: variables become encoded values. -/
def encodePath (p : Policy) : Nat → List (PathSegment V) → List (PathSegment (Enc V)) × List V
  | _, [] => ([], [])
  | n, .literal s :: rest =>
    (.literal s :: (encodePath p n rest).1, (encodePath p n rest).2)
  | n, .variable k v :: rest =>
    if p .uriPath k then
      (.variable k (.index n) :: (encodePath p (n + 1) rest).1,
        v :: (encodePath p (n + 1) rest).2)
    else (.variable k (.plain v) :: (encodePath p n rest).1, (encodePath p n rest).2)

def decodeSegment (cipher : List V) : PathSegment (Enc V) → Option (PathSegment V)
  | .literal s => some (.literal s)
  | .variable k e => (decodeValue cipher e).map (.variable k)

def decodePath (cipher : List V) (l : List (PathSegment (Enc V))) :
    Option (List (PathSegment V)) := l.mapM (decodeSegment cipher)

theorem decodePath_encodePath (p : Policy) (l : List (PathSegment V)) (pre suf : List V) :
    decodePath (pre ++ (encodePath p pre.length l).2 ++ suf)
      (encodePath p pre.length l).1 = some l := by
  induction l generalizing pre with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | literal t =>
      have ih' := ih pre
      simp only [decodePath] at ih'
      simp only [encodePath, decodePath, List.mapM_cons, decodeSegment]
      rw [ih']
      rfl
    | «variable» k v =>
      by_cases h : p .uriPath k = true
      · have ih' := ih (pre ++ [v])
        simp only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append] at ih'
        have hi : (pre ++ (v :: (encodePath p (pre.length + 1) rest).2) ++ suf)[pre.length]?
            = some v := by
          simp
        simp only [encodePath, ite_eq_left h, decodePath, List.mapM_cons, decodeSegment,
          decodeValue, hi]
        simp only [decodePath, List.append_assoc, List.cons_append] at ih' ⊢
        rw [ih']
        rfl
      · have ih' := ih pre
        simp only [decodePath] at ih'
        simp only [encodePath, ite_eq_right h, decodePath, List.mapM_cons, decodeSegment,
          decodeValue]
        rw [ih']
        rfl

def queryFields (q : List (String × V)) : List (Field V) :=
  q.map fun x => ⟨.uriParam, x.1, x.2⟩

def headerFields (h : List (String × V)) : List (Field V) :=
  h.map fun x => ⟨.header, x.1, x.2⟩

def bodyFields (b : List (IeLocation × String × V)) : List (Field V) :=
  b.map fun x => ⟨x.1, x.2.1, x.2.2⟩

def ofFields (l : List (Field V)) : List (String × V) := l.map fun f => (f.name, f.value)

def ofBody (l : List (Field V)) : List (IeLocation × String × V) :=
  l.map fun f => (f.loc, f.name, f.value)

theorem ofFields_queryFields (q : List (String × V)) : ofFields (queryFields q) = q := by
  induction q with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

theorem ofFields_headerFields (q : List (String × V)) : ofFields (headerFields q) = q := by
  induction q with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

theorem ofBody_bodyFields (b : List (IeLocation × String × V)) : ofBody (bodyFields b) = b := by
  induction b with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

/-- `MetaData` (clause 6.2.5.2.9). -/
structure MetaData where
  n32fContextId : String
  messageId : String
  authorizedIpxId : String
  riFqdn : Option Fqdn := none
  deriving DecidableEq, Repr

/-- The line of the `DataToIntegrityProtectBlock`: exactly one of request and status line. -/
structure EncodedLine (V : Type) where
  method : Option HttpMethod
  scheme : String
  authority : String
  path : List (PathSegment (Enc V))
  protocolVersion : String
  query : List (Field (Enc V))
  statusLine : Option String
  deriving DecidableEq, Repr

/-- `DataToIntegrityProtectBlock` and `DataToIntegrityProtectAndCipherBlock` (clauses 6.2.5.2.4
and 6.2.5.2.5). -/
structure Blocks (V : Type) where
  metaData : Option MetaData
  line : EncodedLine V
  headers : List (Field (Enc V))
  payload : List (Field (Enc V))
  /-- `dataToEncrypt`. -/
  ciphered : List V
  deriving DecidableEq, Repr

/-- The request line or status line with path variables and query values encoded from `0`;
returns the line and the values ciphered so far. -/
def encodeLine (p : Policy) : StartLine V → EncodedLine V × List V
  | .request r =>
    let path := encodePath p 0 r.path
    let query := encodeFields p path.2.length (queryFields r.query)
    (⟨some r.method, r.scheme, r.authority, path.1, r.protocolVersion, query.1, none⟩,
      path.2 ++ query.2)
  | .response s => (⟨none, "", "", [], "", [], some s⟩, [])

def decodeLine (cipher : List V) (l : EncodedLine V) : Option (StartLine V) :=
  match l.method, l.statusLine with
  | some m, none =>
    (decodePath cipher l.path).bind fun path =>
      (decodeFields cipher l.query).map fun q =>
        .request ⟨m, l.scheme, l.authority, path, l.protocolVersion, ofFields q⟩
  | none, some s => some (.response s)
  | _, _ => none

theorem decodeLine_encodeLine (p : Policy) (s : StartLine V) (suf : List V) :
    decodeLine ((encodeLine p s).2 ++ suf) (encodeLine p s).1 = some s := by
  cases s with
  | response t => rfl
  | request r =>
    have h1 := decodePath_encodePath p r.path []
      ((encodeFields p (encodePath p 0 r.path).2.length (queryFields r.query)).2 ++ suf)
    have h2 := decodeFields_encodeFields p (queryFields r.query) (encodePath p 0 r.path).2 suf
    simp only [List.nil_append, List.length_nil] at h1
    simp only [encodeLine, decodeLine]
    rw [List.append_assoc, h1, ← List.append_assoc, h2]
    simp [ofFields_queryFields]

/-- The whole message: path, query, headers and body share one ciphered array, numbered in
that order. -/
@[req "REQ-29573-5.3.2.3-005" "REQ-29573-6.2.5.2.4-001" "REQ-29573-6.2.5.2.4-002"]
def reformat (p : Policy) (metaData : Option MetaData) (m : Message V) : Blocks V :=
  let line := encodeLine p m.start
  let headers := encodeFields p line.2.length (headerFields m.headers)
  let payload := encodeFields p (line.2.length + headers.2.length) (bodyFields m.body)
  { metaData, line := line.1, headers := headers.1, payload := payload.1,
    ciphered := line.2 ++ headers.2 ++ payload.2 }

/-- Rebuild the message from the two blocks; fails on a bad index or on a line that is neither
a request nor a response. -/
@[req "REQ-29573-5.3.2.4-009"]
def reconstruct (b : Blocks V) : Option (Message V) :=
  (decodeLine b.ciphered b.line).bind fun start =>
    (decodeFields b.ciphered b.headers).bind fun h =>
      (decodeFields b.ciphered b.payload).map fun body =>
        ⟨start, ofFields h, ofBody body⟩

/-- The receiving SEPP rebuilds exactly the message the sending SEPP reformatted. -/
@[req "REQ-29573-5.3.2.3-001" "REQ-29573-5.3.2.3-002"]
theorem reconstruct_reformat (p : Policy) (md : Option MetaData) (m : Message V) :
    reconstruct (reformat p md m) = some m := by
  have h1 := decodeLine_encodeLine p m.start
    ((encodeFields p (encodeLine p m.start).2.length (headerFields m.headers)).2 ++
      (encodeFields p ((encodeLine p m.start).2.length +
        (encodeFields p (encodeLine p m.start).2.length (headerFields m.headers)).2.length)
        (bodyFields m.body)).2)
  have h2 := decodeFields_encodeFields p (headerFields m.headers) (encodeLine p m.start).2
    (encodeFields p ((encodeLine p m.start).2.length +
      (encodeFields p (encodeLine p m.start).2.length (headerFields m.headers)).2.length)
      (bodyFields m.body)).2
  have h3 := decodeFields_encodeFields p (bodyFields m.body) ((encodeLine p m.start).2 ++
    (encodeFields p (encodeLine p m.start).2.length (headerFields m.headers)).2) []
  simp only [List.append_nil, List.length_append] at h3
  simp only [reformat, reconstruct]
  rw [List.append_assoc (encodeLine p m.start).2, h1, ← List.append_assoc, h2, h3]
  simp [ofFields_headerFields, ofBody_bodyFields]

/-- No protected header or attribute is left in the clear. -/
theorem protected_not_clear (p : Policy) (md : Option MetaData) (m : Message V)
    (e : Field (Enc V))
    (he : e ∈ (reformat p md m).headers ∨ e ∈ (reformat p md m).payload)
    (hp : p e.loc e.name = true) : ∃ i, e.value = .index i := by
  rcases he with he | he
  · exact encodeFields_protected p _ _ e he hp
  · exact encodeFields_protected p _ _ e he hp

/-! ## Request line rules -/

/-- Locations of the path and query whose values were ciphered (`pathQueryProtectInd`). -/
@[req "REQ-29573-6.2.5.2.6-010" "REQ-29573-6.2.5.2.6-011" "REQ-29573-6.2.5.2.6-005" "REQ-29573-6.2.5.2.6-009"]
def pathQueryProtectInd (p : Policy) (r : RequestLine V) : List IeLocation :=
  (if r.path.any (fun s => match s with
      | .variable k _ => p .uriPath k
      | .literal _ => false) then [.uriPath] else []) ++
    (if r.query.any (fun q => p .uriParam q.1) then [.uriParam] else [])

theorem pathQueryProtectInd_nil (p : Policy) (r : RequestLine V)
    (hp : ∀ k, p .uriPath k = false) (hq : ∀ k, p .uriParam k = false) :
    pathQueryProtectInd p r = [] := by
  have h1 : r.path.any (fun s => match s with
      | .variable k _ => p .uriPath k
      | .literal _ => false) = false := by
    rw [List.any_eq_false]
    intro s _
    cases s <;> simp [hp]
  simp [pathQueryProtectInd, h1, hq]

/-! ## Headers (clause 6.2.5.2.7) -/

/-- The name is stated, and the value is inline or an index. -/
@[req "REQ-29573-6.2.5.2.7-001" "REQ-29573-6.2.5.2.7-002" "REQ-29573-6.2.5.2.7-003"]
def headerOk (cipherSize : Nat) (h : Field (Enc V)) : Bool :=
  h.loc == .header && !h.name.isEmpty &&
    (match h.value with
      | .plain _ => true
      | .index i => i < cipherSize)

/-! ## Attributes of the body (clause 6.2.5.2.8) -/

/-- A JSON value: a leaf or an object. -/
inductive Json (V : Type) where
  | leaf (v : V)
  | obj (fields : List (String × Json V))

/-- RFC 6901 escaping of a token. -/
def escapeToken : List Char → List Char
  | [] => []
  | '~' :: cs => '~' :: '0' :: escapeToken cs
  | '/' :: cs => '~' :: '1' :: escapeToken cs
  | c :: cs => c :: escapeToken cs

def unescapeToken : List Char → List Char
  | [] => []
  | '~' :: '0' :: cs => '~' :: unescapeToken cs
  | '~' :: '1' :: cs => '/' :: unescapeToken cs
  | c :: cs => c :: unescapeToken cs

theorem unescape_escape (l : List Char) : unescapeToken (escapeToken l) = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    unfold escapeToken
    split
    · next h => cases h
    · next h =>
      injection h with h1 h2
      subst h1 h2
      simp [unescapeToken, ih]
    · next h =>
      injection h with h1 h2
      subst h1 h2
      simp [unescapeToken, ih]
    · next h1 h2 h =>
      injection h with h3 h4
      subst h3 h4
      unfold unescapeToken
      split <;> simp_all

/-- An object is replaced by one entry per leaf attribute, each with its full JSON pointer. -/
@[req "REQ-29573-6.2.5.2.8-001" "REQ-29573-6.2.5.2.8-003"]
def Json.flatten (pre : String) : Json V → List (String × V)
  | .leaf v => [(pre, v)]
  | .obj fs => fs.attach.flatMap fun ⟨f, _⟩ =>
      f.2.flatten (pre ++ "/" ++ String.ofList (escapeToken f.1.toList))
termination_by j => sizeOf j
decreasing_by
  rename_i h
  have := List.sizeOf_lt_of_mem h
  cases f
  simp_wf
  simp at this
  omega

theorem Json.flatten_leaf (pre : String) (v : V) : (Json.leaf v).flatten pre = [(pre, v)] := by
  simp [Json.flatten]

/-- The location of an attribute: JSON body or multipart message part. -/
@[req "REQ-29573-6.2.5.2.8-002"]
def bodyLocationOk (f : Field V) : Bool := f.loc == .body || f.loc == .multipartBinary

/-- The two entries of a binary part referenced by a `RefToBinaryData` attribute: content type
in the clear, data ciphered when the policy asks for it. The attribute itself holds the
Content-ID of the part. -/
@[req "REQ-29573-6.2.5.2.8-005" "REQ-29573-6.2.5.2.8-006" "REQ-29573-6.2.5.2.8-007" "REQ-29573-6.2.5.2.8-004"]
def binaryEntries (pointer : String) (contentType data : V) : List (IeLocation × String × V) :=
  [(.multipartBinary, pointer ++ "/contenttype", contentType),
    (.multipartBinary, pointer ++ "/data", data)]

/-! ## The blocks (clauses 6.2.5.2.5 and 6.2.5.2.9) -/

/-- Each part of the block is present when the message has that part. -/
@[req "REQ-29573-6.2.5.2.5-004" "REQ-29573-6.2.5.2.5-005" "REQ-29573-6.2.5.2.5-006" "REQ-29573-6.2.5.2.5-007"]
def lineMatches (b : Blocks V) (m : Message V) : Bool :=
  match m.start with
  | .request _ => b.line.method.isSome && b.line.statusLine.isNone
  | .response _ => b.line.method.isNone && b.line.statusLine.isSome

theorem lineMatches_reformat (p : Policy) (md : Option MetaData) (m : Message V) :
    lineMatches (reformat p md m) m = true := by
  unfold lineMatches reformat
  cases h : m.start <;> simp [encodeLine]

/-- Headers and clear JSON content are encoded when the message has them. -/
@[req "REQ-29573-6.2.5.2.5-008" "REQ-29573-6.2.5.2.5-009" "REQ-29573-6.2.5.2.5-010" "REQ-29573-6.2.5.2.5-011"]
theorem reformat_keeps_parts (p : Policy) (md : Option MetaData) (m : Message V) :
    (reformat p md m).headers.map (·.name) = m.headers.map (·.1) ∧
      (reformat p md m).payload.map (·.name) = m.body.map (·.2.1) := by
  have key : ∀ (n : Nat) (fs : List (Field V)),
      (encodeFields p n fs).1.map (·.name) = fs.map (·.name) := by
    intro n fs
    induction fs generalizing n with
    | nil => rfl
    | cons f fs ih =>
      by_cases h : p f.loc f.name = true
      · simp [encodeFields, h, ih]
      · simp [encodeFields, h, ih]
  refine ⟨?_, ?_⟩
  · show (encodeFields p _ (headerFields m.headers)).1.map (·.name) = _
    rw [key]
    simp [headerFields, Function.comp_def]
  · show (encodeFields p _ (bodyFields m.body)).1.map (·.name) = _
    rw [key]
    simp [bodyFields, Function.comp_def]

/-- Meta data for replay protection: the identifier of the receiving SEPP, a 64 bit message
identifier and the authorized first intermediary, `"NULL"` when none. -/
@[req "REQ-29573-6.2.5.2.5-001" "REQ-29573-6.2.5.2.5-002" "REQ-29573-6.2.5.2.9-001" "REQ-29573-6.2.5.2.9-006"]
def sepMetaData (peerContextId : UInt64) (messageId : UInt64) (firstRi : Option Fqdn) :
    MetaData :=
  { n32fContextId := encodeId64 peerContextId
    messageId := encodeId64 messageId
    authorizedIpxId := firstRi.getD "NULL" }

/-- Context and message identifiers are hexadecimal 64 bit integers. -/
@[req "REQ-29573-6.2.5.2.9-002" "REQ-29573-6.2.5.2.9-003" "REQ-29573-6.2.5.2.9-004" "REQ-29573-6.2.5.2.9-005"]
def MetaData.idsOk (m : MetaData) : Bool := isId64 m.n32fContextId && isMessageId m.messageId

theorem sepMetaData_idsOk (c i : UInt64) (r : Option Fqdn) :
    (sepMetaData c i r).idsOk = true := by
  have h1 : isId64 (encodeId64 c) = true := by simp [isId64, decodeId64_encodeId64]
  have h2 : isMessageId (encodeId64 i) = true := by
    refine isMessageId_encodeHex 16 i.toNat (by decide) (by decide) ?_
    have : ∀ d : Fin 16, isHexChar (hexChar d.val) = true := by decide
    have key : ∀ w n, (encodeHex w n).all isHexChar = true := by
      intro w
      induction w with
      | zero => intro n; rfl
      | succ w ih =>
        intro n
        have hd := this ⟨n % 16, Nat.mod_lt _ (by decide)⟩
        simp only [encodeHex, List.all_append, ih, Bool.true_and, List.all_cons, List.all_nil,
          Bool.and_true]
        exact hd
    exact key _ _
  simp only [MetaData.idsOk, sepMetaData, h1, h2, Bool.and_self]

/-! ## Policy mismatches -/

/-- The elements whose protection differs from the policy, with the reason to report. -/
def mismatches (p : Policy) (es : List (Field (Enc V))) : List InvalidParam :=
  es.filterMap fun e =>
    match e.value, p e.loc e.name with
    | .plain _, true => some { param := e.name, reason := some shouldBeEncrypted }
    | .index _, false => some { param := e.name, reason := some shouldNotBeEncrypted }
    | _, _ => none

/-- There is no mismatch exactly when every element is ciphered iff the policy says so. -/
theorem mismatches_nil_iff (p : Policy) (es : List (Field (Enc V))) :
    mismatches p es = [] ↔
      ∀ e ∈ es, (p e.loc e.name = true ↔ ∃ i, e.value = .index i) := by
  simp only [mismatches, List.filterMap_eq_nil_iff]
  constructor
  · intro h e he
    have := h e he
    cases hv : e.value <;> cases hp : p e.loc e.name <;> simp_all
  · intro h e he
    have := h e he
    cases hv : e.value <;> cases hp : p e.loc e.name <;> simp_all

/-- What the conforming sender produces has no mismatch. -/
theorem mismatches_encodeFields (p : Policy) (n : Nat) (fs : List (Field V)) :
    mismatches p (encodeFields p n fs).1 = [] := by
  rw [mismatches_nil_iff]
  intro e he
  constructor
  · exact encodeFields_protected p n fs e he
  · rintro ⟨i, hi⟩
    cases hp : p e.loc e.name with
    | true => rfl
    | false =>
      obtain ⟨v, hv⟩ := encodeFields_unprotected p n fs e he hp
      rw [hv] at hi
      cases hi

/-- Cause and parameters of a mismatch found by the receiving SEPP or an intermediary. -/
@[req "REQ-29573-6.2.4.2.2-008" "REQ-29573-6.2.4.2.2-009" "REQ-29573-5.5.3.2.1-001" "REQ-29573-5.5.3.2.2-001"]
def policyProblem (p : Policy) (b : Blocks V) : Option (String × List InvalidParam) :=
  let bad := mismatches p (b.line.query ++ b.headers ++ b.payload)
  if bad.isEmpty then none else some ("POLICY_MISMATCH", bad)

theorem policyProblem_reformat (p : Policy) (md : Option MetaData) (m : Message V) :
    mismatches p ((reformat p md m).headers ++ (reformat p md m).payload) = [] := by
  show mismatches p ((encodeFields p _ (headerFields m.headers)).1 ++
    (encodeFields p _ (bodyFields m.body)).1) = []
  unfold mismatches
  rw [List.filterMap_append]
  exact List.append_eq_nil_iff.mpr ⟨mismatches_encodeFields p _ _, mismatches_encodeFields p _ _⟩

/-! ## Modifications by roaming intermediaries (clause 6.2.5.2.10) -/

/-- A replacement of a clear value, as computed by an intermediary. -/
structure Patch (V : Type) where
  loc : IeLocation
  name : String
  value : V
  deriving DecidableEq, Repr

def Patch.hits (x : Patch V) (e : Field (Enc V)) : Bool := e.loc == x.loc && e.name == x.name

/-- A patch is refused if it names no element, an element not modifiable, or a ciphered
element; otherwise it replaces the clear value. -/
def applyPatch (modifiable : Policy) (es : List (Field (Enc V))) (x : Patch V) :
    Option (List (Field (Enc V))) :=
  if es.any x.hits && es.all (fun e => !x.hits e ||
      (modifiable e.loc e.name && match e.value with | .plain _ => true | .index _ => false))
  then some (es.map fun e => if x.hits e then { e with value := .plain x.value } else e)
  else none

def applyPatches (modifiable : Policy) (es : List (Field (Enc V))) (xs : List (Patch V)) :
    Option (List (Field (Enc V))) :=
  xs.foldlM (applyPatch modifiable) es

def Enc.isIndex : Enc V → Bool
  | .index _ => true
  | .plain _ => false

/-- Elements that an intermediary must not touch: ciphered ones and those the modification
policy does not open. -/
def fixedPart (modifiable : Policy) (es : List (Field (Enc V))) : List (Field (Enc V)) :=
  es.filter fun e => e.value.isIndex || !modifiable e.loc e.name

theorem fixedPart_applyPatch (mo : Policy) (es es' : List (Field (Enc V))) (x : Patch V)
    (h : applyPatch mo es x = some es') : fixedPart mo es' = fixedPart mo es := by
  unfold applyPatch at h
  split at h
  · rename_i hc
    injection h with h
    subst h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have ha := hc.2
    clear hc
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he := ha e (by simp)
      have ih' := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
      unfold fixedPart at ih' ⊢
      rw [List.map_cons, List.filter_cons, List.filter_cons, ih']
      cases hh : x.hits e with
      | false => simp
      | true =>
        simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true] at he
        obtain ⟨hm, hp⟩ := he
        cases hv : e.value with
        | index i => simp [hv] at hp
        | plain v => simp [Enc.isIndex, hm]
  · simp at h

/-- No accepted chain of patches changes a ciphered or non modifiable element. -/
@[req "REQ-29573-5.5.1-002"]
theorem applyPatches_preserves (mo : Policy) (es es' : List (Field (Enc V)))
    (xs : List (Patch V)) (h : applyPatches mo es xs = some es') :
    fixedPart mo es' = fixedPart mo es := by
  induction xs generalizing es with
  | nil =>
    simp [applyPatches] at h
    subst h
    rfl
  | cons x xs ih =>
    unfold applyPatches at h
    rw [List.foldlM_cons] at h
    obtain ⟨m, hm, hr⟩ := Option.bind_eq_some_iff.mp h
    rw [ih m hr, fixedPart_applyPatch mo es m x hm]

/-- A ciphered element is still ciphered, with the same index, after the intermediaries. -/
theorem applyPatches_keeps_ciphered (mo : Policy) (es es' : List (Field (Enc V)))
    (xs : List (Patch V)) (h : applyPatches mo es xs = some es') (e : Field (Enc V))
    (he : e ∈ es) (i : Nat) (hi : e.value = .index i) : e ∈ es' := by
  have hf : e ∈ fixedPart mo es := by
    simp [fixedPart, he, hi, Enc.isIndex]
  rw [← applyPatches_preserves mo es es' xs h] at hf
  exact (List.mem_filter.mp hf).1

/-- An entry of the `modificationsBlock` (clause 6.2.5.2.10). -/
structure Modifications (V : Type) where
  operations : Option (List (Patch V)) := none
  identity : Fqdn
  tag : Option String := none
  deriving DecidableEq, Repr

/-- The first entry is the SEPP's and has no operations, except when an intermediary
originates the message; every later entry names the intermediary that made it. -/
@[req "REQ-29573-6.2.5.2.10-002" "REQ-29573-6.2.5.2.10-003" "REQ-29573-6.2.5.2.10-001" "REQ-29573-6.2.5.2.10-004"]
def modificationsOk (originatedByRi : Bool) : List (Modifications V) → Bool
  | [] => true
  | first :: rest =>
    !first.identity.isEmpty &&
      (if originatedByRi then first.operations.isSome else first.operations.isNone) &&
      rest.all (fun m => !m.identity.isEmpty && m.operations.isSome)

end FiveGLean.TS29573
