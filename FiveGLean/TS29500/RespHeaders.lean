/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.500: Optional custom headers, HTTP/2 management, retries, query handling, and URL encoding

Computable model of clauses 5.2.3.3, 5.2.4, 5.2.5, 5.2.6, 5.2.8, 5.2.9, and 5.2.10:

* Optional custom HTTP headers catalog (Table 5.2.3.3-1, 13 headers) and usage rules;
* Typed values, ABNF-aligned printers/parsers, and round-trip proofs for:
  - `3gpp-Sbi-Sender-Timestamp` (5.2.3.3.2),
  - `3gpp-Sbi-Max-Rsp-Time` (5.2.3.3.3),
  - `3gpp-Sbi-Correlation-Info` (5.2.3.3.4),
  - `3gpp-Sbi-Alternate-Chf-Id` (5.2.3.3.5),
  - `3gpp-Sbi-Notif-Accepted-Encoding` (5.2.3.3.6),
  - `3gpp-Sbi-Consumer-Info` (5.2.3.3.7),
  - `3gpp-Sbi-Response-Info` (5.2.3.3.8),
  - `3gpp-Sbi-Selection-Info` (5.2.3.3.10),
  - `3gpp-Sbi-Interplmn-Purpose` (5.2.3.3.11),
  - `3gpp-Sbi-Request-Info` (5.2.3.3.12),
  - `3gpp-Sbi-Retry-Info` (5.2.3.3.13),
  - `3gpp-Sbi-Other-Access-Scopes` (5.2.3.3.14),
  - `3gpp-Sbi-Binding-Indication-Notify-Restricted` (5.2.3.3.15);
* HTTP/2 error handling capabilities (5.2.4) and server push settings (5.2.5);
* HTTP/2 connection management, GOAWAY draining, stream exhaustion, and PING policy (5.2.6);
* HTTP/2 request retry decisions and idempotency-key handling (5.2.8);
* Handling of unsupported query parameters for safe and non-safe methods (5.2.9);
* Percent-encoding/decoding for URI components and `application/x-www-form-urlencoded`
  request bodies with unconditional byte-level round-trip proofs (5.2.10).
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-! ## Common character, digit, and whitespace helpers -/

/-- Whether a character is RFC 9110 optional whitespace (`SP` or `HTAB`). -/
def isOws (c : Char) : Bool :=
  c == ' ' || c == '\t'

/-- Trim RFC 9110 optional whitespace (`SP` and `HTAB`) from both ends of a string. -/
def trimOWS (s : String) : String :=
  String.ofList (((s.toList.dropWhile isOws).reverse.dropWhile isOws).reverse)

/-- Lowercase an ASCII uppercase letter, leaving all other characters unchanged. -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Lowercase ASCII characters in a string (reducible in kernel proofs). -/
def asciiToLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- Convert a nibble `0..15` to an uppercase ASCII hexadecimal character. -/
def hexCharOfNat (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

/-- Parse an ASCII hexadecimal digit (case-insensitive) into `0..15`. -/
def hexValOfChar (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Exact round-trip for `hexCharOfNat` and `hexValOfChar` on values `< 16`. -/
theorem hexValOfChar_hexCharOfNat (n : Nat) (h : n < 16) :
    hexValOfChar (hexCharOfNat n) = some n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
         n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Whether a character is an ASCII digit (`0-9`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Whether a character is an ASCII letter (`A-Z`, `a-z`). -/
def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- Whether a character is an ASCII hexadecimal digit (`0-9`, `A-F`, `a-f`). -/
def isAsciiHexDig (c : Char) : Bool :=
  (hexValOfChar c).isSome

/-- Whether a character is an RFC 9110 clause 5.6.2 `tchar`. -/
def isTchar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c ||
  "!#$%&'*+-.^_`|~".contains c

/-- Whether a character is allowed in `extension-token` (clause 5.2.3.3.4):
`tchar` excluding `'-'`. -/
def isExtTokenChar (c : Char) : Bool :=
  isTchar c && c != '-'

/-- Whether a character is allowed in a `servicename` token (clause 5.2.3.3.7). -/
def isServiceNameChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '-' || c == '_'

/-- Whether a character is an RFC 6749 Appendix A `NQCHAR`. -/
def isNqChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x21 || (0x23 ≤ n && n ≤ 0x5B) || (0x5D ≤ n && n ≤ 0x7E)

/-- Format a natural number as a zero-padded decimal string of at least `width` digits. -/
def formatNatPad (width n : Nat) : String :=
  let s := toString n
  if s.length ≥ width then s
  else String.ofList (List.replicate (width - s.length) '0') ++ s

/-- Parse a non-empty ASCII decimal string into a `Nat`. -/
def parseNatExact (s : String) : Option Nat :=
  if s.isEmpty || !s.all isAsciiDigit then none
  else s.toNat?

/-- Whether a string is a valid non-empty RFC 9110 `token`. -/
def isValidToken (s : String) : Bool :=
  !s.isEmpty && s.all isTchar

/-- Whether a string is a valid UUID (8-4-4-4-12 hex digits, used for NF Instance IDs
and RFC 9562 idempotency keys). -/
def isValidUuid (s : String) : Bool :=
  match s.splitOn "-" with
  | [g1, g2, g3, g4, g5] =>
    g1.length == 8 && g1.all isAsciiHexDig &&
    g2.length == 4 && g2.all isAsciiHexDig &&
    g3.length == 4 && g3.all isAsciiHexDig &&
    g4.length == 4 && g4.all isAsciiHexDig &&
    g5.length == 12 && g5.all isAsciiHexDig
  | _ => false

/-- Parse a `"true"` / `"false"` boolean token. -/
def parseBoolToken (s : String) : Option Bool :=
  match trimOWS s with
  | "true" => some true
  | "false" => some false
  | _ => none

/-- Print a boolean token as `"true"` or `"false"`. -/
def printBoolToken : Bool → String
  | true => "true"
  | false => "false"

/-- Round-trip proof for `parseBoolToken` and `printBoolToken`. -/
theorem parseBoolToken_printBoolToken (b : Bool) :
    parseBoolToken (printBoolToken b) = some b := by
  cases b <;> decide

/-- Strip matching surrounding double quotes if present. -/
def unquote (s : String) : String :=
  let t := trimOWS s
  if t.length ≥ 2 && t.front == '"' && t.back == '"' then
    String.ofList (t.toList.drop 1 |>.dropLast)
  else t

/-- Split a string on `sep` and trim optional whitespace from each non-empty part. -/
def splitTrimNonEmpty (sep : String) (s : String) : List String :=
  (s.splitOn sep).filterMap fun part =>
    let t := trimOWS part
    if t.isEmpty then none else some t

/-- Split a header parameter on the first `'='`, trimming both sides. -/
def splitKeyValue (s : String) : Option (String × String) :=
  match s.splitOn "=" with
  | [] => none
  | [_] => none
  | k :: rest => some (trimOWS k, trimOWS (String.intercalate "=" rest))

/-- Split a string on the first `':'`, trimming both sides. -/
def splitFirstColon (s : String) : Option (String × String) :=
  match s.splitOn ":" with
  | [] => none
  | [_] => none
  | p :: rest => some (trimOWS p, trimOWS (String.intercalate ":" rest))

/-- Check that a string matches RFC 3986 `path-absolute` syntax (simplified: starts with
`'/'`, does not start with `"//"`, and contains no whitespace or double quotes). -/
def isValidPathAbsolute (s : String) : Bool :=
  match s.toList with
  | '/' :: '/' :: _ => false
  | '/' :: rest => rest.all (fun c => c != ' ' && c != '\t' && c != '"' && c != '\r' && c != '\n')
  | _ => false

/-! ## Clause 5.2.3.3.1: Optional HTTP custom headers (Table 5.2.3.3-1) -/

/-- Optional HTTP custom headers specified in Table 5.2.3.3-1. -/
@[req "REQ-29500-5.2.3.3.1-001"]
inductive CustomHeaderName where
  | senderTimestamp
  | maxRspTime
  | correlationInfo
  | alternateChfId
  | requestInfo
  | notifAcceptedEncoding
  | consumerInfo
  | responseInfo
  | selectionInfo
  | interplmnPurpose
  | retryInfo
  | otherAccessScopes
  | bindingIndicationNotifyRestricted
  deriving DecidableEq, Repr

/-- Canonical wire header name for an optional custom header. -/
def CustomHeaderName.wireName : CustomHeaderName → String
  | .senderTimestamp => "3gpp-Sbi-Sender-Timestamp"
  | .maxRspTime => "3gpp-Sbi-Max-Rsp-Time"
  | .correlationInfo => "3gpp-Sbi-Correlation-Info"
  | .alternateChfId => "3gpp-Sbi-Alternate-Chf-Id"
  | .requestInfo => "3gpp-Sbi-Request-Info"
  | .notifAcceptedEncoding => "3gpp-Sbi-Notif-Accepted-Encoding"
  | .consumerInfo => "3gpp-Sbi-Consumer-Info"
  | .responseInfo => "3gpp-Sbi-Response-Info"
  | .selectionInfo => "3gpp-Sbi-Selection-Info"
  | .interplmnPurpose => "3gpp-Sbi-Interplmn-Purpose"
  | .retryInfo => "3gpp-Sbi-Retry-Info"
  | .otherAccessScopes => "3gpp-Sbi-Other-Access-Scopes"
  | .bindingIndicationNotifyRestricted => "3gpp-Sbi-Binding-Indication-Notify-Restricted"

/-- Lowercase field name (HTTP/2 convention) for an optional custom header. -/
def CustomHeaderName.toLower (h : CustomHeaderName) : String :=
  asciiToLower h.wireName

/-- All 13 optional HTTP custom headers listed in Table 5.2.3.3-1. -/
@[req "REQ-29500-5.2.3.3.1-001"]
def optionalCustomHeaders : List CustomHeaderName :=
  [ .senderTimestamp
  , .maxRspTime
  , .correlationInfo
  , .alternateChfId
  , .requestInfo
  , .notifAcceptedEncoding
  , .consumerInfo
  , .responseInfo
  , .selectionInfo
  , .interplmnPurpose
  , .retryInfo
  , .otherAccessScopes
  , .bindingIndicationNotifyRestricted
  ]

/-- Message direction in which an optional custom header may be carried (Table 5.2.3.3-1). -/
inductive HeaderDirection where
  | request
  | response
  | requestOrResponse
  deriving DecidableEq, Repr

/-- Direction applicability for each custom header in Table 5.2.3.3-1. -/
@[req "REQ-29500-5.2.3.3.1-002" "REQ-29500-5.2.3.3.1-004"
  "REQ-29500-5.2.3.3.1-014" "REQ-29500-5.2.3.3.1-016"]
def CustomHeaderName.direction : CustomHeaderName → HeaderDirection
  | .senderTimestamp => .requestOrResponse
  | .maxRspTime => .request
  | .correlationInfo => .requestOrResponse
  | .alternateChfId => .response
  | .requestInfo => .request
  | .notifAcceptedEncoding => .request
  | .consumerInfo => .request
  | .responseInfo => .response
  | .selectionInfo => .request
  | .interplmnPurpose => .request
  | .retryInfo => .request
  | .otherAccessScopes => .request
  | .bindingIndicationNotifyRestricted => .request

/-- No optional custom header appears twice in Table 5.2.3.3-1. -/
theorem optionalCustomHeaders_nodup : optionalCustomHeaders.Nodup := by decide

/-- All lowercase field names of Table 5.2.3.3-1 are distinct. -/
theorem optionalCustomHeaders_names_nodup :
    (optionalCustomHeaders.map CustomHeaderName.toLower).Nodup := by decide

/-- Table 5.2.3.3-1 defines exactly 13 optional HTTP custom headers. -/
theorem optionalCustomHeaders_length : optionalCustomHeaders.length = 13 := by decide

/-- `Sender-Timestamp`, `Max-Rsp-Time`, `Alternate-Chf-Id`, and `Request-Info` are in Table 5.2.3.3-1. -/
@[req "REQ-29500-5.2.3.3.1-002" "REQ-29500-5.2.3.3.1-004"
  "REQ-29500-5.2.3.3.1-006" "REQ-29500-5.2.3.3.1-007"]
theorem optionalCustomHeaders_group1 :
    ([CustomHeaderName.senderTimestamp, .maxRspTime, .alternateChfId, .requestInfo].all
      (fun h => optionalCustomHeaders.contains h)) = true := by decide

/-- Idempotency-key, callback-prefix, accepted-encoding, and consumer-info uses of Table 5.2.3.3-1 headers. -/
@[req "REQ-29500-5.2.3.3.1-008" "REQ-29500-5.2.3.3.1-009"
  "REQ-29500-5.2.3.3.1-010" "REQ-29500-5.2.3.3.1-011"]
theorem optionalCustomHeaders_group2 :
    ([CustomHeaderName.requestInfo, .consumerInfo, .notifAcceptedEncoding].all
      (fun h => optionalCustomHeaders.contains h && h.direction == .request)) = true := by decide

/-- `Consumer-Info`, `Response-Info`, and `Selection-Info` are in Table 5.2.3.3-1 with their directions. -/
@[req "REQ-29500-5.2.3.3.1-012" "REQ-29500-5.2.3.3.1-013"
  "REQ-29500-5.2.3.3.1-014" "REQ-29500-5.2.3.3.1-016"]
theorem optionalCustomHeaders_group3 :
    CustomHeaderName.consumerInfo.direction = .request ∧
    CustomHeaderName.responseInfo.direction = .response ∧
    CustomHeaderName.selectionInfo.direction = .request := ⟨rfl, rfl, rfl⟩

/-- `Retry-Info`, `Other-Access-Scopes`, and `Binding-Indication-Notify-Restricted` are request headers. -/
@[req "REQ-29500-5.2.3.3.1-019" "REQ-29500-5.2.3.3.1-020" "REQ-29500-5.2.3.3.1-021"]
theorem optionalCustomHeaders_group4 :
    CustomHeaderName.retryInfo.direction = .request ∧
    CustomHeaderName.otherAccessScopes.direction = .request ∧
    CustomHeaderName.bindingIndicationNotifyRestricted.direction = .request := ⟨rfl, rfl, rfl⟩

/-! ## Clause 5.2.3.3.2: `3gpp-Sbi-Sender-Timestamp` -/

/-- Day-of-week abbreviation per RFC 9110 clause 5.6.7. -/
inductive DayName where
  | mon | tue | wed | thu | fri | sat | sun
  deriving DecidableEq, Repr

/-- Wire string for a `DayName`. -/
def DayName.toString : DayName → String
  | .mon => "Mon" | .tue => "Tue" | .wed => "Wed" | .thu => "Thu"
  | .fri => "Fri" | .sat => "Sat" | .sun => "Sun"

/-- Parse a `DayName` token. -/
def DayName.parse : String → Option DayName
  | "Mon" => some .mon | "Tue" => some .tue | "Wed" => some .wed | "Thu" => some .thu
  | "Fri" => some .fri | "Sat" => some .sat | "Sun" => some .sun | _ => none

/-- Round-trip proof for `DayName`. -/
theorem DayName.parse_toString (d : DayName) : DayName.parse d.toString = some d := by
  cases d <;> decide

/-- Month abbreviation per RFC 9110 clause 5.6.7. -/
inductive MonthName where
  | jan | feb | mar | apr | may | jun | jul | aug | sep | oct | nov | dec
  deriving DecidableEq, Repr

/-- Wire string for a `MonthName`. -/
def MonthName.toString : MonthName → String
  | .jan => "Jan" | .feb => "Feb" | .mar => "Mar" | .apr => "Apr"
  | .may => "May" | .jun => "Jun" | .jul => "Jul" | .aug => "Aug"
  | .sep => "Sep" | .oct => "Oct" | .nov => "Nov" | .dec => "Dec"

/-- Parse a `MonthName` token. -/
def MonthName.parse : String → Option MonthName
  | "Jan" => some .jan | "Feb" => some .feb | "Mar" => some .mar | "Apr" => some .apr
  | "May" => some .may | "Jun" => some .jun | "Jul" => some .jul | "Aug" => some .aug
  | "Sep" => some .sep | "Oct" => some .oct | "Nov" => some .nov | "Dec" => some .dec
  | _ => none

/-- Round-trip proof for `MonthName`. -/
theorem MonthName.parse_toString (m : MonthName) : MonthName.parse m.toString = some m := by
  cases m <;> decide

/-- Typed value for `3gpp-Sbi-Sender-Timestamp` (IMF-fixdate with millisecond precision). -/
@[req "REQ-29500-5.2.3.3.2-001"]
structure SenderTimestamp where
  /-- Three-letter day name (`Mon`..`Sun`). -/
  dayName : DayName
  /-- Two-digit day of month (`01`..`31`). -/
  day : Nat
  /-- Three-letter month name (`Jan`..`Dec`). -/
  month : MonthName
  /-- Four-digit year (`0000`..`9999`). -/
  year : Nat
  /-- Hour (`00`..`23`). -/
  hour : Nat
  /-- Minute (`00`..`59`). -/
  minute : Nat
  /-- Second (`00`..`60`, allowing leap second per RFC 9110 §5.6.7). -/
  second : Nat
  /-- Millisecond (`000`..`999`). -/
  millis : Nat
  deriving DecidableEq, Repr

/-- Range validation for `SenderTimestamp` fields (RFC 9110 clause 5.6.7 and clause 5.2.3.3.2). -/
@[req "REQ-29500-5.2.3.3.2-001"]
def SenderTimestamp.isValid (ts : SenderTimestamp) : Bool :=
  1 ≤ ts.day && ts.day ≤ 31 &&
  ts.year ≤ 9999 &&
  ts.hour ≤ 23 &&
  ts.minute ≤ 59 &&
  ts.second ≤ 60 &&
  ts.millis ≤ 999

/-- Print a `SenderTimestamp` in ABNF format: `Sun, 04 Aug 2019 08:49:37.845 GMT`. -/
@[req "REQ-29500-5.2.3.3.2-001" "REQ-29500-5.2.3.3.2-002"]
def SenderTimestamp.print (ts : SenderTimestamp) : String :=
  s!"{ts.dayName.toString}, {formatNatPad 2 ts.day} {ts.month.toString} {formatNatPad 4 ts.year} " ++
  s!"{formatNatPad 2 ts.hour}:{formatNatPad 2 ts.minute}:{formatNatPad 2 ts.second}.{formatNatPad 3 ts.millis} GMT"

/-- Parse a `3gpp-Sbi-Sender-Timestamp` header value. -/
@[req "REQ-29500-5.2.3.3.2-001"]
def SenderTimestamp.parse (s : String) : Option SenderTimestamp :=
  let t := trimOWS s
  match t.splitOn " " with
  | [dayComma, dayStr, monStr, yearStr, timeMsStr, "GMT"] =>
    if !dayComma.endsWith "," then none
    else
      let dayNameStr := String.ofList dayComma.toList.dropLast
      match DayName.parse dayNameStr, MonthName.parse monStr, timeMsStr.splitOn "." with
      | some dn, some mn, [hmsStr, msStr] =>
        if dayStr.length != 2 || yearStr.length != 4 || msStr.length != 3 then none
        else
          match hmsStr.splitOn ":" with
          | [hhStr, mmStr, ssStr] =>
            if hhStr.length != 2 || mmStr.length != 2 || ssStr.length != 2 then none
            else
              match parseNatExact dayStr, parseNatExact yearStr,
                    parseNatExact hhStr, parseNatExact mmStr,
                    parseNatExact ssStr, parseNatExact msStr with
              | some d, some y, some h, some m, some sec, some ms =>
                let ts : SenderTimestamp :=
                  { dayName := dn, day := d, month := mn, year := y,
                    hour := h, minute := m, second := sec, millis := ms }
                if ts.isValid then some ts else none
              | _, _, _, _, _, _ => none
          | _ => none
      | _, _, _ => none
  | _ => none

/-- Compute the absolute signalling delay in milliseconds from two millisecond timestamps
(illustrating the delay-measurement purpose in Table 5.2.3.3-1). -/
@[req "REQ-29500-5.2.3.3.1-002" "REQ-29500-5.2.3.3.1-003"]
def measureSignalingDelayMs (sentMs receivedMs : Nat) : Option Nat :=
  if sentMs ≤ receivedMs then some (receivedMs - sentMs) else none

/-- Check whether a generated `SenderTimestamp` approximates the local generation clock
within a tolerance in milliseconds (clause 5.2.3.3.2). -/
@[req "REQ-29500-5.2.3.3.2-002"]
def isTimestampApproxAccurate (tsEpochMs localNowMs toleranceMs : Nat) : Bool :=
  (if tsEpochMs ≥ localNowMs then tsEpochMs - localNowMs else localNowMs - tsEpochMs) ≤ toleranceMs

/-! ## Clause 5.2.3.3.3: `3gpp-Sbi-Max-Rsp-Time` -/

/-- Typed value for `3gpp-Sbi-Max-Rsp-Time` (1 to 5 ASCII digits, milliseconds). -/
structure MaxRspTime where
  /-- Maximum wait duration in milliseconds (`0..99999`). -/
  millis : Nat
  deriving DecidableEq, Repr

/-- Whether `MaxRspTime` fits in the ABNF `1*5DIGIT` bound. -/
def MaxRspTime.isValid (t : MaxRspTime) : Bool :=
  t.millis ≤ 99999

/-- Print a `MaxRspTime` header value. -/
def MaxRspTime.print (t : MaxRspTime) : String :=
  toString t.millis

/-- Parse a `3gpp-Sbi-Max-Rsp-Time` header value (`1*5DIGIT`). -/
def MaxRspTime.parse (s : String) : Option MaxRspTime :=
  let t := trimOWS s
  if 1 ≤ t.length && t.length ≤ 5 && t.all isAsciiDigit then
    t.toNat?.map MaxRspTime.mk
  else none

/-! ## Clause 5.2.3.3.4: `3gpp-Sbi-Correlation-Info` -/

/-- Correlation identifier type tokens listed in clause 5.2.3.3.4. -/
inductive CorrelationType where
  | imsi | impi | suci | nai | gci | gli | impu | msisdn
  | extid | imei | imeisv | mac | eui
  | ext (token : String)
  deriving DecidableEq, Repr

/-- Wire token for a `CorrelationType`. -/
def CorrelationType.toString : CorrelationType → String
  | .imsi => "imsi" | .impi => "impi" | .suci => "suci" | .nai => "nai"
  | .gci => "gci" | .gli => "gli" | .impu => "impu" | .msisdn => "msisdn"
  | .extid => "extid" | .imei => "imei" | .imeisv => "imeisv"
  | .mac => "mac" | .eui => "eui" | .ext t => t

/-- Parse a `CorrelationType` token. -/
def CorrelationType.parse (s : String) : Option CorrelationType :=
  match s with
  | "imsi" => some .imsi | "impi" => some .impi | "suci" => some .suci
  | "nai" => some .nai | "gci" => some .gci | "gli" => some .gli
  | "impu" => some .impu | "msisdn" => some .msisdn | "extid" => some .extid
  | "imei" => some .imei | "imeisv" => some .imeisv | "mac" => some .mac
  | "eui" => some .eui
  | tok =>
    if !tok.isEmpty && tok.all isExtTokenChar then some (.ext tok)
    else none

/-- IMPU URI flavour selector referenced by Table 5.2.3.3.4-1. -/
inductive ImpuUriKind where
  | sipUri
  | telUri
  deriving DecidableEq, Repr

/-- Check basic `cvalue` prefix compliance for `impu` (`sip:` or `tel:`). -/
@[req "REQ-29500-5.2.3.3.4-002"]
def checkImpuCvalue (kind : ImpuUriKind) (cvalue : String) : Bool :=
  match kind with
  | .sipUri => cvalue.startsWith "sip:"
  | .telUri => cvalue.startsWith "tel:"

/-- One `correlationinfo = ctype "-" cvalue` element (clause 5.2.3.3.4). -/
@[req "REQ-29500-5.2.3.3.4-001"]
structure CorrelationInfo where
  /-- Correlation type (`imsi`, `msisdn`, ..., or extension token). -/
  ctype : CorrelationType
  /-- Correlation identifier value (without the `<ctype>-` prefix). -/
  cvalue : String
  deriving DecidableEq, Repr

/-- Whether a `CorrelationInfo` entry matches ABNF syntax and Table 5.2.3.3.4-1 basic rules. -/
@[req "REQ-29500-5.2.3.3.4-001"]
def CorrelationInfo.isValid (ci : CorrelationInfo) : Bool :=
  let typeOk :=
    match ci.ctype with
    | .ext tok => !tok.isEmpty && tok.all isExtTokenChar
    | _ => true
  let charsOk := !ci.cvalue.isEmpty && ci.cvalue.all (fun c => isTchar c || c == '@')
  let formatOk :=
    match ci.ctype with
    | .imsi => 5 ≤ ci.cvalue.length && ci.cvalue.length ≤ 15 && ci.cvalue.all isAsciiDigit
    | .msisdn => 5 ≤ ci.cvalue.length && ci.cvalue.length ≤ 15 && ci.cvalue.all isAsciiDigit
    | .imei => ci.cvalue.length == 15 && ci.cvalue.all isAsciiDigit
    | .imeisv => ci.cvalue.length == 16 && ci.cvalue.all isAsciiDigit
    | .impu => ci.cvalue.startsWith "sip:" || ci.cvalue.startsWith "tel:"
    | _ => true
  typeOk && charsOk && formatOk

/-- Print a single `CorrelationInfo` element. -/
def CorrelationInfo.print (ci : CorrelationInfo) : String :=
  s!"{ci.ctype.toString}-{ci.cvalue}"

/-- Parse a single `CorrelationInfo` element (`ctype "-" cvalue`). -/
def CorrelationInfo.parse (s : String) : Option CorrelationInfo :=
  match splitFirstDash (trimOWS s) with
  | some (t, v) =>
    if v.isEmpty || !v.all (fun c => isTchar c || c == '@') then none
    else (CorrelationType.parse t).map (fun ct => { ctype := ct, cvalue := v })
  | none => none

/-- Print a `3gpp-Sbi-Correlation-Info` header value. -/
def printCorrelationInfoList (xs : List CorrelationInfo) : String :=
  String.intercalate "; " (xs.map CorrelationInfo.print)

/-- Parse a `3gpp-Sbi-Correlation-Info` header value. -/
def parseCorrelationInfoList (s : String) : Option (List CorrelationInfo) :=
  let parts := splitTrimNonEmpty ";" s
  if parts.isEmpty then none
  else parts.mapM CorrelationInfo.parse

/-! ## Clause 5.2.3.3.5: `3gpp-Sbi-Alternate-Chf-Id` -/

/-- CHF redundancy role indicated by `3gpp-Sbi-Alternate-Chf-Id`. -/
inductive ChfRole where
  | primary
  | secondary
  deriving DecidableEq, Repr

/-- Wire string for a `ChfRole`. -/
def ChfRole.toString : ChfRole → String
  | .primary => "primary"
  | .secondary => "secondary"

/-- Parse a `ChfRole`. -/
def ChfRole.parse : String → Option ChfRole
  | "primary" => some .primary
  | "secondary" => some .secondary
  | _ => none

/-- Round-trip proof for `ChfRole`. -/
theorem ChfRole.parse_toString (r : ChfRole) : ChfRole.parse r.toString = some r := by
  cases r <;> decide

/-- Typed value for `3gpp-Sbi-Alternate-Chf-Id` (clause 5.2.3.3.5). -/
@[req "REQ-29500-5.2.3.3.5-001"]
structure AlternateChfId where
  /-- Alternate CHF NF Instance ID (UUID per TS 29.510 clause 5.2.2.2.2). -/
  nfInst : String
  /-- Whether the alternate CHF is `primary` or `secondary`. -/
  role : ChfRole
  deriving DecidableEq, Repr

/-- Validate that `AlternateChfId.nfInst` is a UUID. -/
@[req "REQ-29500-5.2.3.3.5-001"]
def AlternateChfId.isValid (h : AlternateChfId) : Bool :=
  isValidUuid h.nfInst

/-- Print an `AlternateChfId` header value. -/
def AlternateChfId.print (h : AlternateChfId) : String :=
  s!"nfinst={h.nfInst}; {h.role.toString}"

/-- Parse a `3gpp-Sbi-Alternate-Chf-Id` header value. -/
@[req "REQ-29500-5.2.3.3.5-001"]
def AlternateChfId.parse (s : String) : Option AlternateChfId :=
  match splitTrimNonEmpty ";" s with
  | [nfPart, rolePart] =>
    match splitKeyValue nfPart, ChfRole.parse rolePart with
    | some ("nfinst", id), some role =>
      if isValidUuid id then some { nfInst := id, role } else none
    | _, _ => none
  | _ => none

/-! ## Clause 5.2.3.3.6: `3gpp-Sbi-Notif-Accepted-Encoding` -/

/-- One weighted content coding in an RFC 9110 clause 12.5.3 `Accept-Encoding` value. -/
@[req "REQ-29500-5.2.3.3.6-001"]
structure AcceptEncodingItem where
  /-- Content coding token (e.g. `"gzip"`, `"identity"`, `"*"`). -/
  coding : String
  /-- Optional quality weight scaled by 1000 (`0..1000`, representing `0.000..1.000`). -/
  qMillis : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether an `AcceptEncodingItem` is valid under RFC 9110 clauses 12.5.3 and 12.4.2. -/
@[req "REQ-29500-5.2.3.3.6-001"]
def AcceptEncodingItem.isValid (item : AcceptEncodingItem) : Bool :=
  isValidToken item.coding &&
  match item.qMillis with
  | none => true
  | some q => q ≤ 1000

/-- Format a scaled quality weight (`0..1000`) as `0.xxx` or `1.000`. -/
def formatQvalue (q : Nat) : String :=
  if q ≥ 1000 then "1.000"
  else s!"0.{formatNatPad 3 q}"

/-- Parse an RFC 9110 `qvalue` string (`0`, `1`, `0.x`, `0.xx`, `0.xxx`, `1.0`, ...) to `0..1000`. -/
def parseQvalue (s : String) : Option Nat :=
  let t := trimOWS s
  match t.splitOn "." with
  | ["0"] => some 0
  | ["1"] => some 1000
  | ["0", frac] =>
    if 1 ≤ frac.length && frac.length ≤ 3 && frac.all isAsciiDigit then
      let scale := if frac.length == 1 then 100 else if frac.length == 2 then 10 else 1
      frac.toNat?.map (· * scale)
    else none
  | ["1", frac] =>
    if 1 ≤ frac.length && frac.length ≤ 3 && frac.all (· == '0') then some 1000
    else none
  | _ => none

/-- Print an `AcceptEncodingItem`. -/
def AcceptEncodingItem.print (item : AcceptEncodingItem) : String :=
  match item.qMillis with
  | none => item.coding
  | some q => s!"{item.coding};q={formatQvalue q}"

/-- Parse an `AcceptEncodingItem`. -/
def AcceptEncodingItem.parse (s : String) : Option AcceptEncodingItem :=
  match splitTrimNonEmpty ";" s with
  | [coding] =>
    if isValidToken coding then some { coding, qMillis := none } else none
  | [coding, qPart] =>
    match splitKeyValue qPart with
    | some ("q", qStr) =>
      if isValidToken coding then
        (parseQvalue qStr).map (fun q => { coding, qMillis := some q })
      else none
    | _ => none
  | _ => none

/-- Print a `3gpp-Sbi-Notif-Accepted-Encoding` header value. -/
@[req "REQ-29500-5.2.3.3.6-001"]
def printAcceptEncoding (items : List AcceptEncodingItem) : String :=
  String.intercalate ", " (items.map AcceptEncodingItem.print)

/-- Parse a `3gpp-Sbi-Notif-Accepted-Encoding` header value. -/
@[req "REQ-29500-5.2.3.3.6-001"]
def parseAcceptEncoding (s : String) : Option (List AcceptEncodingItem) :=
  let parts := splitTrimNonEmpty "," s
  if parts.isEmpty then none
  else parts.mapM AcceptEncodingItem.parse

/-! ## Clause 5.2.3.3.7: `3gpp-Sbi-Consumer-Info` -/

/-- URI scheme allowed for SBI callback roots. -/
inductive SbiScheme where
  | http
  | https
  deriving DecidableEq, Repr

/-- Wire string for an `SbiScheme`. -/
def SbiScheme.toString : SbiScheme → String
  | .http => "http"
  | .https => "https"

/-- Parse an `SbiScheme`. -/
def SbiScheme.parse : String → Option SbiScheme
  | "http" => some .http
  | "https" => some .https
  | _ => none

/-- Round-trip proof for `SbiScheme`. -/
theorem SbiScheme.parse_toString (sc : SbiScheme) : SbiScheme.parse sc.toString = some sc := by
  cases sc <;> decide

/-- Callback root URI (`scheme://authority[prefix]`) used in clauses 5.2.3.3.7 and 5.2.3.3.15. -/
structure CallbackRoot where
  /-- URI scheme (`http` or `https`). -/
  scheme : SbiScheme
  /-- Authority (`host[:port]`). -/
  authority : String
  /-- Optional `path-absolute` prefix. -/
  pathPrefix : Option String := none
  deriving DecidableEq, Repr

/-- Whether a `CallbackRoot` is well formed. -/
def CallbackRoot.isValid (r : CallbackRoot) : Bool :=
  !r.authority.isEmpty &&
  !r.authority.contains '/' &&
  !r.authority.contains ' ' &&
  !r.authority.contains '"' &&
  match r.pathPrefix with
  | none => true
  | some p => isValidPathAbsolute p

/-- Print a `CallbackRoot` without surrounding quotes. -/
def CallbackRoot.print (r : CallbackRoot) : String :=
  match r.pathPrefix with
  | none => s!"{r.scheme.toString}://{r.authority}"
  | some p => s!"{r.scheme.toString}://{r.authority}{p}"

/-- Parse a `CallbackRoot` (with or without surrounding double quotes). -/
def CallbackRoot.parse (s : String) : Option CallbackRoot :=
  let u := unquote s
  match u.splitOn "://" with
  | [scStr, rest] =>
    match SbiScheme.parse scStr with
    | none => none
    | some scheme =>
      match rest.splitOn "/" with
      | [auth] =>
        let r : CallbackRoot := { scheme, authority := auth, pathPrefix := none }
        if r.isValid then some r else none
      | auth :: segs =>
        let p := "/" ++ String.intercalate "/" segs
        let r : CallbackRoot := { scheme, authority := auth, pathPrefix := some p }
        if r.isValid then some r else none
      | [] => none
  | _ => none

/-- One comma-delimited element of `3gpp-Sbi-Consumer-Info` (clause 5.2.3.3.7). -/
@[req "REQ-29500-5.2.3.3.7-001" "REQ-29500-5.2.3.3.7-002" "REQ-29500-5.2.3.3.7-003"]
structure ConsumerInfoEntry where
  /-- Mandatory `service` parameter. -/
  service : String
  /-- Mandatory `apiversion` major version list. -/
  apiVersions : List Nat
  /-- Optional `supportedfeatures` hexadecimal bitmask. -/
  supportedFeatures : Option String := none
  /-- Optional `acceptencoding` value. -/
  acceptEncoding : Option String := none
  /-- Optional `callback-uri-prefix` (`path-absolute`). -/
  callbackUriPrefix : Option String := none
  /-- Optional `intraPlmnCallbackRoot`. -/
  intraPlmnCallbackRoot : Option CallbackRoot := none
  /-- Optional `interPlmnCallbackRoot`. -/
  interPlmnCallbackRoot : Option CallbackRoot := none
  /-- Optional `intermediate-nf=true` indication. -/
  intermediateNf : Bool := false
  deriving DecidableEq, Repr

/-- Validate a `ConsumerInfoEntry` against clause 5.2.3.3.7 ABNF and rules. -/
@[req "REQ-29500-5.2.3.3.7-003"]
def ConsumerInfoEntry.isValid (e : ConsumerInfoEntry) : Bool :=
  !e.service.isEmpty && e.service.all isServiceNameChar &&
  e.apiVersions.all (· ≥ 1) &&
  (match e.supportedFeatures with
   | none => true
   | some f => f.all isAsciiHexDig) &&
  (match e.callbackUriPrefix with
   | none => true
   | some p => isValidPathAbsolute p) &&
  (match e.intraPlmnCallbackRoot with
   | none => true
   | some r => r.isValid) &&
  (match e.interPlmnCallbackRoot with
   | none => true
   | some r => r.isValid)

/-- Print a single `ConsumerInfoEntry`. -/
def ConsumerInfoEntry.print (e : ConsumerInfoEntry) : String :=
  let vers := String.intercalate " " (e.apiVersions.map toString)
  let base := [s!"service={e.service}", s!"apiversion=({vers})"]
  let optFeat := match e.supportedFeatures with
    | some f => [s!"supportedfeatures={f}"] | none => []
  let optEnc := match e.acceptEncoding with
    | some a => [s!"acceptencoding=\"{a}\""] | none => []
  let optPfx := match e.callbackUriPrefix with
    | some p => [s!"callback-uri-prefix=\"{p}\""] | none => []
  let optIntra := match e.intraPlmnCallbackRoot with
    | some r => [s!"intraPlmnCallbackRoot=\"{r.print}\""] | none => []
  let optInter := match e.interPlmnCallbackRoot with
    | some r => [s!"interPlmnCallbackRoot=\"{r.print}\""] | none => []
  let optIntNf := if e.intermediateNf then ["intermediate-nf=true"] else []
  String.intercalate "; " (base ++ optFeat ++ optEnc ++ optPfx ++ optIntra ++ optInter ++ optIntNf)

/-- Split a header string on `sep`, ignoring separators inside double quotes. -/
def splitOutsideQuotes (sep : Char) (s : String) : List String :=
  let rec go (cs : List Char) (inQuote : Bool) (acc : List Char) (out : List String) : List String :=
    match cs with
    | [] => (out ++ [String.ofList acc.reverse])
    | c :: rest =>
      if c == '"' then go rest (!inQuote) (c :: acc) out
      else if c == sep && !inQuote then
        go rest inQuote [] (out ++ [String.ofList acc.reverse])
      else go rest inQuote (c :: acc) out
  go s.toList false [] []

/-- Parse a `apiversion=(1 2 ...)` parameter value. -/
def parseApiVersionList (s : String) : Option (List Nat) :=
  let t := trimOWS s
  if t.length ≥ 2 && t.front == '(' && t.back == ')' then
    let inner := trimOWS (String.ofList (t.toList.drop 1 |>.dropLast))
    if inner.isEmpty then some []
    else
      let parts := splitTrimNonEmpty " " inner
      parts.mapM fun p =>
        match parseNatExact p with
        | some n => if n ≥ 1 then some n else none
        | none => none
  else none

/-- Parse a single `ConsumerInfoEntry` element. -/
def ConsumerInfoEntry.parse (s : String) : Option ConsumerInfoEntry :=
  let parts := (splitOutsideQuotes ';' s).filterMap fun p =>
    let t := trimOWS p
    if t.isEmpty then none else some t
  let kvs := parts.mapM splitKeyValue
  match kvs with
  | none => none
  | some pairs =>
    let svc? := pairs.find? (·.1 == "service") |>.map (·.2)
    let ver? := pairs.find? (·.1 == "apiversion") |>.bind (fun p => parseApiVersionList p.2)
    match svc?, ver? with
    | some svc, some vers =>
      let feat := pairs.find? (·.1 == "supportedfeatures") |>.map (·.2)
      let enc := pairs.find? (·.1 == "acceptencoding") |>.map (fun p => unquote p.2)
      let pfx := pairs.find? (·.1 == "callback-uri-prefix") |>.map (fun p => unquote p.2)
      let intra := pairs.find? (·.1 == "intraPlmnCallbackRoot") |>.bind (fun p => CallbackRoot.parse p.2)
      let inter := pairs.find? (·.1 == "interPlmnCallbackRoot") |>.bind (fun p => CallbackRoot.parse p.2)
      let intNf :=
        match pairs.find? (·.1 == "intermediate-nf") with
        | some (_, "true") => true
        | _ => false
      let entry : ConsumerInfoEntry :=
        { service := svc, apiVersions := vers, supportedFeatures := feat,
          acceptEncoding := enc, callbackUriPrefix := pfx,
          intraPlmnCallbackRoot := intra, interPlmnCallbackRoot := inter,
          intermediateNf := intNf }
      if entry.isValid then some entry else none
    | _, _ => none

/-- Print a `3gpp-Sbi-Consumer-Info` header value. -/
def printConsumerInfo (entries : List ConsumerInfoEntry) : String :=
  String.intercalate ", " (entries.map ConsumerInfoEntry.print)

/-- Parse a `3gpp-Sbi-Consumer-Info` header value. -/
def parseConsumerInfo (s : String) : Option (List ConsumerInfoEntry) :=
  let parts := (splitOutsideQuotes ',' s).filterMap fun p =>
    let t := trimOWS p
    if t.isEmpty then none else some t
  if parts.isEmpty then none
  else parts.mapM ConsumerInfoEntry.parse

/-- Check that `(authority, callback-uri-prefix)` pairs uniquely identify each consumer
service instance (clause 5.2.3.3.7). -/
@[req "REQ-29500-5.2.3.3.7-004"]
def consumerCallbackPrefixesUnique (pairs : List (String × String)) : Bool :=
  let rec nodup : List (String × String) → Bool
    | [] => true
    | x :: xs => !xs.contains x && nodup xs
  nodup pairs

/-! ## Clause 5.2.3.3.8: `3gpp-Sbi-Response-Info` -/

/-- Parameter inside a `3gpp-Sbi-Response-Info` header (clause 5.2.3.3.8). -/
@[req "REQ-29500-5.2.3.3.8-001" "REQ-29500-5.2.3.3.8-002" "REQ-29500-5.2.3.3.8-003"]
inductive RespInfoParam where
  | requestRetransmitted (value : Bool)
  | nfInst (id : String)
  | nfSet (id : String)
  | nfServInst (id : String)
  | nfServiceSet (id : String)
  | contextTransferred (value : Bool)
  | noRetry (value : Bool)
  | ext (name value : String)
  deriving DecidableEq, Repr

/-- Typed value for `3gpp-Sbi-Response-Info`. -/
abbrev ResponseInfo := List RespInfoParam

/-- Print a single `RespInfoParam`. -/
@[req "REQ-29500-5.2.3.3.8-004" "REQ-29500-5.2.3.3.8-008" "REQ-29500-5.2.3.3.8-009"]
def RespInfoParam.print : RespInfoParam → String
  | .requestRetransmitted b => s!"request-retransmitted={printBoolToken b}"
  | .nfInst id => s!"nfinst={id}"
  | .nfSet id => s!"nfset={id}"
  | .nfServInst id => s!"nfservinst={id}"
  | .nfServiceSet id => s!"nfserviceset={id}"
  | .contextTransferred b => s!"context-transferred={printBoolToken b}"
  | .noRetry b => s!"no-retry={printBoolToken b}"
  | .ext k v => s!"{k}={v}"

/-- Parse a single `RespInfoParam`. -/
def RespInfoParam.parse (s : String) : Option RespInfoParam :=
  match splitKeyValue s with
  | some ("request-retransmitted", v) => (parseBoolToken v).map .requestRetransmitted
  | some ("nfinst", v) => if isValidToken v then some (.nfInst v) else none
  | some ("nfset", v) => if isValidToken v then some (.nfSet v) else none
  | some ("nfservinst", v) => if isValidToken v then some (.nfServInst v) else none
  | some ("nfserviceset", v) => if isValidToken v then some (.nfServiceSet v) else none
  | some ("context-transferred", v) => (parseBoolToken v).map .contextTransferred
  | some ("no-retry", v) => (parseBoolToken v).map .noRetry
  | some (k, v) =>
    if isValidToken k && isValidToken v then some (.ext k v) else none
  | none => none

/-- Print a `3gpp-Sbi-Response-Info` header value. -/
def printResponseInfo (ri : ResponseInfo) : String :=
  String.intercalate "; " (ri.map RespInfoParam.print)

/-- Parse a `3gpp-Sbi-Response-Info` header value. -/
def parseResponseInfo (s : String) : Option ResponseInfo :=
  let parts := splitTrimNonEmpty ";" s
  if parts.isEmpty then none
  else parts.mapM RespInfoParam.parse

/-- Validation error for `3gpp-Sbi-Response-Info` usage rules (clause 5.2.3.3.8). -/
inductive RespInfoViolation where
  | attemptedIdWithoutRetransmitted
  | invalidNfInstId (id : String)
  deriving DecidableEq, Repr

/-- Check semantic constraints on `3gpp-Sbi-Response-Info` (clauses 5.2.3.3.1 and 5.2.3.3.8):
* `nfinst`/`nfset`/`nfservinst`/`nfserviceset` require `request-retransmitted=true`;
* `nfinst` values must be valid UUIDs. -/
@[req "REQ-29500-5.2.3.3.1-015" "REQ-29500-5.2.3.3.8-005"
  "REQ-29500-5.2.3.3.8-006" "REQ-29500-5.2.3.3.8-007"]
def checkResponseInfo (ri : ResponseInfo) : List RespInfoViolation :=
  let hasRetransTrue := ri.contains (.requestRetransmitted true)
  let hasAttemptedId := ri.any fun
    | .nfInst _ | .nfSet _ | .nfServInst _ | .nfServiceSet _ => true
    | _ => false
  let vRetrans :=
    if hasAttemptedId && !hasRetransTrue then [.attemptedIdWithoutRetransmitted] else []
  let vIds := ri.filterMap fun
    | .nfInst id => if isValidUuid id then none else some (.invalidNfInstId id)
    | _ => none
  vRetrans ++ vIds

/-- Whether an error response containing `ri` permits retrying at alternative NF instances. -/
@[req "REQ-29500-5.2.3.3.1-015" "REQ-29500-5.2.3.3.8-003" "REQ-29500-5.2.3.3.8-009"]
def responseInfoAllowsRetry (ri : ResponseInfo) : Bool :=
  !ri.contains (.noRetry true)

/-- Whether subsequent requests should target the responding HTTP server instance. -/
@[req "REQ-29500-5.2.3.3.8-008"]
def responseInfoContextTransferred (ri : ResponseInfo) : Bool :=
  ri.contains (.contextTransferred true)

/-! ## Clause 5.2.3.3.10: `3gpp-Sbi-Selection-Info` -/

/-- Negative selection criteria actions in `3gpp-Sbi-Selection-Info` (clause 5.2.3.3.10). -/
@[req "REQ-29500-5.2.3.3.10-007" "REQ-29500-5.2.3.3.10-010"
  "REQ-29500-5.2.3.3.10-012" "REQ-29500-5.2.3.3.10-014"]
inductive SelectionAction where
  | notSelectNfServInst
  | notSelectNfServiceSet
  | notSelectNfInst
  | notSelectNfSet
  deriving DecidableEq, Repr

/-- Wire parameter name for a `SelectionAction`. -/
def SelectionAction.toString : SelectionAction → String
  | .notSelectNfServInst => "not-select-nfservinst"
  | .notSelectNfServiceSet => "not-select-nfserviceset"
  | .notSelectNfInst => "not-select-nfinst"
  | .notSelectNfSet => "not-select-nfset"

/-- Parse a `SelectionAction` parameter name. -/
def SelectionAction.parse : String → Option SelectionAction
  | "not-select-nfservinst" => some .notSelectNfServInst
  | "not-select-nfserviceset" => some .notSelectNfServiceSet
  | "not-select-nfinst" => some .notSelectNfInst
  | "not-select-nfset" => some .notSelectNfSet
  | _ => none

/-- Round-trip proof for `SelectionAction`. -/
theorem SelectionAction.parse_toString (a : SelectionAction) :
    SelectionAction.parse a.toString = some a := by
  cases a <;> decide

/-- One comma-delimited element of `3gpp-Sbi-Selection-Info` (clause 5.2.3.3.10). -/
@[req "REQ-29500-5.2.3.3.10-001" "REQ-29500-5.2.3.3.10-015"]
structure SelectionInfoElement where
  /-- Optional `reselection` boolean flag (defaults to `false` when omitted). -/
  reselection : Option Bool := none
  /-- Negative selection criteria tokens (`action=token`). -/
  criteria : List (SelectionAction × String) := []
  deriving DecidableEq, Repr

/-- Typed value for `3gpp-Sbi-Selection-Info`. -/
abbrev SelectionInfo := List SelectionInfoElement

/-- Print a single `SelectionInfoElement`. -/
def SelectionInfoElement.print (el : SelectionInfoElement) : String :=
  let rPart := match el.reselection with
    | some b => [s!"reselection={printBoolToken b}"]
    | none => []
  let cParts := el.criteria.map fun (a, v) => s!"{a.toString}={v}"
  String.intercalate "; " (rPart ++ cParts)

/-- Parse a single `SelectionInfoElement`. -/
def SelectionInfoElement.parse (s : String) : Option SelectionInfoElement :=
  let parts := splitTrimNonEmpty ";" s
  if parts.isEmpty then none
  else
    let rec go (ps : List String) (resel : Option Bool)
        (crit : List (SelectionAction × String)) : Option SelectionInfoElement :=
      match ps with
      | [] =>
        if resel.isNone && crit.isEmpty then none
        else some { reselection := resel, criteria := crit.reverse }
      | p :: rest =>
        match splitKeyValue p with
        | some ("reselection", v) =>
          match resel, parseBoolToken v with
          | none, some b => go rest (some b) crit
          | _, _ => none
        | some (k, v) =>
          match SelectionAction.parse k with
          | some act =>
            if isValidToken v then go rest resel ((act, v) :: crit) else none
          | none => none
        | none => none
    go parts none []

/-- Print a `3gpp-Sbi-Selection-Info` header value. -/
def printSelectionInfo (si : SelectionInfo) : String :=
  String.intercalate ", " (si.map SelectionInfoElement.print)

/-- Parse a `3gpp-Sbi-Selection-Info` header value. -/
def parseSelectionInfo (s : String) : Option SelectionInfo :=
  let parts := splitTrimNonEmpty "," s
  if parts.isEmpty then none
  else parts.mapM SelectionInfoElement.parse

/-- Semantic violations in a `3gpp-Sbi-Selection-Info` header (clause 5.2.3.3.10). -/
inductive SelectionInfoViolation where
  | inconsistentReselectionValues
  | nfServInstWithoutScope
  deriving DecidableEq, Repr

/-- Check that all `reselection` parameters in `3gpp-Sbi-Selection-Info` agree. -/
@[req "REQ-29500-5.2.3.3.10-006"]
def checkSelectionReselection (si : SelectionInfo) : List SelectionInfoViolation :=
  match si.filterMap (·.reselection) with
  | [] => []
  | first :: rest =>
    if rest.all (· == first) then [] else [.inconsistentReselectionValues]

/-- Check that `not-select-nfservinst` is paired with `not-select-nfserviceset` or `not-select-nfinst`. -/
@[req "REQ-29500-5.2.3.3.10-008" "REQ-29500-5.2.3.3.10-009"
  "REQ-29500-5.2.3.3.10-011" "REQ-29500-5.2.3.3.10-013"]
def checkSelectionExclusions (si : SelectionInfo) : List SelectionInfoViolation :=
  if si.any fun el =>
    let hasServInst := el.criteria.any (·.1 == .notSelectNfServInst)
    let hasScope := el.criteria.any (fun p => p.1 == .notSelectNfServiceSet || p.1 == .notSelectNfInst)
    hasServInst && !hasScope
  then [.nfServInstWithoutScope]
  else []

/-- Validate semantic consistency of `3gpp-Sbi-Selection-Info` (clause 5.2.3.3.10):
* all occurrences of `reselection` across elements must have the same value;
* whenever `not-select-nfservinst` is present in an element, either
  `not-select-nfserviceset` or `not-select-nfinst` must also be present. -/
def checkSelectionInfo (si : SelectionInfo) : List SelectionInfoViolation :=
  checkSelectionReselection si ++ checkSelectionExclusions si

/-- Candidate NF service instance considered by an SCP during (re)selection. -/
structure NfCandidate where
  /-- NF Instance ID. -/
  nfInst : String
  /-- NF Service Instance ID. -/
  nfServInst : String
  /-- NF Set ID. -/
  nfSet : String
  /-- NF Service Set ID. -/
  nfServiceSet : String
  deriving DecidableEq, Repr

/-- Whether a `SelectionInfo` instructs the SCP to perform reselection away from the target. -/
@[req "REQ-29500-5.2.3.3.10-002" "REQ-29500-5.2.3.3.10-003" "REQ-29500-5.2.3.3.10-005"]
def requiresReselection (si : SelectionInfo) : Bool :=
  si.any (·.reselection == some true)

/-- Whether a single `SelectionInfoElement` excludes `cand`. -/
def SelectionInfoElement.excludes (el : SelectionInfoElement) (cand : NfCandidate) : Bool :=
  let badServInsts := el.criteria.filterMap fun
    | (.notSelectNfServInst, v) => some v | _ => none
  let badSets := el.criteria.filterMap fun
    | (.notSelectNfSet, v) => some v | _ => none
  let badSvcSets := el.criteria.filterMap fun
    | (.notSelectNfServiceSet, v) => some v | _ => none
  let badInsts := el.criteria.filterMap fun
    | (.notSelectNfInst, v) => some v | _ => none
  if badSets.contains cand.nfSet then true
  else if !badServInsts.isEmpty then
    let scopeMatches :=
      (badSvcSets.isEmpty || badSvcSets.contains cand.nfServiceSet) &&
      (badInsts.isEmpty || badInsts.contains cand.nfInst)
    scopeMatches && badServInsts.contains cand.nfServInst
  else
    badSvcSets.contains cand.nfServiceSet || badInsts.contains cand.nfInst

/-- Apply `3gpp-Sbi-Selection-Info` at the SCP: filter out the original target when
`reselection=true` and exclude every candidate matched by the selection criteria. -/
@[req "REQ-29500-5.2.3.3.10-002" "REQ-29500-5.2.3.3.10-003"
  "REQ-29500-5.2.3.3.10-004" "REQ-29500-5.2.3.3.10-005"]
def scpApplySelectionInfo (si : SelectionInfo) (originalTargetNfInst : String)
    (candidates : List NfCandidate) : List NfCandidate :=
  let doResel := requiresReselection si
  candidates.filter fun c =>
    (!doResel || c.nfInst != originalTargetNfInst) &&
    !si.any (·.excludes c)

/-! ## Clause 5.2.3.3.11: `3gpp-Sbi-Interplmn-Purpose` -/

/-- Inter-PLMN signalling purpose values (TS 29.573 clause 6.1.5.3.9 / clause 5.2.3.3.11). -/
inductive N32Purpose where
  | roaming
  | interPlmnMobility
  | smsInterconnect
  | roamingTest
  | interPlmnMobilityTest
  | smsInterconnectTest
  | snpnInterconnect
  | snpnInterconnectTest
  | disasterRoaming
  | disasterRoamingTest
  | dataAnalyticsExchange
  | dataAnalyticsExchangeTest
  | indirectNetworkSharing
  | subscriptionBasedRouting
  | other (token : String)
  deriving DecidableEq, Repr

/-- Wire string for an `N32Purpose`. -/
def N32Purpose.toString : N32Purpose → String
  | .roaming => "ROAMING"
  | .interPlmnMobility => "INTER_PLMN_MOBILITY"
  | .smsInterconnect => "SMS_INTERCONNECT"
  | .roamingTest => "ROAMING_TEST"
  | .interPlmnMobilityTest => "INTER_PLMN_MOBILITY_TEST"
  | .smsInterconnectTest => "SMS_INTERCONNECT_TEST"
  | .snpnInterconnect => "SNPN_INTERCONNECT"
  | .snpnInterconnectTest => "SNPN_INTERCONNECT_TEST"
  | .disasterRoaming => "DISASTER_ROAMING"
  | .disasterRoamingTest => "DISASTER_ROAMING_TEST"
  | .dataAnalyticsExchange => "DATA_ANALYTICS_EXCHANGE"
  | .dataAnalyticsExchangeTest => "DATA_ANALYTICS_EXCHANGE_TEST"
  | .indirectNetworkSharing => "INDIRECT_NETWORK_SHARING"
  | .subscriptionBasedRouting => "SUBSCRIPTION_BASED_ROUTING"
  | .other tok => tok

/-- Parse an `N32Purpose` token. -/
def N32Purpose.parse (s : String) : Option N32Purpose :=
  match s with
  | "ROAMING" => some .roaming
  | "INTER_PLMN_MOBILITY" => some .interPlmnMobility
  | "SMS_INTERCONNECT" => some .smsInterconnect
  | "ROAMING_TEST" => some .roamingTest
  | "INTER_PLMN_MOBILITY_TEST" => some .interPlmnMobilityTest
  | "SMS_INTERCONNECT_TEST" => some .smsInterconnectTest
  | "SNPN_INTERCONNECT" => some .snpnInterconnect
  | "SNPN_INTERCONNECT_TEST" => some .snpnInterconnectTest
  | "DISASTER_ROAMING" => some .disasterRoaming
  | "DISASTER_ROAMING_TEST" => some .disasterRoamingTest
  | "DATA_ANALYTICS_EXCHANGE" => some .dataAnalyticsExchange
  | "DATA_ANALYTICS_EXCHANGE_TEST" => some .dataAnalyticsExchangeTest
  | "INDIRECT_NETWORK_SHARING" => some .indirectNetworkSharing
  | "SUBSCRIPTION_BASED_ROUTING" => some .subscriptionBasedRouting
  | tok => if isValidToken tok then some (.other tok) else none

/-- Typed value for `3gpp-Sbi-Interplmn-Purpose` (clause 5.2.3.3.11). -/
@[req "REQ-29500-5.2.3.3.1-017"]
structure InterplmnPurposeHeader where
  /-- Intended N32 purpose. -/
  purpose : N32Purpose
  /-- Additional info token. -/
  additionalInfo : String
  deriving DecidableEq, Repr

/-- Print an `InterplmnPurposeHeader`. -/
def InterplmnPurposeHeader.print (h : InterplmnPurposeHeader) : String :=
  s!"{h.purpose.toString}: {h.additionalInfo}"

/-- Parse a `3gpp-Sbi-Interplmn-Purpose` header value. -/
def InterplmnPurposeHeader.parse (s : String) : Option InterplmnPurposeHeader :=
  match splitFirstColon s with
  | some (pStr, info) =>
    if isValidToken info then
      (N32Purpose.parse pStr).map (fun p => { purpose := p, additionalInfo := info })
    else none
  | none => none

/-- SEPP local-policy check on `3gpp-Sbi-Interplmn-Purpose` (Table 5.2.3.3-1). -/
@[req "REQ-29500-5.2.3.3.1-017" "REQ-29500-5.2.3.3.1-018"]
def seppEvaluateInterplmnPurpose (allowed : N32Purpose → Bool)
    (hdr : Option InterplmnPurposeHeader) : Bool :=
  match hdr with
  | none => true
  | some h => allowed h.purpose

/-! ## Clause 5.2.3.3.12: `3gpp-Sbi-Request-Info` -/

/-- Values of the `reason` parameter in `3gpp-Sbi-Request-Info` (clause 5.2.3.3.12). -/
@[req "REQ-29500-5.2.3.3.12-006"]
inductive RequestRetryReason where
  | unreachable
  | overloaded
  | redirect3xx
  | temporaryRejectionCause
  deriving DecidableEq, Repr

/-- Wire string for a `RequestRetryReason`. -/
@[req "REQ-29500-5.2.3.3.12-007" "REQ-29500-5.2.3.3.12-008"
  "REQ-29500-5.2.3.3.12-009" "REQ-29500-5.2.3.3.12-010"]
def RequestRetryReason.toString : RequestRetryReason → String
  | .unreachable => "unreachable"
  | .overloaded => "overloaded"
  | .redirect3xx => "3xx-redirect"
  | .temporaryRejectionCause => "temporary-rejection-cause"

/-- Parse a `RequestRetryReason`. -/
def RequestRetryReason.parse : String → Option RequestRetryReason
  | "unreachable" => some .unreachable
  | "overloaded" => some .overloaded
  | "3xx-redirect" => some .redirect3xx
  | "temporary-rejection-cause" => some .temporaryRejectionCause
  | _ => none

/-- Round-trip proof for `RequestRetryReason`. -/
theorem RequestRetryReason.parse_toString (r : RequestRetryReason) :
    RequestRetryReason.parse r.toString = some r := by
  cases r <;> decide

/-- Parameter inside a `3gpp-Sbi-Request-Info` header (clause 5.2.3.3.12). -/
@[req "REQ-29500-5.2.3.3.12-001" "REQ-29500-5.2.3.3.12-002"
  "REQ-29500-5.2.3.3.12-003" "REQ-29500-5.2.3.3.12-004"]
inductive ReqInfoParam where
  | retrans (value : Bool)
  | redirect (value : Bool)
  | reason (value : RequestRetryReason)
  | idempotencyKey (key : String)
  | receivedRejectionCause (cause : String)
  | callbackUriPrefix (pathPrefix : String)
  | nfInst (id : String)
  | nfServInst (id : String)
  | redirectionCause (cause : String)
  | ext (name value : String)
  deriving DecidableEq, Repr

/-- Typed value for `3gpp-Sbi-Request-Info`. -/
abbrev RequestInfo := List ReqInfoParam

/-- Print a single `ReqInfoParam`. -/
@[req "REQ-29500-5.2.3.3.12-015" "REQ-29500-5.2.3.3.12-017"
  "REQ-29500-5.2.3.3.12-021" "REQ-29500-5.2.3.3.12-023"]
def ReqInfoParam.print : ReqInfoParam → String
  | .retrans b => s!"retrans={printBoolToken b}"
  | .redirect b => s!"redirect={printBoolToken b}"
  | .reason r => s!"reason={r.toString}"
  | .idempotencyKey k => s!"idempotency-key={k}"
  | .receivedRejectionCause c => s!"receivedrejectioncause={c}"
  | .callbackUriPrefix p => s!"callback-uri-prefix=\"{p}\""
  | .nfInst id => s!"nfinst={id}"
  | .nfServInst id => s!"nfservinst={id}"
  | .redirectionCause c => s!"redirection-cause=\"{c}\""
  | .ext k v => s!"{k}={v}"

/-- Parse a single `ReqInfoParam`. -/
def ReqInfoParam.parse (s : String) : Option ReqInfoParam :=
  match splitKeyValue s with
  | some ("retrans", v) => (parseBoolToken v).map .retrans
  | some ("redirect", v) => (parseBoolToken v).map .redirect
  | some ("reason", v) => (RequestRetryReason.parse v).map .reason
  | some ("idempotency-key", v) => if isValidToken v then some (.idempotencyKey v) else none
  | some ("receivedrejectioncause", v) =>
    if isValidToken v then some (.receivedRejectionCause v) else none
  | some ("callback-uri-prefix", v) =>
    let p := unquote v
    if isValidPathAbsolute p then some (.callbackUriPrefix p) else none
  | some ("nfinst", v) => if isValidToken v then some (.nfInst v) else none
  | some ("nfservinst", v) => if isValidToken v then some (.nfServInst v) else none
  | some ("redirection-cause", v) =>
    let c := unquote v
    if !c.isEmpty then some (.redirectionCause c) else none
  | some (k, v) =>
    if isValidToken k && isValidToken v then some (.ext k v) else none
  | none => none

/-- Print a `3gpp-Sbi-Request-Info` header value. -/
def printRequestInfo (ri : RequestInfo) : String :=
  String.intercalate "; " (ri.map ReqInfoParam.print)

/-- Parse a `3gpp-Sbi-Request-Info` header value. -/
@[req "REQ-29500-5.2.3.3.12-005"]
def parseRequestInfo (s : String) : Option RequestInfo :=
  let parts := (splitOutsideQuotes ';' s).filterMap fun p =>
    let t := trimOWS p
    if t.isEmpty then none else some t
  if parts.isEmpty then none
  else parts.mapM ReqInfoParam.parse

/-- Extract the `idempotency-key` parameter from a `RequestInfo`, if present. -/
def RequestInfo.idempotencyKey? (ri : RequestInfo) : Option String :=
  ri.findSome? fun
    | .idempotencyKey k => some k
    | _ => none

/-- Semantic violations in a `3gpp-Sbi-Request-Info` header (clause 5.2.3.3.12). -/
inductive ReqInfoViolation where
  | retransMustBeTrue
  | redirectMustBeTrue
  | receivedCauseWithoutTempRejection
  | redirectionCauseWithout3xxRedirect
  | nfInstWithoutReason
  | nfServInstWithoutReason
  deriving DecidableEq, Repr

/-- Check `retrans` and `redirect` boolean parameters must be `"true"` when present. -/
@[req "REQ-29500-5.2.3.3.12-013" "REQ-29500-5.2.3.3.12-014"]
def checkRequestInfoFlags (ri : RequestInfo) : List ReqInfoViolation :=
  let vRetrans := if ri.contains (.retrans false) then [.retransMustBeTrue] else []
  let vRedirect := if ri.contains (.redirect false) then [.redirectMustBeTrue] else []
  vRetrans ++ vRedirect

/-- Check cause and previous-instance dependencies on `reason` in `3gpp-Sbi-Request-Info`. -/
@[req "REQ-29500-5.2.3.3.12-011" "REQ-29500-5.2.3.3.12-016"
  "REQ-29500-5.2.3.3.12-018" "REQ-29500-5.2.3.3.12-019"]
def checkRequestInfoCausesAndIds (ri : RequestInfo) : List ReqInfoViolation :=
  let hasRetransTrue := ri.contains (.retrans true)
  let hasTempRej := ri.contains (.reason .temporaryRejectionCause)
  let has3xx := ri.contains (.reason .redirect3xx)
  let hasAnyReason := ri.any fun | .reason _ => true | _ => false
  let vRecCause :=
    if ri.any (fun | .receivedRejectionCause _ => true | _ => false) &&
       !(hasRetransTrue && hasTempRej)
    then [.receivedCauseWithoutTempRejection] else []
  let vRedirCause :=
    if ri.any (fun | .redirectionCause _ => true | _ => false) && !has3xx
    then [.redirectionCauseWithout3xxRedirect] else []
  let vNfInst :=
    if ri.any (fun | .nfInst _ => true | _ => false) && !hasAnyReason
    then [.nfInstWithoutReason] else []
  let vNfServInst :=
    if ri.any (fun | .nfServInst _ => true | _ => false) && !hasAnyReason
    then [.nfServInstWithoutReason] else []
  vRecCause ++ vRedirCause ++ vNfInst ++ vNfServInst

/-- Validate semantic constraints on `3gpp-Sbi-Request-Info` (clause 5.2.3.3.12). -/
def checkRequestInfo (ri : RequestInfo) : List ReqInfoViolation :=
  checkRequestInfoFlags ri ++ checkRequestInfoCausesAndIds ri

/-! ## Clause 5.2.3.3.13: `3gpp-Sbi-Retry-Info` -/

/-- Typed value for `3gpp-Sbi-Retry-Info` (clause 5.2.3.3.13). -/
@[req "REQ-29500-5.2.3.3.13-001" "REQ-29500-5.2.3.3.13-002"]
inductive RetryInfo where
  | noRetries
  deriving DecidableEq, Repr

/-- Print a `RetryInfo` header value. -/
def RetryInfo.print : RetryInfo → String
  | .noRetries => "no-retries"

/-- Parse a `3gpp-Sbi-Retry-Info` header value. -/
def RetryInfo.parse (s : String) : Option RetryInfo :=
  match trimOWS s with
  | "no-retries" => some .noRetries
  | _ => none

/-- Round-trip proof for `RetryInfo`. -/
theorem RetryInfo.parse_print (r : RetryInfo) : RetryInfo.parse r.print = some r := by
  cases r; decide

/-- Whether the SCP may retry a forwarded request given an optional `3gpp-Sbi-Retry-Info` header. -/
@[req "REQ-29500-5.2.3.3.13-002"]
def scpMayRetry (retryInfo : Option RetryInfo) : Bool :=
  retryInfo.isNone

/-! ## Clause 5.2.3.3.14: `3gpp-Sbi-Other-Access-Scopes` -/

/-- Typed value for `3gpp-Sbi-Other-Access-Scopes` (clause 5.2.3.3.14). -/
@[req "REQ-29500-5.2.3.3.14-001" "REQ-29500-5.2.3.3.14-002"]
structure OtherAccessScopes where
  /-- Space-delimited list of case-sensitive OAuth 2.0 scope tokens. -/
  tokens : List String
  deriving DecidableEq, Repr

/-- Whether every scope token is non-empty and made of RFC 6749 `NQCHAR` characters. -/
@[req "REQ-29500-5.2.3.3.14-002"]
def isValidScopeToken (s : String) : Bool :=
  !s.isEmpty && s.all isNqChar

/-- Print an `OtherAccessScopes` header value. -/
def OtherAccessScopes.print (s : OtherAccessScopes) : String :=
  String.intercalate " " s.tokens

/-- Parse a `3gpp-Sbi-Other-Access-Scopes` header value. -/
def OtherAccessScopes.parse (s : String) : Option OtherAccessScopes :=
  let toks := splitTrimNonEmpty " " s
  if toks.isEmpty || !toks.all isValidScopeToken then none
  else some { tokens := toks }

/-- Check that none of the extra scopes already appear in `3gpp-Sbi-Access-Scope`. -/
@[req "REQ-29500-5.2.3.3.14-002"]
def otherAccessScopesDisjoint (primaryScopes : List String) (other : OtherAccessScopes) : Bool :=
  other.tokens.all (fun t => !primaryScopes.contains t)

/-! ## Clause 5.2.3.3.15: `3gpp-Sbi-Binding-Indication-Notify-Restricted` -/

/-- Typed value for `3gpp-Sbi-Binding-Indication-Notify-Restricted` (clause 5.2.3.3.15). -/
@[req "REQ-29500-5.2.3.3.15-001" "REQ-29500-5.2.3.3.15-002"]
structure BindingNotifyRestricted where
  /-- Optional `callback-root` narrowing the restriction to one callback URI. -/
  callbackRoot : Option CallbackRoot := none
  /-- Optional `callback-uri-prefix` narrowing the restriction to one callback prefix. -/
  callbackUriPrefix : Option String := none
  deriving DecidableEq, Repr

/-- Whether the header restricts updated binding indications on all notifications. -/
def BindingNotifyRestricted.restrictsAll (b : BindingNotifyRestricted) : Bool :=
  b.callbackRoot.isNone && b.callbackUriPrefix.isNone

/-- Print a `BindingNotifyRestricted` header value. -/
def BindingNotifyRestricted.print (b : BindingNotifyRestricted) : String :=
  let optRoot := match b.callbackRoot with
    | some r => [s!"callback-root=\"{r.print}\""] | none => []
  let optPfx := match b.callbackUriPrefix with
    | some p => [s!"callback-uri-prefix=\"{p}\""] | none => []
  String.intercalate "; " ("true" :: optRoot ++ optPfx)

/-- Parse a `3gpp-Sbi-Binding-Indication-Notify-Restricted` header value. -/
def BindingNotifyRestricted.parse (s : String) : Option BindingNotifyRestricted :=
  let parts := (splitOutsideQuotes ';' s).filterMap fun p =>
    let t := trimOWS p
    if t.isEmpty then none else some t
  match parts with
  | "true" :: rest =>
    let rec go (ps : List String) (root : Option CallbackRoot)
        (pfx : Option String) : Option BindingNotifyRestricted :=
      match ps with
      | [] => some { callbackRoot := root, callbackUriPrefix := pfx }
      | p :: tail =>
        match splitKeyValue p with
        | some ("callback-root", v) =>
          match CallbackRoot.parse v with
          | some r => go tail (some r) pfx
          | none => none
        | some ("callback-uri-prefix", v) =>
          let u := unquote v
          if isValidPathAbsolute u then go tail root (some u) else none
        | _ => none
    go rest none none
  | _ => none

/-! ## Clause 5.2.4: HTTP error handling -/

/-- HTTP/2 error handling capabilities mandated by clause 5.2.4 (RFC 9113 clause 5.4). -/
@[req "REQ-29500-5.2.4-001"]
structure Http2ErrorCaps where
  /-- Supports HTTP/2 connection error handling (RFC 9113 clause 5.4.1). -/
  supportsConnectionError : Bool := true
  /-- Supports HTTP/2 stream error handling (RFC 9113 clause 5.4.2). -/
  supportsStreamError : Bool := true
  deriving DecidableEq, Repr

/-- Check that an HTTP/2 endpoint satisfies clause 5.2.4 error handling requirements. -/
@[req "REQ-29500-5.2.4-001"]
def checkHttp2ErrorCaps (caps : Http2ErrorCaps) : Bool :=
  caps.supportsConnectionError && caps.supportsStreamError

/-! ## Clause 5.2.5: HTTP/2 server push -/

/-- HTTP/2 Server Push configuration on a producer/consumer pair (clause 5.2.5). -/
@[req "REQ-29500-5.2.5-001" "REQ-29500-5.2.5-002"]
structure ServerPushSettings where
  /-- Whether the NF Service Producer supports HTTP/2 Server Push (RFC 9113 clause 8.4). -/
  producerSupportsPush : Bool := false
  /-- Consumer's `SETTINGS_ENABLE_PUSH` flag (`false` means `0`). -/
  settingsEnablePush : Bool := false
  deriving DecidableEq, Repr

/-- Whether the producer may proactively push a resource to the consumer. -/
@[req "REQ-29500-5.2.5-001" "REQ-29500-5.2.5-002"]
def canServerPush (s : ServerPushSettings) : Bool :=
  s.producerSupportsPush && s.settingsEnablePush

/-- Disable HTTP/2 Server Push by setting `SETTINGS_ENABLE_PUSH` to `0`. -/
@[req "REQ-29500-5.2.5-002"]
def disableServerPush (s : ServerPushSettings) : ServerPushSettings :=
  { s with settingsEnablePush := false }

/-- Disabling `SETTINGS_ENABLE_PUSH` prevents server push regardless of producer support. -/
@[req "REQ-29500-5.2.5-002"]
theorem disableServerPush_prevents_push (s : ServerPushSettings) :
    canServerPush (disableServerPush s) = false := by
  simp [canServerPush, disableServerPush]

/-! ## Clause 5.2.6: HTTP/2 connection management -/

/-- Minimum allowed interval between HTTP/2 PING frames on each path, in seconds. -/
@[req "REQ-29500-5.2.6-012"]
def minPingIntervalSec : Nat := 60

/-- HTTP/2 GOAWAY `NO_ERROR` error code (`0x0`). -/
@[req "REQ-29500-5.2.6-005"]
def goawayNoErrorCode : Nat := 0

/-- Lifecycle state of a single HTTP/2 connection. -/
inductive Http2ConnState where
  | open
  | draining (lastStreamId : Nat) (errorCode : Nat)
  | closed
  | failed
  deriving DecidableEq, Repr

/-- Model of a single HTTP/2 connection towards a peer endpoint. -/
structure Http2Conn where
  /-- Local connection identifier. -/
  id : Nat
  /-- Next stream ID to allocate on this connection. -/
  nextStreamId : Nat
  /-- Maximum allowed stream ID (RFC 9113: `2^31 - 1`). -/
  maxStreamId : Nat := 2147483647
  /-- Connection lifecycle state. -/
  state : Http2ConnState := .open
  /-- Stream IDs currently in progress. -/
  activeStreams : List Nat := []
  /-- Timestamp in seconds when the last PING frame was sent on this path. -/
  lastPingSentSec : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether stream IDs on `c` are exhausted. -/
def Http2Conn.isStreamExhausted (c : Http2Conn) : Bool :=
  c.nextStreamId > c.maxStreamId

/-- Initiate graceful shutdown of an HTTP/2 connection by sending GOAWAY with `NO_ERROR (0x0)`. -/
@[req "REQ-29500-5.2.6-005"]
def initiateGracefulShutdown (c : Http2Conn) (lastStreamId : Nat) : Http2Conn :=
  { c with state := .draining lastStreamId goawayNoErrorCode }

/-- Whether a draining connection should remain open because in-progress streams with
ID `≤ lastStreamId` have not completed yet (clause 5.2.6). -/
@[req "REQ-29500-5.2.6-006"]
def mustRemainOpenWhileDraining (c : Http2Conn) : Bool :=
  match c.state with
  | .draining lastId _ => c.activeStreams.any (· ≤ lastId)
  | _ => false

/-- Check whether sending a PING frame at `nowSec` is permitted (clause 5.2.6):
* clients shall support sending PING;
* servers may send PING when enabled;
* interval between PING frames on the same path must be at least 60 s. -/
@[req "REQ-29500-5.2.6-007" "REQ-29500-5.2.6-008" "REQ-29500-5.2.6-010" "REQ-29500-5.2.6-012"]
def canSendPing (isClient serverPingEnabled : Bool) (lastSentSec : Option Nat)
    (nowSec : Nat) : Bool :=
  let roleOk := isClient || serverPingEnabled
  let rateOk :=
    match lastSentSec with
    | none => true
    | some last => nowSec ≥ last + minPingIntervalSec
  roleOk && rateOk

/-- Action on a received PING frame (RFC 9113 clause 6.7). -/
@[req "REQ-29500-5.2.6-009"]
def respondToPing (isAck : Bool) : Bool :=
  !isAck

/-- Server handling of a detected connection failure (RFC 9113 clause 5.4.1). -/
@[req "REQ-29500-5.2.6-011"]
def handleServerConnFailure (c : Http2Conn) : Http2Conn :=
  { c with state := .failed }

/-- Connection pool capabilities and status for an HTTP/2 endpoint towards one peer. -/
structure Http2PeerPool where
  /-- Peer host derived from the target URI. -/
  peerHost : String
  /-- Peer port. -/
  peerPort : Nat
  /-- Supports RFC 9113 clause 8.1 HTTP request/response exchange. -/
  supportsReqRespExchange : Bool := true
  /-- Maximum concurrent HTTP/2 connections supported towards this peer (must be `≥ 2`). -/
  maxConnsSupported : Nat := 2
  /-- Supports responding to PING frames per RFC 9113 clause 6.7. -/
  supportsPingResponse : Bool := true
  /-- Operator-configured PING interval in seconds (must be `≥ 60` when set). -/
  pingIntervalPolicySec : Option Nat := some 60
  /-- Active connections currently maintained towards this peer. -/
  conns : List Http2Conn := []
  deriving DecidableEq, Repr

/-- Violations of clause 5.2.6 connection management requirements. -/
inductive ConnMgmtViolation where
  | missingReqRespExchange
  | fewerThanTwoConnectionsSupported
  | missingPingResponseSupport
  | pingIntervalTooShort (sec : Nat)
  | allConnectionsStreamExhausted
  | exhaustedConnWithoutReplacement
  deriving DecidableEq, Repr

/-- Check HTTP/2 request/response exchange and PING policy on a peer connection pool. -/
@[req "REQ-29500-5.2.6-001" "REQ-29500-5.2.6-009"
  "REQ-29500-5.2.6-010" "REQ-29500-5.2.6-012"]
def checkConnPoolExchangeAndPing (pool : Http2PeerPool) : List ConnMgmtViolation :=
  let vExch := if pool.supportsReqRespExchange then [] else [.missingReqRespExchange]
  let vPingResp := if pool.supportsPingResponse then [] else [.missingPingResponseSupport]
  let vPingInt :=
    match pool.pingIntervalPolicySec with
    | some sec => if sec ≥ minPingIntervalSec then [] else [.pingIntervalTooShort sec]
    | none => []
  vExch ++ vPingResp ++ vPingInt

/-- Check multiple-connection support and stream-ID exhaustion handling. -/
@[req "REQ-29500-5.2.6-002" "REQ-29500-5.2.6-003" "REQ-29500-5.2.6-004"]
def checkConnPoolConnections (pool : Http2PeerPool) : List ConnMgmtViolation :=
  let vMulti := if pool.maxConnsSupported ≥ 2 then [] else [.fewerThanTwoConnectionsSupported]
  let openConns := pool.conns.filter (·.state == .open)
  let anyExhausted := openConns.any (·.isStreamExhausted)
  let anyFresh := openConns.any (fun c => !c.isStreamExhausted)
  let vExhaust :=
    if !openConns.isEmpty && !anyFresh then [.allConnectionsStreamExhausted]
    else if anyExhausted && !anyFresh then [.exhaustedConnWithoutReplacement]
    else []
  vMulti ++ vExhaust

/-- Check an HTTP/2 peer connection pool against clause 5.2.6. -/
def checkConnPool (pool : Http2PeerPool) : List ConnMgmtViolation :=
  checkConnPoolExchangeAndPing pool ++ checkConnPoolConnections pool

/-- PING frames can never be sent less than 60 seconds after the previous PING on the same path. -/
@[req "REQ-29500-5.2.6-012"]
theorem canSendPing_respects_60s (isClient serverPingEnabled : Bool) (last now : Nat)
    (h : now < last + 60) :
    canSendPing isClient serverPingEnabled (some last) now = false := by
  have hFalse : (now ≥ last + minPingIntervalSec) = false := by
    simp [minPingIntervalSec]
    omega
  simp [canSendPing, hFalse]

/-- Graceful shutdown always sets the GOAWAY error code to `NO_ERROR (0x0)`. -/
@[req "REQ-29500-5.2.6-005"]
theorem initiateGracefulShutdown_no_error (c : Http2Conn) (lastId : Nat) :
    (initiateGracefulShutdown c lastId).state = .draining lastId 0 := rfl

/-! ## Clause 5.2.8: HTTP/2 request retries and idempotency keys -/

/-- Whether an HTTP method is idempotent (RFC 9110 clause 9.2.2). -/
@[req "REQ-29500-5.2.8-001" "REQ-29500-5.2.8-002" "REQ-29500-5.2.8-003"]
def HttpMethod.isIdempotent : HttpMethod → Bool
  | .get | .put | .delete | .options => true
  | .post | .patch => false

/-- Whether an HTTP method is safe (RFC 9110 clause 9.2.1). -/
def HttpMethod.isSafe : HttpMethod → Bool
  | .get | .options => true
  | .post | .put | .patch | .delete => false

/-- Evidence that an HTTP/2 request was definitely not processed by the server (clause 5.2.8). -/
@[req "REQ-29500-5.2.8-005"]
inductive UnprocessedEvidence where
  | none
  | goawayStreamAbove (streamId lastStreamId : Nat)
  | rstRefusedStream
  deriving DecidableEq, Repr

/-- Whether `ev` proves the request was not processed before failing. -/
@[req "REQ-29500-5.2.8-005"]
def UnprocessedEvidence.isUnprocessed : UnprocessedEvidence → Bool
  | .none => false
  | .goawayStreamAbove sid lastId => sid > lastId
  | .rstRefusedStream => true

/-- Context for deciding whether and where to retry an HTTP/2 request (clause 5.2.8). -/
structure RetryContext where
  /-- HTTP method of the request. -/
  method : HttpMethod
  /-- Number of retries already attempted. -/
  retriesDone : Nat := 0
  /-- Configured maximum number of retries. -/
  maxRetries : Nat := 3
  /-- Whether the initial server is overloaded. -/
  initialServerOverloaded : Bool := false
  /-- Whether all candidate servers are overloaded (general overload). -/
  allServersOverloaded : Bool := false
  /-- Whether an alternative server is available. -/
  alternativeAvailable : Bool := false
  /-- Whether the request carries `3gpp-Sbi-Retry-Info: no-retries`. -/
  retryInfoHeader : Option RetryInfo := none
  /-- Evidence that a non-idempotent request was not processed by the server. -/
  unprocessed : UnprocessedEvidence := .none
  /-- Whether conditional request headers protect a non-idempotent retry (RFC 9110). -/
  usesConditionalHeaders : Bool := false
  /-- Whether an idempotency key is carried for duplicate detection. -/
  hasIdempotencyKey : Bool := false
  /-- Whether an API-specific reconciliation mechanism is available after TCP failure. -/
  hasApiReconciliation : Bool := false
  deriving DecidableEq, Repr

/-- Outcome of the client retry policy (clause 5.2.8). -/
inductive RetryDecision where
  | retrySameServer
  | retryAlternativeServer
  | doNotRetry
  deriving DecidableEq, Repr

/-- Whether retrying the request in `ctx` is safe (idempotent, unprocessed, conditional,
protected by an idempotency key, or backed by API reconciliation). -/
@[req "REQ-29500-5.2.8-002" "REQ-29500-5.2.8-003"
  "REQ-29500-5.2.8-004" "REQ-29500-5.2.8-005"]
def isRetrySafe (ctx : RetryContext) : Bool :=
  ctx.method.isIdempotent ||
  ctx.unprocessed.isUnprocessed ||
  ctx.usesConditionalHeaders ||
  ctx.hasIdempotencyKey ||
  ctx.hasApiReconciliation

/-- Compute the HTTP/2 retry decision according to clause 5.2.8. -/
@[req "REQ-29500-5.2.8-006" "REQ-29500-5.2.8-007"
  "REQ-29500-5.2.8-008" "REQ-29500-5.2.8-009"]
def decideRetry (ctx : RetryContext) : RetryDecision :=
  if ctx.allServersOverloaded then .doNotRetry
  else if !scpMayRetry ctx.retryInfoHeader then .doNotRetry
  else if ctx.retriesDone ≥ ctx.maxRetries then .doNotRetry
  else if !isRetrySafe ctx then .doNotRetry
  else if ctx.initialServerOverloaded && ctx.alternativeAvailable then .retryAlternativeServer
  else .retrySameServer

/-- Retries are always disabled during general overload (all candidate servers overloaded). -/
@[req "REQ-29500-5.2.8-009"]
theorem decideRetry_general_overload (ctx : RetryContext)
    (h : ctx.allServersOverloaded = true) :
    decideRetry ctx = .doNotRetry := by
  simp [decideRetry, h]

/-- Retries stop once the configured retry limit is reached. -/
@[req "REQ-29500-5.2.8-007"]
theorem decideRetry_limit_reached (ctx : RetryContext)
    (h : ctx.retriesDone ≥ ctx.maxRetries) :
    decideRetry ctx = .doNotRetry := by
  unfold decideRetry
  split
  · rfl
  · split
    · rfl
    · simp

/-- Client idempotency-key compliance check (clause 5.2.8):
* non-idempotent initial request shall carry a fresh key not in `usedKeys`;
* retry of the same request shall reuse the exact same key as the initial attempt. -/
@[req "REQ-29500-5.2.8-010" "REQ-29500-5.2.8-011"
  "REQ-29500-5.2.8-012" "REQ-29500-5.2.8-015"]
def checkClientIdempotency (method : HttpMethod) (isRetry : Bool)
    (originalKey? currentKey? : Option String) (usedKeys : List String) : Bool :=
  if method.isIdempotent then true
  else if isRetry then
    match originalKey?, currentKey? with
    | some k1, some k2 => k1 == k2
    | _, _ => false
  else
    match currentKey? with
    | some k => !k.isEmpty && !usedKeys.contains k
    | none => false

/-- SCP forwarding rule for `idempotency-key`: forward unmodified regardless of target
(re)selection (clause 5.2.8). -/
@[req "REQ-29500-5.2.8-014"]
def scpForwardIdempotencyKey (incoming : RequestInfo) (_reselectedTarget : Bool)
    (outgoing : RequestInfo) : Bool :=
  incoming.idempotencyKey? == outgoing.idempotencyKey?

/-- Entry stored by an HTTP/2 server for optional duplicate-request detection (clause 5.2.8). -/
structure IdempotencyEntry where
  /-- Idempotency key received from the client. -/
  key : String
  /-- Timestamp in seconds when the key was recorded. -/
  recordedAtSec : Nat
  /-- Stored response status code for replaying on duplicate requests. -/
  responseStatus : Nat
  deriving DecidableEq, Repr

/-- Server duplicate lookup respecting the operator-configurable expiry timer (clause 5.2.8). -/
@[req "REQ-29500-5.2.8-013" "REQ-29500-5.2.8-016"]
def serverLookupIdempotency (table : List IdempotencyEntry) (key : String)
    (nowSec expirySec : Nat) : Option Nat :=
  table.findSome? fun e =>
    if e.key == key && nowSec < e.recordedAtSec + expirySec then some e.responseStatus
    else none

/-! ## Clause 5.2.9: Handling of unsupported query parameters -/

/-- `ProblemDetails` payload extended with `supportedFeatures` for clause 5.2.9 rejections. -/
@[req "REQ-29500-5.2.9-004" "REQ-29500-5.2.9-005" "REQ-29500-5.2.9-006"]
structure UnsupportedQueryProblem where
  /-- Standard `ProblemDetails` fields (`status = 400`, `cause = "INVALID_QUERY_PARAM"`). -/
  problem : ProblemDetails
  /-- Optional `supportedFeatures` hex bitmask supported by the NF Service Producer. -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- Action taken by an NF Service Producer upon receiving unsupported query parameters. -/
inductive UnsupportedQueryAction where
  /-- Ignore unsupported query parameters and process the remaining request. -/
  | ignoreAndProcess
  /-- Reject with HTTP 400 Bad Request and `INVALID_QUERY_PARAM` problem details. -/
  | reject (response : HttpResponse) (body : UnsupportedQueryProblem)
  deriving DecidableEq, Repr

/-- Handle unsupported query parameters according to clause 5.2.9:
* safe methods (`GET`, `OPTIONS`): ignore unless `rejectSafe` applies (e.g. huge response);
* non-safe methods (`POST`, `PUT`, `PATCH`, `DELETE`): reject with 400 `INVALID_QUERY_PARAM`. -/
@[req "REQ-29500-5.2.9-001" "REQ-29500-5.2.9-002" "REQ-29500-5.2.9-003"]
def handleUnsupportedQueryParams (method : HttpMethod) (unsupportedParams : List String)
    (supportedFeatures : Option String := none) (rejectSafe : Bool := false) :
    UnsupportedQueryAction :=
  if unsupportedParams.isEmpty then .ignoreAndProcess
  else if method.isSafe && !rejectSafe then .ignoreAndProcess
  else
    let resp : HttpResponse :=
      { status := 400
        headers := [{ name := "Content-Type", value := MediaType.problemJson.toString }]
        bodyMediaType := some .problemJson }
    let body : UnsupportedQueryProblem :=
      { problem :=
          { status := some 400
            cause := some "INVALID_QUERY_PARAM"
            invalidParams := FiveGLean.TS29571.InvalidParam.ofNames unsupportedParams }
        supportedFeatures }
    .reject resp body

/-- Non-safe HTTP methods with at least one unsupported query parameter are always rejected
with HTTP 400 and `cause = "INVALID_QUERY_PARAM"`. -/
@[req "REQ-29500-5.2.9-003" "REQ-29500-5.2.9-004" "REQ-29500-5.2.9-005"]
theorem handleUnsupportedQueryParams_nonsafe_rejects (method : HttpMethod)
    (params : List String) (sf : Option String) (rejectSafe : Bool)
    (hNonEmpty : params ≠ []) (hNonSafe : method.isSafe = false) :
    ∃ resp body,
      handleUnsupportedQueryParams method params sf rejectSafe = .reject resp body ∧
      resp.status = 400 ∧
      body.problem.cause = some "INVALID_QUERY_PARAM" ∧
      body.problem.invalidParamNames = params := by
  have hEmpty : params.isEmpty = false := by cases params <;> simp_all
  simp only [handleUnsupportedQueryParams, hEmpty, hNonSafe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl, rfl, rfl,
    FiveGLean.TS29571.ProblemDetails.invalidParamNames_ofNames _ _ rfl⟩

/-! ## Clause 5.2.10: URL Encoding of data (with round-trip proofs) -/

/-- Bytes required to be percent-encoded in URI components (clause 5.2.10.2, including
RFC 3986 reserved characters `! # $ & ' ( ) * + , / : ; = ? @ [ ]` plus `" % { }`). -/
@[req "REQ-29500-5.2.10.1-001" "REQ-29500-5.2.10.2-001"
  "REQ-29500-5.2.10.2-018" "REQ-29500-5.2.10.2-027"]
def uriComponentReservedBytes : List UInt8 :=
  [ 0x21 -- !
  , 0x23 -- #
  , 0x24 -- $
  , 0x26 -- &
  , 0x27 -- '
  , 0x28 -- (
  , 0x29 -- )
  , 0x2A -- *
  , 0x2B -- +
  , 0x2C -- ,
  , 0x2F -- /
  , 0x3A -- :
  , 0x3B -- ;
  , 0x3D -- =
  , 0x3F -- ?
  , 0x40 -- @
  , 0x5B -- [
  , 0x5D -- ]
  , 0x22 -- "
  , 0x25 -- %
  , 0x7B -- {
  , 0x7D -- }
  ]

/-- Bytes required to be percent-encoded in `application/x-www-form-urlencoded` bodies
(clause 5.2.10.3: RFC 1738 reserved `& / : ; = ? @`, extra `" % , [ ] { }`, plus `+`
per the permission in 5.2.10.3 so `+` unambiguously decodes as space). -/
@[req "REQ-29500-5.2.10.1-002" "REQ-29500-5.2.10.3-001"
  "REQ-29500-5.2.10.3-002" "REQ-29500-5.2.10.3-010"]
def formUrlEncodedReservedBytes : List UInt8 :=
  [ 0x26 -- &
  , 0x2F -- /
  , 0x3A -- :
  , 0x3B -- ;
  , 0x3D -- =
  , 0x3F -- ?
  , 0x40 -- @
  , 0x22 -- "
  , 0x25 -- %
  , 0x2C -- ,
  , 0x5B -- [
  , 0x5D -- ]
  , 0x7B -- {
  , 0x7D -- }
  , 0x2B -- + (allowed by 5.2.10.3 to guarantee lossless decoding with space -> '+')
  ]

/-- Whether a byte should be percent-encoded in a URI component (clause 5.2.10.2). -/
@[req "REQ-29500-5.2.10.2-025"]
def isUriComponentEncoded (b : UInt8) : Bool :=
  uriComponentReservedBytes.contains b || b.toNat < 0x20 || b.toNat ≥ 0x7F

/-- Whether a byte should be percent-encoded in a form-urlencoded body (clause 5.2.10.3). -/
@[req "REQ-29500-5.2.10.3-018"]
def isFormUrlEncoded (b : UInt8) : Bool :=
  formUrlEncodedReservedBytes.contains b || b.toNat < 0x20 || b.toNat ≥ 0x7F

/-- Percent-encode a single byte as `['%', hi, lo]` using uppercase hex digits. -/
def percentEncodeByte (b : UInt8) : List Char :=
  ['%', hexCharOfNat (b.toNat / 16), hexCharOfNat (b.toNat % 16)]

/-- Percent-encode a list of bytes into characters.
If `spaceAsPlus` is `true`, `0x20` is emitted as `'+'`; otherwise it is emitted as `"%20"`. -/
@[req "REQ-29500-5.2.10.2-023" "REQ-29500-5.2.10.3-009"]
def percentEncodeBytes (shouldEncode : UInt8 → Bool) (spaceAsPlus : Bool) :
    List UInt8 → List Char
  | [] => []
  | b :: rest =>
    let head :=
      if b == 0x20 then
        if spaceAsPlus then ['+'] else ['%', '2', '0']
      else if shouldEncode b then
        percentEncodeByte b
      else
        [Char.ofNat b.toNat]
    head ++ percentEncodeBytes shouldEncode spaceAsPlus rest

/-- Percent-decode a list of characters back into bytes (RFC 3986 section 2.4).
If `plusAsSpace` is `true`, `'+'` decodes to `0x20`. -/
@[req "REQ-29500-5.2.10.2-026"]
def percentDecodeBytes (plusAsSpace : Bool) : List Char → Option (List UInt8)
  | [] => some []
  | '%' :: h :: l :: rest =>
    match hexValOfChar h, hexValOfChar l, percentDecodeBytes plusAsSpace rest with
    | some hv, some lv, some bs => some ((hv * 16 + lv).toUInt8 :: bs)
    | _, _, _ => none
  | '%' :: _ => none
  | c :: rest =>
    let b := if plusAsSpace && c == '+' then (0x20 : UInt8) else c.toNat.toUInt8
    (percentDecodeBytes plusAsSpace rest).map (b :: ·)

/-- Helper lemma: `(Char.ofNat b.toNat).toNat.toUInt8 = b`. -/
private theorem charOfNat_toUInt8 (b : UInt8) :
    (Char.ofNat b.toNat).toNat.toUInt8 = b := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hvalid : b.toNat.isValidChar := by
    unfold Nat.isValidChar
    left
    omega
  have hToNat : (Char.ofNat b.toNat).toNat = b.toNat := by
    unfold Char.ofNat Char.ofNatAux Char.toNat
    simp only [hvalid, ↓reduceDIte]
    rfl
  rw [hToNat]
  exact UInt8.ofNat_toNat

/-- Helper lemma: `(Char.ofNat b.toNat) ≠ '%'` when `b ≠ 0x25`. -/
private theorem charOfNat_ne_pct (b : UInt8) (h : b ≠ 0x25) :
    Char.ofNat b.toNat ≠ '%' := by
  intro heq
  apply h
  have := congrArg (fun c => c.toNat.toUInt8) heq
  simpa [charOfNat_toUInt8] using this

/-- Helper lemma: `(Char.ofNat b.toNat) ≠ '+'` when `b ≠ 0x2b`. -/
private theorem charOfNat_ne_plus (b : UInt8) (h : b ≠ 0x2b) :
    Char.ofNat b.toNat ≠ '+' := by
  intro heq
  apply h
  have := congrArg (fun c => c.toNat.toUInt8) heq
  simpa [charOfNat_toUInt8] using this

/-- Helper lemma: decoding a single encoded byte `percentEncodeByte b` recovers `b`. -/
private theorem percentDecodeBytes_encodeByte (plusAsSpace : Bool) (b : UInt8)
    (rest : List Char) :
    percentDecodeBytes plusAsSpace (percentEncodeByte b ++ rest) =
      (percentDecodeBytes plusAsSpace rest).map (b :: ·) := by
  have hLt : b.toNat < 256 := b.toBitVec.isLt
  have hDiv : b.toNat / 16 < 16 := by omega
  have hMod : b.toNat % 16 < 16 := by omega
  unfold percentEncodeByte
  simp only [List.cons_append, List.nil_append, percentDecodeBytes]
  rw [hexValOfChar_hexCharOfNat _ hDiv, hexValOfChar_hexCharOfNat _ hMod]
  have hRec : (b.toNat / 16 * 16 + b.toNat % 16).toUInt8 = b := by
    have hEq : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
    rw [hEq]
    exact UInt8.ofNat_toNat
  cases percentDecodeBytes plusAsSpace rest <;> simp [hRec]

/-- Helper lemma: decoding a non-`'%'` leading character steps past that character. -/
private theorem percentDecodeBytes_cons_ne_pct (plusAsSpace : Bool) (c : Char) (rest : List Char)
    (h : c ≠ '%') :
    percentDecodeBytes plusAsSpace (c :: rest) =
      (percentDecodeBytes plusAsSpace rest).map
        ((if plusAsSpace && c == '+' then (0x20 : UInt8) else c.toNat.toUInt8) :: ·) := by
  cases rest with
  | nil =>
    rw [percentDecodeBytes.eq_def]
    split <;> simp_all [percentDecodeBytes]
  | cons c2 rest2 =>
    rw [percentDecodeBytes.eq_def]
    split <;> simp_all

/-- Unconditional round-trip theorem for percent-encoding and percent-decoding:
if `'%'` (0x25) is encoded, `'+'` (0x2B) is encoded whenever `plusAsSpace` is enabled,
and `plusAsSpace` is enabled whenever `spaceAsPlus` is enabled,
then decoding the encoded byte list recovers the original bytes exactly. -/
@[req "REQ-29500-5.2.10.2-023" "REQ-29500-5.2.10.2-026" "REQ-29500-5.2.10.3-009"]
theorem percentDecodeBytes_percentEncodeBytes (shouldEncode : UInt8 → Bool)
    (spaceAsPlus plusAsSpace : Bool) (bs : List UInt8)
    (hPct : shouldEncode 0x25 = true)
    (hPlus : plusAsSpace = true → shouldEncode 0x2B = true)
    (hSpMode : spaceAsPlus = true → plusAsSpace = true) :
    percentDecodeBytes plusAsSpace (percentEncodeBytes shouldEncode spaceAsPlus bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold percentEncodeBytes
    by_cases hSp : b == 0x20
    · have hb : b = 0x20 := beq_iff_eq.mp hSp
      subst hb
      cases hsap : spaceAsPlus
      · simp only [hsap] at ih
        simp only [BEq.rfl, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
                   percentDecodeBytes]
        have h2 : hexValOfChar '2' = some 2 := by decide
        have h0 : hexValOfChar '0' = some 0 := by decide
        rw [h2, h0, ih]
        simp
      · have hpas := hSpMode hsap
        simp only [hsap, hpas] at ih
        simp only [BEq.rfl, ↓reduceIte, List.cons_append, List.nil_append]
        rw [hpas, percentDecodeBytes_cons_ne_pct true '+' _ (by decide), ih]
        simp
    · simp only [hSp, Bool.false_eq_true, ↓reduceIte]
      by_cases hEnc : shouldEncode b = true
      · simp only [hEnc, ↓reduceIte, percentDecodeBytes_encodeByte, ih, Option.map_some]
      · have hEncF : shouldEncode b = false := by
          cases h : shouldEncode b <;> simp_all
        have hNePct : b ≠ 0x25 := by
          intro hb; subst hb; simp [hPct] at hEncF
        have hCharNePct := charOfNat_ne_pct b hNePct
        simp only [hEncF, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        rw [percentDecodeBytes_cons_ne_pct plusAsSpace _ _ hCharNePct, ih, Option.map_some]
        cases hps : plusAsSpace
        · simp [charOfNat_toUInt8]
        · have hNePlus : b ≠ 0x2B := by
            intro hb; subst hb; have := hPlus hps; simp [this] at hEncF
          have hCharNePlus := charOfNat_ne_plus b hNePlus
          have hBeqFalse : (Char.ofNat b.toNat == '+') = false := beq_false_of_ne hCharNePlus
          simp [hBeqFalse, charOfNat_toUInt8]

/-- Round-trip theorem for URI component percent-encoding (clause 5.2.10.2, `%20` for space). -/
@[req "REQ-29500-5.2.10.2-026"]
theorem uriComponent_roundtrip (bs : List UInt8) :
    percentDecodeBytes true (percentEncodeBytes isUriComponentEncoded false bs) = some bs :=
  percentDecodeBytes_percentEncodeBytes isUriComponentEncoded false true bs
    (by decide) (fun _ => by decide) (fun h => by cases h)

/-- Round-trip theorem for `application/x-www-form-urlencoded` encoding (clause 5.2.10.3). -/
@[req "REQ-29500-5.2.10.3-001" "REQ-29500-5.2.10.3-009"]
theorem formUrlEncoded_roundtrip (bs : List UInt8) :
    percentDecodeBytes true (percentEncodeBytes isFormUrlEncoded true bs) = some bs :=
  percentDecodeBytes_percentEncodeBytes isFormUrlEncoded true true bs
    (by decide) (fun _ => by decide) (fun h => h)

/-- Encode a UTF-8 string as a URI component (clause 5.2.10.2, `%20` for space). -/
@[req "REQ-29500-5.2.10.2-001" "REQ-29500-5.2.10.2-023"]
def encodeUriComponent (s : String) : String :=
  String.ofList (percentEncodeBytes isUriComponentEncoded false s.toUTF8.toList)

/-- Encode a UTF-8 string using `application/x-www-form-urlencoded` rules (clause 5.2.10.3). -/
@[req "REQ-29500-5.2.10.3-001" "REQ-29500-5.2.10.3-009"]
def encodeFormUrlEncoded (s : String) : String :=
  String.ofList (percentEncodeBytes isFormUrlEncoded true s.toUTF8.toList)

/-- Decode a percent-encoded URI component string (RFC 3986 section 2.4). -/
@[req "REQ-29500-5.2.10.2-026"]
def decodeUriComponent (s : String) : Option String :=
  (percentDecodeBytes true s.toList).bind fun bs =>
    String.fromUTF8? ⟨bs.toArray⟩

/-- Decode an `application/x-www-form-urlencoded` string. -/
def decodeFormUrlEncoded (s : String) : Option String :=
  (percentDecodeBytes true s.toList).bind fun bs =>
    String.fromUTF8? ⟨bs.toArray⟩

/-- Encode an array-of-strings query parameter by percent-encoding each element
(including any embedded `,`) and joining with unescaped `,` delimiters (clause 5.2.10.2). -/
@[req "REQ-29500-5.2.10.2-024"]
def encodeStringArrayQueryParam (items : List String) : String :=
  String.intercalate "," (items.map encodeUriComponent)

/-- Every character in `uriComponentReservedBytes` is encoded by `isUriComponentEncoded`. -/
theorem uriComponentReservedBytes_all_encoded :
    uriComponentReservedBytes.all isUriComponentEncoded = true := by decide

/-- Every character in `formUrlEncodedReservedBytes` is encoded by `isFormUrlEncoded`. -/
theorem formUrlEncodedReservedBytes_all_encoded :
    formUrlEncodedReservedBytes.all isFormUrlEncoded = true := by decide

/-- URI component reserved bytes `!`, `#`, `$`, and `&` are percent-encoded. -/
@[req "REQ-29500-5.2.10.2-002" "REQ-29500-5.2.10.2-003"
  "REQ-29500-5.2.10.2-004" "REQ-29500-5.2.10.2-005"]
theorem uriComponentReservedBytes_group1 :
    ([0x21, 0x23, 0x24, 0x26].all isUriComponentEncoded) = true := by decide

/-- URI component reserved bytes `'`, `(`, `)`, and `+` are percent-encoded. -/
@[req "REQ-29500-5.2.10.2-006" "REQ-29500-5.2.10.2-007"
  "REQ-29500-5.2.10.2-008" "REQ-29500-5.2.10.2-009"]
theorem uriComponentReservedBytes_group2 :
    ([0x27, 0x28, 0x29, 0x2B].all isUriComponentEncoded) = true := by decide

/-- URI component reserved bytes `,`, `/`, `;`, and `=` are percent-encoded. -/
@[req "REQ-29500-5.2.10.2-010" "REQ-29500-5.2.10.2-011"
  "REQ-29500-5.2.10.2-012" "REQ-29500-5.2.10.2-013"]
theorem uriComponentReservedBytes_group3 :
    ([0x2C, 0x2F, 0x3B, 0x3D].all isUriComponentEncoded) = true := by decide

/-- URI component reserved bytes `?`, `@`, `[`, and `]` are percent-encoded. -/
@[req "REQ-29500-5.2.10.2-014" "REQ-29500-5.2.10.2-015"
  "REQ-29500-5.2.10.2-016" "REQ-29500-5.2.10.2-017"]
theorem uriComponentReservedBytes_group4 :
    ([0x3F, 0x40, 0x5B, 0x5D].all isUriComponentEncoded) = true := by decide

/-- URI component extra bytes `"`, `%`, `{`, and `}` are percent-encoded. -/
@[req "REQ-29500-5.2.10.2-019" "REQ-29500-5.2.10.2-020"
  "REQ-29500-5.2.10.2-021" "REQ-29500-5.2.10.2-022"]
theorem uriComponentReservedBytes_group5 :
    ([0x22, 0x25, 0x7B, 0x7D].all isUriComponentEncoded) = true := by decide

/-- Form-urlencoded reserved bytes `&`, `/`, `;`, and `=` are percent-encoded. -/
@[req "REQ-29500-5.2.10.3-003" "REQ-29500-5.2.10.3-004"
  "REQ-29500-5.2.10.3-005" "REQ-29500-5.2.10.3-006"]
theorem formUrlEncodedReservedBytes_group1 :
    ([0x26, 0x2F, 0x3B, 0x3D].all isFormUrlEncoded) = true := by decide

/-- Form-urlencoded reserved/extra bytes `?`, `@`, `"`, and `%` are percent-encoded. -/
@[req "REQ-29500-5.2.10.3-007" "REQ-29500-5.2.10.3-008"
  "REQ-29500-5.2.10.3-011" "REQ-29500-5.2.10.3-012"]
theorem formUrlEncodedReservedBytes_group2 :
    ([0x3F, 0x40, 0x22, 0x25].all isFormUrlEncoded) = true := by decide

/-- Form-urlencoded extra bytes `,`, `[`, `]`, and `{` are percent-encoded. -/
@[req "REQ-29500-5.2.10.3-013" "REQ-29500-5.2.10.3-014"
  "REQ-29500-5.2.10.3-015" "REQ-29500-5.2.10.3-016"]
theorem formUrlEncodedReservedBytes_group3 :
    ([0x2C, 0x5B, 0x5D, 0x7B].all isFormUrlEncoded) = true := by decide

/-- Form-urlencoded extra byte `}` is percent-encoded. -/
@[req "REQ-29500-5.2.10.3-017"]
theorem formUrlEncodedReservedBytes_group4 :
    isFormUrlEncoded 0x7D = true := by decide

end FiveGLean.TS29500
