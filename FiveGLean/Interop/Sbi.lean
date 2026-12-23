/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Lean.Data.Json
import FiveGLean.Crypto.Bytes

/-!
# Reading the service based interface messages of a capture

A fixture line holds one HTTP/2 message as a JSON object with its method, path, status,
content type and body (hexadecimal). A `multipart/related` body carries a JSON part and the
NAS or NGAP containers (TS 29.502, TS 29.518).
-/

namespace FiveGLean.Interop.Sbi

open Lean (Json)

structure Message where
  method : String
  path : String
  status : String
  contentType : String
  body : List UInt8

def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

def parse (line : String) : Option Message :=
  match Json.parse line with
  | .ok j => some
      { method := str j "method", path := str j "path", status := str j "status"
        contentType := str j "type", body := FiveGLean.Crypto.hex (str j "body") }
  | .error _ => none

/-- The octets before the first occurrence of `sep`, and those after it. -/
def cut (sep bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  go [] bs
where
  go (seen : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
    | [] => none
    | b :: rest =>
      if sep.isPrefixOf (b :: rest) then some (seen.reverse, (b :: rest).drop sep.length)
      else go (b :: seen) rest

def utf8 (s : String) : List UInt8 := s.toUTF8.toList

/-- The parts of a multipart body: the header block and the content of each. -/
def splitParts (delim : List UInt8) : Nat → List UInt8 → List (List UInt8 × List UInt8)
  | 0, _ => []
  | fuel + 1, bs =>
    match cut (utf8 "\r\n\r\n") bs with
    | none => []
    | some (head, rest) =>
      match cut (utf8 "\r\n" ++ delim) rest with
      | none => []
      | some (content, rest') => (head, content) :: splitParts delim fuel rest'

/-- The `boundary` parameter of a content type. -/
def boundary (contentType : String) : Option String :=
  match contentType.splitOn "boundary=\"" with
  | [_, r] => (r.splitOn "\"").head?
  | _ => none

/-- The content of each part of a message, with its header block as text. A message that is not
multipart has one part, the whole body. -/
def Message.parts (m : Message) : List (String × List UInt8) :=
  match boundary m.contentType with
  | none => [(m.contentType, m.body)]
  | some b =>
    let delim := utf8 ("--" ++ b)
    (splitParts delim m.body.length m.body).map fun (head, content) =>
      (String.fromUTF8! (ByteArray.mk head.toArray), content)

/-- The JSON of a message: the whole body, or the JSON part of a multipart body. -/
def Message.json (m : Message) : Option Json :=
  let part := m.parts.find? fun p => (p.1.splitOn "application/json").length > 1 ||
    (p.1.splitOn "application/3gppHal+json").length > 1 ||
    (p.1.splitOn "application/problem+json").length > 1
  part.bind fun p => (Json.parse (String.fromUTF8! (ByteArray.mk p.2.toArray))).toOption

/-- The part whose header block names the media type `t`. -/
def Message.part (m : Message) (t : String) : Option (List UInt8) :=
  (m.parts.find? fun p => (p.1.splitOn t).length > 1).map (·.2)

/-- The value at a path of object keys. -/
def get (j : Json) : List String → Option Json
  | [] => some j
  | k :: ks => (j.getObjVal? k).toOption.bind (get · ks)

/-- The octets written in hexadecimal at a path of object keys. -/
def getHex (j : Json) (path : List String) : Option (List UInt8) :=
  (get j path).bind fun v => (v.getStr?).toOption.map FiveGLean.Crypto.hex

end FiveGLean.Interop.Sbi
