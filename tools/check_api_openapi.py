#!/usr/bin/env python3
"""Compare the compiled API models with the OpenAPI files of the specifications.

The annex that holds the OpenAPI definitions "takes precedence when being discrepant to other
parts of the specification with respect to the encoding of information elements and methods", and
no generator of tools/ reads it. It is therefore an independent source for the models, most of
which are transcribed from the tables of the .docx.

The model side is read from the compiled Lean values (tools/DumpApiModels.lean), not from the
source text. For every operation table:

* ``operation``: the OpenAPI files have no operation with this method and URI (or, for a
  notification, with this method, request body and success status);
* ``status-extra``: the model answers with a status that the operation does not define;
* ``status-missing``: the operation defines a success, redirect or API specific error status that
  the model lacks (the error responses common to all APIs, TS 29.571, are not required);
* ``body`` and ``request``: another data type for a response or request body;
* ``query-extra`` and ``query-missing``: a query parameter that is not defined, or a required one
  that is left out.

For every resource URI written in an API module (``uri := "/..."``):

* ``resource``: no OpenAPI path of the specification is this URI or lies below it.

For every structure that models a data type:

* ``presence``: a required attribute modelled ``Option``, or an optional one modelled as
  mandatory, according to the OpenAPI file alone (check_api_types.py also accepts the table);
* ``type``: a field whose type models another data type than the attribute has;
* ``kind``: an array, boolean or integer attribute modelled as something else.

Findings that are correct are listed, with the reason, in tools/api_openapi_allow.txt. The tool
exits with 1 when a finding is not listed. See docs/API_NAMES.md.

Usage: python3 -I tools/check_api_openapi.py --model build/api_model.jsonl [--report FILE]
(after fetch_specs.py and convert_specs.py; needs PyYAML, see tools/requirements-api.txt)
"""
import argparse
import collections
import json
import re
import sys
import zipfile
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_api_names as names  # noqa: E402
import check_api_types as apit  # noqa: E402
import openapi_fixes  # noqa: E402

ALLOW = Path(__file__).resolve().parent / "api_openapi_allow.txt"
Finding = collections.namedtuple("Finding", "ts check key detail")
# Words of a body notation of the tables that are not data types.
NOT_TYPES = {"n", "a", "na", "none", "array", "map", "rm"}


# -------------------------------------------------------------- OpenAPI side

class OpenApi:
    """The operations of the OpenAPI files of the API specifications."""

    def __init__(self):
        lock = {e["ts"]: e for e in json.loads(names.LOCK.read_text(encoding="utf-8"))}
        loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
        self.files, self.owner = {}, {}
        for ts in names.SPECS:
            with zipfile.ZipFile(names.ZIPS / lock[ts]["file"]) as z:
                for name in sorted(z.namelist()):
                    if name.endswith((".yaml", ".yml")):
                        text = z.read(name).decode("utf-8-sig").replace("\t", "  ")
                        base = name.split("/")[-1]
                        self.files[base] = yaml.load(text, Loader=loader)
                        self.owner[base] = ts
        self.operations = collections.defaultdict(list)
        for base, doc in self.files.items():
            servers = doc.get("servers") or [{}]
            api = re.sub(r"^\{apiRoot\}/", "", servers[0].get("url", "")).split("/")[0]
            for path, item in (doc.get("paths") or {}).items():
                self.add(base, api, path, item)

    def add(self, base, api, path, item):
        item, base = self.resolve(item, base)
        for method, node in item.items():
            if method not in names.METHODS:
                continue
            shared = (item.get("parameters") or []) + (node.get("parameters") or [])
            query = {}
            for p in shared:
                p, _ = self.resolve(p, base)
                if p.get("in") == "query":
                    query[p["name"]] = bool(p.get("required"))
            request, _ = self.resolve(node.get("requestBody") or {}, base)
            responses = {}
            for status, response in (node.get("responses") or {}).items():
                if not str(status).isdigit():
                    continue
                target = response.get("$ref", "") if isinstance(response, dict) else ""
                common = "TS29571_CommonData" in target or "TS29122_CommonData" in target
                body, where = self.resolve(response, base)
                responses[int(status)] = (self.bodies(body, where), bool(body.get("content")),
                                          common)
            self.operations[self.owner[base]].append(dict(
                api=api, path=shape_of(path), method=method, query=query,
                request=self.bodies(request, base), has_request=bool(request.get("content")),
                responses=responses, file=base))
            for callback in (node.get("callbacks") or {}).values():
                callback, where = self.resolve(callback, base)
                for expression, inner in callback.items():
                    self.add(where, api, "{notification}" + expression.split("}")[-1], inner)

    def resolve(self, node, base):
        """Follows `$ref` to the referenced object and the file that holds it."""
        for _ in range(8):
            if not isinstance(node, dict) or "$ref" not in node:
                break
            file, _, pointer = node["$ref"].partition("#")
            base = file.split("/")[-1] or base
            target = self.files.get(base)
            if target is None:  # a file of a specification outside the checked set
                return {}, base
            for part in pointer.strip("/").split("/"):
                target = (target or {}).get(part.replace("~1", "/"))
            node = target
        return node or {}, base

    def bodies(self, node, base):
        """The names of the data types of a request or response body."""
        found = set()
        for media in (node.get("content") or {}).values():
            self.type_names(media.get("schema") or {}, found, 0)
        return found

    def type_names(self, schema, found, depth):
        if "$ref" in schema:
            found.add(schema["$ref"].split("/")[-1])
        elif depth < 4:
            for key in ("items", "additionalProperties"):
                if isinstance(schema.get(key), dict):
                    self.type_names(schema[key], found, depth + 1)
            for key in ("oneOf", "anyOf", "allOf"):
                for sub in schema.get(key) or []:
                    self.type_names(sub, found, depth + 1)
            for sub in (schema.get("properties") or {}).values():
                # multipart bodies: the JSON part names the data type
                if "multipart" in str(schema.get("description", "")) or "jsonData" in str(
                        list(schema.get("properties"))):
                    self.type_names(sub, found, depth + 1)


def shape_of(path):
    """A URI with the names of its variables removed."""
    return re.sub(r"\{[^}]*\}|<[^>]*>", "{}", path).rstrip("/") or "/"


# ---------------------------------------------------------------- Model side

CLAUSE = re.compile(r"(\d+(?:_\d+[A-Z]?)+)(?:_op)?$")
# The URI that a clause announces ("Resource URI: ..."), not one quoted in a table cell.
URI = re.compile(r"URI\b[^\n|<]{0,40}:\s*\{apiRoot\}\s*/\s*([^\s`|\"]+)")


class Clauses:
    """The resource URI that the text gives for the clause of an operation table."""

    def __init__(self):
        self.cache = {}

    def uri(self, ts, clause):
        parts = clause.split(".")
        folder = names.RAW / ts[:2] / ts.replace(".", "")
        for k in range(len(parts), max(2, len(parts) - 4), -1):
            prefix = ".".join(parts[:k])
            for suffix in ("", ".1", ".2"):
                uri = self.first(folder / f"{prefix}{suffix}.md")
                if uri:
                    return uri
        return None

    def first(self, path):
        if path not in self.cache:
            found = None
            if path.exists():
                text = path.read_text(encoding="utf-8")
                text = re.sub(r"\\([_<>{}\[\]])", r"\1", text).replace("**", "")
                # The URIs that the text writes differently, known and recorded.
                for wrong, right in openapi_fixes.FIXES.get(f"{path.parent.name[:2]}.{path.parent.name[2:]}", []):
                    if "/" in wrong:
                        text = text.replace(wrong.strip('"'), right.strip('"'))
                m = URI.search(text)
                if m:
                    segments = m[1].rstrip(".,;)").split("/")
                    if len(segments) >= 2 and re.match(r"v\d|<|\{api", segments[1]):
                        found = (segments[0], shape_of("/" + "/".join(segments[2:])))
            self.cache[path] = found
        return self.cache[path]


def load_model(path):
    operations, structures = [], []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        (structures if "struct" in row else operations).append(row)
    if not operations or not structures:
        sys.exit(f"check_api_openapi: {path} holds no model")
    return operations, structures


def ts_of(qualified):
    """`29.503` of `FiveGLean.TS29503.DataEe.x`, None outside the API specifications."""
    m = re.match(r"FiveGLean\.TS(\d\d)(\d+)\.", qualified + ".")
    ts = f"{m[1]}.{m[2]}" if m else None
    return ts if ts in names.SPECS else None


def body_names(text):
    """The data type names of a body notation such as `array(5GVnGroupConfiguration)`."""
    return {w for w in re.findall(r"\w+", text)
            if w.lower() not in NOT_TYPES and not w.isdigit()}


def lowered(names_):
    """Names compared without letter case: the tables differ from the files in it."""
    return {n.lower() for n in names_}


def compare(model, wanted):
    """The differences between an operation table and an OpenAPI operation:
    `[(check, key suffix, detail)]`."""
    out = []
    statuses = collections.defaultdict(set)
    unknown = set()
    for status, body in model["responses"]:
        if body == "?":
            unknown.add(status)
        statuses[status] |= body_names(body) if body != "?" else set()
    for status in sorted(set(statuses) - set(wanted["responses"])):
        out.append(("status-extra", str(status), "not a response of the operation"))
    for status, (types, has_body, common) in sorted(wanted["responses"].items()):
        if status not in statuses:
            if status < 400 or not common:
                out.append(("status-missing", str(status), "response of the operation"))
            continue
        have = statuses[status] - {"ProblemDetails"}
        want = types - {"ProblemDetails"}
        if status in unknown or common or status >= 300:
            continue
        if have and want and not lowered(have) & lowered(want):
            out.append(("body", str(status), f"{'/'.join(sorted(want))}, modelled "
                        f"{'/'.join(sorted(have))}"))
        elif want and not have:
            out.append(("body", str(status), f"{'/'.join(sorted(want))}, modelled without body"))
        elif have and not has_body:
            out.append(("body", str(status), f"no body, modelled {'/'.join(sorted(have))}"))
    asked = set().union(*(body_names(r) for r in model["request"]), set())
    if asked and wanted["request"] and not lowered(asked) & lowered(wanted["request"]):
        out.append(("request", "-", f"{'/'.join(sorted(wanted['request']))}, modelled "
                    f"{'/'.join(sorted(asked))}"))
    elif asked and not wanted["has_request"]:
        out.append(("request", "-", f"no request body, modelled {'/'.join(sorted(asked))}"))
    elif not asked and wanted["request"]:
        out.append(("request", "-", f"{'/'.join(sorted(wanted['request']))}, modelled without"))
    return out


def compare_query(model, wanted):
    given = set(model["query"])
    return ([("query-extra", q, "not a query parameter of the operation")
             for q in sorted(given - set(wanted["query"]))]
            + [("query-missing", q, "required query parameter")
               for q, required in sorted(wanted["query"].items()) if required and q not in given])


# Operation types that record no query parameters.
NO_QUERY = {"FiveGLean.TS29502.Api.Operation", "FiveGLean.TS29507.Api.Operation",
            "FiveGLean.TS29514.Api.Operation"}


def check_operations(api, clauses, operations, counts):
    for row in operations:
        ts = ts_of(row["decl"])
        if ts is None:
            continue
        model = row["v"]
        key = row["decl"].removeprefix("FiveGLean.")
        counts["operation tables"] += 1
        available = [o for o in api.operations[ts] if o["method"] == model["method"]]
        found = []
        uri = None
        if model["path"] is not None:
            path = model["path"]
            if path.startswith("{apiRoot}"):
                path = "/" + "/".join(path.split("/")[3:])
            path = shape_of(path)
            found = [o for o in available if o["path"] == path]
        else:
            # The clause of the table: from the name of the declaration or from its links.
            m = CLAUSE.search(row["decl"].split(".")[-1])
            stated = [m[1].replace("_", ".")] if m else []
            stated += sorted({r.rsplit("-", 2)[1] for r in row["reqs"]})
            for clause in stated:
                uri = clauses.uri(ts, clause)
                if uri:
                    break
            if uri:
                found = [o for o in available if (o["api"], o["path"]) == uri]
                # A custom operation lies below the resource whose URI the clause gives.
                asked = lowered(set().union(*(body_names(r) for r in model["request"]), set()))
                found += [o for o in available if o["api"] == uri[0] and asked & lowered(o["request"])
                          and o["path"].startswith(uri[1].rstrip("/") + "/")]
        # A table that carries its own URI must have it in the file: only the URI of a
        # notification, chosen by the consumer, is not compared.
        if not found and (model["path"] is None or model["path"].startswith("{")):
            # Notifications (their URI is chosen by the consumer) and custom operations whose
            # URI the text gives only in a table: the request body and the success statuses
            # identify the operation.
            success = {s for s, _ in model["responses"] if s < 300}
            asked = lowered(set().union(*(body_names(r) for r in model["request"]), set()))
            found = [o for o in available if asked and asked & lowered(o["request"])
                     and success == {s for s in o["responses"] if s < 300}]
        if not found:
            counts["operation tables not found"] += 1
            yield Finding(ts, "operation", key,
                          f"no {model['method'].upper()} {model['path'] or uri or '(no URI)'}")
            continue
        counts["operation tables compared"] += 1
        counts["statuses compared"] += len({s for s, _ in model["responses"]})
        query = row["type"] not in NO_QUERY
        best = min((compare(model, o) + (compare_query(model, o) if query else [])
                    for o in found), key=len)
        for check, suffix, detail in best:
            yield Finding(ts, check, f"{key}.{suffix}", detail)


def field_shape(t):
    """`(is Option, is List, full name of the base type)`."""
    opt = t["c"] == "Option"
    if opt:
        t = t["a"][0]
    lst = t["c"] in ("List", "Array")
    if lst:
        t = t["a"][0]
    return opt, lst, t["c"]


def check_structures(types, mapping, structures, counts):
    all_names = {s["struct"] for s in structures}

    def spec_name(full):
        """The data type that the Lean type `full` models."""
        ts = ts_of(full)
        short = full.split(".")[-1]
        name = mapping.get((ts, short), short)
        return name if full.startswith("FiveGLean.") and name in types.schemas else None

    def aliases(name, ts):
        """`name` and the types it stands for."""
        seen = [name]
        for n in seen:
            for node in types.lookup(n, ts)[:1]:
                refs = [node.get("$ref")] + [s.get("$ref") for k in ("allOf", "anyOf", "oneOf")
                                             for s in node.get(k) or []]
                seen += [r.split("/")[-1] for r in refs if r and r.split("/")[-1] not in seen]
        return set(seen)

    assert all_names
    for row in structures:
        ts = ts_of(row["struct"])
        if ts is None or row["module"].endswith("Tests"):
            continue
        struct = row["struct"].split(".")[-1]
        fields = [(f["name"], "", False) for f in row["fields"]]
        match = apit.matched_type(types, mapping, ts, row["module"], struct, fields)
        if not match:
            continue
        name, attrs, required = match
        counts["structures compared"] += 1
        by_norm = {apit.norm(a): a for a in attrs}
        for f in row["fields"]:
            attr = by_norm.get(apit.norm(f["name"]))
            if attr is None:
                continue
            counts["attributes compared"] += 1
            node = attrs[attr]
            key = f"{struct}.{f['name']}"
            opt, lst, base = field_shape(f["t"])
            kind, nullable = types.kind(node, ts)
            if attr in required and opt and not nullable:
                yield Finding(ts, "presence", key, f"required in {name}, modelled Option")
            if attr not in required and not (opt or lst or f.get("default") or base == "Bool"
                                             or "default" in node):
                yield Finding(ts, "presence", key, f"optional in {name}, modelled mandatory")
            scalar = {"Nat": "integer", "Int": "integer", "Bool": "boolean",
                      "String": "string"}.get(base)
            if not (kind == "array" and node.get("maxItems") == 1) \
                    and apit.kind_mismatch(kind, lst, scalar):
                yield Finding(ts, "kind", key, f"{kind} in {name}, modelled {base}")
            item = node.get("items") if node.get("type") == "array" else node
            ref = (item or {}).get("$ref", "").split("/")[-1]
            modelled = spec_name(base)
            own = {t for t, _ in types.schemas.get(modelled, ())}
            if ref and modelled and ref in types.schemas and own & {ts_of(base), *names.COMMON}:
                counts["field types compared"] += 1
                if not lowered(aliases(ref, ts)) & lowered(aliases(modelled, ts)):
                    yield Finding(ts, "type", key, f"{ref} in {name}, modelled {modelled}")


# A resource declaration of an API module.
RESOURCE = re.compile(r'\buri := "(/[^"]*)"')


def check_resources(api, counts):
    for folder in sorted((names.ROOT / "FiveGLean").glob("TS*")):
        ts = ts_of(f"FiveGLean.{folder.name}.x")
        if ts is None:
            continue
        paths = {o["path"] for o in api.operations[ts]}
        for source in sorted(folder.rglob("*.lean")):
            for match in RESOURCE.finditer(source.read_text(encoding="utf-8")):
                counts["resource URIs compared"] += 1
                shape = shape_of(match[1])
                if shape not in paths and not any(p.startswith(shape + "/") for p in paths):
                    yield Finding(ts, "resource", match[1], f"no such path ({source.name})")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--model", required=True, type=Path, help="output of DumpApiModels.lean")
    ap.add_argument("--report", type=Path, help="write every finding to this TSV file")
    args = ap.parse_args()
    api = OpenApi()
    types = apit.Types(apit.load_schemas())
    mapping = {(ts, lean): name for (ts, lean, name) in
               apit.read_table(apit.MAP, 3, "ts LeanType SpecType # reason")}
    operations, structures = load_model(args.model)
    counts = collections.Counter()
    findings = list(check_operations(api, Clauses(), operations, counts))
    findings += check_structures(types, mapping, structures, counts)
    findings += check_resources(api, counts)
    findings = sorted(set(findings))
    if args.report:
        args.report.write_text("".join("\t".join(f) + "\n" for f in findings), encoding="utf-8")
    allow = apit.read_table(ALLOW, 3, "ts check key # reason")
    # A presence that check_api_types.py already explains is not asked for twice.
    explained = {k for k in apit.read_table(apit.ALLOW, 3, "ts check key # reason")
                 if k[1] == "presence"}
    failures = [f for f in findings if (f.ts, f.check, f.key) not in allow
                and (f.ts, f.check, f.key) not in explained]
    for f in failures:
        print(f"{f.check} {f.key}: {f.detail} (TS {f.ts})")
    stale = set(allow) - {(f.ts, f.check, f.key) for f in findings}
    for key in sorted(stale):
        print(f"warning: unused exception: {' '.join(key)}")
    for name, value in sorted(counts.items()):
        print(f"{name}: {value}")
    print(f"check_api_openapi: {len(failures)} unexplained findings, "
          f"{len(allow) - len(stale)} exceptions used, {len(stale)} unused")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
