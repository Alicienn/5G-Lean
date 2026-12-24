#!/usr/bin/env python3
"""Tests of extract_reqs.py on made-up text (no specification needed).

Usage: python3 -I tools/test_extract_reqs.py
"""
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402


def extract(body, ts="99.999"):
    """(id, sentence) of every requirement of a one-clause specification."""
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "index.json").write_text(json.dumps({"ts": ts, "clauses": [
            {"clause": "5", "title": "Procedures", "kind": "", "file": "5.md"}]}), encoding="utf-8")
        (d / "5.md").write_text(body, encoding="utf-8")
        texts = {}
        _, reqs = e.process_ts(d, texts=texts)
    for r in reqs:
        hashed = texts[r["id"]]  # what is read has the literal characters the hash ignores
        if not any(x in body for x in ("*", "_", "`", "\\")):
            assert r["sha256"] == hashlib.sha256(hashed.encode("utf-8")).hexdigest()
    return [(r["id"].rsplit("-", 1)[1], texts[r["id"]]) for r in reqs]


class Normalise(unittest.TestCase):
    def test_escaped_names_are_kept(self):
        self.assertEqual(e.normalise(r"the \<msg-type\> field and the \<user_id\> element"),
                         "the <msg-type> field and the <user_id> element")

    def test_literal_xml_uri_and_comparisons_are_kept(self):
        for raw, want in [
            (r"see \<http://example.com/a\>.", "see <http://example.com/a>."),
            ("see <http://example.com/a>.", "see <http://example.com/a>."),
            (r"i \< N<sub>c</sub> and N \> 0", "i < Nc and N > 0"),
            ("if $a < b$ and $c > d$", "if $a < b$ and $c > d$"),
            (r"the \</xs:sequence\> tag", "the </xs:sequence> tag"),
        ]:
            self.assertEqual(e.normalise(raw), want)

    def test_html_is_removed(self):
        for raw, want in [
            ("H<sub>2</sub>O and x<sup>2</sup>", "H2O and x2"),
            ('<span class="mark">a</span> <a href="u">b</a><!-- --> c', "a b c"),
            ("<p><strong>d</strong></p><br />", "d"),
            (r"<td>\</td>", ""),  # a literal backslash before a real tag
            ("&lt;name&gt; element", "<name> element"),
        ]:
            self.assertEqual(e.normalise(raw), want)


class Literal(unittest.TestCase):
    def shown(self, line):
        return e.display(e.protect(line))

    def test_escaped_characters_are_read(self):
        for raw, want in [
            (r'":path" set with the value "\*"', '":path" set with the value "*"'),
            (r"add a \"\_links\" attribute", 'add a "_links" attribute'),
            (r"XRES\* and *emphasis* and **strong**", "XRES* and emphasis and strong"),
            (r"the \[NAS message\] and \<a_b\>", "the [NAS message] and <a_b>"),
        ]:
            self.assertEqual(self.shown(raw), want)

    def test_code_math_and_tables_are_read_as_written(self):
        for raw, want in [
            ("let $`f_{l}^{\\text{*}}`$ be", "let $f_{l}^{\\text{*}}$ be"),
            ("the `a*b` and ``_x``", "the a*b and _x"),
            ("<table>\n<td><p>'^\\d+*_$'</p></td>\n</table>", "'^\\d+*_$'"),
            ("``` math\nx_{1} \\\\\n```", "x_{1} \\\\"),
        ]:
            got = [e.display(u) for u in e.units(e.protect(raw))]
            self.assertIn(want, got)

    def test_the_hash_ignores_them(self):
        body = 'The value \\* shall be used. The *name* "\\_links" may be added.\n'
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "index.json").write_text(json.dumps({"ts": "99.999", "clauses": [
                {"clause": "5", "title": "Procedures", "kind": "", "file": "5.md"}]}), encoding="utf-8")
            (d / "5.md").write_text(body, encoding="utf-8")
            texts = {}
            _, reqs = e.process_ts(d, texts=texts)
        self.assertEqual([texts[r["id"]] for r in reqs],
                         ["The value * shall be used.", 'The name "_links" may be added.'])
        self.assertEqual([r["sha256"] for r in reqs],
                         [hashlib.sha256(s.encode("utf-8")).hexdigest()
                          for s in ["The value shall be used.", 'The name "links" may be added.']])


class Sentences(unittest.TestCase):
    def test_names_stay_with_their_sentence(self):
        unit = r"\<a\> shall be sent to the \<b\>. The \<c\> may be \<d\>"
        self.assertEqual(list(e.sentences(unit)),
                         ["<a> shall be sent to the <b>.", "The <c> may be <d>"])

    def test_name_after_a_list_mark(self):
        self.assertEqual(list(e.sentences(r"a\) \<msg-type\> field is set")),
                         ["<msg-type> field is set"])

    def test_splitting_is_the_one_of_the_legacy_text(self):
        for unit in [r"It is sent. \<x\> element shall follow. \<y\> Then it ends.",
                     r"- \<user_id\>_\<z\> fields; see e.g. \<t\>. Next one.",
                     r"1\) \<only-a-name\>"]:
            old = e.legacy_sentences(unit)
            new = list(e.sentences(unit))
            self.assertEqual(len(old), len(new))
            self.assertEqual("".join(new).count("<"), unit.count("\\<"))


class Identifiers(unittest.TestCase):
    def test_numbering_ignores_the_names(self):
        body = "\n".join([
            r"The document shall contain:",
            "",
            r"a\) \<first\> element;",
            "",
            r"b\) \<second\>; and",
            "",
            r"c\) a \<third\> element which may be empty.",
        ])
        with_names = extract(body)
        without = extract(body.replace(r"\<first\> ", "").replace(r"\<second\>", "")
                          .replace(r"\<third\> ", ""))
        self.assertEqual([n for n, _ in with_names], [n for n, _ in without])
        self.assertEqual([s for _, s in with_names], [
            "The document shall contain:", "<first> element;", "<second>; and",
            "a <third> element which may be empty."])


class NoContent(unittest.TestCase):
    def test_layout_is_not_a_requirement(self):
        for unit, sentence in [
            ("``` math", "math"),
            ("``` math", "ROW math"),
            (r"\end{bmatrix}$$", "end{bmatrix}$$"),
            (r"\end{pmatrix} \right\rceil$$", "end{pmatrix} rightrceil$$"),
            (r"\end{matrix}\begin{matrix}", "end{matrix}begin{matrix}"),
            (r"\vdots \\", "vdots \\"),
            ("ROW ; ; ...", "ROW ; ; ..."),
            ("... ; ...", "... ; ..."),
        ]:
            self.assertFalse(e.has_content(unit, sentence), unit)

    def test_values_and_fragments_are_kept(self):
        for unit, sentence in [
            (r"\frac{1}{2}\begin{bmatrix}", "frac{1}{2}begin{bmatrix}"),
            (r"j & - j \\", "j & - j \\"),
            (r"\end{bmatrix} = 0$, where $c$ is", "end{bmatrix} = 0$, where $c$ is"),
            ("end for", "end for"),
            ("ROW ; - ; ...", "ROW ; - ; ..."),
            ("= 0", "= 0"),
            ("math", "math"),
            ("ROW + ; -", "ROW + ; -"),
        ]:
            self.assertTrue(e.has_content(unit, sentence), unit)

    def test_skipped_entries_keep_their_number(self):
        body = "\n".join(["The value is x.", "", "``` math", "a = 1", "```", "", "It ends."])
        ts = sorted(e.DESCRIPTIVE)[0]
        self.assertEqual(extract(body, ts),
                         [("001", "The value is x."), ("003", "a = 1"), ("004", "It ends.")])


if __name__ == "__main__":
    unittest.main()
