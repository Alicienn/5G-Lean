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


def extract(body):
    """(id, sentence) of every requirement of a one-clause specification."""
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "index.json").write_text(json.dumps({"ts": "99.999", "clauses": [
            {"clause": "5", "title": "Procedures", "kind": "", "file": "5.md"}]}), encoding="utf-8")
        (d / "5.md").write_text(body, encoding="utf-8")
        texts = {}
        _, reqs = e.process_ts(d, texts=texts)
    for r in reqs:
        assert r["sha256"] == hashlib.sha256(texts[r["id"]].encode("utf-8")).hexdigest()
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


if __name__ == "__main__":
    unittest.main()
