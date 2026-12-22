# SPDX-License-Identifier: Apache-2.0
"""Regression checks for missing, duplicated, wrapped and unauthorized reports."""
import importlib.util
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("audit_claims", HERE / "audit_claims.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
REPORT = (HERE.parent / "audit_artifacts/verify_axioms_output.txt").read_text(encoding="utf-8")


class ClaimChecks(unittest.TestCase):
    def test_inventory(self):
        audit.check_sources()
        records = audit.check_reports(REPORT)
        self.assertEqual(set(records), audit.EXPECTED)
        self.assertEqual(set(records[audit.PREFIX + audit.SELECTED[0]]), audit.PERMITTED)

    def test_empty(self):
        with self.assertRaises(ValueError):
            audit.check_reports("")

    def test_wrapped_unapproved(self):
        for bad in ("sorryAx", "Lean.ofReduceBool", "Test.custom"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                audit.check_reports(REPORT.replace("Quot.sound", "\n " + bad, 1))

    def test_missing_declaration(self):
        with self.assertRaises(ValueError):
            audit.check_reports(REPORT[:REPORT.rfind("'TorusReducible.")])

    def test_duplicate(self):
        with self.assertRaises(ValueError):
            audit.check_reports(REPORT + "\n" + REPORT)

    def test_unexpected_declaration(self):
        with self.assertRaises(ValueError):
            audit.check_reports(REPORT.replace("noLine27_unconditional", "merely_similar"))

    def test_unexpected_premise(self):
        source = (HERE.parent / "Solution.lean").read_text(encoding="utf-8")
        with self.assertRaises(ValueError):
            audit.signatures(source.replace("(hNo76 : NoPlane76)", "(hNo76 : True)", 1))
        with self.assertRaises(ValueError):
            audit.signatures(source.replace("theorem noPlane76_unconditional : NoPlane76 :=",
                                            "theorem noPlane76_unconditional (hNo76 : NoPlane76) : NoPlane76 :=", 1))


if __name__ == "__main__":
    unittest.main(verbosity=2)
