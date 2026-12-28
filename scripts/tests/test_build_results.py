"""Exercise the catalogue CLI without Lean, network access or a docs build."""

from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/build_results.py"
ENTRY = """[[result]]
name = "Revenue"
source = "Fixture"
relationship = "Test case"
status = "merged"
declarations = ["MathEconLib.Auction.revenue"]
"""


class Catalogue(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.area = Path(temp.name) / "Auctions.toml"
        self.db = self.area.with_suffix(".db")
        db = sqlite3.connect(self.db)
        db.execute("""CREATE TABLE name_info (
            module_name TEXT NOT NULL, position INTEGER NOT NULL, kind TEXT,
            name TEXT NOT NULL, type BLOB NOT NULL, sorried INTEGER NOT NULL,
            render INTEGER NOT NULL, PRIMARY KEY (module_name, position))""")
        db.executemany("INSERT INTO name_info VALUES (?, ?, 'theorem', ?, X'', 0, ?)", [
            ("MathEconLib.Auction.Basic", 0, "MathEconLib.Auction.revenue", 1),
            ("MathEconLib.Auction.Basic", 1, "MathEconLib.Auction.hidden", 0),
            ("MathEconLibTest.Auction", 2, "MathEconLib.Auction.testOnly", 1),
        ])
        db.commit()
        db.close()

    def invoke(self, text, error=None):
        self.area.write_text(text, encoding="utf-8")
        result = subprocess.run(
            [sys.executable, SCRIPT, "--db", self.db, self.area],
            capture_output=True, text=True, check=False,
        )
        if error:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)
            self.assertEqual(result.stdout, "")
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def test_public_link_uses_defining_module(self):
        self.assertIn("MathEconLib/Auction/Basic.html#MathEconLib.Auction.revenue",
                      self.invoke(ENTRY))

    def test_missing_hidden_or_nonlibrary(self):
        for name in ("missing", "hidden", "testOnly"):
            with self.subTest(name=name):
                self.invoke(ENTRY.replace("revenue", name), "missing public declaration")

    def test_schema_errors(self):
        for text, error in [
            (ENTRY.replace("merged", "approved"), "unknown status"),
            (ENTRY.replace('source = "Fixture"', ''), "source"),
            (ENTRY + "pr = 1", "unexpected fields"),
            (ENTRY.replace("merged", "in review"), "positive pr"),
            (ENTRY.replace("merged", "designed") + "issue = true", "positive issue"),
            (ENTRY.replace("merged", "in review") + "pr = 0", "positive pr"),
            (ENTRY.split("declarations")[0] + "declarations = []", "declarations"),
            (ENTRY + ENTRY, "duplicate result"),
            ("[[result]", "Auctions.toml"),
        ]:
            with self.subTest(text=text):
                self.invoke(text, error)

    def test_order_and_pending_links(self):
        draft = ENTRY.replace("revenue", "future").replace("Revenue", "Allocation")
        review = draft.replace("merged", "in review") + "pr = 12\n"
        design = draft.replace("Allocation", "Bid").replace("merged", "designed") + "issue = 9\n"
        page = self.invoke(ENTRY + review + design)
        self.assertEqual(page, self.invoke(design + ENTRY + review))
        self.assertLess(page.index("### Allocation"), page.index("### Revenue"))
        self.assertIn("/pull/12)", page)
        self.assertIn("/issues/9)", page)
        self.assertEqual(page.count("(proposed)"), 2)

    def test_missing_db_is_not_created(self):
        self.db = self.area.with_suffix(".missing")
        self.invoke(ENTRY, "unable to open database")
        self.assertFalse(self.db.exists())


if __name__ == "__main__":
    unittest.main()
