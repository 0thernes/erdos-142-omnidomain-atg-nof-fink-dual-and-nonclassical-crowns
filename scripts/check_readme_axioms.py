#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that README.md's verbatim #print axioms block matches audit_artifacts/verify_axioms_output.txt."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
readme = (ROOT / "README.md").read_text(encoding="utf-8").replace("\r\n", "\n")
axioms = (ROOT / "audit_artifacts" / "verify_axioms_output.txt").read_text(encoding="utf-8").replace("\r\n", "\n").strip()

start = "<!-- VERIFY_AXIOMS_START -->\n```text\n"
end = "\n```\n<!-- VERIFY_AXIOMS_END -->"
i = readme.find(start)
j = readme.find(end)
if i < 0 or j < 0 or j <= i:
    sys.exit("ERROR: Missing VERIFY_AXIOMS markers in README.md")

block = readme[i + len(start):j].strip()
if block != axioms:
    sys.exit("ERROR: README.md #print axioms block drifted from audit_artifacts/verify_axioms_output.txt!")

n_decls = sum(1 for line in axioms.splitlines() if line.startswith("'"))
print(f"README axiom drift check PASSED (exact byte match on all {n_decls} declarations).")
