"""Verify the document bundle, not the mathematical proof. Python 3.10+."""
import hashlib
from pathlib import Path
import re
import sys

p = Path(__file__).resolve().parents[1]
required = {"paper.tex","THREE-CHECKS.tex","THREE-CHECKS.md","FIRST-PROJECTION.md","README.md","REVIEW-NOTES.md","CHECKING.md","VERIFICATION-GUIDE-96a4h8.md","SECOND-READ-96a4h8.md","LICENSE","LICENSE-DATA",
            ".github/workflows/check.yml","checks/build.sh","checks/files.py",
            "CITATION.cff", ".gitignore", "formal/README.md",
            "formal/ci/install-lean.sh", "formal/ci/check.sh", "formal/lakefile.toml",
            "formal/lean-toolchain", "formal/lake-manifest.json", "formal/verify.py",
            "formal/Galvin.lean", "formal/ModelStep.lean", "formal/Audit.lean",
            "formal/Palette.lean", "formal/Compact.lean", "formal/Singular.lean",
            "formal/Split.lean", "formal/Centered.lean", "formal/Final.lean",
            "formal/Foreman.lean", "formal/Bridge.lean", "formal/ci/fc.py",
            "formal/LICENSE-APACHE", "formal/NOTICE"}
seen = set()
for line in (p / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    if filename not in required or filename in seen:
        sys.exit("Unexpected or repeated path: " + filename)
    if hashlib.sha256((p / filename).read_bytes()).hexdigest() != digest:
        sys.exit("Hash mismatch: " + filename)
    seen.add(filename)
if seen != required:
    sys.exit("Missing manifest entries")
s = (p / "paper.tex").read_text()
labels = re.findall(r"\\label\{([^}]+)\}", s)
refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", s)
bib = re.findall(r"\\bibitem\{([^}]+)\}", s)
cites = re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", s)
if len(set(labels)) != len(labels) or not set(refs) <= set(labels):
    sys.exit("Bad cross reference")
if len(set(bib)) != len(bib) or set(cites) != set(bib):
    sys.exit("Unexpected bibliography")
if r"\newcommand{\repo}{https://github.com/Javilop/erdos-739-chromatic-interpolation}" not in s or r"\href{\repo}" not in s:
    sys.exit("Missing project link")
if (p / "paper.pdf").exists():
    sys.exit("paper.pdf is not tracked: CI builds it from paper.tex (artifact paper-pdf)")
print(f"{len(seen)} hashes, {len(refs)} references and {len(bib)} citations checked.")
