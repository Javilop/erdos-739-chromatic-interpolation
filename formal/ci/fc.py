"""Compare the text copied from Formal Conjectures with the pinned upstream files.

Downloads two files at a fixed commit, checks their SHA-256 digests and requires the
definition of the chromatic cardinal (Palette.lean, Bridge.lean) and the statement of
erdos_739 (Bridge.lean) to match them token for token. Standard library only.
"""
import hashlib
from pathlib import Path
import sys
import time
import urllib.request

COMMIT = "e86fe5e8baea92df5a106dfd3720eb995041f626"
VERTEX = "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean"
PROBLEM = "FormalConjectures/ErdosProblems/739.lean"
DIGESTS = {VERTEX: "8359fad57eb96580a08bb35bf4fe83526b5d49bda8db727a067be5ee18055e28",
           PROBLEM: "8376201f23c2f206f667016567f49e93aebc3969d4c387cd81aca1ce996a9e4a"}
tree = Path(__file__).resolve().parents[1]


def fetch(path):
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{COMMIT}/{path}"
    for attempt in range(4):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
            break
        except OSError:
            if attempt == 3:
                raise
            time.sleep(10 * (attempt + 1))
    if hashlib.sha256(data).hexdigest() != DIGESTS[path]:
        sys.exit("Digest mismatch for " + path)
    return data.decode()


def block(text, start, end="\n\n"):
    """The unique text from start up to end, with whitespace normalized."""
    if text.count(start) != 1:
        sys.exit(f"Expected exactly one occurrence of {start!r}.")
    begin = text.index(start) + len(start)
    return " ".join(text[begin:text.index(end, begin)].split())


vertex, problem = fetch(VERTEX), fetch(PROBLEM)
palette = (tree / "Palette.lean").read_text()
bridge = (tree / "Bridge.lean").read_text()
signature = " {V : Type u} (G : SimpleGraph V) : Cardinal :="
definition = block(vertex, "noncomputable def chromaticCardinal.{u}" + signature)
if block(palette, "noncomputable def chromaticCardinal.{u}" + signature) != definition:
    sys.exit("Palette.lean does not copy the Formal Conjectures definition verbatim.")
if block(bridge, "noncomputable def fcChromaticCardinal.{u}" + signature) != definition:
    sys.exit("Bridge.lean does not copy the Formal Conjectures definition verbatim.")
statement = block(problem, "theorem erdos_739 :", ":= by")
if block(bridge, "def FCErdos739 : Prop :=") != statement:
    sys.exit("FCErdos739 is not the statement of erdos_739 verbatim.")
print(f"Formal Conjectures {COMMIT[:12]}: both files match their digests; the definition "
      "in Palette.lean and Bridge.lean and the statement FCErdos739 match the upstream text.")
