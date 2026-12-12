#!/usr/bin/env python3
"""Static trust/import audit only: deliberately never executes Lean or Lake."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
AUTHORIZED = {
    "lower_transfer", "upper_transfer", "sharp", "sharp_eq_iff", "z_channel", "interior_channel",
}


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(out)


files = sorted(ROOT.rglob("*.lean"))
files = [p for p in files if ".lake" not in p.parts]
modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}
graph, axioms, counts = {}, set(), {"theorem": 0, "lemma": 0}
for module, path in modules.items():
    text = strip_comments(path.read_text())
    assert not re.search(r"\b(sorry|admit|unsafe|implemented_by|native_decide)\b", text), path
    declarations = set(re.findall(r"^axiom\s+(\w+)", text, re.M))
    if declarations:
        assert module == "BinaryPair.Trusted", f"Unexpected trust boundary: {path}"
        axioms |= declarations
    for key in counts:
        counts[key] += len(re.findall(r"\b" + key + r"\s+\w+", text))
    graph[module] = []
    for dependency in re.findall(r"^import\s+(\S+)", text, re.M):
        if dependency == "BinaryPair" or dependency.startswith("BinaryPair."):
            assert dependency in modules, f"Missing import {dependency} in {path}"
            graph[module].append(dependency)
assert axioms == AUTHORIZED, f"Trust declarations changed: {axioms ^ AUTHORIZED}"


def visit(module, active, done):
    assert module not in active, f"Import cycle at {module}"
    if module not in done:
        for dependency in graph[module]:
            visit(dependency, active | {module}, done)
        done.add(module)


for module in graph:
    visit(module, set(), set())

# These proofs are meant to depend only on the concrete definitions and mathlib.
for module in ["BinaryPair.Conjecture", "BinaryPair.KLRange", "BinaryPair.Inverse",
               "BinaryPair.ShannonLimit", "BinaryPair.HellingerKL"]:
    dependencies = set()
    visit(module, set(), dependencies)
    assert "BinaryPair.Trusted" not in dependencies, f"Unexpected paper assumption import in {module}"
print(f"Static audit passed: {len(files)} Lean files, "
      f"{sum(counts.values())} theorem/lemma declarations, {len(axioms)} authorized external axioms.")
print("This static check does not run Lean or verify proof terms.")
