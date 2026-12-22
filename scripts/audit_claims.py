# SPDX-License-Identifier: Apache-2.0
"""Check this project's declarations, actual Lean axiom reports and a paired control."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "TorusReducible.Palomar."
SELECTED = (
    "isMidpointReducible_iff_peels_empty_3",
    "reducible_F3_3_le_9",
    "cap9Witness_exact",
    "noLine27_unconditional",
    "c9_cube_shatter_222",
    "torus_v3_shatter_74_243",
    "noPlane76_unconditional",
    "c9_cube_shatter_222_unconditional",
    "torus_v3_shatter_74_243_unconditional",
)
CONDITIONAL_LEGACY = {"c9_cube_shatter_222", "torus_v3_shatter_74_243"}
AUXILIARY = ("strict_shatter_vs_ciracioglu", "c5_2_witnesses_and_noncollinear_core")
EXPECTED = {PREFIX + n for n in SELECTED + AUXILIARY}
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise ValueError(message)


def check_reports(text):
    # Lean wraps long lists over several lines. Consume the complete output,
    # including declarations whose proof uses no axioms.
    record = re.compile(
        r"'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\[\]]*)\]|does not depend on any axioms)"
    )
    found = {}
    tail = text.strip()
    while tail:
        match = record.match(tail)
        require(match, "Unrecognized or incomplete Lean output: " + tail[:180])
        name, deps = match.groups()
        require(name in EXPECTED and name not in found, "Unexpected or duplicate report: " + name)
        items = [s.strip() for s in deps.split(",")] if deps is not None else []
        require(set(items) <= PERMITTED, f"Unapproved axiom in {name}: {items}")
        found[name] = items
        tail = tail[match.end():].lstrip()
    require(set(found) == EXPECTED, "Missing axiom reports: " + str(sorted(EXPECTED - set(found))))
    require(not found[PREFIX + AUXILIARY[0]], "The numerical comparison must be axiom-free")
    return found


def signatures(source):
    # This deliberately handles the eleven simple theorem headers in v2.0.0.
    # The comparator is still needed for a general elaborated statement comparison.
    headers = re.findall(r"^theorem\s+([a-zA-Z0-9_]+)\b(.*?):=", source, re.M | re.S)
    require(len(headers) == 11, "Expected eleven theorem headers")
    result = {n: s.strip() for n, s in headers}
    require(set(result) == set(SELECTED + AUXILIARY), "Wrong declaration inventory")
    for n in SELECTED + AUXILIARY:
        require(("hNo76 : NoPlane76" in result[n]) == (n in CONDITIONAL_LEGACY),
                "Changed coverage hypothesis in " + n)
    require(result["noLine27_unconditional"] == ": NoLine27", "Changed line predicate")
    require(result["noPlane76_unconditional"] == ": NoPlane76", "Changed plane predicate")
    return result


def check_sources():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "Unexpected comparator modules")
    require(config["theorem_names"] == [PREFIX + n for n in SELECTED], "Comparator selection changed")
    require(set(config["permitted_axioms"]) == PERMITTED, "Comparator axiom policy changed")
    challenge, solution = [(ROOT / f"{stem}.lean").read_text(encoding="utf-8")
                           for stem in ("Challenge", "Solution")]
    require(signatures(challenge) == signatures(solution), "Challenge/Solution header mismatch")
    for src in (challenge, solution):
        for predicate in ("canon4Cap", "planeFibreCount", "NoPlane76", "NoLine27"):
            def block(txt):
                match = re.search(r"^def " + predicate + r" .*?(?=\n\s*\n)", txt, re.M | re.S)
                require(match, "Missing predicate " + predicate)
                return match[0].strip()
            require(block(challenge) == block(solution), "Different definitions of " + predicate)
        require("(∀ r ∈ canon4Cap, planeFibreCount S r.1 r.2 = 9) →" in src,
                "Missing four-fibre premise")
    require(not re.search(r"(?m)^\s*(?:public\s+)?import\s+Challenge\b", solution),
            "Solution must be isolated from the challenge stubs")


def lean(path):
    return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], cwd=ROOT,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")


def controls():
    template = ("import Solution\nopen TorusReducible.Palomar\n"
                "example : count3 3 cap9Witness = N := cap9Witness_exact.1\n")
    with tempfile.TemporaryDirectory(dir=ROOT) as directory:
        src = Path(directory) / "Control.lean"
        src.write_text(template.replace("= N", "= 9"), encoding="utf-8")
        good = lean(src)
        require(good.returncode == 0, "Positive control failed\n" + good.stdout)
        src.write_text(template.replace("= N", "= 8"), encoding="utf-8")
        bad = lean(src)
        require(bad.returncode == 1 and "type mismatch" in bad.stdout.lower()
                and "cap9Witness" in bad.stdout and "= 8" in bad.stdout and "= 9" in bad.stdout,
                "Expected a type mismatch between 9 and 8\n" + bad.stdout)
    print("Control: Lean accepted the size-9 witness and rejected the size-8 mutation.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saved-output", type=Path, help="Parse a saved transcript only. No Lean run.")
    args = parser.parse_args()
    check_sources()
    if args.saved_output:
        check_reports(args.saved_output.read_text(encoding="utf-8"))
        print("Saved output only. Eleven declarations recorded. No compilation or controls.")
        return
    result = lean("VerifyAxioms.lean")
    require(result.returncode == 0, result.stdout)
    print(result.stdout, end="")
    check_reports(result.stdout)
    controls()
    print("Nine selected and two auxiliary declarations checked. NoPlane76, M((Z/9Z)^3)<=222, and v_3<=74/243 are unconditional.")


if __name__ == "__main__":
    main()
