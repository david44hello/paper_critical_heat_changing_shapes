#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the mapped declarations and report the kernel axioms used by each."""

import argparse
import csv
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME = r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*"
BLOCKED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
REPORT = re.compile(
    rf"^'({NAME})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    flags=re.MULTILINE,
)


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", strict=True))
    compared = []
    declarations = {}
    for number, row in enumerate(rows, 2):
        name = row["lean_declaration"]
        if not re.fullmatch(NAME, name) or name in declarations:
            raise ValueError(f"Invalid or duplicate declaration at claim map line {number}")
        declarations[name] = number
        if row["comparator"] == "yes":
            compared.append(name)
        elif row["comparator"] != "no":
            raise ValueError(f"Invalid comparison flag on line {number}")
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if not compared or compared != config["theorem_names"] or set(config["permitted_axioms"]) != AXIOMS:
        raise ValueError("Check the claim map and the names and permitted axioms in comparator.json")
    return declarations


def scan():
    for source in ROOT.rglob("*.lean"):
        path = source.relative_to(ROOT)
        if ".lake" in path.parts:
            continue
        code = source.read_text(encoding="utf-8")
        if path == Path("RegistryChallenge.lean"):
            code, count = re.subn(r"^  sorry$", "", code, flags=re.MULTILINE)
            if count != 1:
                raise ValueError("Expected a single open proof in the comparison statement")
        match = BLOCKED.search(code)
        if match:
            raise ValueError(f"Unexpected {match[0]} in {path}")


def parse(output, names):
    reports = {}
    for name, values in REPORT.findall(output):
        axioms = {item.strip() for item in values.split(",") if item.strip()}
        if name in reports or not axioms <= AXIOMS:
            raise ValueError(f"Duplicate report or unapproved axioms for {name}: {axioms}")
        reports[name] = sorted(axioms)
    if set(reports) != set(names):
        raise ValueError(f"Unexpected set of declarations in Lean output\n{output}")
    return reports


def render(declarations):
    query = "import CriticalHeat\n" + "".join(f"#print axioms {name}\n" for name in declarations)
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                         input=query, stdout=subprocess.PIPE, check=True)
    reports = parse(run.stdout, declarations)
    lines = [
        "# Kernel axiom audit", "",
        "The explicit hypotheses of each result are part of its type. "
        "Theorem 1.1 takes StationaryInput.CHS as a hypothesis.", "",
        "| Lean declaration | Claim map line | Kernel axioms |", "| --- | --- | --- |",
    ]
    for name, number in declarations.items():
        labels = ", ".join(reports[name]) or "none"
        lines.append(f"| {name} | {number} | {labels} |")
    return "\n".join(lines) + "\n"


def self_test():
    valid = "'CriticalHeat.test' depends on axioms: [propext,\n Quot.sound]"
    if parse(valid, ["CriticalHeat.test"]) != {"CriticalHeat.test": ["Quot.sound", "propext"]}:
        raise ValueError("Failed to parse an axiom report")
    for invalid in ["", valid + "\n" + valid, valid.replace("propext", "sorryAx")]:
        try:
            parse(invalid, ["CriticalHeat.test"])
        except ValueError:
            continue
        raise ValueError("An invalid report passed")
    print("PASS Audit controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for option in ("scan", "markdown", "test"):
        modes.add_argument("--" + option, action="store_true")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    declarations = claims()
    scan()
    if args.scan:
        print("PASS Source and claim map checks")
        return
    report = render(declarations)
    if args.markdown:
        print(report, end="")
    elif report != (ROOT / "AUDIT.md").read_text(encoding="utf-8"):
        raise ValueError("Lean output differs from AUDIT.md")
    else:
        print("PASS Lean reports match AUDIT.md")


if __name__ == "__main__":
    main()
