"""Rebuild the project and check the exported theorems in an empty kernel."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
THEOREMS = (
    "Propagation.ordinal_propagation",
    "Propagation.second_successor_regular",
    "Propagation.variable_regular",
    "Propagation.singular_strong_limit",
    "Propagation.continuous_propagation",
    "Propagation.jump_sSup",
    "Propagation.second_successor",
    "Propagation.StrongCompact.inaccessible",
    "Propagation.MeasurableAt.strongCompact_of_limit",
    "Propagation.Supercompact.reflect_measurable_limit",
    "Propagation.non_supercompact_witness",
    "Propagation.Schedule.admissible",
    "Propagation.Schedule.separation",
    "Propagation.Schedule.power_separation",
    "Propagation.Schedule.supercompact_case",
    "Propagation.Schedule.nonsupercompact_case",
    "Propagation.Schedule.double_admissible",
    "Propagation.Schedule.double_separation",
    "Propagation.Local.rule_local",
    "Propagation.Local.double_local",
    "Propagation.Local.Language.ruleF_correct",
    "Propagation.Local.Language.doubleF_correct",
    "Propagation.Local.Language.totalF_correct",
    "Propagation.Local.Pure.eval_encode",
    "Propagation.Local.Pure.rule_definition",
    "Propagation.Local.Pure.double_definition",
    "Propagation.equation_iff_realized",
    "Propagation.omega_square_separation",
    "Propagation.omega_square_nonsupercompact",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lake(*args, **kwargs):
    subprocess.run(["lake", *args], cwd=ROOT, check=True, **kwargs)


def audit(path):
    # Lean 4.36 exports one JSON object per line. Names refer to earlier
    # prefix entries. Look for actual theorem declarations, not name strings.
    names = {0: ""}
    theorems = set()
    axioms = set()
    with path.open(encoding="utf-8") as stream:
        version = json.loads(next(stream))["meta"]["format"]["version"]
        if version != "3.1.0":
            raise ValueError(f"Unexpected Lean export format {version}")
        for line in stream:
            item = json.loads(line)
            if "in" in item:
                part = item["str"] if "str" in item else item["num"]
                suffix = part["str"] if "str" in part else str(part["i"])
                prefix = names[part["pre"]]
                names[item["in"]] = f"{prefix}.{suffix}" if prefix else suffix
            elif "axiom" in item:
                axioms.add(names[item["axiom"]["name"]])
            elif "thm" in item:
                theorems.add(names[item["thm"]["name"]])
    missing = set(THEOREMS) - theorems
    if missing:
        raise ValueError(f"Missing theorems {sorted(missing)}")
    if axioms != AXIOMS:
        raise ValueError(f"Unexpected axiom set {sorted(axioms)}")
    print(f"Found all {len(THEOREMS)} requested theorems and only {sorted(axioms)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay the entire imported environment from scratch")
    args = parser.parse_args()
    lake("build")
    scratch = ROOT / ".scratch"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        export = Path(tmp) / "theorems.jsonl"
        with export.open("wb") as stream:
            lake("env", "leanexport", "Propagation", "--", *THEOREMS, stdout=stream)
        audit(export)
        for checker in ("leanchecker", "leanchecker-paranoid"):
            print(f"Replaying the exported declarations with {checker}", flush=True)
            lake("env", checker, "--from-export", str(export))
    if args.fresh:
        lake("env", "leanchecker", "--fresh", "--verbose", "Propagation")


if __name__ == "__main__":
    main()
