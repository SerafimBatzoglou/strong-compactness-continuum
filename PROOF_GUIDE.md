# Lean verification of ordinal bounds on the continuum

[Manuscript](paper/main.pdf) · [Expanded theorem](Propagation/Statement.lean) · [Proof of the main theorem](Propagation/Main.lean) · [Verification record](VERIFICATION.md)

## What the theorem says

For any strongly compact cardinal κ and any ordinal 0 < α < κ, the bound of α cardinal successors on the power set function transfers from all sufficiently large regular cardinals below κ to every cardinal at least κ. The formalization works in one arbitrary universe. It takes the existence of fine κ-complete ultrafilters as a hypothesis.

Start with `Propagation.continuous_propagation` in [Statement.lean](Propagation/Statement.lean). Its statement expands strong compactness and quantifies over any iteration satisfying the zero, successor and supremum equations. In [OrdinalBound.lean](Propagation/OrdinalBound.lean), `jump b α` uses ordinal addition on the right in the enumeration of all cardinals. The lemmas `jump_zero`, `jump_succ`, `jump_sSup` and `iteration_eq_jump` establish the equations and uniqueness.

## Theorem 7 and its assumptions

The example in Sections 5 and 6 shows why a single smaller ordinal may fail to work uniformly. In one extension, the strict ω² bound holds at every infinite cardinal. Each fixed smaller bound fails at regular cardinals unbounded below κ and arbitrarily high above it.

Start with [Application.lean](Propagation/Application.lean). `RegularEquation` states equation (5) for every infinite regular cardinal using aleph indices. The lemma `equation_iff_realized` identifies it with `Schedule.Realized Schedule.rule`. The definition `SeparatedAtOmegaSquare` gives the three conclusions with all quantifiers displayed.

* `omega_square_separation` derives the conclusions from that equation and strong compactness of κ.
* `omega_square_nonsupercompact` assumes the same equation and a supercompact limit of supercompact cardinals. It gives a smaller strongly compact witness that is not supercompact.

Lean verifies the conditions on the proposed function and the deductions in the extension. Menas’s forcing theorem supplies the extension and preservation of supercompactness. This step of the relative consistency proof is external to Lean. Theorem 1 is fully formalized and uses no forcing.

## Reproduction

Use Lean 4.36.0 and the pinned Lake manifest. The mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run the following commands from this directory with Lean and Python 3 installed.

```sh
lake exe cache get
lake build
lake env lean Propagation.lean
python3 verify.py --fresh
```

The [root module](Propagation.lean) prints the theorem types and axiom reports. The [verification script](verify.py) exports the 29 specified theorems and their dependencies. It checks the theorem declarations and the exact list of axiom declarations in the exported data, then replays that export with both `leanchecker` and `leanchecker-paranoid`. The optional `--fresh` replays the entire environment, including imports. For a separate replay of the 31 proof modules against their imports, use one process per module. The root module contains imports and inspection commands. It is covered by `--fresh`.

```sh
lake env python3 - <<'PYTHON'
from pathlib import Path
import subprocess
for source in sorted(Path("Propagation").glob("*.lean")):
    subprocess.run(["leanchecker", "--verbose", "Propagation." + source.stem], check=True)
PYTHON
```

## Reading the proof

| Manuscript | Lean modules and main steps |
|---|---|
| Theorem 1 | [Main](Propagation/Main.lean) combines the limit and successor arguments by induction on the target cardinal. [Statement](Propagation/Statement.lean) expands the hypotheses. |
| Second successor and Corollary 2 | [Corollaries](Propagation/Corollaries.lean) gives `second_successor_regular` and `variable_regular` under exactly the eventual regular hypothesis. |
| Section 1 | [Base](Propagation/Base.lean) constructs a minimal fine family. [Traces](Propagation/Traces.lean), [Counting](Propagation/Counting.lean) and [OrdinalBound](Propagation/OrdinalBound.lean) handle equality, successor and limit in the induction. |
| Section 2 | [Traces](Propagation/Traces.lean) uses first differences. [Solovay](Propagation/Solovay.lean) proves strong limitness and the two facts about regular cardinals. |
| Section 3 | [Branches](Propagation/Branches.lean) bounds traces of branches. [Grouping](Propagation/Grouping.lean) builds the covering families. [Source](Propagation/Source.lean) proves that the least exponent crossing a threshold is regular. |
| Section 4 | [Source](Propagation/Source.lean) eliminates successor failures. [Sections](Propagation/Sections.lean) collects first differences across all the sections. [Main](Propagation/Main.lean) concludes the limit case. |
| Section 5 | [Schedule](Propagation/Schedule.lean) computes the gaps. [Separation](Propagation/Separation.lean) proves the Easton conditions, closure, the bound at singulars and the failure of each smaller uniform bound. |
| Section 6, local definition | [LocalRule](Propagation/LocalRule.lean) checks the graph on hereditary sets. [Definition](Propagation/Definition.lean) proves the local definition in the language of membership and equality. |
| Section 6, witnesses | [Measures](Propagation/Measures.lean) defines supercompactness using normal fine measures and constructs the ultrafilter at a measurable limit. [ReflectMeasure](Propagation/ReflectMeasure.lean) proves reflection and gives the witness. [Application](Propagation/Application.lean) states the implications with the equation from the paper. |
| Appendix A | [Threshold](Propagation/Threshold.lean) rules out small cofinality. [Silver](Propagation/Silver.lean) proves the singular strong limit bound needed for larger cofinalities. |

Branch nodes in Lean omit the level tag because the value of a restriction alone suffices. At a threshold R the formalization uses indices whose initial segments have cardinality below R, precisely the ordinals below R as in Section 4.

The finite comparison in Section 6 uses `Schedule.double_admissible`, `Local.Pure.double_definition` and `Schedule.double_separation` for the function ν ↦ ν⁺⁺. Apply `second_successor_regular` to the resulting bound on the regulars to include singular cardinals above κ.

The earlier [finite proof](Propagation/Finite.lean) remains available. It assumes the bound for all infinite cardinals below κ and uses only countable completeness in its counting argument. The later theorem has the weaker eventual regular hypothesis.

## Additional check with Lean4Lean

We used [Lean4Lean](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) as a separate implementation of the proof checker. The following optional commands build a small driver outside the proof library, then check each selected declaration with its dependencies in a fresh environment. Run these commands after the main build with a new scratch directory. See [VERIFICATION.md](VERIFICATION.md) for the declaration counts.

```sh
set -e
mkdir -p .scratch
d=.scratch/lean4lean-audit
git clone --no-checkout https://github.com/digama0/lean4lean.git "$d"
git -C "$d" checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
cat > "$d/ReplaySelected.lean" <<'EOF'
import Lean4Lean.Replay
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [arg] := args | throw <| IO.userError "expected a single theorem name"
  let n ← Lean4Lean.Replay.replayFromFresh `Propagation (decl := some arg.toName)
  if n == 0 then throw <| IO.userError s!"no declarations for {arg}"
  IO.println s!"{arg} checked with {n} declarations"
EOF
cp "$d/lakefile.toml" "$d/selected.toml"
cat >> "$d/selected.toml" <<'EOF'

[[lean_exe]]
name = "replaySelected"
root = "ReplaySelected"
supportInterpreter = true
EOF
(cd "$d" && lake -f selected.toml build replaySelected)
export LEAN_NUM_THREADS=1
for t in ordinal_propagation continuous_propagation variable_regular \
  second_successor_regular Local.Pure.rule_definition Schedule.admissible \
  equation_iff_realized omega_square_separation omega_square_nonsupercompact
do
  lake env "$d/.lake/build/bin/replaySelected" "Propagation.$t"
done
```
