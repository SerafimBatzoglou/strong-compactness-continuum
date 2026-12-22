# Verification record · 22 December 2026

The final project was rebuilt from an empty project build directory with cached dependencies. All nine dependency checkouts matched the pinned Lake manifest, with no changes to their tracked files. Lean 4.36.0 reported no warnings or errors. A source scan found no proof placeholders, user axioms or native decision procedures.

## Statement review

Theorem 1 uses a single ordinal fixed before quantification over cardinals. The cutoff ρ is allowed to depend on that ordinal. The assumption covers regular cardinals in the interval from ρ inclusive to κ exclusive. The conclusion ranges over all cardinals at least κ, including singular cardinals. The expanded statement below specifies the ultrafilter hypothesis and three equations directly. The file [Statement.lean](Propagation/Statement.lean) also proves existence and uniqueness of the continuous iteration.

## Separation theorem

Theorem 7 is a relative consistency result. The formal development checks the Easton conditions, closure at inaccessibles and local definability in pure set theory. The construction of the forcing extension and preservation of supercompactness use Menas’s theorem externally.

In [Application.lean](Propagation/Application.lean), `RegularEquation` spells out the premise on infinite regular cardinals in the extension. The equivalence `equation_iff_realized` connects it to the function used in the definability proof. The two applications below give the strict bound everywhere and the unbounded failures of every smaller fixed bound. The second application produces a strongly compact witness without supercompactness under the additional large cardinal hypothesis.

## Export and replay

We ran the checks described in the [reproduction guide](PROOF_GUIDE.md). The [script](verify.py) checked the declarations and exported axioms for 29 results covering propagation, singular cardinal arithmetic, definability, the numerical bounds and both witnesses. The root file printed 49 axiom reports. One auxiliary lemma uses only `propext` and `Quot.sound`. All the other reports also list `Classical.choice`. Both executables report acceptance using the same wording. The fresh replay includes the imported environment and exited successfully. All 31 proof modules are reachable from the root imports. A second run of the verification script gave the same replay summary. These are toolchain checks, separate from human review of the statement, exposition and priority.

```text
Build completed successfully (2160 jobs).
Found all 29 requested theorems and only ['Classical.choice', 'Quot.sound', 'propext']
Replaying the exported declarations with leanchecker
Lean default kernel accepts the solution
Replaying the exported declarations with leanchecker-paranoid
Lean default kernel accepts the solution
replaying Propagation with --fresh
```

## Lean statements and axiom reports

```text
'Propagation.countFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.finite_propagation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.second_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.variable_propagation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.countOrdinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.regular_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.small_subsets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.singular_strong_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.successor_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Cover.section_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.limit_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.ordinal_propagation' depends on axioms: [propext, Classical.choice, Quot.sound]
Propagation.ordinal_propagation.{u} {κ : Cardinal.{u}} {α : Ordinal.{u}} {ρ : Cardinal.{u}}
  (hk : Propagation.StrongCompact κ) (ha : 0 < α) (hα : α < κ.ord) (hρ : ρ < κ)
  (below : ∀ (ν : Cardinal.{u}), ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ Propagation.jump ν α) (l : Cardinal.{u}) :
  κ ≤ l → 2 ^ l ≤ Propagation.jump l α
'Propagation.second_successor_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.variable_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
Propagation.second_successor_regular.{u} {κ ρ : Cardinal.{u}} (hk : Propagation.StrongCompact κ) (hρ : ρ < κ)
  (below : ∀ (ν : Cardinal.{u}), ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ Order.succ (Order.succ ν)) (l : Cardinal.{u}) :
  κ ≤ l → 2 ^ l ≤ Order.succ (Order.succ l)
Propagation.variable_regular.{u} {κ ρ : Cardinal.{u}} (hk : Propagation.StrongCompact κ) (hρ : ρ < κ)
  (below : ∀ (ν : Cardinal.{u}), ρ ≤ ν → ν < κ → ν.IsRegular → ∃ n, 2 ^ ν ≤ Propagation.step ν n) (l : Cardinal.{u}) :
  κ ≤ l → ∃ n, 2 ^ l ≤ Propagation.step l n
'Propagation.jump_sSup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.continuous_propagation' depends on axioms: [propext, Classical.choice, Quot.sound]
Propagation.continuous_propagation.{u} {κ : Cardinal.{u}} {α : Ordinal.{u}} (uncountable : Cardinal.aleph0 < κ)
  (compact :
    ∀ (X : Type u),
      κ ≤ Cardinal.mk X →
        ∃ U,
          (∀ (x : X), {s | x ∈ ↑s} ∈ U) ∧
            ∀ (S : Set (Set { s // Cardinal.mk ↑s < κ })), Cardinal.mk ↑S < κ → (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U)
  (F : Cardinal.{u} → Ordinal.{u} → Cardinal.{u}) (zero : ∀ (b : Cardinal.{u}), F b 0 = b)
  (next : ∀ (b : Cardinal.{u}) (a : Ordinal.{u}), F b (a + 1) = Order.succ (F b a))
  (lim : ∀ (b : Cardinal.{u}) (a : Ordinal.{u}), Order.IsSuccLimit a → F b a = sSup (F b '' Set.Iio a)) (ha : 0 < α)
  (hα : α < κ.ord) {ρ : Cardinal.{u}} (hρ : ρ < κ)
  (below : ∀ (ν : Cardinal.{u}), ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ F ν α) (l : Cardinal.{u}) : κ ≤ l → 2 ^ l ≤ F l α
'Propagation.StrongCompact.inaccessible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.MeasurableAt.strongCompact_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Supercompact.reflect_measurable_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.non_supercompact_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.power_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.supercompact_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.nonsupercompact_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.double_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Schedule.double_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
Propagation.non_supercompact_witness.{u} {κ : Cardinal.{u}} (hk : Propagation.Supercompact κ)
  (hl : Propagation.LimitOf Propagation.Supercompact κ) :
  ∃ μ < κ,
    Propagation.StrongCompact μ ∧
      ¬Propagation.Supercompact μ ∧ Propagation.MeasurableAt μ ∧ Propagation.LimitOf Propagation.Supercompact μ
Propagation.Schedule.nonsupercompact_case.{u} {κ : Cardinal.{u}} (hk : Propagation.Supercompact κ)
  (hl : Propagation.LimitOf Propagation.Supercompact κ) (hr : Propagation.Schedule.Realized Propagation.Schedule.rule) :
  ∃ μ < κ, Propagation.StrongCompact μ ∧ ¬Propagation.Supercompact μ ∧ Propagation.Schedule.Separation μ fun a => 2 ^ a
'Propagation.Local.rule_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.double_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.window_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Closed.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Closed.cofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Closed.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Closed.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Closed.alephCode' depends on axioms: [propext, Classical.choice, Quot.sound]
Propagation.Local.rule_local.{u} : Propagation.Local.LocalTest Propagation.Local.RuleGraph Propagation.Schedule.rule
'Propagation.Local.Language.ruleF_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Language.doubleF_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Language.totalF_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Pure.eval_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Pure.rule_definition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Pure.double_definition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Pure.eval_omegaF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Pure.eval_hasPairF' depends on axioms: [propext, Quot.sound]
'Propagation.Local.Pure.eval_sentence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.Local.Pure.eval_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
Propagation.Local.Pure.rule_definition.{u} :
  Propagation.Local.Pure.LocalDefinition (Propagation.Local.Pure.sentence Propagation.Local.Language.ruleF)
    (Propagation.Local.Pure.graph Propagation.Local.Language.ruleF) Propagation.Schedule.rule
Propagation.Schedule.supercompact_case.{u} {κ : Cardinal.{u}} (hk : Propagation.Supercompact κ)
  (hr : Propagation.Schedule.Realized Propagation.Schedule.rule) :
  Propagation.StrongCompact κ ∧ Propagation.Schedule.Separation κ fun a => 2 ^ a
Propagation.Schedule.power_separation.{u} {κ : Cardinal.{u}} (hk : Propagation.StrongCompact κ)
  (hr : Propagation.Schedule.Realized Propagation.Schedule.rule) : Propagation.Schedule.Separation κ fun a => 2 ^ a
@[expose] def Propagation.RegularEquation.{u} : Prop :=
∀ (q : Ordinal.{u}) (m n : ℕ),
  have a := Cardinal.aleph (Ordinal.omega0 * Ordinal.omega0 * q + Ordinal.omega0 * ↑m + ↑n);
  a.IsRegular → 2 ^ a = Cardinal.aleph (Ordinal.omega0 * Ordinal.omega0 * q + Ordinal.omega0 * ↑(2 * m + 1) + 1)
@[expose] def Propagation.SeparatedAtOmegaSquare.{u} : Cardinal.{u} → Prop :=
fun κ =>
  (∀ (ν : Cardinal.{u}), Cardinal.aleph0 ≤ ν → 2 ^ ν < Propagation.jump ν (Ordinal.omega0 * Ordinal.omega0)) ∧
    (∀ β < Ordinal.omega0 * Ordinal.omega0, ∀ ρ < κ, ∃ ν, ρ < ν ∧ ν < κ ∧ ν.IsRegular ∧ Propagation.jump ν β < 2 ^ ν) ∧
      ∀ β < Ordinal.omega0 * Ordinal.omega0,
        ∀ (b : Cardinal.{u}), ∃ ν, κ < ν ∧ b < ν ∧ ν.IsRegular ∧ Propagation.jump ν β < 2 ^ ν
Propagation.omega_square_separation.{u} {κ : Cardinal.{u}} (h : Propagation.RegularEquation)
  (hk : Propagation.StrongCompact κ) : Propagation.SeparatedAtOmegaSquare κ
Propagation.omega_square_nonsupercompact.{u} {κ : Cardinal.{u}} (h : Propagation.RegularEquation)
  (hk : Propagation.Supercompact κ) (hl : Propagation.LimitOf Propagation.Supercompact κ) :
  ∃ μ < κ, Propagation.StrongCompact μ ∧ ¬Propagation.Supercompact μ ∧ Propagation.SeparatedAtOmegaSquare μ
'Propagation.equation_iff_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.omega_square_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Propagation.omega_square_nonsupercompact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Additional Lean4Lean replay

Each line below records a separate Lean4Lean check starting from an empty environment. The counts include dependencies, which overlap between theorems. The [guide](PROOF_GUIDE.md#additional-check-with-lean4lean) gives the revision and driver. For the final two results, the hypothesis on regular cardinals remains explicit in the statements above.

```text
Propagation.ordinal_propagation checked with 8176 declarations
Propagation.continuous_propagation checked with 8183 declarations
Propagation.variable_regular checked with 8179 declarations
Propagation.second_successor_regular checked with 8181 declarations
Propagation.Local.Pure.rule_definition checked with 6816 declarations
Propagation.Schedule.admissible checked with 7656 declarations
Propagation.equation_iff_realized checked with 5746 declarations
Propagation.omega_square_separation checked with 8043 declarations
Propagation.omega_square_nonsupercompact checked with 8205 declarations
```

## Local module replay

The optional command `lake env leanchecker --verbose Propagation` crashed twice in `lean_name_eq` during module lookup on this machine. We ran each of the 31 proof modules in a separate checker process against its imports. Every process exited successfully. The fresh replay above covers the root module and its complete imported environment.

```text
replaying Propagation.Application
replaying Propagation.Base
replaying Propagation.Binders
replaying Propagation.Branches
replaying Propagation.Corollaries
replaying Propagation.Compile
replaying Propagation.Counting
replaying Propagation.Definition
replaying Propagation.Finite
replaying Propagation.Formulas
replaying Propagation.Grouping
replaying Propagation.Hereditary
replaying Propagation.LocalRule
replaying Propagation.Main
replaying Propagation.Measures
replaying Propagation.Membership
replaying Propagation.OrdinalBound
replaying Propagation.OrdinalCodes
replaying Propagation.ReflectMeasure
replaying Propagation.OrdinalRelations
replaying Propagation.Reflection
replaying Propagation.Schedule
replaying Propagation.Separation
replaying Propagation.Sections
replaying Propagation.Solovay
replaying Propagation.Silver
replaying Propagation.Source
replaying Propagation.Statement
replaying Propagation.Terms
replaying Propagation.Threshold
replaying Propagation.Traces
```
