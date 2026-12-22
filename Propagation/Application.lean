module

public import Propagation.Definition

@[expose] public section
noncomputable section
open Cardinal Order Ordinal
universe u
namespace Propagation

variable {κ : Cardinal.{u}}

/-- The regular-cardinal equation in the extension, written using just
aleph indices. The existence of this extension is the external Menas step. -/
def RegularEquation : Prop :=
  ∀ (q : Ordinal.{u}) (m n : ℕ),
    let a := aleph (ω * ω * q + ω * m + n)
    a.IsRegular → 2 ^ a = aleph (ω * ω * q + ω * (2*m+1 : ℕ) + 1)

lemma equation_iff_realized : RegularEquation.{u} ↔ Schedule.Realized Schedule.rule.{u} := by
  constructor
  · intro h a ha
    obtain ⟨q,m,n,rfl⟩ := Schedule.coordinates ha.aleph0_le
    rw [Schedule.rule_at]
    exact h q m n ha
  · intro h q m n
    dsimp only
    intro ha
    exact (h _ ha).trans (Schedule.rule_at q m n)

/-- The three assertions in the separation theorem, expanded. -/
def SeparatedAtOmegaSquare (κ : Cardinal.{u}) : Prop :=
  (∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → 2 ^ ν < jump ν (ω * ω)) ∧
  (∀ β : Ordinal.{u}, β < ω * ω → ∀ ρ < κ,
    ∃ ν, ρ < ν ∧ ν < κ ∧ ν.IsRegular ∧ jump ν β < 2 ^ ν) ∧
  (∀ β : Ordinal.{u}, β < ω * ω → ∀ b : Cardinal.{u},
    ∃ ν, κ < ν ∧ b < ν ∧ ν.IsRegular ∧ jump ν β < 2 ^ ν)

/-- Once Menas's extension has been produced, the same equation gives the
separation at every strongly compact cardinal in that universe. -/
theorem omega_square_separation (h : RegularEquation.{u}) (hk : StrongCompact κ) :
    SeparatedAtOmegaSquare κ :=
  Schedule.power_separation hk (equation_iff_realized.mp h)

/-- In the extension with a supercompact limit of supercompacts, the
witness can be chosen strictly below the limit and non-supercompact. -/
theorem omega_square_nonsupercompact (h : RegularEquation.{u})
    (hk : Supercompact κ) (hl : LimitOf Supercompact κ) :
    ∃ μ < κ, StrongCompact μ ∧ ¬ Supercompact μ ∧ SeparatedAtOmegaSquare μ :=
  Schedule.nonsupercompact_case hk hl (equation_iff_realized.mp h)

end Propagation
