module

public import Propagation.Corollaries

@[expose] public section
noncomputable section
open Cardinal Order Set Filter Ordinal
universe u
namespace Propagation

variable {κ : Cardinal.{u}} {α : Ordinal.{u}}

/-- The project’s ordinal-indexing formula is continuous in the usual
supremum sense, including at limits of small cofinality. -/
lemma jump_sSup (b : Cardinal.{u}) (ha : IsSuccLimit α) :
    jump b α = sSup (jump b '' Iio α) := by
  have hb : ∀ c ∈ jump b '' Iio α, c ≤ jump b α := by
    rintro _ ⟨a,h,rfl⟩
    exact (jump_strict b h).le
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,hx⟩ := jump_limit ha h
    exact hx.not_ge (le_csSup ⟨_,hb⟩ (mem_image_of_mem _ (typein_lt_self x)))
  · exact csSup_le ⟨_,mem_image_of_mem _ (show 0 ∈ Iio α from
      bot_lt_iff_ne_bot.mpr (Ordinal.isSuccLimit_iff.mp ha).1)⟩ hb

/-- Any iteration specified by the three recursion rules agrees with jump. -/
lemma iteration_eq_jump (F : Cardinal.{u} → Ordinal.{u} → Cardinal.{u})
    (zero : ∀ b, F b 0 = b)
    (next : ∀ b a, F b (a + 1) = succ (F b a))
    (lim : ∀ b a, IsSuccLimit a → F b a = sSup (F b '' Iio a)) :
    F = jump := by
  funext b a
  induction a using Ordinal.limitRecOn with
  | zero => rw [zero,jump_zero]
  | add_one a ih => rw [next,ih,jump_succ]
  | limit a ha ih =>
    rw [lim b a ha,jump_sSup b ha]
    exact congrArg sSup (Set.EqOn.image_eq (fun _ h => ih _ h))

/-- A statement in library terminology only. The strong compactness
hypothesis uses fine κ-complete ultrafilters on sets of size below κ.
The ordinal iteration is given by its three defining equations. -/
theorem continuous_propagation
    (uncountable : ℵ₀ < κ)
    (compact : ∀ X : Type u, κ ≤ #X →
      ∃ U : Ultrafilter {s : Set X // #s < κ},
        (∀ x : X, {s | x ∈ s.val} ∈ U) ∧
        ∀ S : Set (Set {s : Set X // #s < κ}), #S < κ →
          (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U)
    (F : Cardinal.{u} → Ordinal.{u} → Cardinal.{u})
    (zero : ∀ b, F b 0 = b)
    (next : ∀ b a, F b (a + 1) = succ (F b a))
    (lim : ∀ b a, IsSuccLimit a → F b a = sSup (F b '' Iio a))
    (ha : 0 < α) (hα : α < κ.ord)
    {ρ : Cardinal.{u}} (hρ : ρ < κ)
    (below : ∀ ν : Cardinal.{u}, ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ F ν α) :
    ∀ l : Cardinal.{u}, κ ≤ l → 2 ^ l ≤ F l α := by
  rw [iteration_eq_jump F zero next lim] at below ⊢
  exact ordinal_propagation ⟨uncountable,compact⟩ ha hα hρ below

end Propagation
