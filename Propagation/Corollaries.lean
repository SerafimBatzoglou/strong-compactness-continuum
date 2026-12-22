module

public import Propagation.Main
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


variable {ρ : Cardinal.{u}}

lemma jump_nat (l : Cardinal.{u}) (n : ℕ) : jump l n = step l n := by
  induction n with
  | zero => simp [step]
  | succ n ih => simp [step,ih]

theorem second_successor_regular (hk : StrongCompact κ) (hρ : ρ < κ)
    (below : ∀ ν : Cardinal.{u}, ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ succ (succ ν)) :
    ∀ l : Cardinal.{u}, κ ≤ l → 2 ^ l ≤ succ (succ l) := by
  have ha : (2 : Ordinal.{u}) < κ.ord :=
    (ofNat_lt_omega0 2).trans (Cardinal.lt_ord.mpr (card_omega0.trans_lt hk.1))
  have eq (m : Cardinal.{u}) : jump m 2 = succ (succ m) := jump_nat m 2
  intro l hl
  rw [← eq]
  exact ordinal_propagation hk (by simp) ha hρ
    (fun ν h₁ h₂ h₃ => (below ν h₁ h₂ h₃).trans_eq (eq ν).symm) l hl

/-- Corollary 2 of the manuscript, with the finite number allowed to vary. -/
theorem variable_regular (hk : StrongCompact κ) (hρ : ρ < κ)
    (below : ∀ ν : Cardinal.{u}, ρ ≤ ν → ν < κ → ν.IsRegular → ∃ n, 2 ^ ν ≤ step ν n) :
    ∀ l : Cardinal.{u}, κ ≤ l → ∃ n, 2 ^ l ≤ step l n := by
  have ha : ω < κ.ord := Cardinal.lt_ord.mpr (card_omega0.trans_lt hk.1)
  have hb : Below κ ρ ω := by
    intro ν h₁ h₂ h₃
    obtain ⟨n,hn⟩ := below _ h₁ h₂ h₃
    rw [← jump_nat] at hn
    exact hn.trans (jump_strict _ (natCast_lt_omega0 _)).le
  intro l hl
  have h := ordinal_propagation hk (zero_lt_one.trans one_lt_omega0) ha hρ hb l hl
  obtain ⟨x,hx⟩ := jump_cofinal isSuccLimit_omega0 (hk.1.le.trans hl)
    (card_omega0.trans_le (hk.1.le.trans hl)) h
  obtain ⟨n,hn⟩ := lt_omega0.mp (typein_lt_self x)
  rw [hn,jump_nat] at hx
  exact ⟨n,hx⟩

end Propagation
