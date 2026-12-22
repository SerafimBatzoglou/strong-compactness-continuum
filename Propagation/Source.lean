module

public import Propagation.Silver
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


/-- The first exponent crossing a regular threshold is regular at a least failure. -/
lemma source (hk : StrongCompact κ) (hkl : κ ≤ l) (hα : α.card < κ)
    (ih : ∀ m, m < l → κ ≤ m → 2 ^ m ≤ jump m α)
    (hR : R.IsRegular) (hlR : l < R) (hr : R ≤ jump l α) (hh : R < 2 ^ l) :
    ∃ ν, κ ≤ ν ∧ ν ≤ l ∧ ν.IsRegular ∧ (∀ m, m < ν → 2 ^ m ≤ R) ∧
      ∃ A : Set (Set (Points ν)), Thin A ν ∧ R < #A := by
  obtain ⟨ν,hν,hmin⟩ := (wellFounded_lt (α := Cardinal.{u})).has_min
    {m | R < 2 ^ m} ⟨l,hh⟩
  change R < 2 ^ ν at hν
  have hn (m) (hm : m < ν) : 2 ^ m ≤ R := le_of_not_gt fun h => hmin m h hm
  have hνl := le_of_not_gt (hmin l hh)
  have hkν : κ ≤ ν := le_of_not_gt fun h =>
    (hk.strongLimit.isStrongPrelimit h).not_ge ((hkl.trans hlR.le).trans hν.le)
  have hνR := hνl.trans hlR.le
  have hi := hk.1.le.trans hkν
  have hc := high_cof hk hR hνR hkν hn hν
  have reg : ν.IsRegular := by
    refine ⟨hi,le_of_not_gt fun he => ?_⟩
    have hp : IsSuccPrelimit ν := by
      by_contra hn'
      obtain ⟨m,_,e⟩ := not_isSuccPrelimit_iff_succ_eq.mp hn'
      have hm : ℵ₀ ≤ m := lt_succ_iff.mp ((hk.1.trans_le hkν).trans_eq e.symm)
      have hr' := isRegular_succ hm
      rw [e] at hr'
      exact he.not_ge hr'.le_cof_ord
    have hs : IsStrongLimit ν := by
      refine ⟨(aleph0_pos.trans_le hi).ne',fun {m} hm => ?_⟩
      rcases lt_or_ge m κ with h | h
      · exact (hk.strongLimit.isStrongPrelimit h).trans_le hkν
      exact (ih _ (hm.trans_le hνl) h).trans_lt (jump_below hp hm (hα.trans_le hc))
    exact hν.not_ge ((singular_strong_limit hk hkν hs hc he).trans
      (succ_le_iff.mpr (hνl.trans_lt hlR)))
  refine ⟨ν,hkν,hνl,reg,hn,extract hk hR hkν reg hνR hα hn ?_ hν⟩
  rcases hνl.eq_or_lt with e | h
  · exact e.symm ▸ hr
  exact hν.le.trans (ih _ h hkν)

def Below (κ ρ : Cardinal.{u}) (α : Ordinal.{u}) :=
  ∀ ν : Cardinal.{u}, ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ jump ν α

lemma successor_case (hk : StrongCompact κ) (hkl : κ ≤ l)
    (hα : (α+1).card < κ) {ρ} (hρ : ρ < κ) (below : Below κ ρ (α+1))
    (ih : ∀ m, m < l → κ ≤ m → 2 ^ m ≤ jump m (α+1)) :
    2 ^ l ≤ jump l (α+1) := by
  by_contra! hh
  have hR : (jump l (α+1)).IsRegular := by
    rw [jump_succ]
    exact isRegular_succ ((hk.1.le.trans hkl).trans (le_jump _ _))
  have ht : l < jump l (α+1) := (le_jump l α).trans_lt (jump_strict l (lt_add_one _))
  obtain ⟨ν,hkν,hνl,hreg,_,A,ha,hl⟩ := source hk hkl hα ih hR ht le_rfl hh
  exact hl.not_ge ((regular_count hk hkν hreg hα hρ below ha).trans (jump_left hνl _))

end Propagation
