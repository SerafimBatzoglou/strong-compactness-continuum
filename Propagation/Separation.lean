module

public import Propagation.Schedule

@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function Ordinal
universe u
namespace Propagation

variable {X Y I : Type u} {κ μ ν : Cardinal.{u}}

namespace Schedule

/-- Easton's requirements on infinite regulars, and preservation of
closure points at all inaccessible cardinals. -/
structure Admissible (F : Cardinal.{u} → Cardinal.{u}) : Prop where
  monotone : ∀ {a b}, a.IsRegular → b.IsRegular → a ≤ b → F a ≤ F b
  cofinality : ∀ {a}, a.IsRegular → a < (F a).ord.cof
  closure : ∀ {a k}, k.IsInaccessible → a.IsRegular → a < k → F a < k

variable {p : Cardinal.{u} → Cardinal.{u}}

lemma below_aleph (hk : κ.IsInaccessible) {a : Ordinal.{u}} :
    aleph a < κ ↔ a < κ.ord := by
  nth_rw 1 [← hk.aleph_ord]
  exact aleph_lt_aleph

lemma width_small (hk : ℵ₀ < κ) : width.card < κ := by
  rw [width,card_mul,card_omega0,mul_eq_self le_rfl]
  exact hk

lemma add_width (hk : κ.IsInaccessible) (hn : ℵ₀ ≤ ν) (h : ν < κ) :
    jump ν width < κ := by
  obtain ⟨x,rfl⟩ := mem_range_aleph_iff.mpr hn
  rw [jump_aleph,below_aleph hk,Cardinal.lt_ord,card_add]
  exact add_lt_of_lt hk.aleph0_lt.le (Cardinal.lt_ord.mp ((below_aleph hk).mp h))
    (width_small hk.aleph0_lt)

theorem admissible : Admissible rule.{u} := by
  refine ⟨fun _ _ h => monotone h,?_,?_⟩
  · intro a ha
    rw [(regular ha.aleph0_le).cof_ord]
    exact larger ha.aleph0_le
  · intro a k hk ha h
    exact (upper ha.aleph0_le).trans (add_width hk ha.aleph0_le h)

lemma input_below (hk : κ.IsInaccessible) {q : Ordinal.{u}} (hq : aleph q < κ)
    (m : ℕ) : aleph (block q m + 1) < κ := by
  apply (below_aleph hk).mpr
  apply lt_trans (by simpa using block_bound q m 1)
  have h := (isSuccLimit_ord hk.aleph0_lt.le).succ_lt ((below_aleph hk).mp hq)
  rw [succ_eq_add_one] at h
  rw [Cardinal.lt_ord,card_mul]
  exact mul_lt_of_lt hk.aleph0_lt.le (width_small hk.aleph0_lt) (Cardinal.lt_ord.mp h)

lemma input_above (q : Ordinal.{u}) (m : ℕ) : aleph q < aleph (block q m + 1) :=
  aleph_lt_aleph.mpr (((Ordinal.le_mul_right _ width_pos).trans
    (show width * q ≤ block q m from le_self_add)).trans_lt (lt_add_one _))

lemma input_regular (q : Ordinal.{u}) (m : ℕ) : (aleph (block q m + 1)).IsRegular := by
  rw [← succ_aleph]
  exact isRegular_succ (aleph0_le_aleph _)

lemma input_failure (hr : ∀ a, a.IsRegular → p a = rule a)
    {β : Ordinal.{u}} {m : ℕ} (h : β < gap m) (q : Ordinal.{u}) :
    jump (aleph (block q m + 1)) β < p (aleph (block q m + 1)) := by
  rw [hr _ (input_regular q m)]
  simpa using ((jump_strict (aleph (block q m + (↑(1 : ℕ) : Ordinal))) h).trans_eq
    (exact_gap q m 1).symm)

lemma succ_width (ν : Cardinal.{u}) : jump (succ ν) width = jump ν width := by
  have hw : ω ≤ width.{u} := Ordinal.le_mul_left ω omega0_pos
  rw [← show jump ν (0+1) = succ ν by rw [jump_succ,jump_zero]]
  simp only [jump,OrderIso.symm_apply_apply,zero_add,add_assoc,one_add_of_omega0_le hw]

/-- The upper bound includes all singular cardinals. -/
theorem upper_everywhere (hm : Monotone p)
    (hr : ∀ a, a.IsRegular → p a = rule a) (h : ℵ₀ ≤ ν) : p ν < jump ν width := by
  apply (hm (le_succ ν)).trans_lt
  rw [hr _ (isRegular_succ h),← succ_width ν]
  exact upper (h.trans (le_succ ν))

def Separation (κ : Cardinal.{u}) (p : Cardinal.{u} → Cardinal.{u}) : Prop :=
  (∀ ν, ℵ₀ ≤ ν → p ν < jump ν width) ∧
  (∀ β < width, ∀ ρ < κ, ∃ ν, ρ < ν ∧ ν < κ ∧ ν.IsRegular ∧ jump ν β < p ν) ∧
  (∀ β < width, ∀ b : Cardinal.{u}, ∃ ν, κ < ν ∧ b < ν ∧ ν.IsRegular ∧ jump ν β < p ν)

theorem separation (hk : κ.IsInaccessible) (hm : Monotone p)
    (hr : ∀ a, a.IsRegular → p a = rule a) : Separation κ p := by
  refine ⟨fun _ => upper_everywhere hm hr,?_,?_⟩
  · intro β hb ρ hρ
    obtain ⟨m,h⟩ := gaps_cofinal hb
    obtain ⟨q,hq⟩ := mem_range_aleph_iff.mpr (le_max_right ρ ℵ₀)
    have ht := input_above q m
    have hqk := hq.trans_lt (max_lt hρ hk.aleph0_lt)
    exact ⟨_,(le_max_left _ _).trans_lt (hq.symm.trans_lt ht),input_below hk hqk m,
      input_regular q m,input_failure hr h q⟩
  intro β hb b
  obtain ⟨m,h⟩ := gaps_cofinal hb
  obtain ⟨q,hq⟩ := mem_range_aleph_iff.mpr (hk.aleph0_lt.le.trans (le_max_left κ b))
  have ht := hq.symm.trans_lt (input_above q m)
  exact ⟨_,(le_max_left _ _).trans_lt ht,(le_max_right _ _).trans_lt ht,
    input_regular q m,input_failure hr h q⟩


/-- The post-forcing regular-cardinal equation, separated from existence
of a forcing extension in which the equation holds. -/
def Realized (F : Cardinal.{u} → Cardinal.{u}) : Prop :=
  ∀ a : Cardinal.{u}, a.IsRegular → 2 ^ a = F a

theorem power_separation (hk : StrongCompact κ) (hr : Realized rule.{u}) :
    Separation κ (fun a => 2 ^ a) :=
  separation hk.inaccessible (fun _ _ h => power_le_power_left (by simp) h) hr

theorem supercompact_case (hk : Supercompact κ) (hr : Realized rule.{u}) :
    StrongCompact κ ∧ Separation κ (fun a => 2 ^ a) :=
  ⟨hk.strongCompact,power_separation hk.strongCompact hr⟩

theorem nonsupercompact_case (hk : Supercompact κ) (hl : LimitOf Supercompact κ)
    (hr : Realized rule.{u}) :
    ∃ μ < κ, StrongCompact μ ∧ ¬ Supercompact μ ∧ Separation μ (fun a => 2 ^ a) := by
  obtain ⟨μ,h,hsc,hn,_⟩ := non_supercompact_witness hk hl
  exact ⟨μ,h,hsc,hn,power_separation hsc hr⟩

def double (a : Cardinal.{u}) := succ (succ a)

theorem double_admissible : Admissible double.{u} := by
  refine ⟨fun _ _ h => succ_le_succ (succ_le_succ h),?_,?_⟩
  · intro a ha
    rw [double,(isRegular_succ (ha.aleph0_le.trans (le_succ a))).cof_ord]
    exact (lt_succ a).trans (lt_succ _)
  intro a k hk _ h
  exact hk.isSuccLimit.succ_lt (hk.isSuccLimit.succ_lt h)

theorem double_separation (hk : Supercompact κ) (hr : Realized double.{u}) :
    StrongCompact κ ∧
    (∀ a : Cardinal.{u}, a.IsRegular → 2 ^ a ≤ succ (succ a)) ∧
    ∀ ρ < κ, ∃ a, ρ < a ∧ a < κ ∧ a.IsRegular ∧ succ a < 2 ^ a := by
  refine ⟨hk.strongCompact,fun _ h => (hr _ h).le,?_⟩
  intro ρ hρ
  let a := max ρ ℵ₀
  have ha : ℵ₀ ≤ a := le_max_right _ _
  refine ⟨succ a,(le_max_left _ _).trans_lt (lt_succ a),
    hk.strongCompact.strongLimit.isSuccLimit.succ_lt (max_lt hρ hk.1),
    isRegular_succ ha,?_⟩
  rw [hr _ (isRegular_succ ha)]
  exact lt_succ _

end Schedule

end Propagation
