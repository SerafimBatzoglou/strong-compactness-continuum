module

public import Propagation.ReflectMeasure

@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function Ordinal
universe u
namespace Propagation

variable {X Y I : Type u} {κ μ ν : Cardinal.{u}}

theorem StrongCompact.inaccessible (hk : StrongCompact κ) : κ.IsInaccessible := by
  obtain ⟨_,W,hc,hw⟩ := hk.measurable
  refine isInaccessible_def.mpr ⟨hk.1,⟨hk.1.le,?_⟩,hk.strongLimit⟩
  by_contra! h
  obtain ⟨s,hs,he⟩ := Order.exists_cof_eq (Points κ)
  have e : #s < κ := he.trans_lt ((cof_toType _).trans_lt h)
  obtain ⟨z,hz⟩ := (all_ae hc e (p := fun x y => y ∉ Iic x.val)
    fun x => avoids_small hc hw (rank_le_lt hk.1.le x.val)).exists
  obtain ⟨y,hy,hzy⟩ := hs z
  exact hz ⟨y,hy⟩ hzy

namespace Schedule

/-- The ordinal ω², with ordinal multiplication. -/
def width : Ordinal.{u} := ω * ω

def block (q : Ordinal.{u}) (m : ℕ) := width * q + ω * m

def output (q : Ordinal.{u}) (m : ℕ) := block q (2*m+1) + 1

def gap (m : ℕ) : Ordinal.{u} := ω * (m+1 : ℕ) + 1

lemma width_pos : 0 < width := mul_pos omega0_pos omega0_pos

lemma gap_lt (m : ℕ) : gap m < width := by
  have h := (isNormal_mul_right omega0_pos).strictMono (natCast_lt_omega0 (m+1+1))
  rw [Nat.cast_add_one, mul_add_one] at h
  exact lt_trans ((isNormal_add_right _).strictMono one_lt_omega0) h

lemma gaps_cofinal {a : Ordinal.{u}} (h : a < width) : ∃ m, a < gap m := by
  obtain ⟨b,hb,h'⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp h
  obtain ⟨m,rfl⟩ := lt_omega0.mp hb
  exact ⟨m,h'.trans_le (((isNormal_mul_right omega0_pos).monotone
    (Nat.cast_le.mpr (Nat.le_succ m))).trans (le_self_add))⟩

lemma decompose (a : Ordinal.{u}) : ∃ (q : Ordinal.{u}) (m n : ℕ), a = block q m + n := by
  obtain ⟨n,hn⟩ := lt_omega0.mp (Ordinal.mod_lt a omega0_ne_zero)
  obtain ⟨m,hm⟩ := lt_omega0.mp (Ordinal.mod_lt (a / ω) omega0_ne_zero)
  refine ⟨a / ω / ω,m,n,?_⟩
  rw [block,width,← hn,← hm,mul_assoc,← mul_add,div_add_mod,div_add_mod]

lemma output_eq (q : Ordinal.{u}) (m n : ℕ) :
    output q m = block q m + n + gap m := by
  have h : ω ≤ ω * (m+1 : ℕ) := by
    simpa only [mul_one] using (isNormal_mul_right omega0_pos).monotone
      (show (1 : Ordinal.{u}) ≤ (↑(m+1 : ℕ)) by simp)
  unfold output block gap
  rw [add_assoc (_ + _ : Ordinal) (n : Ordinal), ← add_assoc (n : Ordinal),
    natCast_add_of_omega0_le h,← add_assoc, add_assoc _ (ω * (m : Ordinal)),
    ← mul_add, ← Nat.cast_add, two_mul, Nat.add_assoc]

/-- A finite offset stays within its ω block. -/
lemma before_next (q : Ordinal.{u}) (m n : ℕ) :
    block q m + n < block q (m+1) := by
  rw [block,block,Nat.cast_add_one,mul_add_one,← add_assoc]
  exact (isNormal_add_right _).strictMono (natCast_lt_omega0 n)

lemma block_mono (q : Ordinal.{u}) : StrictMono (block q) := by
  intro m n h
  exact (isNormal_add_right _).strictMono ((isNormal_mul_right omega0_pos).strictMono
    (Nat.cast_lt.mpr h))

lemma block_bound (q : Ordinal.{u}) (m n : ℕ) :
    block q m + n < width * (q+1) := by
  rw [mul_add_one]
  exact (before_next q m n).trans ((isNormal_add_right _).strictMono
    ((isNormal_mul_right omega0_pos).strictMono (natCast_lt_omega0 _)))

lemma blocks_lt {q r : Ordinal.{u}} {m n j k : ℕ} (h : q < r) :
    block q m + n < block r j + k :=
  (block_bound q m n).trans_le (((isNormal_mul_right width_pos).monotone
    (add_one_le_iff.mpr h)).trans (le_self_add.trans le_self_add))

lemma rows_lt {q : Ordinal.{u}} {m n j k : ℕ} (h : m < j) :
    block q m + n < block q j + k :=
  (before_next q m n).trans_le (((block_mono q).monotone h).trans le_self_add)


lemma coordinates (h : ℵ₀ ≤ ν) : ∃ q m n, ν = aleph (block q m + (n : ℕ)) := by
  obtain ⟨a,rfl⟩ := mem_range_aleph_iff.mpr h
  obtain ⟨q,m,n,rfl⟩ := decompose a
  exact ⟨q,m,n,rfl⟩

lemma comparison {q r : Ordinal.{u}} {m n j k : ℕ}
    (h : block q m + n ≤ block r j + k) : output q m ≤ output r j := by
  rcases lt_trichotomy q r with e|rfl|e
  · simpa only [output, Nat.cast_one] using
      (blocks_lt (m := 2*m+1) (n := 1) (j := 2*j+1) (k := 1) e).le
  · have hm : m ≤ j := le_of_not_gt fun t => h.not_gt (rows_lt t)
    exact add_le_add ((block_mono q).monotone (by omega)) le_rfl
  exact (h.not_gt (blocks_lt e)).elim

/-- The prescribed function on infinite regulars, extended to all
cardinals for convenience. The finite values are unused. -/
def rule (b : Cardinal.{u}) : Cardinal.{u} := by
  classical
  exact if h : ℵ₀ ≤ b then
    aleph (output (coordinates h).choose (coordinates h).choose_spec.choose)
  else 0

lemma rule_at (q : Ordinal.{u}) (m n : ℕ) :
    rule (aleph (block q m + n)) = aleph (output q m) := by
  rw [rule,dite_eq_left (aleph0_le_aleph _)]
  obtain ⟨k,hk⟩ := (coordinates (aleph0_le_aleph (block q m + n))).choose_spec.choose_spec
  exact congrArg aleph (le_antisymm (comparison (aleph_le_aleph.mp hk.ge))
    (comparison (aleph_le_aleph.mp hk.le)))

lemma monotone : Monotone rule.{u} := by
  intro a b h
  by_cases ha : ℵ₀ ≤ a
  · obtain ⟨q,m,n,rfl⟩ := coordinates ha
    obtain ⟨r,j,k,rfl⟩ := coordinates (ha.trans h)
    rw [rule_at,rule_at]
    exact aleph_le_aleph.mpr (comparison (aleph_le_aleph.mp h))
  rw [rule,dite_eq_right ha]
  exact bot_le

lemma regular (h : ℵ₀ ≤ ν) : (rule ν).IsRegular := by
  obtain ⟨q,m,n,rfl⟩ := coordinates h
  rw [rule_at,output,← succ_aleph]
  exact isRegular_succ (aleph0_le_aleph _)

lemma jump_aleph (x y : Ordinal.{u}) : jump (aleph x) y = aleph (x+y) := by
  rw [jump,preAleph_symm_aleph,aleph_eq_preAleph (x+y),add_assoc]

lemma exact_gap (q : Ordinal.{u}) (m n : ℕ) :
    rule (aleph (block q m + n)) = jump (aleph (block q m + n)) (gap m) := by
  rw [rule_at,output_eq q m n,jump_aleph]

lemma larger (h : ℵ₀ ≤ ν) : ν < rule ν := by
  obtain ⟨q,m,n,rfl⟩ := coordinates h
  rw [exact_gap]
  exact (jump_zero _).ge.trans_lt (jump_strict _ (show 0 < gap m from
    (bot_le).trans_lt (lt_add_one _)))

lemma upper (h : ℵ₀ ≤ ν) : rule ν < jump ν width := by
  obtain ⟨q,m,n,rfl⟩ := coordinates h
  rw [exact_gap]
  exact jump_strict _ (gap_lt m)

end Schedule

end Propagation
