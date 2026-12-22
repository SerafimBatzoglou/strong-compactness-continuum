module

public import Propagation.Grouping
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


/-- On a union of fewer than κ pieces, record the codes of all the restrictions. -/
lemma power_from_pieces (hk : StrongCompact κ) (hR : R.IsRegular) (hκR : κ ≤ R)
    (hi : #I < κ) (W : I → Set X) (hs : ∀ i, 2 ^ #(W i) ≤ R)
    (s : Set X) (h : s ⊆ ⋃ i, W i) : 2 ^ #s ≤ R := by
  classical
  choose q hq using fun i => ranks (𝒫 (W i)) hR.pos ((mk_powerset _).trans_le (hs i))
  let f (a : ↥(𝒫 s)) (i : I) := (i,q i (a.val ∩ W i))
  let F (a : ↥(𝒫 s)) : Small κ (I × Points R) :=
    ⟨range (f a),mk_range_le.trans_lt hi⟩
  have hF : Injective F := by
    intro a b hab
    have e : range (f a) = range (f b) := congrArg Subtype.val hab
    have he (i) : a.val ∩ W i = b.val ∩ W i := by
      obtain ⟨j,hj⟩ := (show f a i ∈ range (f b) from e ▸ mem_range_self _)
      have hj' : j = i := congrArg Prod.fst hj
      subst j
      exact hq i inter_subset_right inter_subset_right (congrArg Prod.snd hj.symm)
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi'⟩ := mem_iUnion.mp (h (a.property hx))
      exact (show x ∈ b.val ∩ W i from he i ▸ (show x ∈ a.val ∩ W i from ⟨hx,hi'⟩)).1
    · intro hx
      obtain ⟨i,hi'⟩ := mem_iUnion.mp (h (b.property hx))
      exact (show x ∈ a.val ∩ W i from (he i).symm ▸ (show x ∈ b.val ∩ W i from ⟨hx,hi'⟩)).1
  rw [← mk_powerset s]
  refine (mk_le_of_injective hF).trans (few_small hk hR hκR ?_)
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
  exact (mul_le_mul' (hi.le.trans hκR) le_rfl).trans_eq (mul_eq_self hR.aleph0_le)

lemma high_cof (hk : StrongCompact κ) (hR : R.IsRegular) (hlR : l ≤ R)
    (hκ : κ ≤ l) (hn : ∀ ν : Cardinal.{u}, ν < l → 2 ^ ν ≤ R)
    (hh : R < 2 ^ l) : κ ≤ l.ord.cof := by
  obtain ⟨s,h,hsize⟩ := Order.exists_cof_eq (Points l)
  rw [cof_toType] at hsize
  by_contra! he
  let W (i : ↥s) := Iic i.val
  have hs (i : ↥s) := hn _ (rank_le_lt (hk.1.le.trans hκ) i.val)
  have hu : Set.univ ⊆ ⋃ i, W i := by
    intro x _
    obtain ⟨i,hi,hix⟩ := h x
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hix⟩
  have ho := power_from_pieces hk hR (hκ.trans hlR) (hsize.trans_lt he) W hs _ hu
  rw [mk_univ,mk_ord_toType] at ho
  exact hh.not_ge ho

lemma jump_below (hp : IsSuccPrelimit l) (h : b < l) (ha : α.card < l.ord.cof) :
    jump b α < l := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using h
  | add_one α ih =>
    rw [jump_succ]
    exact hp.succ_lt (ih ((card_le_card (lt_add_one α).le).trans_lt ha))
  | limit α hl ih =>
    let f (x : α.ToType) := jump b (typein LT.lt x)
    have hs : ⨆ x, f x < l := iSup_lt_of_lt_cof_ord ((mk_toType _).trans_lt ha)
      fun x => ih _ (typein_lt_self x) ((card_le_card (typein_lt_self x).le).trans_lt ha)
    refine lt_of_le_of_lt (le_of_not_gt ?_) hs
    intro he
    obtain ⟨x,hx⟩ := jump_limit hl he
    exact hx.not_ge (le_ciSup Cardinal.bddAbove_of_small x)

lemma jump_cofinal (ha : IsSuccLimit α) (hl : ℵ₀ ≤ l) (hle : α.card ≤ l)
    (h : 2 ^ l ≤ jump l α) : ∃ x : α.ToType, 2 ^ l ≤ jump l (typein LT.lt x) := by
  by_contra! hn
  let f (x : α.ToType) := jump l (typein LT.lt x)
  have hs : ⨆ x, f x < 2 ^ l := iSup_lt_of_lt_cof_ord
    (((mk_toType _).trans_le hle).trans_lt (lt_cof_ord_power hl (by simp))) hn
  obtain ⟨x,hx⟩ := jump_limit ha (hs.trans_le h)
  exact hx.not_ge (le_ciSup Cardinal.bddAbove_of_small x)

end Propagation
