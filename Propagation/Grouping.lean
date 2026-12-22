module

public import Propagation.Solovay
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


lemma few_small (hk : StrongCompact κ) (hR : R.IsRegular) (hκR : κ ≤ R)
    (hx : #X ≤ R) : #(Small κ X) ≤ R := by
  obtain ⟨e⟩ := (Cardinal.le_def X (Points R)).mp (hx.trans_eq (mk_ord_toType _).symm)
  let f : Small κ X → Small κ (Points R) :=
    fun s => ⟨e '' s.val,mk_image_le.trans_lt s.property⟩
  have hf : Injective f := fun s t h => Subtype.ext
    (Set.image_injective.mpr e.injective (congrArg Subtype.val h))
  exact (mk_le_of_injective hf).trans (small_subsets hk hκR hR)

def Covers (s : Set Y) (b R : Cardinal.{u}) : Prop :=
  ∃ F : Set (Set Y), #F ≤ R ∧ (∀ t ∈ F, #t ≤ b) ∧
    ∀ a : Set Y, a ⊆ s → #a ≤ b → ∃ t ∈ F, a ⊆ t

lemma combine (hk : StrongCompact κ) (hR : R.IsRegular) (hκR : κ ≤ R)
    (hb : κ ≤ b) (hi : #I < κ) (L : I → Set Y)
    (hc : ∀ i, Covers (L i) b R) {s : Set Y} (hs : s ⊆ ⋃ i, L i) :
    Covers s b R := by
  classical
  unfold Covers at hc
  choose F hF hsize hcov using hc
  let P := ⋃ i, F i
  have hP : #P ≤ R := union_bound hR.aleph0_le (hi.le.trans hκR) F hF
  let G (z : Small κ (↥P)) := ⋃ t : ↥z.val, t.val.val
  refine ⟨range G,mk_range_le.trans (few_small hk hR hκR hP),?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    apply union_bound (hk.1.le.trans hb) (z.property.le.trans hb)
    intro t
    obtain ⟨i,hi'⟩ := mem_iUnion.mp t.val.property
    exact hsize i _ hi'
  · intro a ha hnum
    choose t ht hsub using fun i => hcov i (a ∩ L i) inter_subset_right
      ((mk_le_mk_of_subset inter_subset_left).trans hnum)
    let f (i : I) : ↥P := ⟨t i,mem_iUnion.mpr ⟨i,ht i⟩⟩
    let z : Small κ (↥P) := ⟨range f,mk_range_le.trans_lt hi⟩
    refine ⟨G z,mem_range_self _,fun y hy => ?_⟩
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (hs (ha hy))
    exact mem_iUnion.mpr ⟨⟨f i,mem_range_self _⟩,hsub i ⟨hy,hi'⟩⟩

lemma group_nodes (hk : StrongCompact κ) (hR : R.IsRegular) (hκR : κ ≤ R)
    (hb : κ ≤ b) (hα : α.card < κ) (s : Set Y) (hs : #s ≤ R)
    (ht : #s ≤ jump b α) : Covers s b R := by
  classical
  have bi := hk.1.le.trans hb
  induction α using Ordinal.limitRecOn generalizing s with
  | zero =>
    rw [jump_zero] at ht
    exact ⟨{s},by simpa using (one_le_aleph0.trans hR.aleph0_le),
      by simpa using ht,fun a ha _ => ⟨s,rfl,ha⟩⟩
  | add_one α ih =>
    have ih' := ih ((card_le_card (lt_add_one α).le).trans_lt hα)
    rcases le_or_gt R (jump b α) with h | h
    · exact ih' s hs (hs.trans h)
    have hj := isRegular_succ (bi.trans (le_jump b α))
    rw [jump_succ] at ht
    obtain ⟨q,hq⟩ := ranks s hj.pos ht
    let L (i : Points (succ (jump b α))) := {y ∈ s | q y ∈ Iio i}
    have hl (i) : #(L i) ≤ jump b α :=
      lt_succ_iff.mp ((restrict_bound hq _).trans_lt (rank_lt i))
    have hc (i) := ih' (L i) ((hl i).trans h.le) (hl i)
    unfold Covers at hc
    choose F hF hsize hcov using hc
    refine ⟨⋃ i, F i,union_bound hR.aleph0_le
      ((mk_ord_toType _).trans_le (succ_le_iff.mpr h)) F hF,?_,?_⟩
    · intro t h'
      obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      exact hsize i t hi
    · intro a ha hc'
      obtain ⟨i,hi⟩ := bounded hj
        ((mk_image_le (f := q) (s := a)).trans_lt ((hc'.trans (le_jump b α)).trans_lt (lt_succ _)))
      obtain ⟨t,ht,hsub⟩ := hcov i a (fun y hy => ⟨ha hy,hi _ (mem_image_of_mem _ hy)⟩) hc'
      exact ⟨t,mem_iUnion.mpr ⟨i,ht⟩,hsub⟩
  | limit α hlim ih =>
    obtain ⟨q,hq⟩ := ranks s (aleph0_pos.trans_le (bi.trans (le_jump b α))) ht
    let L (x : α.ToType) := {y ∈ s | #(Iio (q y)) < jump b (typein LT.lt x)}
    have hl (x) : #(L x) ≤ jump b (typein LT.lt x) := by
      let f : ↥(L x) → Points (jump b α) := fun a => q a.val
      have hf : Injective f := fun a a' e => Subtype.ext (hq a.property.1 a'.property.1 e)
      apply Ordinal.mk_le_of_forall_mk_setOfPred_lt f hf
      intro a
      exact (mk_preimage_of_injective f (Iio (f a)) hf).trans_lt a.property.2
    refine combine hk hR hκR hb ((mk_toType _).trans_lt hα) L
      (fun x => ih _ (typein_lt_self x) ((card_le_card (typein_lt_self x).le).trans_lt hα)
        _ ((mk_le_mk_of_subset (fun _ h => h.1 : L x ⊆ s)).trans hs) (hl x)) ?_
    intro y hy
    obtain ⟨x,hx⟩ := jump_limit hlim (rank_lt (q y))
    exact mem_iUnion.mpr ⟨x,hy,hx⟩

theorem extract (hk : StrongCompact κ) (hR : R.IsRegular) (hκl : κ ≤ l)
    (hl : l.IsRegular) (hlR : l ≤ R) (hα : α.card < κ)
    (hn : ∀ ν : Cardinal.{u}, ν < l → 2 ^ ν ≤ R)
    (hRα : R ≤ jump l α) (hh : R < 2 ^ l) :
    ∃ A : Set (Set (Points l)), Thin A l ∧ R < #A := by
  let s := ⋃ i : Points l, 𝒫 (Iio i)
  have hs : #s ≤ R := union_bound hR.aleph0_le ((mk_ord_toType _).trans_le hlR) _
    fun i => (mk_powerset _).trans_le (hn _ (rank_lt i))
  obtain ⟨F,hF,hsize,hcov⟩ := group_nodes hk hR (hκl.trans hlR) hκl hα s hs (hs.trans hRα)
  by_contra! he
  let G (t : ↥F) := {a | path a ⊆ t.val}
  have sub : (univ : Set (Set (Points l))) ⊆ ⋃ t, G t := by
    intro a _
    have hp : path a ⊆ s := by
      rintro _ ⟨i,rfl⟩
      exact mem_iUnion.mpr ⟨i,inter_subset_right⟩
    obtain ⟨t,ht,ht'⟩ := hcov _ hp (mk_range_le.trans_eq (mk_ord_toType _))
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,ht'⟩
  have h := (mk_le_mk_of_subset sub).trans (union_bound hR.aleph0_le hF G
    fun t => he _ (path_thin hl t.val (hsize _ t.property)))
  rw [mk_univ,mk_set,mk_ord_toType] at h
  exact hh.not_ge h

end Propagation
