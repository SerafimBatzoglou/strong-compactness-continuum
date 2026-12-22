module

public import Propagation.Threshold
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


/-! A direct form of Silver's counting argument for strong limits.
The indices will be countable sets closed under a given function. -/

lemma closure_filter (I : Type u) [Nonempty I] :
    ∃ U : Ultrafilter (Small ℵ₁ I),
      Fine U (fun w => w.val) ∧
      ∀ f : I → I, ∀ᶠ w in (U : Filter (Small ℵ₁ I)), ∀ i ∈ w.val, f i ∈ w.val := by
  classical
  let B (F : Set (I → I)) := {w : Small ℵ₁ I | w.val.Nonempty ∧
    ∀ f ∈ F, ∀ i ∈ w.val, f i ∈ w.val}
  have hb : Filter.IsBasis (fun F => F.Finite) B := by
    refine ⟨⟨∅,finite_empty⟩,fun {F G} hF hG => ⟨F ∪ G,hF.union hG,?_⟩⟩
    exact fun _ h => ⟨⟨h.1,fun f hf => h.2 f (Or.inl hf)⟩,
      ⟨h.1,fun f hf => h.2 f (Or.inr hf)⟩⟩
  have hn : hb.filter.NeBot := by
    apply hb.hasBasis.neBot_iff.mpr
    intro F hF
    let i := Classical.arbitrary I
    let t (L : List (↥F)) := L.foldr (fun f x => f.val x) i
    have : Countable (↥F) := hF.countable.to_subtype
    have hs : #(range t) < ℵ₁ :=
      (mk_le_aleph0_iff.mpr (Set.countable_range t).to_subtype).trans_lt aleph0_lt_aleph_one
    refine ⟨⟨range t,hs⟩,⟨i,[],rfl⟩,?_⟩
    rintro f hf _ ⟨L,rfl⟩
    exact ⟨⟨f,hf⟩ :: L,rfl⟩
  let U := Ultrafilter.of hb.filter
  have hs (f : I → I) : ∀ᶠ w in (U : Filter (Small ℵ₁ I)), w ∈ B {f} :=
    Ultrafilter.of_le _ (hb.hasBasis.mem_of_mem (finite_singleton _))
  refine ⟨U,fun i => ?_,fun f => (hs f).mono (fun _ h => h.2 f rfl)⟩
  exact (hs (fun _ => i)).mono fun _ h =>
    let ⟨j,hj⟩ := h.1
    h.2 _ rfl j hj

/-- On a cofinal subcollection of successful tests, a chosen member is fixed. -/
lemma press {U : Ultrafilter (Small ℵ₁ I)}
    (hu : ∀ f : I → I, ∀ᶠ w in (U : Filter (Small ℵ₁ I)), ∀ i ∈ w.val, f i ∈ w.val)
    (p : Small ℵ₁ I → I → Prop)
    (hp : ∀ᶠ w in (U : Filter (Small ℵ₁ I)), ∃ i ∈ w.val, p w i) :
    ∃ i, ∀ j : I, ∃ w, j ∈ w.val ∧ p w i := by
  by_contra! hn
  choose f hf using hn
  obtain ⟨w,⟨i,hi,hip⟩,hw⟩ := (hp.and (hu f)).exists
  exact hf i w (hw i hi) hip

lemma linear_size (hl : ℵ₀ ≤ l) (r : X → X → Prop)
    (ht : ∀ a b, ¬r a b → ¬r b a → a = b)
    (hs : ∀ a, #({b | r b a} : Set X) ≤ l) : #X ≤ succ l := by
  by_contra! hn
  obtain ⟨s,h⟩ := le_mk_iff_exists_set.mp hn.le
  let L (a : ↥s) := insert a.val {b | r b a.val}
  have hi := hl.trans (le_succ l)
  have hl' (a : ↥s) : #(L a) ≤ succ l := by
    refine (mk_union_le {a.val} {b | r b a.val}).trans ?_
    rw [mk_singleton]
    exact (add_le_add (one_le_aleph0.trans hi)
      ((hs a.val).trans (le_succ l))).trans_eq (add_eq_self hi)
  have sub : (Set.univ : Set X) ⊆ ⋃ a, L a := by
    intro b _
    by_contra hn'
    have he : s ⊆ {a | r a b} := by
      intro a ha
      have hne : b ∉ L ⟨a,ha⟩ := fun he => hn' (mem_iUnion.mpr ⟨⟨a,ha⟩,he⟩)
      exact by_contra fun he => hne (Or.inl (ht b a (fun hx => hne (Or.inr hx)) he))
    exact (lt_succ l).not_ge (h.ge.trans ((mk_le_mk_of_subset he).trans (hs b)))
  exact hn.not_ge ((mk_univ.symm.trans_le (mk_le_mk_of_subset sub)).trans
    (union_bound hi h.le L hl'))


/-- Count an almost disjoint family using countable unions of the W i.
The range of every local restriction fits in the successor of that union. -/
lemma silver_count (hl : ℵ₀ ≤ l) (hlim : IsStrongLimit l)
    (hi : #I < l) [Nonempty I] (W : I → Set X)
    (hw : ∀ i, #(W i) < l) (hc : ∀ x, ∃ i, x ∈ W i)
    (hs : ∀ w : Small ℵ₁ I, 2 ^ #(⋃ i : ↥w.val, W i.val) ≤
      succ #(⋃ i : ↥w.val, W i.val)) : 2 ^ #X ≤ succ l := by
  classical
  let J := Small ℵ₁ I
  let D (w : J) := ⋃ i : ↥w.val, W i.val
  have hj : #J < l := (mk_subtype_le _).trans_lt
    (mk_set.trans_lt (hlim.isStrongPrelimit hi))
  choose q hq using fun w => ranks (𝒫 (D w))
    ((show (0 : Cardinal.{u}) ≤ #(D w) from bot_le).trans_lt (lt_succ _))
    ((mk_powerset _).trans_le (hs w))
  let f (a : Set X) (w : J) := q w (a ∩ D w)
  have he {a b : Set X} {w} (h : f a w = f b w) : a ∩ D w = b ∩ D w :=
    hq w inter_subset_right inter_subset_right h
  obtain ⟨U,hf,hu⟩ := closure_filter I
  let r (a b : Set X) := ∀ᶠ w in (U : Filter J), f a w < f b w
  rw [← mk_set]
  apply linear_size hl r
  · intro a b hn hn'
    have eq : ∀ᶠ w in (U : Filter J), f a w = f b w :=
      ((Ultrafilter.eventually_not.mpr hn).and (Ultrafilter.eventually_not.mpr hn')).mono
        fun _ h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)
    ext x
    obtain ⟨i,hi'⟩ := hc x
    obtain ⟨w,hw',he'⟩ := ((hf i).and eq).exists
    have hx : x ∈ D w := mem_iUnion.mpr ⟨⟨i,hw'⟩,hi'⟩
    have hx' : x ∈ a ∩ D w ↔ x ∈ b ∩ D w := by rw [he he']
    simpa only [mem_inter_iff,hx,and_true] using hx'
  intro b
  let g (w : J) := Classical.choice ((Cardinal.le_def (↥(Iio (f b w))) (↥(D w))).mp
    (lt_succ_iff.mp (rank_lt _)))
  let P (a : Set X) (w : J) (x : X) :=
    ∃ h : f a w < f b w, (g w ⟨f a w,h⟩).val = x
  let L (i : I) := {a : Set X | ∀ j : I, ∃ w : J, j ∈ w.val ∧ ∃ x ∈ W i, P a w x}
  have sub : {a | r a b} ⊆ ⋃ i, L i := by
    intro a ha
    apply mem_iUnion.mpr
    apply press hu (fun w i => ∃ x ∈ W i, P a w x)
    refine (show ∀ᶠ w in (U : Filter J), f a w < f b w from ha).mono fun w h => ?_
    let x := g w ⟨f a w,h⟩
    obtain ⟨i,hi'⟩ := mem_iUnion.mp x.property
    exact ⟨i.val,i.property,x.val,hi',h,rfl⟩
  apply (mk_le_mk_of_subset sub).trans
  apply union_bound hl hi.le
  intro i
  let G (a : ↥(L i)) := {p : J × ↥(W i) | P a.val p.1 p.2.val}
  have hg : Injective G := by
    intro a a' eq
    apply Subtype.ext
    ext x
    obtain ⟨j,hj'⟩ := hc x
    obtain ⟨w,hw',y,hy,p⟩ := a.property j
    have p' : P a'.val w y := by
      change (w,⟨y,hy⟩) ∈ G a'
      rw [← eq]
      exact p
    obtain ⟨h₁,h₂⟩ := p
    obtain ⟨h₃,h₄⟩ := p'
    have e : f a.val w = f a'.val w :=
      congrArg Subtype.val ((g w).injective (Subtype.ext (h₂.trans h₄.symm)))
    have hx : x ∈ D w := mem_iUnion.mpr ⟨⟨j,hw'⟩,hj'⟩
    have hx' : x ∈ a.val ∩ D w ↔ x ∈ a'.val ∩ D w := by rw [he e]
    simpa only [mem_inter_iff,hx,and_true] using hx'
  apply (mk_le_of_injective hg).trans
  simp only [mk_set,mk_prod,Cardinal.lift_id]
  exact (hlim.isStrongPrelimit (mul_lt_of_lt hl hj (hw i))).le


/-- Pad every piece by successively adjoining sets of size at least its power set.
This makes each countable union large enough to code all its constituent pieces. -/
theorem singular_strong_limit (hk : StrongCompact κ) (hl : κ ≤ l)
    (hlim : IsStrongLimit l) (hcf : κ ≤ l.ord.cof) (hsg : l.ord.cof < l) :
    2 ^ l ≤ succ l := by
  classical
  let X := Points l
  have hx : #X = l := mk_ord_toType _
  have kl := hcf.trans_lt hsg
  have li := hk.1.le.trans hl
  obtain ⟨s,hco,hsize⟩ := Order.exists_cof_eq X
  rw [cof_toType] at hsize
  have ns : Nonempty (↥s) := mk_ne_zero_iff.mp
    (hsize.symm ▸ (aleph0_pos.trans (hk.1.trans_le hcf)).ne')
  let I := ↥s
  let N := ULift.{u} ℕ
  have hN : #N = ℵ₀ := by simp [N]
  let Z := Small l X
  have ex (z : Z) : ∃ t : Z, #(t.val) = max κ (2 ^ #(z.val)) := by
    have h := max_lt kl (hlim.isStrongPrelimit z.property)
    obtain ⟨t,ht⟩ := le_mk_iff_exists_set.mp (h.le.trans_eq hx.symm)
    exact ⟨⟨t,ht.trans_lt h⟩,ht⟩
  choose F hF using ex
  let P (i : I) (n : N) := (F^[n.down]) (⟨Iic i.val,rank_le_lt li _⟩ : Z)
  let W (i : I) := ⋃ n, (P i n).val
  have hw (i : I) : #(W i) < l := by
    have hi := hN.trans_lt (hk.1.trans_le hcf)
    exact (mk_iUnion_le _).trans_lt (mul_lt_of_lt li (hi.trans hsg)
      (iSup_lt_of_lt_cof_ord hi fun n => (P i n).property))
  have hc (x : X) : ∃ i : I, x ∈ W i := by
    obtain ⟨i,hi,hxi⟩ := hco x
    exact ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨⟨0⟩,hxi⟩⟩
  nth_rw 1 [← hx]
  apply silver_count li hlim (hsize.trans_lt hsg) W hw hc
  intro w
  let D := ⋃ i : ↥w.val, W i.val
  rcases w.val.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · simp [he]
  have ge (i : ↥w.val) (n : N) : max κ (2 ^ #((P i.val n).val)) ≤ #D := by
    rw [← hF]
    have eq : F (P i.val n) = P i.val ⟨n.down+1⟩ := (iterate_succ_apply' F _ _).symm
    rw [eq]
    exact mk_le_mk_of_subset (fun x hx' =>
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨_,hx'⟩⟩)
  have hd := (le_max_left _ _).trans (ge ⟨i,hi⟩ ⟨0⟩)
  let V (p : ↥w.val × N) := (P p.1.val p.2).val
  have ht : #(↥w.val × N) < κ := by
    simp only [mk_prod,Cardinal.lift_id,hN]
    exact mul_lt_of_lt hk.1.le ((lt_aleph_one_iff.mp w.property).trans_lt hk.1) hk.1
  have sub : D ⊆ ⋃ p, V p := by
    intro x h
    obtain ⟨i,hi'⟩ := mem_iUnion.mp h
    obtain ⟨n,hn⟩ := mem_iUnion.mp hi'
    exact mem_iUnion.mpr ⟨(i,n),hn⟩
  exact power_from_pieces hk (isRegular_succ (hk.1.le.trans hd)) (hd.trans (le_succ _))
    ht V (fun p => ((le_max_right _ _).trans (ge p.1 p.2)).trans (le_succ _)) D sub

end Propagation
