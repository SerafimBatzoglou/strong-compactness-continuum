module

public import Propagation.OrdinalBound
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}

/-- A κ-complete ultrafilter cannot have κ or more distinct binary codes
    on fewer than κ coordinates if every singleton is null. -/
lemma StrongCompact.strongLimit (hk : StrongCompact κ) : IsStrongLimit κ := by
  classical
  let X := κ.ord.ToType
  obtain ⟨U,hf,hc⟩ := hk.2 X (mk_ord_toType _).ge
  let I := Small κ X
  have h (i : I) : ∃ x : X, x ∉ i.val := by
    by_contra! he
    have eq : i.val = Set.univ := Set.eq_univ_of_forall he
    have s := i.property
    rw [eq, mk_univ, mk_ord_toType] at s
    exact s.false
  choose f hf' using h
  refine ⟨(aleph0_pos.trans hk.1).ne',?_⟩
  intro ν hν
  by_contra! hn
  obtain ⟨e⟩ := (Cardinal.le_def X (Set ν.ord.ToType)).mp
    (by rw [mk_ord_toType, mk_set, mk_ord_toType]; exact hn)
  let a := {x | ∀ᶠ i in (U : Filter I), x ∈ e (f i)}
  have he : ∀ᶠ i in (U : Filter I), e (f i) = a := by
    have hp (x : ν.ord.ToType) : ∀ᶠ i in (U : Filter I), x ∈ e (f i) ↔ x ∈ a := by
      by_cases hx : x ∈ a
      · exact (show ∀ᶠ i in (U : Filter I), x ∈ e (f i) from hx).mono
          fun _ hi => iff_of_true hi hx
      · exact (Ultrafilter.eventually_not.mpr
          (show ¬∀ᶠ i in (U : Filter I), x ∈ e (f i) from hx)).mono
          fun _ hi => iff_of_false hi hx
    exact (all_ae (κ := κ) (U := U) hc ((mk_ord_toType _).trans_lt hν)
      (p := fun x i => x ∈ e (f i) ↔ x ∈ a) hp).mono fun _ hi => Set.ext hi
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨j,hj,hij⟩ := (he.and (hf (f i))).exists
  exact hf' j ((e.injective (hi.trans hj.symm)) ▸ hij)

abbrev Points (l : Cardinal.{u}) := l.ord.ToType

/-- Pick disjoint bounded intervals, one above each of l successive lower bounds. -/
lemma spaced (hl : l.IsRegular) (g : Points l → Points l) :
    ∃ f : Points l → Points l, ∀ x y, x < y → g (f x) < f y := by
  classical
  let F (x : Points l) (f : ∀ y : Points l, y < x → Points l) : Points l :=
    Classical.choose (bounded hl
      (s := range (fun y : Iio x => g (f y.val y.property)))
      (mk_range_le.trans_lt (rank_lt x)))
  let f : Points l → Points l := WellFoundedLT.fix F
  refine ⟨f,fun x y xy => ?_⟩
  have eq : f y = F y (fun z _ => f z) := WellFoundedLT.fix_eq F y
  rw [eq]
  exact (Classical.choose_spec (bounded hl
    (s := range (fun z : Iio y => g (f z.val)))
    (mk_range_le.trans_lt (rank_lt y)))) _ (mem_range_self (⟨x,xy⟩ : Iio y))

/-- Minimal ordinal-valued function above the constants. -/
lemma cutoff {U : Ultrafilter I} [CountableInterFilter (U : Filter I)]
    {D : I → Set (Points l)} (hf : Fine U D) (hl : l.IsRegular)
    (hs : ∀ i, #(D i) < l) :
    ∃ f : I → Points l, (∀ x, ∀ᶠ i in (U : Filter I), x < f i) ∧
      (∀ g : I → Points l, (∀ᶠ i in (U : Filter I), g i < f i) →
        ∃ x, ∀ᶠ i in (U : Filter I), g i ≤ x) := by
  let S := {f : I → Points l | ∀ x, ∀ᶠ i in (U : Filter I), x < f i}
  choose q hq using fun i => bounded hl (hs i)
  have hq' : q ∈ S := fun x => (hf x).mono (fun i hi => hq i x hi)
  obtain ⟨f,hf',hmin⟩ := (mod_wf (B := fun _ => Points l) U
    (fun g : I → Points l => g)).has_min S ⟨q,hq'⟩
  refine ⟨f,hf',fun g hg => ?_⟩
  by_contra! hn
  exact hmin g hn hg

/-- Any family cofinal below the cutoff yields a fine family of no greater size.
    Each fixed interval is hit on a large set of indices. -/
lemma fine_intervals {U : Ultrafilter I} (hl : l.IsRegular)
    (f : I → Points l) (hf : ∀ x, ∀ᶠ i in (U : Filter I), x < f i)
    (hmin : ∀ g : I → Points l, (∀ᶠ i in (U : Filter I), g i < f i) →
        ∃ x, ∀ᶠ i in (U : Filter I), g i ≤ x)
    (A : Points l → Set (Points l))
    (ha : ∀ᶠ i in (U : Filter I), ∀ x < f i, ∃ y ∈ A (f i), x ≤ y ∧ y < f i) :
    ∃ M : Points l → Set (Points l), (∀ z, #(M z) ≤ #(A z)) ∧ Fine U (M ∘ f) := by
  classical
  have H (x : Points l) : ∃ z, ∀ᶠ i in (U : Filter I), ∃ y ∈ A (f i), x ≤ y ∧ y ≤ z := by
    have he (i : I) : ∃ y, (∀ h : (∀ a < f i, ∃ b ∈ A (f i), a ≤ b ∧ b < f i),
        x < f i → y ∈ A (f i) ∧ x ≤ y ∧ y < f i) := by
      by_cases h : (∀ a < f i, ∃ b ∈ A (f i), a ≤ b ∧ b < f i) ∧ x < f i
      · obtain ⟨b,hb⟩ := h.1 x h.2
        exact ⟨b,fun _ _ => hb⟩
      · exact ⟨x,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
    choose g hg using he
    have hb := (ha.and (hf x)).mono (fun i h => hg i h.1 h.2)
    obtain ⟨z,hz⟩ := hmin g (hb.mono (fun _ h => h.2.2))
    exact ⟨z,(hb.and hz).mono fun i h => ⟨g i,h.1.1,h.1.2.1,h.2⟩⟩
  choose g hg using H
  obtain ⟨p,hp⟩ := spaced hl g
  let M (z : Points l) := {x | ∃ y ∈ A z, p x ≤ y ∧ y ≤ g (p x)}
  refine ⟨M,fun z => ?_,fun x => hg (p x)⟩
  choose q hq using fun x : M z => x.property
  let w : ↥(M z) → ↥(A z) := fun x => ⟨q x,(hq x).1⟩
  have hn (x y : M z) (h : x.val < y.val) : w x ≠ w y := by
    intro he
    have e : q x = q y := congrArg Subtype.val he
    exact (hp _ _ h).not_ge ((hq y).2.1.trans (e ▸ (hq x).2.2))
  apply mk_le_of_injective (f := w)
  intro x y h
  exact Subtype.ext (le_antisymm (le_of_not_gt fun hy => hn _ _ hy h.symm)
    (le_of_not_gt fun hx => hn _ _ hx h))


/-- Compute the minimal size as the cofinality of the least upper cut. -/
lemma regularCover {U : Ultrafilter I} [CountableInterFilter (U : Filter I)]
    (C : Cover κ (Points l) U) (hl : l.IsRegular) (hkl : κ ≤ l) :
    ∃ f : I → Points l, ∃ M : Points l → Set (Points l), Fine U (M ∘ f) ∧
      ∀ᶠ i in (U : Filter I), #(M (f i)) ≤ #(C.D i) ∧ (#(C.D i)).IsRegular := by
  classical
  obtain ⟨f,hf,hmin⟩ := cutoff C.fine hl (fun i => (C.small i).trans_le hkl)
  have hd : ∀ᶠ i in (U : Filter I), ∀ x < f i, ∃ y ∈ C.D i, x ≤ y ∧ y < f i := by
    by_contra hn
    have he := Ultrafilter.eventually_not.mpr hn
    have bad (i : I) : ∃ x, (¬∀ a < f i, ∃ y ∈ C.D i, a ≤ y ∧ y < f i) →
         x < f i ∧ ∀ y ∈ C.D i, y < f i → y < x := by
      by_cases h : ∀ a < f i, ∃ y ∈ C.D i, a ≤ y ∧ y < f i
      · exact ⟨f i,fun k => (k h).elim⟩
      push Not at h
      obtain ⟨a,ha,hh⟩ := h
      exact ⟨a,fun _ => ⟨ha,fun y hy hy' => lt_of_not_ge
        (fun h' => hy'.not_ge (hh y hy h'))⟩⟩
    choose g hg using bad
    obtain ⟨x,hx⟩ := hmin g (he.mono fun i h => (hg i h).1)
    obtain ⟨i,⟨hi,hxi⟩,h₁,h₂⟩ := ((he.and hx).and ((C.fine x).and (hf x))).exists
    exact hxi.not_gt ((hg i hi).2 x h₁ h₂)
  choose E he hsize using fun z : Points l => Order.exists_cof_eq (↥(Iio z))
  let A (z : Points l) := Subtype.val '' E z
  have ha (z) : ∀ x < z, ∃ y ∈ A z, x ≤ y ∧ y < z := by
    intro x hx
    obtain ⟨y,hy,he'⟩ := he z ⟨x,hx⟩
    exact ⟨y.val,mem_image_of_mem _ hy,he',y.property⟩
  obtain ⟨M,hm,hmf⟩ := fine_intervals hl f hf hmin A (Eventually.of_forall fun i => ha (f i))
  have hge : ∀ᶠ i in (U : Filter I), #(C.D i) ≤ #(M (f i)) := by
    have h := Ultrafilter.eventually_not.mpr (C.minimal (M ∘ f) hmf)
    exact h.mono fun i hi => le_of_not_gt hi
  refine ⟨f,M,hmf,(hd.and hge).mono fun i h => ?_⟩
  have heq : Order.cof (↥(Iio (f i))) ≤ #(C.D i) := by
    let S := {x : Iio (f i) | x.val ∈ C.D i}
    have hs : IsCofinal S := by
      intro x
      obtain ⟨y,hy,hxy,hyf⟩ := h.1 _ x.property
      exact ⟨⟨y,hyf⟩,hy,hxy⟩
    exact (Order.cof_le hs).trans
      (mk_preimage_of_injective Subtype.val _ Subtype.val_injective)
  have hm' := (hm (f i)).trans (mk_image_le.trans_eq (hsize (f i)))
  have e := le_antisymm (h.2.trans hm') heq
  refine ⟨hm'.trans heq,C.inf i,?_⟩
  rw [e,Order.cof_ord_cof]

theorem regular_count (hk : StrongCompact κ) (hkl : κ ≤ l) (hl : l.IsRegular)
    (hα : α.card < κ) {ρ : Cardinal.{u}} (hρ : ρ < κ)
    (below : ∀ ν : Cardinal.{u}, ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ jump ν α)
    {A : Set (Set (Points l))} (ha : Thin A l) : #A ≤ jump l α := by
  classical
  have hx : κ ≤ #(Points l) := hkl.trans_eq (mk_ord_toType _).symm
  obtain ⟨U,hf,hc⟩ := hk.2 _ hx
  have _ := as_countable (κ := κ) (U := U) hc hk.1
  obtain ⟨C⟩ := minimalCover U hf hk.1 hx
  obtain ⟨_,_,_,hr⟩ := regularCover C hl hkl
  obtain ⟨z,hz⟩ := le_mk_iff_exists_set.mp (hρ.le.trans hx)
  let I := Small κ (Points l)
  have hz' : ∀ᶠ i in (U : Filter I), ∀ x : z, x.val ∈ C.D i :=
    all_ae (κ := κ) (U := U) hc (hz.trans_lt hρ) (p := fun x i => x.val ∈ C.D i)
      (fun x => C.fine x.val)
  let P (i : I) := 2 ^ #(C.D i) ≤ jump #(C.D i) α
  have hp : ∀ᶠ i in (U : Filter I), P i := (hz'.and hr).mono fun i h =>
    below _ (hz.ge.trans (mk_le_mk_of_subset (fun x hx' => h.1 ⟨x,hx'⟩))) (C.small i) h.2.2
  let T (i : I) : Set (Set (Points l)) := if P i then 𝒫 (C.D i) else ∅
  have ht (i) : #(T i) ≤ jump #(C.D i) α := by
    unfold T
    split
    · exact (mk_powerset _).trans_le ‹P i›
    · simp
  have sub : A ⊆ C.hit A T := by
    intro a h
    refine ⟨h,hp.mono fun i hi => ?_⟩
    simp only [T,hi,ite_true]
    exact inter_subset_right
  exact (mk_le_mk_of_subset sub).trans
    (C.transfinite hk.1 hc ha (mk_ord_toType _).le hx hα T ht)

theorem small_subsets (hk : StrongCompact κ) (hkl : κ ≤ l) (hl : l.IsRegular) :
    #({s : Set (Points l) | #s < κ} : Set (Set (Points l))) ≤ l := by
  classical
  have hx : κ ≤ #(Points l) := hkl.trans_eq (mk_ord_toType _).symm
  obtain ⟨U,hf,hc⟩ := hk.2 _ hx
  have _ := as_countable (κ := κ) (U := U) hc hk.1
  obtain ⟨C⟩ := minimalCover U hf hk.1 hx
  obtain ⟨f,M,hm,hr⟩ := regularCover C hl hkl
  let T (z : Points l) : Set (Set (Points l)) := if #(M z) < κ then 𝒫 (M z) else ∅
  have ht (z) : #(T z) ≤ l := by
    unfold T
    split
    · exact (mk_powerset _).trans_le ((hk.strongLimit.isStrongPrelimit ‹_›).le.trans hkl)
    · simp
  have sub : {s : Set (Points l) | #s < κ} ⊆ ⋃ z, T z := by
    intro s hs
    have h := all_ae (κ := κ) (U := U) hc (X := ↥s) hs
      (p := fun x i => x.val ∈ M (f i)) (fun x => hm x.val)
    obtain ⟨i,hi,hi'⟩ := (h.and hr).exists
    refine mem_iUnion.mpr ⟨f i,?_⟩
    simp only [T,hi'.1.trans_lt (C.small i),ite_true]
    exact fun x h' => hi ⟨x,h'⟩
  exact (mk_le_mk_of_subset sub).trans (union_bound hl.aleph0_le (mk_ord_toType _).le T ht)

end Propagation
