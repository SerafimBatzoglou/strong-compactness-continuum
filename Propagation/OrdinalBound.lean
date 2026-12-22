module

public import Propagation.Finite
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}

/-- Iterated successor, continuous at all nonzero limits. -/
def jump (b : Cardinal.{u}) (α : Ordinal.{u}) :=
  preAleph (preAleph.symm b + α)

@[simp] lemma jump_zero (b : Cardinal.{u}) : jump b 0 = b := by simp [jump]

@[simp] lemma jump_succ (b : Cardinal.{u}) (α : Ordinal.{u}) :
    jump b (α+1) = succ (jump b α) := by
  simp only [jump,succ_preAleph,add_assoc]

lemma jump_left (h : b ≤ R) (α : Ordinal.{u}) : jump b α ≤ jump R α :=
  preAleph.monotone (add_le_add (preAleph.symm.monotone h) le_rfl)

lemma jump_strict (b : Cardinal.{u}) : StrictMono (jump b) :=
  preAleph.strictMono.comp (Ordinal.isNormal_add_right _).strictMono

lemma le_jump (b : Cardinal.{u}) (α : Ordinal.{u}) : b ≤ jump b α :=
  (jump_zero b).ge.trans ((jump_strict b).monotone bot_le)

lemma jump_limit (ha : IsSuccLimit α) (h : R < jump b α) :
    ∃ x : α.ToType, R < jump b (typein LT.lt x) := by
  have hh : preAleph.symm R < preAleph.symm b + α :=
    preAleph.symm_apply_lt.mpr h
  obtain ⟨β,hβ,hb⟩ := (Ordinal.lt_add_iff_of_isSuccLimit ha).mp hh
  obtain ⟨x,hx⟩ := typein_surj (α := α.ToType) LT.lt (hβ.trans_eq (type_toType α).symm)
  exact ⟨x, by rw [hx]; exact preAleph.symm_apply_lt.mp hb⟩

/-- A small disjunction holding almost everywhere has a uniform witness. -/
def CompleteAt (κ : Cardinal.{u}) (U : Ultrafilter I) :=
  ∀ S : Set (Set I), #S < κ → (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U

lemma all_ae {U : Ultrafilter I} (h : CompleteAt κ U) (hx : #X < κ)
    {p : X → I → Prop} (hs : ∀ x, ∀ᶠ i in (U : Filter I), p x i) :
    ∀ᶠ i in (U : Filter I), ∀ x, p x i := by
  let s := fun x => {i | p x i}
  have he := h (Set.range s) (mk_range_le.trans_lt hx)
    (by rintro _ ⟨x,rfl⟩; exact hs x)
  exact (show ∀ᶠ i in (U : Filter I), i ∈ ⋂₀ Set.range s from he).mono
    fun _ hi x => hi _ (mem_range_self x)

lemma exists_ae {U : Ultrafilter I} (h : CompleteAt κ U) (hx : #X < κ)
    {p : X → I → Prop} (hs : ∀ᶠ i in (U : Filter I), ∃ x, p x i) :
    ∃ x, ∀ᶠ i in (U : Filter I), p x i := by
  by_contra hn
  have he : ∀ᶠ i in (U : Filter I), ∀ x, ¬p x i :=
    all_ae h hx (p := fun x i => ¬p x i) fun x =>
      Ultrafilter.eventually_not.mpr fun e => hn ⟨x,e⟩
  obtain ⟨i,⟨x,hx'⟩,hi⟩ := (hs.and he).exists
  exact hi x hx'

lemma as_countable {U : Ultrafilter I} (hu : CompleteAt κ U) (hk : ℵ₀ < κ) :
    CountableInterFilter (U : Filter I) :=
  ⟨fun S hS hs => hu S ((mk_le_aleph0_iff.mpr hS.to_subtype).trans_lt hk) hs⟩

lemma Cover.transfiniteOfBase {U : Ultrafilter I} (C : Cover κ X U)
    (hk : ℵ₀ < κ) (hu : CompleteAt κ U) {A : Set (Set X)}
    (ha : C.Bound A (fun i => #(C.D i)) b) (hb : #X ≤ b) (hx : κ ≤ #X) (hα : α.card < κ) :
    C.Bound A (fun i => jump #(C.D i) α) (jump b α) := by
  have _ := as_countable hu hk
  have hxb := hx.trans hb
  have hi := hk.le.trans hxb
  induction α using Ordinal.limitRecOn with
  | zero =>
    simp only [jump_zero]
    exact ha
  | add_one α ih =>
    simp only [jump_succ]
    exact C.successor (ih ((card_le_card (lt_add_one α).le).trans_lt hα))
  | limit α hlim ih =>
    intro T ht
    let d (i : I) := #(C.D i)
    choose q hq using fun i => ranks (T i)
      ((aleph0_pos.trans_le (C.inf i)).trans_le (le_jump _ α)) (ht i)
    let L (x : α.ToType) (i : I) :=
      {a ∈ T i | #(Iio (q i a)) < jump (d i) (typein LT.lt x)}
    have hl (x : α.ToType) (i : I) : #(L x i) ≤ jump (d i) (typein LT.lt x) := by
      let f : ↥(L x i) → (jump (d i) α).ord.ToType := fun a => q i a.val
      have hf : Injective f := fun a a' e =>
        Subtype.ext (hq i a.property.1 a'.property.1 e)
      apply Ordinal.mk_le_of_forall_mk_setOfPred_lt f hf
      intro a
      exact (mk_preimage_of_injective f (Iio (f a)) hf).trans_lt a.property.2
    have hs : #α.ToType < κ := (mk_toType _).trans_lt hα
    have sub : C.hit A T ⊆ ⋃ x, C.hit A (L x) := by
      intro a h
      have e := exists_ae hu hs (p := fun x i => a ∩ C.D i ∈ L x i)
        (h.2.mono fun i hi' => by
          obtain ⟨x,hx'⟩ := jump_limit hlim (rank_lt (q i (a ∩ C.D i)))
          exact ⟨x,hi',hx'⟩)
      obtain ⟨x,hx'⟩ := e
      exact mem_iUnion.mpr ⟨x,h.1,hx'⟩
    exact (mk_le_mk_of_subset sub).trans (union_bound (hi.trans (le_jump b _))
      (hs.le.trans (hxb.trans (le_jump _ _))) _ fun x =>
        (ih _ (typein_lt_self x) ((card_le_card (typein_lt_self x).le).trans_lt hα)
          _ (hl x)).trans (jump_strict _ (typein_lt_self x)).le)

lemma Cover.transfinite {U : Ultrafilter I} (C : Cover κ X U)
    (hk : ℵ₀ < κ) (hu : CompleteAt κ U) {A : Set (Set X)}
    (ha : Thin A b) (hb : #X ≤ b) (hx : κ ≤ #X) (hα : α.card < κ) :
    C.Bound A (fun i => jump #(C.D i) α) (jump b α) := by
  have _ := as_countable hu hk
  exact C.transfiniteOfBase hk hu (C.iterateBound ha hb (hk.le.trans hx) 0) hb hx hα

theorem countOrdinal (hk : StrongCompact κ) (hα : α.card < κ)
    (below : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < κ → 2 ^ ν ≤ jump ν α)
    (hx : κ ≤ #X) {A : Set (Set X)} (ha : Thin A b) (hb : #X ≤ b) :
    #A ≤ jump b α := by
  obtain ⟨U,hf,hc⟩ := hk.2 X hx
  have _ := as_countable (κ := κ) (U := U) hc hk.1
  obtain ⟨C⟩ := minimalCover U hf hk.1 hx
  exact C.finish (C.transfinite hk.1 hc ha hb hx hα)
    (fun i => below _ (C.inf i) (C.small i))

end Propagation
