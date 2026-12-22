module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.CountableInter
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

/-! All cardinal bounds and index types are in the same universe.
A fine, countably complete ultrafilter is enough for the finite proof. -/

variable {X Y I : Type u} {κ b : Cardinal.{u}}

abbrev Small (κ : Cardinal.{u}) (X : Type u) := {s : Set X // #s < κ}

def Fine (U : Ultrafilter I) (D : I → Set X) : Prop :=
  ∀ x, ∀ᶠ i in (U : Filter I), x ∈ D i

/-- The fine ultrafilter formulation of strong compactness. -/
def StrongCompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∀ (X : Type u), κ ≤ #X →
    ∃ U : Ultrafilter (Small κ X), Fine U (fun i => i.val) ∧
      ∀ S : Set (Set (Small κ X)), #S < κ →
        (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U

theorem StrongCompact.obtainFilter (h : StrongCompact κ) (hX : κ ≤ #X) :
    ∃ U : Ultrafilter (Small κ X), Fine U (fun i => i.val) ∧
      CountableInterFilter (U : Filter (Small κ X)) := by
  obtain ⟨U,hU,hc⟩ := h.2 X hX
  exact ⟨U,hU,⟨fun S hS hs => hc S ((mk_le_aleph0_iff.mpr hS.to_subtype).trans_lt h.1) hs⟩⟩

lemma union_bound (hb : ℵ₀ ≤ b) (hi : #I ≤ b) (s : I → Set X) (hs : ∀ i, #(s i) ≤ b) :
    #(⋃ i, s i) ≤ b :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self hb))

lemma ranks (s : Set X) (hb : 0 < b) (h : #s ≤ b) :
    ∃ q : X → b.ord.ToType, InjOn q s := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def (↥s) b.ord.ToType).mp (h.trans_eq (mk_ord_toType b).symm)
  obtain ⟨a⟩ : Nonempty b.ord.ToType :=
    mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact hb.ne')
  let q := Function.extend (Subtype.val : s → X) e (fun _ => a)
  have he (x : s) : q x.val = e x := Subtype.val_injective.extend_apply _ _ x
  refine ⟨q, fun x hx y hy eq => ?_⟩
  exact congrArg Subtype.val (e.injective
    ((he ⟨x,hx⟩).symm.trans (eq.trans (he ⟨y,hy⟩))))

lemma rank_lt (x : b.ord.ToType) : #(Iio x) < b := by
  exact (mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType b)

lemma rank_le_lt (hb : ℵ₀ ≤ b) (x : b.ord.ToType) : #(Iic x) < b := by
  exact (mk_Iic_lt x (by rw [mk_ord_toType, Ordinal.type_toType])
    (by rwa [mk_ord_toType])).trans_eq (mk_ord_toType b)

lemma restrict_bound {s : Set X} {q : X → Y} (h : InjOn q s) (t : Set Y) :
    #({x ∈ s | q x ∈ t} : Set X) ≤ #t := by
  let r := {x ∈ s | q x ∈ t}
  have hr : InjOn q r := h.mono (fun _ hx => hx.1)
  rw [← mk_image_eq_of_injOn _ _ hr]
  exact mk_le_mk_of_subset (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)

/-- Countable completeness rules out an infinite descending sequence
    in the pointwise order modulo the filter, even for dependent ranks. -/
lemma mod_wf {B : I → Type*} [∀ i, LT (B i)] [∀ i, WellFoundedLT (B i)]
    (U : Ultrafilter I) [CountableInterFilter (U : Filter I)]
    (f : X → ∀ i, B i) :
    WellFounded (fun x y => ∀ᶠ i in (U : Filter I), f x i < f y i) := by
  rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_iff]
  rintro ⟨g,hg⟩
  obtain ⟨i,hi⟩ := (eventually_countable_forall.mpr
    (show ∀ n : ℕ, ∀ᶠ i in (U : Filter I), f (g (n+1)) i < f (g n) i from hg)).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α := B i))).false ⟨fun n => f (g n) i,hi⟩

/-- A smallest fine cover modulo U, made infinite everywhere. -/
structure Cover (κ : Cardinal.{u}) (X : Type u) (U : Ultrafilter I) where
  D : I → Set X
  fine : Fine U D
  inf : ∀ i, ℵ₀ ≤ #(D i)
  small : ∀ i, #(D i) < κ
  minimal : ∀ E : I → Set X, Fine U E → ¬ ∀ᶠ i in (U : Filter I), #(E i) < #(D i)

theorem minimalCover (U : Ultrafilter (Small κ X))
    [CountableInterFilter (U : Filter (Small κ X))]
    (hf : Fine U (fun i => i.val)) (hk : ℵ₀ < κ) (hx : κ ≤ #X) :
    Nonempty (Cover κ X U) := by
  classical
  let I := Small κ X
  let W := {D : I → Set X | Fine U D}
  have hw : W.Nonempty := ⟨fun i => i.val,hf⟩
  obtain ⟨D,hD,hmin⟩ := (mod_wf (B := fun _ => Cardinal.{u}) U
    (fun (E : I → Set X) i => #(E i))).has_min W hw
  change Fine U D at hD
  obtain ⟨z,hz⟩ := le_mk_iff_exists_set.mp (hk.le.trans hx)
  have zc : Countable (↥z) := mk_le_aleph0_iff.mp hz.le
  have hi : ∀ᶠ i in (U : Filter I), ℵ₀ ≤ #(D i) := by
    have he : ∀ᶠ i in (U : Filter I), ∀ x : z, x.val ∈ D i :=
      eventually_countable_forall.mpr (fun x => hD x.val)
    exact he.mono fun i hi => hz.ge.trans (mk_le_mk_of_subset (fun x h => hi ⟨x,h⟩))
  have hs : ∀ᶠ i in (U : Filter I), #(D i) < κ := by
    by_contra hn
    apply hmin (fun i => i.val) hf
    exact (Ultrafilter.eventually_not.mpr hn).mono fun i h => i.property.trans_le (le_of_not_gt h)
  let E (i : I) := if ℵ₀ ≤ #(D i) ∧ #(D i) < κ then D i else z
  have he : ∀ᶠ i in (U : Filter I), E i = D i := (hi.and hs).mono fun _ h => ite_eq_left h
  refine ⟨E,fun x => (he.and (hD x)).mono fun i h => h.1.symm ▸ h.2,?_,?_,?_⟩
  · intro i
    unfold E
    split
    · exact ‹_ ∧ _›.1
    · exact hz.ge
  · intro i
    unfold E
    split
    · exact ‹_ ∧ _›.2
    · exact hz.trans_lt hk
  · intro S hs' lt
    apply hmin S hs'
    exact (lt.and he).mono fun i h => h.1.trans_eq (congrArg (fun s : Set X => #s) h.2)

end Propagation
