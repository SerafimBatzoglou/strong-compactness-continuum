module

public import Propagation.Source
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


variable {J Z : Type u} {V : J → Type u}

def bundle (e : ∀ j, V j ↪ X) (f : ∀ j, Z → Set (V j)) (z : Z) :=
  ⋃ j, e j '' f j z

lemma section_eq (e : ∀ j, V j ↪ X) (f : ∀ j, Z → Set (V j))
    (he : ∀ j k a b, e j a = e k b → j = k) (z : Z) (j : J) :
    e j ⁻¹' bundle e f z = f j z := by
  ext a
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show e j a ∈ bundle e f z from h)
    obtain ⟨b,hb,eq⟩ := hk
    obtain rfl := he _ _ _ _ eq
    exact (e _).injective eq ▸ hb
  · intro h
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ h⟩

namespace Cover

variable [∀ j, LinearOrder (V j)] [∀ j, WellFoundedLT (V j)]
  {U : Ultrafilter I} (C : Cover κ X U)

def differences (e : ∀ j, V j ↪ X) (T : Set (Set X)) :=
  ⋃ j, e j '' coords ((fun t => e j ⁻¹' t) '' T)

lemma diff_size (e : ∀ j, V j ↪ X) (T : Set (Set X)) :
    #(differences e T) ≤ #J * (#T * #T) := by
  apply (mk_iUnion_le _).trans
  apply mul_le_mul' le_rfl
  apply ciSup_le'
  intro j
  apply mk_image_le.trans
  unfold coords
  refine mk_range_le.trans ((mk_subtype_le _).trans ?_)
  simp only [mk_prod,Cardinal.lift_id]
  exact mul_le_mul' mk_image_le mk_image_le

lemma large (hc : CompleteAt κ U) (hx : κ ≤ #X) {m : Cardinal.{u}} (hm : m < κ) :
    ∀ᶠ i in (U : Filter I), m ≤ #(C.D i) := by
  obtain ⟨z,hz⟩ := le_mk_iff_exists_set.mp (hm.le.trans hx)
  have he := all_ae hc (hz.trans_lt hm) (p := fun x : ↥z => fun i => x.val ∈ C.D i)
    (fun x => C.fine x.val)
  exact he.mono fun i hi => hz.ge.trans (mk_le_mk_of_subset fun _ h => hi ⟨_,h⟩)

lemma shared_set (hk : StrongCompact κ) (hc : CompleteAt κ U) (hx : κ ≤ #X)
    (hj : #J < κ) (e : ∀ j, V j ↪ X) (T : I → Set (Set X))
    (ht : ∀ i, #(T i) < #(C.D i)) :
    ∃ u : Set X, #u < #X ∧ ∀ a b : Set X,
      (∀ᶠ i in (U : Filter I), a ∩ C.D i ∈ T i) →
      (∀ᶠ i in (U : Filter I), b ∩ C.D i ∈ T i) →
      ∀ j, (e j ⁻¹' a) ∩ (e j ⁻¹' u) = (e j ⁻¹' b) ∩ (e j ⁻¹' u) →
        e j ⁻¹' a = e j ⁻¹' b := by
  classical
  let S (i : I) := if #J < #(C.D i) then differences e (T i) else ∅
  have hs (i) : #(S i) < #(C.D i) := by
    unfold S
    split
    · exact (diff_size _ _).trans_lt (mul_lt_of_lt (C.inf _) ‹_›
        (mul_lt_of_lt (C.inf _) (ht _) (ht _)))
    · simpa using aleph0_pos.trans_le (C.inf i)
  let u := {a | ∀ᶠ i in (U : Filter I), a ∈ S i}
  have hl := C.large hc hx (hk.strongLimit.isSuccPrelimit.succ_lt hj)
  refine ⟨u,C.small_coords S hs,fun a b ha hb j he => ?_⟩
  by_contra ne
  let x := wellFounded_lt.min (diffs (e j ⁻¹' a) (e j ⁻¹' b)) (diff_nonempty ne)
  have hx' : x ∈ e j ⁻¹' u := by
    refine (((ha.and hb).and (C.fine (e j x))).and hl).mono fun i hi => ?_
    simp only [S,succ_le_iff.mp hi.2,ite_true]
    refine mem_iUnion.mpr ⟨j,mem_image_of_mem _ ?_⟩
    exact first_mem (D := e j ⁻¹' C.D i) ne
      (mem_image_of_mem (fun t => e j ⁻¹' t) hi.1.1.1)
      (mem_image_of_mem (fun t => e j ⁻¹' t) hi.1.1.2) hi.1.2
  have hd : ¬ (x ∈ e j ⁻¹' a ↔ x ∈ e j ⁻¹' b) :=
    wellFounded_lt.min_mem _ (diff_nonempty ne)
  apply hd
  have eq : x ∈ (e j ⁻¹' a) ∩ (e j ⁻¹' u) ↔ x ∈ (e j ⁻¹' b) ∩ (e j ⁻¹' u) := by rw [he]
  simpa only [mem_inter_iff,hx',and_true] using eq


/-- Count the captured indices by a union of the large enough sections. -/
lemma section_count (hk : StrongCompact κ) (hc : CompleteAt κ U) (hx : κ ≤ #X)
    (hxl : #X ≤ l) (hj : #J < κ) (e : ∀ j, V j ↪ X)
    (he : ∀ j k a b, e j a = e k b → j = k)
    (f : ∀ j, Z → Set (V j)) (L : J → Set Z)
    (hsep : ∀ j, InjOn (f j) (L j))
    (hthin : ∀ j, Thin (f j '' L j) l)
    (hcovers : ∀ θ : Cardinal.{u}, θ < #X → ∀ z, ∃ j, θ < #(V j) ∧ z ∈ L j) :
    C.Bound (range (bundle e f)) (fun i => #(C.D i)) l := by
  classical
  have hi := hk.1.le.trans hx
  apply C.expand _ hxl hi
  intro T ht
  obtain ⟨u,hu,heq⟩ := C.shared_set hk hc hx hj e T ht
  let H := C.hit (range (bundle e f)) T
  let S (j : J) := {z ∈ L j | #u < #(V j) ∧ bundle e f z ∈ H}
  have sub : H ⊆ ⋃ j, bundle e f '' S j := by
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    obtain ⟨j,hj',hz'⟩ := hcovers _ hu z
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ ⟨hz',hj',mem_range_self _,hz⟩⟩
  apply (mk_le_mk_of_subset sub).trans
  apply union_bound (hi.trans hxl) (hj.le.trans (hx.trans hxl))
  intro j
  apply mk_image_le.trans
  by_cases hj' : #u < #(V j)
  · let s := e j ⁻¹' u
    let g (z : Z) := f j z ∩ s
    have inj : InjOn g (S j) := by
      intro z hz z' hz' eq
      apply hsep j hz.1 hz'.1
      rw [← section_eq e f he z j,← section_eq e f he z' j]
      apply heq _ _ hz.2.2.2 hz'.2.2.2 j
      rw [section_eq e f he,section_eq e f he]
      exact eq
    have sub' : g '' S j ⊆ (fun a => a ∩ s) '' (f j '' L j) := by
      rintro _ ⟨z,hz,rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ hz.1)
    rw [← mk_image_eq_of_injOn _ _ inj]
    exact (mk_le_mk_of_subset sub').trans
      (hthin j s ((mk_preimage_of_injective _ _ (e j).injective).trans_lt hj'))
  · have eq : S j = ∅ := eq_empty_iff_forall_notMem.mpr fun z h => hj' h.2.1
    simp [eq]

end Cover

end Propagation
