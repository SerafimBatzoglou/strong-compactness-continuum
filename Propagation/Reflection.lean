module

public import Propagation.Measures

@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function Ordinal
universe u
namespace Propagation

variable {X Y I : Type u} {κ μ ν : Cardinal.{u}}

/-! We reflect a full measure through a normal fine measure on small
families of subsets. This avoids taking a class ultrapower of the universe. -/

abbrev Frame (κ : Cardinal.{u}) (X : Type u) := Small κ (Set X)

def slice (i : Frame κ X) := {x : X | {x} ∈ i.val}

variable {U : Ultrafilter (Frame κ X)}

lemma slice_lt (i : Frame κ X) : #(slice i) < κ := by
  let f : ↥(slice i) → ↥i.val := fun x => ⟨{x.val},x.property⟩
  have hi : Injective f := by
    intro a b e
    exact Subtype.ext (Set.singleton_injective (congrArg Subtype.val e))
  exact (Cardinal.mk_le_of_injective hi).trans_lt i.property

lemma slice_large (hf : Fine U (fun i => i.val)) (hc : CompleteAt κ U)
    (hx : κ ≤ #X) (h : μ < κ) :
    ∀ᶠ i in (U : Filter (Frame κ X)), μ ≤ #(slice i) := by
  obtain ⟨s,_,he⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (h.le.trans (hx.trans_eq (mk_univ (α := X)).symm))
  rw [← he] at h ⊢
  have g := all_ae hc h (p := fun a i => a.val ∈ slice i) (fun a => hf {a.val})
  exact g.mono fun _ hi => mk_le_mk_of_subset (fun x h => hi ⟨x,h⟩)

lemma Diagonal.on_slice (hd : Diagonal U) (p : X → Frame κ X → Prop)
    (h : ∀ x, ∀ᶠ i in (U : Filter (Frame κ X)), p x i) :
    ∀ᶠ i in (U : Filter (Frame κ X)), ∀ x ∈ slice i, p x i := by
  have he : ∀ A : Set X, ∀ᶠ i in (U : Filter (Frame κ X)), ∀ x, A = {x} → p x i := by
    intro A
    by_cases ha : ∃ y, A = {y}
    · obtain ⟨y,rfl⟩ := ha
      exact (h y).mono fun i hi x hx => Set.singleton_injective hx ▸ hi
    exact Eventually.of_forall fun _ x e => (ha ⟨x,e⟩).elim
  exact (hd _ he).mono fun i hi x hx => hi {x} hx x rfl

/-- A point chosen from each small family is constant almost everywhere. -/
lemma Diagonal.pick (hd : Diagonal U) (f : Frame κ X → Set X)
    (h : ∀ᶠ i in (U : Filter (Frame κ X)), f i ∈ i.val) :
    ∃ b, ∀ᶠ i in (U : Filter (Frame κ X)), f i = b := by
  by_contra hn
  have he := hd (fun b i => f i ≠ b)
    (fun b => Ultrafilter.eventually_not.mpr fun h => hn ⟨b,h⟩)
  obtain ⟨i,hi,hi'⟩ := (h.and he).exists
  exact hi' (f i) hi rfl

lemma ae_witness {V : Filter I} [Nonempty Y] {p : I → Y → Prop}
    (h : ∀ᶠ i in V, ∃ y, p i y) : ∃ f : I → Y, ∀ᶠ i in V, p i (f i) := by
  classical
  choose! f hf using show ∀ i, (∃ y, p i y) → ∃ y, p i y from fun _ e => e
  exact ⟨f,h.mono hf⟩

/-- Every subset of the slice is represented by a member of the family. -/
lemma Diagonal.represents (hd : Diagonal U) (hf : Fine U (fun i => i.val)) :
    ∀ᶠ i in (U : Filter (Frame κ X)), ∀ A : Set X, ∃ B ∈ i.val,
      ∀ x ∈ slice i, x ∈ B ↔ x ∈ A := by
  classical
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  push Not at hb
  obtain ⟨A,ha⟩ := ae_witness hb
  let B := {x | ∀ᶠ i in (U : Filter (Frame κ X)), x ∈ A i}
  have g (x : X) : ∀ᶠ i in (U : Filter (Frame κ X)), x ∈ B ↔ x ∈ A i := by
    by_cases hx : x ∈ B
    · exact (show ∀ᶠ i in (U : Filter (Frame κ X)), x ∈ A i from hx).mono
        fun i hi => iff_of_true hx hi
    exact (Ultrafilter.eventually_not.mpr (show ¬∀ᶠ i in (U : Filter (Frame κ X)),
      x ∈ A i from hx)).mono fun i hi => iff_of_false hx hi
  obtain ⟨i,⟨hs,ht⟩,he⟩ := ((ha.and (hf B)).and (hd.on_slice _ g)).exists
  obtain ⟨x,hx,hx'⟩ := hs B ht
  exact hx'.elim (fun h => h.2 ((he x hx).mp h.1)) (fun h => h.1 ((he x hx).mpr h.2))


/-- Closure under intersections of families with a fixed small index set. -/
lemma Diagonal.closed (hd : Diagonal U) (hf : Fine U (fun i => i.val))
    (hc : CompleteAt κ U) (hy : #Y < κ) :
    ∀ᶠ i in (U : Filter (Frame κ X)), ∀ f : Y → Set X,
      (∀ y, f y ∈ i.val) → (⋂ y, f y) ∈ i.val := by
  classical
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  push Not at hb
  obtain ⟨f,he⟩ := ae_witness hb
  choose b h using fun y => hd.pick (fun i => f i y) (he.mono fun _ hi => hi.1 y)
  obtain ⟨i,⟨hi,hb⟩,hf'⟩ := ((he.and (hf (⋂ y, b y))).and
    (all_ae hc hy (p := fun y i => f i y = b y) h)).exists
  exact hi.2 ((funext hf' : f i = b).symm ▸ hb)

lemma slice_rank {i : Frame κ (Points κ)} (h : μ < #(slice i)) :
    ∃ x ∈ slice i, μ ≤ #(Iio x) := by
  by_contra! hn
  apply h.not_ge
  apply Ordinal.mk_le_of_forall_mk_setOfPred_lt
    (fun x : ↥(slice i) => x.val) Subtype.val_injective
  intro x
  exact (mk_preimage_of_injective _ (Iio x.val) Subtype.val_injective).trans_lt
    (hn _ x.property)

variable {V : Ultrafilter (Frame κ (Points κ))}

/-- The small family is closed under intersections indexed below the
cardinality of its own slice. -/
lemma Diagonal.closed_small (hd : Diagonal V) (hf : Fine V (fun i => i.val))
    (hc : CompleteAt κ V) :
    ∀ᶠ i in (V : Filter (Frame κ (Points κ))), ∀ S : Set (Set (Points κ)),
      #S < #(slice i) → S ⊆ i.val → ⋂₀ S ∈ i.val := by
  classical
  have g := hd.on_slice (fun x i => ∀ f : ↥(Iio x) → Set (Points κ),
    (∀ y, f y ∈ i.val) → (⋂ y, f y) ∈ i.val) fun x =>
      hd.closed hf hc (rank_lt x)
  filter_upwards [g,hf Set.univ] with i hi hall S hs hsub
  obtain ⟨x,hx,h⟩ := slice_rank hs
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let f := Function.extend e (Subtype.val : ↥S → Set (Points κ)) (fun _ => Set.univ)
  have he (s : S) : f (e s) = s.val := e.injective.extend_apply _ _ s
  have hdich (y : ↥(Iio x)) : f y ∈ S ∨ f y = Set.univ := by
    by_cases h : ∃ s, e s = y
    · obtain ⟨s,rfl⟩ := h
      exact Or.inl ((he s).symm ▸ s.property)
    exact Or.inr (Function.extend_apply' _ _ _ h)
  have hh : ⋂₀ S = ⋂ y, f y := by
    ext z
    simp only [Set.mem_sInter,Set.mem_iInter]
    constructor
    · intro h y
      rcases hdich y with h' | h'
      · exact h _ h'
      · rw [h']; exact mem_univ _
    intro h s hs
    simpa only [he] using h (e ⟨s,hs⟩)
  rw [hh]
  apply hi x hx f
  intro y
  exact (hdich y).elim (fun hy => hsub hy) (fun hy => hy.symm ▸ hall)

end Propagation
