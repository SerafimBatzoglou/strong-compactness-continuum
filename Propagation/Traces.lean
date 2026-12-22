module

public import Propagation.Base
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

variable {X I : Type u} {κ b : Cardinal.{u}} {U : Ultrafilter I}

/-- Upper bound on the number of restrictions to each small set of coordinates. -/
def Thin (A : Set (Set X)) (b : Cardinal.{u}) : Prop :=
  ∀ s : Set X, #s < #X → #((fun a => a ∩ s) '' A) ≤ b

namespace Cover
variable (C : Cover κ X U)

/-- The family of sets whose restrictions pass the tests almost everywhere. -/
def hit (A : Set (Set X)) (T : I → Set (Set X)) : Set (Set X) :=
  {a ∈ A | ∀ᶠ i in (U : Filter I), a ∩ C.D i ∈ T i}

lemma small_coords (S : I → Set X) (hs : ∀ i, #(S i) < #(C.D i)) :
    #({x | ∀ᶠ i in (U : Filter I), x ∈ S i} : Set X) < #X := by
  let s := {x | ∀ᶠ i in (U : Filter I), x ∈ S i}
  by_contra! hn
  obtain ⟨e⟩ := (Cardinal.le_def X (↥s)).mp hn
  let f := (Subtype.val : s → X) ∘ e
  apply C.minimal (fun i => f ⁻¹' S i) (fun x => (e x).property)
  exact Eventually.of_forall fun i =>
    (mk_preimage_of_injective _ _ (Subtype.val_injective.comp e.injective)).trans_lt (hs i)

lemma cofinal (p : ∀ i, X → (#(C.D i)).ord.ToType)
    (hp : ∀ i, InjOn (p i) (C.D i)) (r : ∀ i, (#(C.D i)).ord.ToType) :
    ∃ x, ∀ᶠ i in (U : Filter I), r i ≤ p i x := by
  by_contra! hn
  apply C.minimal (fun i => {x ∈ C.D i | p i x ∈ Iio (r i)})
  · intro x
    exact (C.fine x).and (hn x)
  · exact Eventually.of_forall fun i =>
      (restrict_bound (hp i) _).trans_lt (rank_lt (r i))

section
variable [LinearOrder X] [WellFoundedLT X]

def diffs (a b : Set X) : Set X := {x | ¬ (x ∈ a ↔ x ∈ b)}

omit [LinearOrder X] [WellFoundedLT X] in
lemma diff_nonempty {a b : Set X} (hne : a ≠ b) : (diffs a b).Nonempty := by
  by_contra hn
  apply hne
  exact Set.ext fun x => by_contra fun h => hn ⟨x,h⟩

/-- Collect first differences of pairs. Restrict the domain to unequal pairs
    so that no default coordinate is required. -/
def coords (t : Set (Set X)) : Set X :=
  Set.range fun p : {p : (↥t) × (↥t) // p.1.val ≠ p.2.val} =>
    wellFounded_lt.min (diffs p.val.1.val p.val.2.val) (diff_nonempty p.property)

lemma coords_lt {t : Set (Set X)} {d : Cardinal.{u}} (hd : ℵ₀ ≤ d) (ht : #t < d) :
    #(coords t) < d := by
  unfold coords
  refine mk_range_le.trans_lt ((mk_subtype_le _).trans_lt ?_)
  rw [mk_prod, lift_id]
  exact mul_lt_of_lt hd ht ht

lemma first_mem {a b D : Set X} {t : Set (Set X)} (h : a ≠ b)
    (ha : a ∩ D ∈ t) (hb : b ∩ D ∈ t)
    (hx : wellFounded_lt.min (diffs a b) (diff_nonempty h) ∈ D) :
    wellFounded_lt.min (diffs a b) (diff_nonempty h) ∈ coords t := by
  let x := wellFounded_lt.min (diffs a b) (diff_nonempty h)
  have dx : ¬ (x ∈ a ↔ x ∈ b) := wellFounded_lt.min_mem (diffs a b) (diff_nonempty h)
  have d : x ∈ diffs (a ∩ D) (b ∩ D) := by
    change ¬ (x ∈ a ∩ D ↔ x ∈ b ∩ D)
    have hd : x ∈ D := hx
    simpa only [mem_inter_iff, hd, and_true] using dx
  have ne : a ∩ D ≠ b ∩ D := fun e => d (by rw [e])
  refine ⟨⟨(⟨a ∩ D,ha⟩,⟨b ∩ D,hb⟩),ne⟩, ?_⟩
  let y := wellFounded_lt.min (diffs (a ∩ D) (b ∩ D)) (diff_nonempty ne)
  have dy : ¬ (y ∈ a ∩ D ↔ y ∈ b ∩ D) := wellFounded_lt.min_mem (diffs (a ∩ D) (b ∩ D)) (diff_nonempty ne)
  have hy : y ∈ diffs a b := fun e => dy (and_congr e Iff.rfl)
  exact le_antisymm (WellFoundedLT.min_le d) (WellFoundedLT.min_le hy)

lemma hit_lt {A : Set (Set X)} (ha : Thin A b) (T : I → Set (Set X))
    (ht : ∀ i, #(T i) < #(C.D i)) : #(C.hit A T) ≤ b := by
  let s := {x | ∀ᶠ i in (U : Filter I), x ∈ coords (T i)}
  have hs : #s < #X := C.small_coords (fun i => coords (T i))
    fun i => coords_lt (C.inf i) (ht i)
  have hinj : InjOn (fun a => a ∩ s) (C.hit A T) := by
    intro a h₁ a' h₂ eq
    by_contra ne
    let x := wellFounded_lt.min (diffs a a') (diff_nonempty ne)
    have hxs : x ∈ s := ((h₁.2.and h₂.2).and (C.fine x)).mono
      fun _ h => first_mem ne h.1.1 h.1.2 h.2
    have d : ¬ (x ∈ a ↔ x ∈ a') := wellFounded_lt.min_mem (diffs a a') (diff_nonempty ne)
    apply d
    have he : x ∈ a ∩ s ↔ x ∈ a' ∩ s := by dsimp only at eq; rw [eq]
    simpa only [mem_inter_iff,hxs,and_true] using he
  rw [← mk_image_eq_of_injOn _ _ hinj]
  exact (mk_le_mk_of_subset (image_mono (show C.hit A T ⊆ A from fun _ h => h.1))).trans (ha s hs)

end

lemma expand {A : Set (Set X)}
    (ha : ∀ T : I → Set (Set X), (∀ i, #(T i) < #(C.D i)) → #(C.hit A T) ≤ b)
    (hb : #X ≤ b) (hx : ℵ₀ ≤ #X)
    (T : I → Set (Set X)) (ht : ∀ i, #(T i) ≤ #(C.D i)) : #(C.hit A T) ≤ b := by
  choose p hp using fun i => ranks (C.D i) (aleph0_pos.trans_le (C.inf i)) le_rfl
  choose q hq using fun i => ranks (T i) (aleph0_pos.trans_le (C.inf i)) (ht i)
  let L (x : X) (i : I) := {a ∈ T i | q i a ∈ Iic (p i x)}
  have hs (x : X) (i : I) : #(L x i) < #(C.D i) :=
    (restrict_bound (hq i) _).trans_lt (rank_le_lt (C.inf i) _)
  have sub : C.hit A T ⊆ ⋃ x, C.hit A (L x) := by
    intro a h
    obtain ⟨x,he⟩ := C.cofinal p hp (fun i => q i (a ∩ C.D i))
    exact mem_iUnion.mpr ⟨x,h.1,h.2.and he⟩
  exact (mk_le_mk_of_subset sub).trans (union_bound (hx.trans hb) hb _
    fun x => ha _ (hs x))

lemma hit_le [LinearOrder X] [WellFoundedLT X] {A : Set (Set X)} (ha : Thin A b)
    (hb : #X ≤ b) (hx : ℵ₀ ≤ #X)
    (T : I → Set (Set X)) (ht : ∀ i, #(T i) ≤ #(C.D i)) : #(C.hit A T) ≤ b :=
  C.expand (C.hit_lt ha) hb hx T ht
end Cover
end Propagation
