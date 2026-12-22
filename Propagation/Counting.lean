module

public import Propagation.Traces
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

variable {X I : Type u} {κ b c : Cardinal.{u}} {U : Ultrafilter I}

lemma rel_bound {Y : Type u} (R : Y → Y → Prop) [IsWellOrder Y R]
    (h : ∀ a, #({z | R z a} : Set Y) < c) : #Y ≤ c := by
  let _ := IsWellOrder.linearOrder R
  let _ : WellFoundedLT Y := IsWellOrder.wf (r := R)
  exact Ordinal.mk_le_of_forall_mk_setOfPred_lt id injective_id h

namespace Cover
variable (C : Cover κ X U) {A : Set (Set X)}

/-- A bound for all tests of a given pointwise size. -/
def Bound (A : Set (Set X)) (τ : I → Cardinal.{u}) (c : Cardinal.{u}) : Prop :=
  ∀ T : I → Set (Set X), (∀ i, #(T i) ≤ τ i) → #(C.hit A T) ≤ c

lemma eq_of_eq_restr (a a' : Set X)
    (h : ∀ᶠ i in (U : Filter I), a ∩ C.D i = a' ∩ C.D i) : a = a' := by
  ext x
  obtain ⟨i,he,hx⟩ := (h.and (C.fine x)).exists
  have e : x ∈ a ∩ C.D i ↔ x ∈ a' ∩ C.D i := by rw [he]
  simpa only [mem_inter_iff,hx,and_true] using e

/-- Order the captured sets by local ranks modulo the ultrafilter.
    Each predecessor set is captured by tests one cardinal smaller. -/
lemma successor [CountableInterFilter (U : Filter I)] {τ : I → Cardinal.{u}}
    (h : C.Bound A τ c) : C.Bound A (fun i => succ (τ i)) (succ c) := by
  classical
  intro T ht
  choose q hq using fun i => ranks (T i) ((show (0 : Cardinal.{u}) ≤ τ i from bot_le).trans_lt (lt_succ (τ i))) (ht i)
  let H := C.hit A T
  let f (a : H) (i : I) := q i (a.val ∩ C.D i)
  let R (a a' : H) := ∀ᶠ i in (U : Filter I), f a i < f a' i
  have hw : WellFounded R := mod_wf (B := fun i => (succ (τ i)).ord.ToType) U f
  have ht' : Std.Trichotomous R := by
    constructor
    intro a a' hn hn'
    have h₁ : ∀ᶠ i in (U : Filter I), ¬ f a i < f a' i := Ultrafilter.eventually_not.mpr hn
    have h₂ : ∀ᶠ i in (U : Filter I), ¬ f a' i < f a i := Ultrafilter.eventually_not.mpr hn'
    apply Subtype.ext
    apply C.eq_of_eq_restr
    exact ((a.property.2.and a'.property.2).and (h₁.and h₂)).mono fun i hi =>
      hq i hi.1.1 hi.1.2 (le_antisymm (le_of_not_gt hi.2.2) (le_of_not_gt hi.2.1))
  let _ : IsWellOrder (↥H) R := { wf := hw, toTrichotomous := ht' }
  apply rel_bound R
  intro a
  let L (i : I) := {x ∈ T i | q i x ∈ Iio (f a i)}
  have hl (i : I) : #(L i) ≤ τ i :=
    lt_succ_iff.mp ((restrict_bound (hq i) _).trans_lt (rank_lt (f a i)))
  let P : Set (↥H) := {a' | R a' a}
  have sub : Subtype.val '' P ⊆ C.hit A L := by
    rintro _ ⟨a',ha',rfl⟩
    exact ⟨a'.property.1,a'.property.2.and ha'⟩
  apply lt_succ_iff.mpr
  change #P ≤ c
  rw [← mk_image_eq_of_injOn _ P (injOn_of_injective Subtype.val_injective)]
  exact (mk_le_mk_of_subset sub).trans (h L hl)

lemma finish {τ : I → Cardinal.{u}} (h : C.Bound A τ c)
    (hp : ∀ i, 2 ^ #(C.D i) ≤ τ i) : #A ≤ c := by
  let T (i : I) := 𝒫 (C.D i)
  have sub : A ⊆ C.hit A T := fun _ ha =>
    ⟨ha,Eventually.of_forall (fun _ => inter_subset_right)⟩
  exact (mk_le_mk_of_subset sub).trans (h T (fun i => (mk_powerset _).trans_le (hp i)))

end Cover

/-- Cardinal reached by taking n successive successors. -/
def step (b : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => b
  | n+1 => succ (step b n)

lemma le_step (b : Cardinal.{u}) (n : ℕ) : b ≤ step b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_succ _)

lemma step_mono (h : b ≤ c) (n : ℕ) : step b n ≤ step c n := by
  induction n with
  | zero => exact h
  | succ n ih => exact succ_le_succ ih

lemma Cover.iterateBound {A : Set (Set X)} [CountableInterFilter (U : Filter I)]
    (C : Cover κ X U) (ha : Thin A b) (hb : #X ≤ b) (hx : ℵ₀ ≤ #X) (n : ℕ) :
    C.Bound A (fun i => step #(C.D i) n) (step b n) := by
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT X
  induction n with
  | zero => exact C.hit_le ha hb hx
  | succ n ih => exact C.successor ih

/-- The trace bound at every fixed finite gap. -/
theorem countFinite (hk : StrongCompact κ) (n : ℕ)
    (below : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < κ → 2 ^ ν ≤ step ν n)
    (hx : κ ≤ #X) {A : Set (Set X)} (ha : Thin A b) (hb : #X ≤ b) :
    #A ≤ step b n := by
  obtain ⟨U,hf,hc⟩ := hk.obtainFilter hx
  obtain ⟨C⟩ := minimalCover U hf hk.1 hx
  exact C.finish (C.iterateBound ha hb (hk.1.le.trans hx) n)
    (fun i => below _ (C.inf i) (C.small i))

end Propagation
