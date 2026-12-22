module

public import Propagation.Statement

@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function Ordinal
universe u
namespace Propagation

variable {X Y I : Type u} {κ μ ν : Cardinal.{u}}

/-- Normality in the diagonal intersection formulation. -/
def Diagonal (U : Ultrafilter (Small κ X)) : Prop :=
  ∀ p : X → Small κ X → Prop, (∀ x, ∀ᶠ i in (U : Filter (Small κ X)), p x i) →
    ∀ᶠ i in (U : Filter (Small κ X)), ∀ x ∈ i.val, p x i

/-- Normal fine measure formulation, in a fixed universe. -/
def Supercompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∀ (X : Type u), κ ≤ #X →
    ∃ U : Ultrafilter (Small κ X),
      Fine U (fun i => i.val) ∧ CompleteAt κ U ∧ Diagonal U

def MeasurableAt (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter (Points κ),
    CompleteAt κ U ∧ ∀ x, ∀ᶠ y in (U : Filter (Points κ)), y ≠ x

def LimitOf (P : Cardinal.{u} → Prop) (κ : Cardinal.{u}) : Prop :=
  ∀ b < κ, ∃ d, b < d ∧ d < κ ∧ P d

theorem Supercompact.strongCompact (h : Supercompact κ) : StrongCompact κ := by
  refine ⟨h.1, fun X hx => ?_⟩
  obtain ⟨U,hf,hc,_⟩ := h.2 X hx
  exact ⟨U,hf,hc⟩

lemma CompleteAt.push {U : Ultrafilter X} (h : CompleteAt κ U) (f : X → Y) :
    CompleteAt κ (U.map f) := by
  intro S hs he
  have e : ∀ᶠ x in (U : Filter X), ∀ a : ↥S, f x ∈ a.val :=
    all_ae h hs (p := fun a x => f x ∈ a.val) fun a => he a.val a.property
  exact e.mono fun x hx a ha => hx ⟨a,ha⟩

lemma measurable_of_measure (hX : #X = κ) (hk : ℵ₀ < κ)
    (U : Ultrafilter X) (hc : CompleteAt κ U)
    (hf : ∀ x, ∀ᶠ y in (U : Filter X), y ≠ x) : MeasurableAt κ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (mk_ord_toType κ).symm)
  refine ⟨hk,U.map e,hc.push e,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  exact (hf z).mono fun _ h => e.injective.ne h

theorem StrongCompact.measurable (hk : StrongCompact κ) : MeasurableAt κ := by
  classical
  obtain ⟨U,hf,hc⟩ := hk.2 (Points κ) (mk_ord_toType κ).ge
  have h (i : Small κ (Points κ)) : ∃ x, x ∉ i.val := by
    by_contra! he
    have eq := Set.eq_univ_of_forall he
    have s := i.property
    rw [eq, mk_univ, mk_ord_toType] at s
    exact s.false
  choose f h using h
  have hu : CompleteAt κ U := hc
  exact ⟨hk.1,U.map f,hu.push f,fun x =>
    (hf x).mono fun i hi he => h i (he.symm ▸ hi)⟩

/-- Every small set is null for a free κ-complete measure. -/
lemma avoids_small {U : Ultrafilter X} (hc : CompleteAt κ U)
    (hf : ∀ x, ∀ᶠ y in (U : Filter X), y ≠ x) {s : Set X} (hs : #s < κ) :
    ∀ᶠ x in (U : Filter X), x ∉ s :=
  (all_ae hc hs (p := fun a y => y ≠ a.val) fun a => hf a.val).mono
    fun x hx h => hx ⟨x,h⟩ rfl

/-- The sum of the fine measures along a free measure on κ is fine and
κ-complete. No normality is needed in this step. -/
theorem MeasurableAt.strongCompact_of_limit (hk : MeasurableAt κ)
    (hl : LimitOf StrongCompact κ) : StrongCompact κ := by
  classical
  obtain ⟨hu,W,hW,hw⟩ := hk
  refine ⟨hu,fun X hX => ?_⟩
  choose d hd hd' hc using fun i : Points κ => hl _ (rank_lt i)
  have h (i : Points κ) :
      ∃ U : Ultrafilter (Small κ X), Fine U (fun z => z.val) ∧ CompleteAt (d i) U := by
    obtain ⟨V,hf,hv⟩ := (hc i).2 X ((hd' i).le.trans hX)
    let f : Small (d i) X → Small κ X := fun s => ⟨s.val,s.property.trans (hd' i)⟩
    have hv' : CompleteAt (d i) V := hv
    exact ⟨V.map f,fun x => hf x,hv'.push f⟩
  choose V hf hv using h
  refine ⟨W.bind V,fun x => Eventually.of_forall (f := (W : Filter (Points κ))) fun i => hf i x,?_⟩
  intro S hs he
  have hs' : ∀ᶠ i in (W : Filter (Points κ)), ∀ s : ↥S, s.val ∈ V i :=
    all_ae hW hs (p := fun s i => s.val ∈ V i) fun s => he _ s.property
  have htail : ∀ᶠ i in (W : Filter (Points κ)), #S ≤ #(Iio i) := by
    let T := {i : Points κ | #(Iio i) < #S}
    have hb : #T ≤ #S := by
      apply Ordinal.mk_le_of_forall_mk_setOfPred_lt (fun i : ↥T => i.val) Subtype.val_injective
      intro i
      exact (mk_preimage_of_injective _ (Iio i.val) Subtype.val_injective).trans_lt i.property
    exact (avoids_small hW hw (hb.trans_lt hs)).mono fun i hi => le_of_not_gt hi
  exact (htail.and hs').mono fun i hi =>
    hv i S (hi.1.trans_lt (hd i)) (fun s h => hi.2 ⟨s,h⟩)

end Propagation
