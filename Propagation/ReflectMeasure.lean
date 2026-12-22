module

public import Propagation.Reflection

@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function Ordinal
universe u
namespace Propagation

variable {X Y I : Type u} {κ μ ν : Cardinal.{u}}

/-- A small family of subsets that represents the powerset of its slice. -/
structure Reflects (W : Ultrafilter (Points κ)) (i : Frame κ (Points κ)) : Prop where
  large : ℵ₀ < #(slice i)
  full : Set.univ ∈ i.val
  compl : ∀ A ∈ i.val, Aᶜ ∈ i.val
  closed : ∀ S : Set (Set (Points κ)), #S < #(slice i) → S ⊆ i.val → ⋂₀ S ∈ i.val
  meets : ∀ A ∈ i.val, A ∈ W → ∃ x ∈ slice i, x ∈ A
  represents : ∀ A : Set (Points κ), ∃ B ∈ i.val, ∀ x ∈ slice i, x ∈ B ↔ x ∈ A

variable {i : Frame κ (Points κ)} {W : Ultrafilter (Points κ)}

/-- The restriction of the global measure to sets in the small family. -/
def accepts (W : Ultrafilter (Points κ)) (i : Frame κ (Points κ)) (s : Set ↥(slice i)) :=
  ∃ A ∈ i.val, A ∈ W ∧ ∀ x : ↥(slice i), x.val ∈ A → x ∈ s

lemma Reflects.intersections (hi : Reflects W i) (hc : CompleteAt κ W)
    {S : Set (Set ↥(slice i))} (hs : #S < #(slice i)) (ha : ∀ s ∈ S, accepts W i s) :
    accepts W i (⋂₀ S) := by
  classical
  choose A he hw hsub using fun s : ↥S => ha s.val s.property
  have hl := (mk_range_le (f := A)).trans_lt hs
  refine ⟨⋂₀ range A,hi.closed _ hl ?_,hc _ (hl.trans (slice_lt i)) ?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact he s
  · rintro _ ⟨s,rfl⟩
    exact hw s
  intro x hx s h
  exact hsub ⟨s,h⟩ x (hx _ (mem_range_self _))

lemma Reflects.decide (hi : Reflects W i) (s : Set ↥(slice i)) :
    accepts W i s ∨ accepts W i sᶜ := by
  obtain ⟨B,hB,h⟩ := hi.represents (Subtype.val '' s)
  have he (x : ↥(slice i)) : x.val ∈ B ↔ x ∈ s :=
    (h _ x.property).trans (by
      constructor
      · rintro ⟨z,hz,e⟩
        exact Subtype.val_injective e ▸ hz
      exact fun hx => ⟨x,hx,rfl⟩)
  by_cases hb : B ∈ W
  · exact Or.inl ⟨B,hB,hb,fun x => (he x).mp⟩
  exact Or.inr ⟨Bᶜ,hi.compl B hB,Ultrafilter.compl_mem_iff_notMem.mpr hb,
    fun x h h' => h ((he x).mpr h')⟩

theorem Reflects.measurable (hi : Reflects W i) (hc : CompleteAt κ W)
    (hw : ∀ x, ∀ᶠ y in (W : Filter (Points κ)), y ≠ x) :
    MeasurableAt #(slice i) := by
  have full : accepts W i Set.univ :=
    ⟨Set.univ,hi.full,Filter.univ_mem,fun _ _ => trivial⟩
  have nonempty {s} (hs : accepts W i s) : s.Nonempty := by
    obtain ⟨A,hA,ha,hsub⟩ := hs
    obtain ⟨x,hx,hx'⟩ := hi.meets A hA ha
    exact ⟨⟨x,hx⟩,hsub _ hx'⟩
  have inter {s t} (hs : accepts W i s) (ht : accepts W i t) :
      accepts W i (s ∩ t) := by
    have h : #({s,t} : Set (Set ↥(slice i))) < #(slice i) :=
      (mk_le_aleph0_iff.mpr ((Set.finite_singleton t).insert s).countable.to_subtype).trans_lt hi.large
    have e := hi.intersections hc h (by
      intro u hu
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl <;> assumption)
    simpa using e
  let F : Filter ↥(slice i) := {
    sets := {s | accepts W i s}
    univ_sets := full
    sets_of_superset := by
      rintro s t ⟨A,hA,ha,hsub⟩ h
      exact ⟨A,hA,ha,fun x hx => h (hsub x hx)⟩
    inter_sets := fun hs ht => inter hs ht }
  have dec (s : Set ↥(slice i)) : sᶜ ∉ F ↔ s ∈ F := by
    refine ⟨fun h => (hi.decide s).resolve_right h,?_⟩
    intro h hn
    obtain ⟨x,hx,hx'⟩ := nonempty (inter h hn)
    exact hx' hx
  let V := Ultrafilter.ofComplNotMemIff F dec
  refine measurable_of_measure rfl hi.large V (fun _ hs ha => hi.intersections hc hs ha) ?_
  intro x
  refine ⟨{x.val}ᶜ,hi.compl _ x.property,hw x.val,?_⟩
  exact fun y hy h => hy (congrArg Subtype.val h)


/-- Supercompactness reflects the existence of a measurable in any
prescribed class of limit points, without a class ultrapower in Lean. -/
theorem Supercompact.reflect_measurable_limit (hk : Supercompact κ)
    {P : Cardinal.{u} → Prop} (hp : LimitOf P κ) :
    ∃ μ < κ, MeasurableAt μ ∧ LimitOf P μ := by
  classical
  have hX : κ ≤ #(Points κ) := (mk_ord_toType _).ge
  obtain ⟨W,hW,hw⟩ := hk.strongCompact.measurable.2
  obtain ⟨V,hf,hc,hd⟩ := hk.2 (Set (Points κ))
    (hX.trans (Cardinal.mk_le_of_injective (Set.singleton_injective (α := Points κ))))
  let I := Frame κ (Points κ)
  have hit (A : Set (Points κ)) : ∀ᶠ i in (V : Filter I),
      A ∈ W → ∃ x ∈ slice i, x ∈ A := by
    by_cases h : A ∈ W
    · obtain ⟨x,hx⟩ := Filter.nonempty_of_mem (f := (W : Filter (Points κ))) h
      exact (hf {x}).mono fun _ hi _ => ⟨x,hi,hx⟩
    exact Eventually.of_forall fun _ h' => (h h').elim
  have hlarge := slice_large hf hc hX
    (hk.strongCompact.strongLimit.isSuccLimit.succ_lt hk.1)
  have hri : ∀ᶠ i in (V : Filter I), Reflects W i := by
    filter_upwards [hlarge,hf Set.univ,hd (fun A i => Aᶜ ∈ i.val) (fun A => hf Aᶜ),
      hd.closed_small hf hc,hd _ hit,hd.represents hf] with i h1 h2 h3 h4 h5 h6
    exact ⟨succ_le_iff.mp h1,h2,h3,h4,h5,h6⟩
  have hstep (x : Points κ) : ∀ᶠ i in (V : Filter I),
      ∃ d, #(Iio x) < d ∧ d < #(slice i) ∧ P d := by
    obtain ⟨d,hd,hdk,hp'⟩ := hp _ (rank_lt x)
    have h := slice_large hf hc hX
      (hk.strongCompact.strongLimit.isSuccLimit.succ_lt hdk)
    exact h.mono fun _ e => ⟨d,hd,succ_le_iff.mp e,hp'⟩
  obtain ⟨i,hi,hh⟩ := (hri.and (hd.on_slice _ hstep)).exists
  refine ⟨#(slice i),slice_lt i,hi.measurable hW hw,?_⟩
  intro b hb
  obtain ⟨x,hx,h⟩ := slice_rank hb
  obtain ⟨d,hd,hd',hP⟩ := hh x hx
  exact ⟨d,h.trans_lt hd,hd',hP⟩

/-- The least measurable limit of supercompact cardinals cannot itself
be supercompact. -/
theorem least_limit_not_supercompact (hl : LimitOf Supercompact κ)
    (hmin : ∀ μ < κ, MeasurableAt μ → ¬ LimitOf Supercompact μ) :
    ¬ Supercompact κ := by
  intro hk
  obtain ⟨μ,hμ,hm,hp⟩ := hk.reflect_measurable_limit hl
  exact hmin μ hμ hm hp

/-- A supercompact limit gives a strictly smaller strongly compact
cardinal which is not supercompact. -/
theorem non_supercompact_witness (hk : Supercompact κ) (hl : LimitOf Supercompact κ) :
    ∃ μ < κ, StrongCompact μ ∧ ¬ Supercompact μ ∧ MeasurableAt μ ∧ LimitOf Supercompact μ := by
  obtain ⟨b,hb,he⟩ := hk.reflect_measurable_limit hl
  obtain ⟨μ,hμ,hmin⟩ := (wellFounded_lt (α := Cardinal.{u})).has_min
    {ν | MeasurableAt ν ∧ LimitOf Supercompact ν} ⟨b,he⟩
  change MeasurableAt μ ∧ LimitOf Supercompact μ at hμ
  have hsc : LimitOf StrongCompact μ := by
    intro d hd
    obtain ⟨e,hde,hem,h⟩ := hμ.2 d hd
    exact ⟨e,hde,hem,h.strongCompact⟩
  exact ⟨μ,(le_of_not_gt (hmin b he)).trans_lt hb,hμ.1.strongCompact_of_limit hsc,
    least_limit_not_supercompact hμ.2 (fun ν h hn hp => hmin ν ⟨hn,hp⟩ h),hμ⟩

end Propagation
