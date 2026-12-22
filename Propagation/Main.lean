module

public import Propagation.Sections
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

open Ordinal
variable {X Y I : Type u} {κ l b R : Cardinal.{u}} {α β : Ordinal.{u}}


variable {ρ : Cardinal.{u}}

/-- At an infinite ordinal index, the regular bound extends to singular
cardinals below κ by passing to the successor of the base. -/
lemma below_limit (hk : StrongCompact κ) (hlim : IsSuccLimit α) (below : Below κ ρ α)
    (hl : ℵ₀ ≤ l) (hr : ρ ≤ l) (h : l < κ) : 2 ^ l ≤ jump l α := by
  have he : jump (succ l) α = jump l α := by
    have e : preAleph.symm (succ l) = preAleph.symm l + 1 := by
      apply preAleph.injective
      rw [← succ_preAleph,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
    unfold jump
    rw [e,add_assoc,one_add_of_omega0_le (omega0_le_of_isSuccLimit hlim)]
  exact (power_le_power_left (by simp) (le_succ _)).trans
    ((below _ (hr.trans (le_succ _)) (hk.strongLimit.isSuccPrelimit.succ_lt h)
      (isRegular_succ hl)).trans_eq he)

lemma strict_previous (hk : StrongCompact κ) (hkl : κ ≤ l)
    (hlim : IsSuccLimit α) (hα : α.card < κ)
    (ih : ∀ m, m < l → κ ≤ m → 2 ^ m ≤ jump m α)
    {m} (hm : m < l) : 2 ^ m < jump l α := by
  rcases lt_or_ge m κ with h | h
  · exact (hk.strongLimit.isStrongPrelimit h).trans_le (hkl.trans (le_jump _ _))
  obtain ⟨x,hx⟩ := jump_cofinal hlim (hk.1.le.trans h) (hα.le.trans h) (ih _ hm h)
  exact hx.trans_lt ((jump_left hm.le _).trans_lt (jump_strict l (typein_lt_self x)))

lemma Cover.strict_total {U : Ultrafilter I} (C : Cover κ X U)
    (hk : StrongCompact κ) (hu : CompleteAt κ U) (hx : κ ≤ #X)
    (hxl : #X ≤ l) (hlim : IsSuccLimit α) (hα : α.card < κ)
    (hρ : ρ < κ) (below : Below κ ρ α) {A : Set (Set X)}
    (base : C.Bound A (fun i => #(C.D i)) l) :
    #A < jump l α := by
  classical
  let P (x : α.ToType) (i : I) := 2 ^ #(C.D i) ≤ jump #(C.D i) (typein LT.lt x)
  have hp : ∀ᶠ i in (U : Filter I), ∃ x, P x i :=
    ((C.large hu hx hα).and (C.large hu hx hρ)).mono fun i hi =>
      jump_cofinal hlim (C.inf i) hi.1
        (below_limit hk hlim below (C.inf i) hi.2 (C.small i))
  obtain ⟨x,he⟩ := exists_ae hu ((mk_toType _).trans_lt hα) (p := P) hp
  let T (i : I) : Set (Set X) := if P x i then 𝒫 (C.D i) else ∅
  have ht (i) : #(T i) ≤ jump #(C.D i) (typein LT.lt x) := by
    unfold T
    split
    · exact (mk_powerset _).trans_le ‹P x i›
    · simp
  have sub : A ⊆ C.hit A T := by
    intro a ha
    refine ⟨ha,he.mono fun i hi => ?_⟩
    simp only [T,hi,ite_true]
    exact inter_subset_right
  exact (mk_le_mk_of_subset sub).trans_lt
    ((C.transfiniteOfBase hk.1 hu base hxl hx
      ((card_le_card (typein_lt_self x).le).trans_lt hα) T ht).trans_lt
        (jump_strict l (typein_lt_self x)))

/-- Enumerate an initial part of the family and use the empty set elsewhere. -/
lemma index_family (A : Set (Set X)) (ha : Thin A b) (hl : b ≤ l)
    (L : Set Y) (hL : #L ≤ #A) :
    ∃ f : Y → Set X, InjOn f L ∧ Thin (f '' L) l := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def (↥L) (↥A)).mp hL
  let f : Y → Set X := Function.extend (Subtype.val : L → Y)
    (fun z => (e z).val) (fun _ => ∅)
  have he (z : ↥L) : f z.val = (e z).val := Subtype.val_injective.extend_apply _ _ z
  have sub : f '' L ⊆ A := by
    rintro _ ⟨y,hy,rfl⟩
    rw [show f y = _ from he ⟨y,hy⟩]
    exact (e _).property
  refine ⟨f,fun y hy z hz eq => ?_,fun s hs =>
    (mk_le_mk_of_subset (image_mono sub)).trans ((ha s hs).trans hl)⟩
  exact congrArg Subtype.val (e.injective
    (Subtype.ext ((he ⟨y,hy⟩).symm.trans (eq.trans (he ⟨z,hz⟩)))))


theorem limit_case (hk : StrongCompact κ) (hkl : κ ≤ l)
    (hlim : IsSuccLimit α) (hα : α.card < κ) (hρ : ρ < κ) (below : Below κ ρ α)
    (ih : ∀ m, m < l → κ ≤ m → 2 ^ m ≤ jump m α) : 2 ^ l ≤ jump l α := by
  classical
  by_contra! hh
  let B := jump l α
  let J := α.ToType
  let X := J × Points l
  let Z := Points B
  let R (j : J) := jump l (typein LT.lt j + 1)
  have hi := hk.1.le.trans hkl
  have hj : #J < κ := (mk_toType _).trans_lt hα
  have hreg (j : J) : (R j).IsRegular := by
    unfold R
    rw [jump_succ]
    exact isRegular_succ (hi.trans (le_jump _ _))
  have gt (j : J) : l < R j :=
    (le_jump l _).trans_lt (jump_strict l (lt_add_one _))
  have lt (j : J) : R j < B := jump_strict l (hlim.add_one_lt (typein_lt_self j))
  have wide (m : Cardinal.{u}) (hm : m < B) : ∃ j, m < R j := by
    obtain ⟨j,hj'⟩ := jump_limit hlim hm
    exact ⟨j,hj'.trans (jump_strict _ (lt_add_one _))⟩
  obtain ⟨j₀,_⟩ := wide l ((jump_zero l).ge.trans_lt (jump_strict _ hlim.pos))
  have hx : #X = l := by
    simp only [X,mk_prod,Cardinal.lift_id,mk_ord_toType]
    rw [mul_eq_max_of_aleph0_le_right (mk_ne_zero_iff.mpr ⟨j₀⟩) hi,
      max_eq_right (hj.le.trans hkl)]
  choose ν hkν hνl hreg' hn ha using fun j =>
    source hk hkl hα ih (hreg j) (gt j) (lt j).le ((lt j).trans hh)
  choose A hthin hmany using ha
  let V (j : J) := Points (ν j)
  let L (j : J) := {z : Z | #(Iio z) < R j}
  have size (j) : #(L j) ≤ R j := by
    let p : ↥(L j) → Z := Subtype.val
    apply Ordinal.mk_le_of_forall_mk_setOfPred_lt p Subtype.val_injective
    intro z
    exact (mk_preimage_of_injective p _ Subtype.val_injective).trans_lt z.property
  choose f hsep hthin' using fun j =>
    index_family (A j) (hthin j) (hνl j) (L j) ((size j).trans (hmany j).le)
  let g (j : J) := Classical.choice ((Cardinal.le_def (V j) (Points l)).mp
    (by rw [mk_ord_toType,mk_ord_toType]; exact hνl j))
  let e (j : J) : V j ↪ X := (g j).trans (Embedding.sectR j (Points l))
  have he (j k : J) (a : V j) (b : V k) (h : e j a = e k b) : j = k :=
    congrArg Prod.fst h
  have cover (θ : Cardinal.{u}) (hθ : θ < #X) (z : Z) :
      ∃ j, θ < #(V j) ∧ z ∈ L j := by
    obtain ⟨j,hj'⟩ := wide _ (max_lt (strict_previous hk hkl hlim hα ih (hθ.trans_eq hx))
      (rank_lt z))
    refine ⟨j,?_,(max_lt_iff.mp hj').2⟩
    rw [mk_ord_toType]
    by_contra! h
    exact (hmany j).not_ge ((mk_set_le (A j)).trans (by
      rw [mk_set,mk_ord_toType]
      exact (power_le_power_left (by simp) h).trans (max_lt_iff.mp hj').1.le))
  have inject : Injective (bundle e f) := by
    intro z z' eq
    obtain ⟨j,hj'⟩ := wide _ (max_lt (rank_lt z) (rank_lt z'))
    apply hsep j (max_lt_iff.mp hj').1 (max_lt_iff.mp hj').2
    rw [← section_eq e f he z j,← section_eq e f he z' j,eq]
  have hkx := hkl.trans_eq hx.symm
  obtain ⟨U,hf,hc⟩ := hk.2 X hkx
  have _ := as_countable (κ := κ) (U := U) hc hk.1
  obtain ⟨C⟩ := minimalCover U hf hk.1 hkx
  have base := C.section_count hk hc hkx hx.le hj e he f L hsep hthin' cover
  have small := C.strict_total hk hc hkx hx.le hlim hα hρ below base
  have size' : #(range (bundle e f)) = #Z := by simpa using mk_range_eq_of_injective inject
  rw [size',mk_ord_toType] at small
  exact small.false

/-- The ordinal propagation theorem. The bound need only hold eventually
    on regular cardinals below the strongly compact cardinal. -/
theorem ordinal_propagation (hk : StrongCompact κ) (ha : 0 < α) (hα : α < κ.ord)
    (hρ : ρ < κ)
    (below : ∀ ν : Cardinal.{u}, ρ ≤ ν → ν < κ → ν.IsRegular → 2 ^ ν ≤ jump ν α) :
    ∀ l : Cardinal.{u}, κ ≤ l → 2 ^ l ≤ jump l α := by
  have hcard := Cardinal.lt_ord.mp hα
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    by_cases h : IsSuccPrelimit α
    · exact limit_case hk hl (isSuccLimit_iff_of_orderBot.mpr ⟨ha.ne',h⟩) hcard hρ below ih
    obtain ⟨β,_,rfl⟩ := not_isSuccPrelimit_iff_succ_eq.mp h
    exact successor_case hk hl hcard hρ below ih

end Propagation
