module

public import Propagation.Branches
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

variable {κ l : Cardinal.{u}}

/-- A previously established bound at the predecessor suffices to count all nodes. -/
lemma at_successor {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (m : ℕ) (h : 2 ^ μ ≤ step μ m)
    {c : Cardinal.{u}} (hc : step (succ μ) m ≤ c)
    (count : ∀ A : Set (Set (succ μ).ord.ToType), Thin A (succ μ) → #A ≤ c) :
    2 ^ (succ μ) ≤ c := by
  apply branch_count (isRegular_succ hμ) m hc _ count
  intro ν hv
  exact (power_le_power_left (by simp) (lt_succ_iff.mp hv)).trans
    (h.trans (step_mono (le_succ _) m))

/-- The finite bound, with a fixed number of successors. -/
theorem finite_propagation (hk : StrongCompact κ) (n : ℕ)
    (below : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < κ → 2 ^ ν ≤ step ν n) :
    ∀ l : Cardinal.{u}, ℵ₀ ≤ l → 2 ^ l ≤ step l n := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    rcases lt_or_ge l κ with h | h
    · exact below _ hl h
    have count : ∀ A : Set (Set l.ord.ToType), Thin A l → #A ≤ step l n :=
      fun _ ha => countFinite hk n below (h.trans_eq (mk_ord_toType _).symm) ha
        (mk_ord_toType _).le
    by_cases hp : IsSuccPrelimit l
    · exact limit_count hp hl (fun ν hν hlt => ⟨n,ih ν hlt hν⟩) count
    obtain ⟨μ,_,rfl⟩ := not_isSuccPrelimit_iff_succ_eq.mp hp
    have hm : ℵ₀ ≤ μ := lt_succ_iff.mp (hk.1.trans_le h)
    exact at_successor hm n (ih _ (lt_succ μ) hm) le_rfl count

theorem second_successor (hk : StrongCompact κ)
    (below : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < κ → 2 ^ ν ≤ succ (succ ν)) :
    ∀ l : Cardinal.{u}, ℵ₀ ≤ l → 2 ^ l ≤ succ (succ l) :=
  finite_propagation hk 2 below

/-- One finite bound suffices for all thin families on this fixed X.
    Countable completeness permits the local finite bounds to vary with i. -/
theorem countVariable (hk : StrongCompact κ)
    (below : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < κ → ∃ n, 2 ^ ν ≤ step ν n)
    {X : Type u} (hx : κ ≤ #X) (b : Cardinal.{u}) (hb : #X ≤ b) :
    ∃ n, ∀ A : Set (Set X), Thin A b → #A ≤ step b n := by
  classical
  obtain ⟨U,hf,hc⟩ := hk.obtainFilter hx
  obtain ⟨C⟩ := minimalCover U hf hk.1 hx
  let I := Small κ X
  let P (i : I) (n : ℕ) := 2 ^ #(C.D i) ≤ step #(C.D i) n
  have hex : ∃ n, ∀ᶠ i in (U : Filter I), P i n := by
    by_contra hn
    have hall : ∀ᶠ i in (U : Filter I), ∀ n, ¬P i n :=
      eventually_countable_forall.mpr fun n =>
        Ultrafilter.eventually_not.mpr fun h => hn ⟨n,h⟩
    obtain ⟨i,hi⟩ := hall.exists
    obtain ⟨n,h⟩ := below _ (C.inf i) (C.small i)
    exact hi n h
  obtain ⟨n,hn⟩ := hex
  refine ⟨n,fun A ha => ?_⟩
  let T (i : I) : Set (Set X) := if P i n then 𝒫 (C.D i) else ∅
  have ht (i) : #(T i) ≤ step #(C.D i) n := by
    unfold T
    split
    · exact (mk_powerset _).trans_le ‹P i n›
    · simp
  have sub : A ⊆ C.hit A T := by
    intro a h
    refine ⟨h,hn.mono fun i hi => ?_⟩
    simp only [T,hi,ite_true]
    exact inter_subset_right
  exact (mk_le_mk_of_subset sub).trans (C.iterateBound ha hb (hk.1.le.trans hx) n T ht)

lemma step_increasing (c : Cardinal.{u}) : Monotone (step c) :=
  monotone_nat_of_le_succ (fun _ => le_succ _)

/-- The finite gap may depend on the cardinal, both below and above κ. -/
theorem variable_propagation (hk : StrongCompact κ)
    (below : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < κ → ∃ n, 2 ^ ν ≤ step ν n) :
    ∀ l : Cardinal.{u}, ℵ₀ ≤ l → ∃ n, 2 ^ l ≤ step l n := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    rcases lt_or_ge l κ with h | h
    · exact below _ hl h
    obtain ⟨n,count⟩ := countVariable hk below
      (h.trans_eq (mk_ord_toType _).symm) l (mk_ord_toType _).le
    by_cases hp : IsSuccPrelimit l
    · exact ⟨n,limit_count hp hl (fun ν hν hlt => ih ν hlt hν) count⟩
    obtain ⟨μ,_,rfl⟩ := not_isSuccPrelimit_iff_succ_eq.mp hp
    have hm : ℵ₀ ≤ μ := lt_succ_iff.mp (hk.1.trans_le h)
    obtain ⟨m,hm'⟩ := ih _ (lt_succ μ) hm
    refine ⟨max m n,at_successor hm m hm' (step_increasing _ (le_max_left _ _)) ?_⟩
    exact fun A ha => (count A ha).trans (step_increasing _ (le_max_right _ _))

end Propagation
