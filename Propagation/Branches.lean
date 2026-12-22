module

public import Propagation.Counting
@[expose] public section
noncomputable section
open Cardinal Order Set Filter Function
universe u
namespace Propagation

variable {X Y : Type u} {l b c : Cardinal.{u}}

lemma bounded {s : Set l.ord.ToType} (hl : l.IsRegular) (hs : #s < l) :
    ∃ i : l.ord.ToType, ∀ j ∈ s, j < i := by
  apply not_isCofinal_iff.mp
  intro hc
  have h := Order.cof_le hc
  rw [Ordinal.cof_toType, hl.cof_ord] at h
  exact hs.not_ge h

/-- Shrink a set of possible nodes one successor at a time.
Each branch is coded by at most l nodes, hence fits into one proper initial segment. -/
lemma shrink (hl : ℵ₀ ≤ l) (m : ℕ) (hc : step l m ≤ c)
    (nodes : X → Set Y) (hs : ∀ x, #(nodes x) ≤ l)
    (h : ∀ t : Set Y, #t ≤ l → #({x | nodes x ⊆ t} : Set X) ≤ c)
    (s : Set Y) (hb : #s ≤ step l m) : #({x | nodes x ⊆ s} : Set X) ≤ c := by
  induction m generalizing s with
  | zero => exact h s hb
  | succ n ih =>
    let d := step l n
    have hd : ℵ₀ ≤ d := hl.trans (le_step l n)
    have hd' := isRegular_succ hd
    obtain ⟨q,hq⟩ := ranks s hd'.pos hb
    let t (i : (succ d).ord.ToType) := {y ∈ s | q y ∈ Iio i}
    have ht (i) : #(t i) ≤ d :=
      lt_succ_iff.mp ((restrict_bound hq _).trans_lt (rank_lt i))
    let T (i) := {x | nodes x ⊆ t i}
    have sub : {x | nodes x ⊆ s} ⊆ ⋃ i, T i := by
      intro x hx
      have small : #(q '' nodes x) < succ d :=
        (mk_image_le.trans ((hs x).trans (le_step l n))).trans_lt (lt_succ _)
      obtain ⟨i,hi⟩ := bounded hd' small
      exact mem_iUnion.mpr ⟨i,fun y hy => ⟨hx hy,hi _ (mem_image_of_mem q hy)⟩⟩
    have hdc : d ≤ c := (le_succ d).trans hc
    exact (mk_le_mk_of_subset sub).trans (union_bound (hd.trans hdc)
      ((mk_ord_toType _).trans_le hc) T fun i => ih hdc (t i) (ht i))

/-- Use just the initial segments themselves as nodes. No level tag is necessary. -/
def path (a : Set l.ord.ToType) := Set.range (fun i : l.ord.ToType => a ∩ Iio i)

lemma path_thin (hl : l.IsRegular) (t : Set (Set l.ord.ToType)) (ht : #t ≤ l) :
    Thin {a | path a ⊆ t} l := by
  intro u hu
  obtain ⟨i,hi⟩ := bounded hl (hu.trans_eq (mk_ord_toType _))
  have sub : (fun a => a ∩ u) '' {a | path a ⊆ t} ⊆ (fun a => a ∩ u) '' t := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨a ∩ Iio i, ha (mem_range_self i), ?_⟩
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hi x h.2⟩,h.2⟩⟩
  exact (mk_le_mk_of_subset sub).trans (mk_image_le.trans ht)

theorem branch_count (hl : l.IsRegular) (m : ℕ) (hc : step l m ≤ c)
    (hn : ∀ ν : Cardinal.{u}, ν < l → 2 ^ ν ≤ step l m)
    (count : ∀ A : Set (Set l.ord.ToType), Thin A l → #A ≤ c) : 2 ^ l ≤ c := by
  let s := ⋃ i : l.ord.ToType, 𝒫 (Iio i)
  have hs : #s ≤ step l m := by
    apply union_bound (hl.aleph0_le.trans (le_step l m))
      ((mk_ord_toType _).trans_le (le_step l m))
    intro i
    exact (mk_powerset _).trans_le (hn _ (rank_lt i))
  have hall : (Set.univ : Set (Set l.ord.ToType)) ⊆ {a | path a ⊆ s} := by
    rintro a _ y ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨i,inter_subset_right⟩
  have h := (mk_le_mk_of_subset hall).trans
    (shrink hl.aleph0_le m hc path (fun _ => mk_range_le.trans_eq (mk_ord_toType _))
      (fun t ht => count _ (path_thin hl t ht)) s hs)
  rwa [mk_univ,mk_set,mk_ord_toType] at h

lemma full_thin (hn : ∀ ν : Cardinal.{u}, ν < #X → 2 ^ ν ≤ b) :
    Thin (Set.univ : Set (Set X)) b := by
  intro u hu
  have sub : (fun a => a ∩ u) '' (Set.univ : Set (Set X)) ⊆ 𝒫 u := by
    rintro _ ⟨a,_,rfl⟩
    exact inter_subset_right
  exact (mk_le_mk_of_subset sub).trans ((mk_powerset u).trans_le (hn _ hu))

theorem limit_count (hl : IsSuccPrelimit l) (hinf : ℵ₀ ≤ l)
    (hn : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → ν < l → ∃ n, 2 ^ ν ≤ step ν n)
    (count : ∀ A : Set (Set l.ord.ToType), Thin A l → #A ≤ c) : 2 ^ l ≤ c := by
  have hp : ∀ ν : Cardinal.{u}, ν < #(l.ord.ToType) → 2 ^ ν ≤ l := by
    rw [mk_ord_toType]
    intro ν hv
    rcases lt_or_ge ν ℵ₀ with hf | hi
    · exact (isStrongLimit_aleph0.isStrongPrelimit hf).le.trans hinf
    obtain ⟨n,h⟩ := hn ν hi hv
    apply h.trans
    suffices step ν n < l from this.le
    clear h
    induction n with
    | zero => exact hv
    | succ n ih => exact hl.succ_lt ih
  have h := count _ (full_thin hp)
  rwa [mk_univ,mk_set,mk_ord_toType] at h

end Propagation
