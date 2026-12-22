module
public import Propagation.Separation
public import Mathlib.SetTheory.ZFC.Ordinal

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

/-- Hereditary size below γ, witnessed by a small transitive set. -/
def window (γ : Cardinal.{u}) : Set ZFSet.{u} :=
  {x | ∃ t : ZFSet.{u}, t.IsTransitive ∧ t.card < γ ∧ x ∈ t}

def Holds (H : Set ZFSet.{u}) (a : Ordinal.{u}) := a.toZFSet ∈ H

lemma holds_iff (hg : ℵ₀ ≤ γ) : Holds (window γ) a ↔ a.card < γ := by
  constructor
  · rintro ⟨t,ht,h,hx⟩
    rw [← card_toZFSet]
    exact (ZFSet.card_mono (ht.subset_of_mem hx)).trans_lt h
  intro h
  refine ⟨(a+1).toZFSet,(ZFSet.isOrdinal_toZFSet _).1,?_,
    toZFSet_mem_toZFSet_iff.mpr (lt_add_one _)⟩
  rw [card_toZFSet,card_add_one]
  exact add_lt_of_lt hg h (one_lt_aleph0.trans_le hg)

/-- One small transitive set contains the whole family. -/
def Captured (γ : Cardinal.{u}) (f : I → ZFSet.{u}) : Prop :=
  ∃ t : ZFSet.{u}, t.IsTransitive ∧ t.card < γ ∧ ∀ i, f i ∈ t

lemma range_small (f : I → ZFSet.{u}) (hi : #I < γ) : (ZFSet.range f).card < γ :=
  (show (ZFSet.range f).card ≤ #I by
    simpa using (ZFSet.lift_card_range_le (f := f))).trans_lt hi

lemma Captured.pairs {f g : I → ZFSet.{u}} (hf : Captured γ f) (he : Captured γ g)
    (hg : ℵ₀ ≤ γ) (hi : #I < γ) : Captured γ (fun i => {f i,g i}) := by
  obtain ⟨s,hs,hs',hfs⟩ := hf
  obtain ⟨t,ht,ht',hgt⟩ := he
  let p (i : I) : ZFSet.{u} := {f i,g i}
  refine ⟨(s ∪ t) ∪ ZFSet.range p,?_,ZFSet.card_union_le.trans_lt
    (add_lt_of_lt hg (ZFSet.card_union_le.trans_lt (add_lt_of_lt hg hs' ht'))
      (range_small p hi)),fun i => ZFSet.mem_union.mpr (.inr (ZFSet.mem_range_self i))⟩
  intro x hx y hy
  apply ZFSet.mem_union.mpr
  left
  rcases ZFSet.mem_union.mp hx with h | h
  · exact (hs.union ht).subset_of_mem h hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  apply ZFSet.mem_union.mpr
  rcases ZFSet.mem_pair.mp hy with rfl|rfl
  · exact .inl (hfs i)
  exact .inr (hgt i)

lemma Captured.graph {f g : I → ZFSet.{u}} (hf : Captured γ f) (he : Captured γ g)
    (hg : ℵ₀ ≤ γ) (hi : #I < γ) :
    ZFSet.range (fun i => ZFSet.pair (f i) (g i)) ∈ window γ := by
  have hsing : Captured γ (fun i => {f i}) := by
    simpa only [ZFSet.pair_eq_singleton] using hf.pairs hf hg hi
  obtain ⟨t,ht,h,hp⟩ := hsing.pairs (hf.pairs he hg hi) hg hi
  let r := ZFSet.range (fun i => ZFSet.pair (f i) (g i))
  refine ⟨insert r t,?_,ZFSet.card_insert_le.trans_lt
    (add_lt_of_lt hg h (one_lt_aleph0.trans_le hg)),ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
  intro x hx y hy
  apply ZFSet.mem_insert_iff.mpr
  right
  rcases ZFSet.mem_insert_iff.mp hx with rfl|h
  · obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
    exact hp i
  exact ht.subset_of_mem h hy

def pairIn (r : ZFSet.{u}) (x y : Ordinal.{u}) :=
  ZFSet.pair x.toZFSet y.toZFSet ∈ r

/-- A context with ordinals, initial segments and graphs of all maps
between its ordinals. -/
structure Closed (H : Set ZFSet.{u}) : Prop where
  down : ∀ {a b : Ordinal.{u}}, Holds H b → a ≤ b → Holds H a
  next : ∀ {a : Ordinal.{u}}, Holds H a → Holds H (a+1)
  graphs : ∀ {a b : Ordinal.{u}}, Holds H a → Holds H b →
    ∀ f : a.ToType → b.ToType, ZFSet.range (fun x =>
      ZFSet.pair (typein LT.lt x).toZFSet (typein LT.lt (f x)).toZFSet) ∈ H

theorem window_closed (hg : ℵ₀ ≤ γ) : Closed (window γ) := by
  refine ⟨fun ha h => (holds_iff hg).mpr
    ((card_le_card h).trans_lt ((holds_iff hg).mp ha)),?_,?_⟩
  · intro a ha
    rw [holds_iff hg,card_add_one]
    exact add_lt_of_lt hg ((holds_iff hg).mp ha) (one_lt_aleph0.trans_le hg)
  intro a b ha hb f
  have h (x : Ordinal.{u}) (hx : Holds (window γ) x) (g : a.ToType → x.ToType) :
      Captured γ (fun z => (typein LT.lt (g z)).toZFSet) :=
    ⟨x.toZFSet,(ZFSet.isOrdinal_toZFSet _).1,
      (card_toZFSet _).trans_lt ((holds_iff hg).mp hx),
      fun _ => toZFSet_mem_toZFSet_iff.mpr (typein_lt_self _)⟩
  exact (h a ha id).graph (h b hb f) hg ((mk_toType _).trans_lt ((holds_iff hg).mp ha))

theorem universe_closed : Closed (Set.univ : Set ZFSet.{u}) :=
  ⟨fun _ _ => trivial,fun _ => trivial,fun _ _ _ => trivial⟩

end Propagation.Local
