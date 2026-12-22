module
public import Propagation.Hereditary

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

lemma index {x : Ordinal.{u}} (h : x < a) : ∃ i : a.ToType, typein LT.lt i = x :=
  typein_surj (α := a.ToType) LT.lt (h.trans_eq (type_toType a).symm)

lemma Closed.code (h : Closed H) (ha : Holds H a) (hb : Holds H b)
    (f : a.ToType → b.ToType) :
    ∃ r ∈ H, ∀ i : a.ToType, ∀ y, pairIn r (typein LT.lt i) y ↔
      typein LT.lt (f i) = y := by
  refine ⟨_,h.graphs ha hb f,?_⟩
  intro i y
  rw [pairIn,ZFSet.mem_range]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨e,e'⟩ := ZFSet.pair_inj.mp hj
    have : j = i := typein_injective _ (toZFSet_injective e)
    subst j
    exact toZFSet_injective e'
  rintro rfl
  exact ⟨i,rfl⟩

lemma Closed.code_ord (h : Closed H) (ha : Holds H a) (hb : Holds H b)
    (f : Ordinal.{u} → Ordinal.{u}) (hf : ∀ x < a, f x < b) :
    ∃ r ∈ H, ∀ x < a, ∀ y, pairIn r x y ↔ f x = y := by
  choose g hg using fun i : a.ToType => index (hf _ (typein_lt_self i))
  obtain ⟨r,hr,he⟩ := h.code ha hb g
  refine ⟨r,hr,?_⟩
  intro x hx y
  obtain ⟨i,rfl⟩ := index hx
  rw [he,hg]

/-- The initial-ordinal test using only smaller ordinals and an internal
relation that assigns disjoint nonempty fibers to the input points. -/
def Initial (H : Set ZFSet.{u}) (a : Ordinal.{u}) :=
  ¬ ∃ b < a, ∃ r ∈ H, (∀ x < a, ∃ y < b, pairIn r x y) ∧
    ∀ x < a, ∀ z < a, ∀ y < b, pairIn r x y → pairIn r z y → x = z

theorem Closed.initial (h : Closed H) (ha : Holds H a) :
    Initial H a ↔ a.card.ord = a := by
  constructor
  · intro he
    apply (ord_card_le a).eq_of_not_lt
    intro e
    have eq : #a.ToType = #(Points a.card) := (mk_toType _).trans (mk_ord_toType _).symm
    obtain ⟨f⟩ := Cardinal.eq.mp eq
    obtain ⟨r,hr,hi⟩ := h.code ha (h.down ha e.le) f
    apply he
    refine ⟨_,e,r,hr,?_,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := index hx
      exact ⟨_,typein_lt_self (f i),(hi _ _).mpr rfl⟩
    intro x hx z hz y _ hx' hz'
    obtain ⟨i,rfl⟩ := index hx
    obtain ⟨j,rfl⟩ := index hz
    exact congrArg _ (f.injective (typein_injective _
      (((hi _ _).mp hx').trans ((hi _ _).mp hz').symm)))
  · rintro he ⟨b,hb,r,_,hf,hi⟩
    have hs (i : a.ToType) : ∃ j : b.ToType,
        pairIn r (typein LT.lt i) (typein LT.lt j) := by
      obtain ⟨y,hy,hh⟩ := hf _ (typein_lt_self i)
      obtain ⟨j,rfl⟩ := index hy
      exact ⟨j,hh⟩
    choose f h' using hs
    have inj : Injective f := by
      intro i j e
      apply typein_injective LT.lt
      exact hi _ (typein_lt_self i) _ (typein_lt_self j) _ (typein_lt_self (f j))
        (e ▸ h' i) (h' j)
    have ht := Cardinal.mk_le_of_injective inj
    rw [mk_toType,mk_toType] at ht
    exact (Cardinal.lt_ord.mp (hb.trans_eq he.symm)).not_ge ht

/-- Absence of a cofinal function on a shorter ordinal. -/
def UnboundedCof (H : Set ZFSet.{u}) (a : Ordinal.{u}) :=
  ¬ ∃ b < a, ∃ r ∈ H, (∀ x < b, ∃! y, y < a ∧ pairIn r x y) ∧
    ∀ z < a, ∃ x < b, ∃ y < a, pairIn r x y ∧ z ≤ y

theorem Closed.cofinal (h : Closed H) {k : Cardinal.{u}} (ha : Holds H k.ord) :
    UnboundedCof H k.ord ↔ k ≤ k.ord.cof := by
  constructor
  · intro he
    by_contra! hn
    obtain ⟨s,hs,heq⟩ := Order.exists_cof_eq (Points k)
    rw [cof_toType] at heq
    obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType _).trans heq.symm)
    let f (i : Points k.ord.cof) := (e i).val
    have ht := ord_lt_ord.mpr hn
    obtain ⟨r,hr,hf⟩ := h.code (h.down ha ht.le) ha f
    apply he
    refine ⟨_,ht,r,hr,?_,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := index hx
      exact ⟨_,⟨typein_lt_self (f i),(hf _ _).mpr rfl⟩,fun _ h' => ((hf _ _).mp h'.2).symm⟩
    intro z hz
    obtain ⟨i,rfl⟩ := index hz
    obtain ⟨y,hy,hi⟩ := hs i
    obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
    have ee : f j = y := congrArg Subtype.val hj
    exact ⟨_,typein_lt_self j,_,typein_lt_self (f j),(hf _ _).mpr rfl,
      (typein LT.lt).monotone (hi.trans_eq ee.symm)⟩
  · rintro hle ⟨b,hb,r,_,hf,hcof⟩
    have hs (i : b.ToType) : ∃ j : Points k,
        pairIn r (typein LT.lt i) (typein LT.lt j) := by
      obtain ⟨y,⟨hy,hh⟩,_⟩ := hf _ (typein_lt_self i)
      obtain ⟨j,rfl⟩ := index hy
      exact ⟨j,hh⟩
    choose f h' using hs
    have hh : IsCofinal (range f) := by
      intro i
      obtain ⟨x,hx,y,hy,hp,hi⟩ := hcof _ (typein_lt_self i)
      obtain ⟨j,rfl⟩ := index hx
      have eq := (hf _ (typein_lt_self j)).unique ⟨hy,hp⟩ ⟨typein_lt_self (f j),h' j⟩
      exact ⟨f j,mem_range_self j,le_of_not_gt
        ((hi.trans_eq eq).not_gt.imp (typein_lt_typein LT.lt).mpr)⟩
    have h' := (Order.cof_le hh).trans mk_range_le
    rw [cof_toType,mk_toType] at h'
    exact (Cardinal.lt_ord.mp hb).not_ge (hle.trans h')

end Propagation.Local
