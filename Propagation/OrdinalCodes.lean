module
public import Propagation.OrdinalRelations

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

/-- The graph test has a uniform bound c on all values, including
at intermediate stages. The local equation may inspect earlier pairs. -/
def RecTest (H : Set ZFSet.{u}) (b c : Ordinal.{u})
    (step : ZFSet.{u} → Ordinal.{u} → Ordinal.{u} → Prop) :=
  ∃ r ∈ H, pairIn r b c ∧
    (∀ x ≤ b, ∃ y ≤ c, pairIn r x y) ∧
    ∀ x ≤ b, ∀ y ≤ c, pairIn r x y → step r x y

theorem Closed.recTest (h : Closed H) (hb : Holds H b) (hc : Holds H c)
    (f : Ordinal.{u} → Ordinal.{u}) (hm : Monotone f)
    (step : ZFSet.{u} → Ordinal.{u} → Ordinal.{u} → Prop)
    (law : ∀ r x y, x ≤ b → y ≤ c →
      (∀ z < x, ∀ t ≤ c, pairIn r z t ↔ f z = t) →
      (∀ z < x, f z ≤ c) → (step r x y ↔ f x = y)) :
    RecTest H b c step ↔ f b = c := by
  constructor
  · rintro ⟨r,_,hr,ht,hs⟩
    have he (x) (hx : x ≤ b) : ∀ y ≤ c, pairIn r x y → f x = y := by
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        intro y hy hp
        apply (law r x y hx hy ?_ ?_).mp (hs x hx y hy hp)
        · intro z hz t htc
          refine ⟨ih z hz (hz.le.trans hx) t htc,?_⟩
          intro eq
          obtain ⟨s,hsc,hp⟩ := ht z (hz.le.trans hx)
          exact ((ih z hz (hz.le.trans hx) s hsc hp).symm.trans eq) ▸ hp
        intro z hz
        obtain ⟨s,hsc,hp⟩ := ht z (hz.le.trans hx)
        exact (ih z hz (hz.le.trans hx) s hsc hp).trans_le hsc
    exact he _ le_rfl _ le_rfl hr
  intro hf
  have bound (x) (hx : x ≤ b) : f x ≤ c := (hm hx).trans_eq hf
  obtain ⟨r,hr,hg⟩ := h.code_ord (h.next hb) (h.next hc) f
    (fun x hx => lt_add_one_iff.mpr (bound x (lt_add_one_iff.mp hx)))
  refine ⟨r,hr,(hg _ (lt_add_one _) _).mpr hf,fun x hx =>
    ⟨_,bound _ hx,(hg _ (lt_add_one_iff.mpr hx) _).mpr rfl⟩,?_⟩
  intro x hx y hy hp
  exact (law r x y hx hy (fun z hz t _ => hg _ (lt_add_one_iff.mpr (hz.le.trans hx)) _)
    (fun z hz => bound _ (hz.le.trans hx))).mpr ((hg _ (lt_add_one_iff.mpr hx) _).mp hp)

lemma same_cut {x y : Ordinal.{u}} (h : y ≤ c)
    (he : ∀ z ≤ c, z < y ↔ z < x) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · exact ((lt_irrefl x) ((he _ (e.le.trans h)).mp e)).elim
  · exact e
  exact ((lt_irrefl y) ((he _ h).mpr e)).elim

def SumCode (H : Set ZFSet.{u}) (a b c : Ordinal.{u}) :=
  RecTest H b c fun r x y =>
    ∀ z ≤ c, z < y ↔ z < a ∨ ∃ u < x, pairIn r u z

theorem Closed.sum (h : Closed H) (hb : Holds H b) (hc : Holds H c) :
    SumCode H a b c ↔ a + b = c := by
  apply h.recTest hb hc (a + ·) (isNormal_add_right _).monotone
  intro r x y _ hy he _
  have eq (z) (hz : z ≤ c) :
      (z < a ∨ ∃ u < x, pairIn r u z) ↔ z < a + x := by
    constructor
    · rintro (e|⟨u,hu,hp⟩)
      · exact e.trans_le le_self_add
      exact ((he u hu z hz).mp hp).symm.trans_lt ((isNormal_add_right a).strictMono hu)
    intro hh
    rcases lt_or_ge z a with e|e
    · exact .inl e
    have hx : 0 < x := pos_iff_ne_zero.mpr (by
      rintro rfl
      rw [add_zero] at hh
      exact hh.not_ge e)
    have ht := sub_lt_of_lt_add hh hx
    exact .inr ⟨_,ht,(he _ ht z hz).mpr (Ordinal.add_sub_cancel_of_le e)⟩
  exact ⟨fun e => same_cut hy fun z hz => (e z hz).trans (eq z hz),
    fun e z hz => by rw [eq z hz,e]⟩

def MulCode (H : Set ZFSet.{u}) (a b c : Ordinal.{u}) :=
  RecTest H b c fun r x y =>
    ∀ z ≤ c, z < y ↔ ∃ u < x, ∃ v ≤ c, pairIn r u v ∧ ∃ w < a, SumCode H v w z

theorem Closed.mul (h : Closed H) (ha : Holds H a) (hb : Holds H b) (hc : Holds H c) :
    MulCode H a b c ↔ a * b = c := by
  apply h.recTest hb hc (a * ·) (fun _ _ e => mul_le_mul_of_nonneg_left e bot_le)
  intro r x y _ hy he hv
  have eq (z) (hz : z ≤ c) :
      (∃ u < x, ∃ v ≤ c, pairIn r u v ∧ ∃ w < a, SumCode H v w z) ↔ z < a * x := by
    rw [Ordinal.lt_mul_iff]
    constructor
    · rintro ⟨u,hu,v,hv,hp,w,hw,hs⟩
      refine ⟨u,hu,w,hw,?_⟩
      rw [(he u hu _ hv).mp hp]
      exact ((h.sum (h.down ha hw.le) (h.down hc hz)).mp hs).symm
    rintro ⟨u,hu,w,hw,e⟩
    exact ⟨u,hu,_,hv _ hu,(he u hu _ (hv _ hu)).mpr rfl,w,hw,
      (h.sum (h.down ha hw.le) (h.down hc hz)).mpr e.symm⟩
  exact ⟨fun e => same_cut hy fun z hz => (e z hz).trans (eq z hz),
    fun e z hz => by rw [eq z hz,e]⟩


def AlephCode (H : Set ZFSet.{u}) (b c : Ordinal.{u}) :=
  RecTest H b c fun r x y =>
    ω ≤ y ∧ Initial H y ∧ ∀ z ≤ c, ω ≤ z → Initial H z →
      (z < y ↔ ∃ u < x, pairIn r u z)

lemma aleph_range (h : Closed H) (ha : Holds H a) :
    (ω ≤ a ∧ Initial H a) ↔ ∃ v, (aleph v).ord = a := by
  rw [h.initial ha,← ord_aleph0,Cardinal.ord_le]
  constructor
  · rintro ⟨he,he'⟩
    obtain ⟨v,hv⟩ := mem_range_aleph_iff.mpr he
    exact ⟨v,by rw [hv,he']⟩
  rintro ⟨v,rfl⟩
  rw [card_ord]
  exact ⟨aleph0_le_aleph _,rfl⟩

theorem Closed.alephCode (h : Closed H) (hb : Holds H b) (hc : Holds H c) :
    AlephCode H b c ↔ (aleph b).ord = c := by
  apply h.recTest hb hc (fun x => (aleph x).ord)
    (fun _ _ e => ord_le_ord.mpr (aleph_le_aleph.mpr e))
  intro r x y _ hy he _
  constructor
  · rintro ⟨hy',hi,hs⟩
    obtain ⟨v,hv⟩ := (aleph_range h (h.down hc hy)).mp ⟨hy',hi⟩
    rcases lt_trichotomy v x with hl|hl|hl
    · exact ((lt_irrefl _) ((hs y hy hy' hi).mpr ⟨_,hl,(he _ hl y hy).mpr hv⟩)).elim
    · exact hl ▸ hv
    have ht := (ord_lt_ord.mpr (aleph_lt_aleph.mpr hl)).trans_eq hv
    obtain ⟨ha,hb⟩ := (aleph_range h (h.down hc (ht.le.trans hy))).mpr ⟨x,rfl⟩
    obtain ⟨u,hu,hp⟩ := (hs _ (ht.le.trans hy) ha hb).mp ht
    exact ((ord_lt_ord.mpr (aleph_lt_aleph.mpr hu)).ne
      ((he u hu _ (ht.le.trans hy)).mp hp)).elim
  intro e
  have hs := (aleph_range h (h.down hc hy)).mpr ⟨x,e⟩
  refine ⟨hs.1,hs.2,?_⟩
  intro z hz ha hi
  obtain ⟨v,hv⟩ := (aleph_range h (h.down hc hz)).mp ⟨ha,hi⟩
  constructor
  · intro ht
    have hl := aleph_lt_aleph.mp (ord_lt_ord.mp (hv.trans_lt (ht.trans_eq e.symm)))
    exact ⟨v,hl,(he _ hl z hz).mpr hv⟩
  rintro ⟨u,hu,hp⟩
  exact ((he u hu z hz).mp hp).symm.trans_lt
    ((ord_lt_ord.mpr (aleph_lt_aleph.mpr hu)).trans_eq e)

end Propagation.Local
