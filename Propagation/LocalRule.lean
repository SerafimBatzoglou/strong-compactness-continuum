module
public import Propagation.OrdinalCodes

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

open Schedule

/-- Tests of the input and output indices using bounded ordinal variables
and the internal arithmetic relations. -/
def Row (H : Set ZFSet.{u}) (w q m n x : Ordinal.{u}) :=
  ∃ b ≤ x, MulCode H w q b ∧ ∃ t ≤ x, MulCode H ω m t ∧
    ∃ y ≤ x, SumCode H b t y ∧ SumCode H y n x

theorem Closed.row (h : Closed H) (hw : Holds H width) (ha : Holds H a)
    {q : Ordinal.{u}} (hq : Holds H q) (m n : ℕ) :
    Row H width q m n a ↔ block q m + n = a := by
  have ho := h.down hw (Ordinal.le_mul_left ω omega0_pos)
  have hm := h.down ho (natCast_lt_omega0 m).le
  have hn := h.down ho (natCast_lt_omega0 n).le
  constructor
  · rintro ⟨b,hb,e,t,ht,f,y,hy,g,j⟩
    rw [block,(h.mul hw hq (h.down ha hb)).mp e,
      (h.mul ho hm (h.down ha ht)).mp f,
      (h.sum (h.down ha ht) (h.down ha hy)).mp g,(h.sum hn ha).mp j]
  intro e
  have hy : block q m ≤ a := le_self_add.trans_eq e
  have hb : width * q ≤ a := le_self_add.trans hy
  have ht : ω * m ≤ a := le_add_self.trans hy
  exact ⟨_,hb,(h.mul hw hq (h.down ha hb)).mpr rfl,_,ht,
    (h.mul ho hm (h.down ha ht)).mpr rfl,_,hy,
    (h.sum (h.down ha ht) (h.down ha hy)).mpr rfl,(h.sum hn ha).mpr e⟩

def Input (H : Set ZFSet.{u}) (a : Ordinal.{u}) :=
  ω ≤ a ∧ Initial H a ∧ UnboundedCof H a

lemma Closed.input (h : Closed H) (ha : Holds H a) :
    Input H a ↔ ∃ k : Cardinal.{u}, k.ord = a ∧ k.IsRegular := by
  constructor
  · rintro ⟨hω,hi,hc⟩
    have e := (h.initial ha).mp hi
    have ht : Holds H a.card.ord := e.symm ▸ ha
    have h' : UnboundedCof H a.card.ord := by rwa [e]
    rw [← ord_aleph0,Cardinal.ord_le] at hω
    exact ⟨_,e,hω,(h.cofinal ht).mp h'⟩
  rintro ⟨k,rfl,hk⟩
  exact ⟨ord_aleph0.ge.trans (ord_le_ord.mpr hk.aleph0_le),
    (h.initial ha).mpr (by rw [card_ord]),(h.cofinal ha).mpr hk.le_cof_ord⟩

def RuleGraph (H : Set ZFSet.{u}) (a b : Ordinal.{u}) :=
  Input H a ∧
  ∃ w, Holds H w ∧ MulCode H ω ω w ∧
    ∃ x ≤ a, AlephCode H x a ∧ ∃ y ≤ b, AlephCode H y b ∧
    ∃ q ≤ x, ∃ m < ω, ∃ n < ω, ∃ k < ω, SumCode H m m k ∧
      Row H w q m n x ∧ Row H w q (k+1) 1 y

lemma le_aleph_ord (x : Ordinal.{u}) : x ≤ (aleph x).ord := by
  rw [ord_aleph]
  exact le_omega_self _

theorem Closed.ruleGraph (h : Closed H) (hw : Holds H width)
    (ha : Holds H a) (hb : Holds H b) :
    RuleGraph H a b ↔ ∃ k : Cardinal.{u}, k.ord = a ∧ k.IsRegular ∧ (rule k).ord = b := by
  have ho := h.down hw (Ordinal.le_mul_left ω omega0_pos)
  constructor
  · rintro ⟨hi,w,hw',he,x,hx,hxa,y,hy,hyb,q,hq,m,hm,n,hn,k,hk,hs,hi',ho'⟩
    have ew : width = w := (h.mul ho ho hw').mp he
    subst w
    obtain ⟨m,rfl⟩ := lt_omega0.mp hm
    obtain ⟨n,rfl⟩ := lt_omega0.mp hn
    have ex := h.down ha hx
    have eq := h.down ex hq
    have em := h.down ho (natCast_lt_omega0 m).le
    have ek : (↑(2*m : ℕ) : Ordinal) = k := by
      rw [two_mul,Nat.cast_add]
      exact (h.sum em (h.down ho hk.le)).mp hs
    subst k
    have ix := (h.row hw ex eq m n).mp hi'
    have iy : output q m = y := by
      simpa only [output,Nat.cast_one] using
        (h.row hw (h.down hb hy) eq (2*m+1) 1).mp (by
          simpa only [Nat.cast_one,Nat.cast_add_one,Nat.cast_zero,zero_add] using ho')
    obtain ⟨u,hu,hr⟩ := (h.input ha).mp hi
    have eu : aleph (block q m + n) = u := by
      apply Cardinal.ord_injective
      rw [ix,(h.alephCode ex ha).mp hxa,hu]
    refine ⟨u,hu,hr,?_⟩
    rw [← eu,rule_at,iy]
    exact (h.alephCode (h.down hb hy) hb).mp hyb
  rintro ⟨z,rfl,hreg,rfl⟩
  obtain ⟨q,m,n,rfl⟩ := coordinates hreg.aleph0_le
  rw [rule_at] at hb ⊢
  let x := block q m + n
  let y := output q m
  have hx := h.down ha (le_aleph_ord x)
  have hy := h.down hb (le_aleph_ord y)
  have hq : q ≤ x := (Ordinal.le_mul_right _ width_pos).trans (le_self_add.trans le_self_add)
  have eq := h.down hx hq
  refine ⟨(h.input ha).mpr ⟨_,rfl,hreg⟩,width,hw,(h.mul ho ho hw).mpr rfl,
    x,le_aleph_ord x,(h.alephCode hx ha).mpr rfl,y,le_aleph_ord y,
    (h.alephCode hy hb).mpr rfl,q,hq,_,natCast_lt_omega0 m,_,natCast_lt_omega0 n,
    _,natCast_lt_omega0 (2*m),?_,(h.row hw hx eq m n).mpr rfl,?_⟩
  · apply (h.sum (h.down ho (natCast_lt_omega0 m).le)
      (h.down ho (natCast_lt_omega0 (2*m)).le)).mpr
    rw [two_mul,Nat.cast_add]
  simpa only [Nat.cast_add_one,Nat.cast_one,Nat.cast_zero,zero_add] using
    (h.row hw hy eq (2*m+1) 1).mpr (by simp only [Nat.cast_one,y,output])


def DoubleGraph (H : Set ZFSet.{u}) (a b : Ordinal.{u}) :=
  Input H a ∧ ∃ x ≤ a, AlephCode H x a ∧ x + 1 + 1 ≤ b ∧ AlephCode H (x+1+1) b

lemma double_eq (x : Ordinal.{u}) : double (aleph x) = aleph (x+1+1) := by
  rw [double,succ_aleph,succ_aleph]

theorem Closed.doubleGraph (h : Closed H) (ha : Holds H a) (hb : Holds H b) :
    DoubleGraph H a b ↔ ∃ k : Cardinal.{u}, k.ord = a ∧ k.IsRegular ∧ (double k).ord = b := by
  constructor
  · rintro ⟨hi,x,hx,hxa,hy,hyb⟩
    obtain ⟨u,hu,hr⟩ := (h.input ha).mp hi
    have e : aleph x = u := Cardinal.ord_injective
      (((h.alephCode (h.down ha hx) ha).mp hxa).trans hu.symm)
    refine ⟨u,hu,hr,?_⟩
    rw [← e,double_eq]
    exact (h.alephCode (h.down hb hy) hb).mp hyb
  rintro ⟨k,rfl,hk,rfl⟩
  obtain ⟨x,rfl⟩ := mem_range_aleph_iff.mpr hk.aleph0_le
  rw [double_eq] at hb ⊢
  exact ⟨(h.input ha).mpr ⟨_,rfl,hk⟩,x,le_aleph_ord _,
    (h.alephCode (h.down ha (le_aleph_ord _)) ha).mpr rfl,le_aleph_ord _,
    (h.alephCode (h.down hb (le_aleph_ord _)) hb).mpr rfl⟩

abbrev Graph := Set ZFSet.{u} → Ordinal.{u} → Ordinal.{u} → Prop

/-- The sentence requires ω and totality on the infinite regulars. -/
def Total (G : Graph.{u}) (H : Set ZFSet.{u}) :=
  Holds H ω ∧ ∀ a, Holds H a → Input H a → ∃ b, Holds H b ∧ G H a b

def Correct (G : Graph.{u}) (F : Cardinal.{u} → Cardinal.{u}) (H : Set ZFSet.{u}) :=
  ∀ ⦃a b⦄, Holds H a → Holds H b →
    (G H a b ↔ ∃ k : Cardinal.{u}, k.ord = a ∧ k.IsRegular ∧ (F k).ord = b)

/-- The semantic local definition test. The graph is evaluated using only
internal witnesses, both in the universe and in each hereditary window. -/
def LocalTest (G : Graph.{u}) (F : Cardinal.{u} → Cardinal.{u}) :=
  Total G Set.univ ∧ Correct G F Set.univ ∧
    ∀ γ, Total G (window γ) → Correct G F (window γ) ∧
      ∀ k, k.IsRegular → k < γ → F k < γ

theorem local_test {G : Graph.{u}} {F : Cardinal.{u} → Cardinal.{u}}
    (h : ∀ H, Closed H → Holds H width → Correct G F H) :
    LocalTest G F := by
  have hV := h Set.univ universe_closed (Set.mem_univ _)
  refine ⟨⟨Set.mem_univ _,?_⟩,hV,?_⟩
  · intro a ha e
    obtain ⟨k,hk,hr⟩ := (universe_closed.input ha).mp e
    exact ⟨(F k).ord,Set.mem_univ _,(hV ha (Set.mem_univ _)).mpr ⟨_,hk,hr,rfl⟩⟩
  intro γ ht
  have hg : ℵ₀ < γ := by
    obtain ⟨t,htr,hs,hω⟩ := ht.1
    rw [← Ordinal.card_omega0, ← card_toZFSet]
    exact (ZFSet.card_mono (htr.subset_of_mem hω)).trans_lt hs
  have hc := window_closed hg.le
  have eq := h _ hc ((holds_iff hg.le).mpr (width_small hg))
  refine ⟨eq,?_⟩
  intro k hr hkg
  have hk : Holds (window γ) k.ord :=
    (holds_iff hg.le).mpr ((card_ord k).trans_lt hkg)
  obtain ⟨b,hb,he⟩ := ht.2 _ hk ((hc.input hk).mpr ⟨_,rfl,hr⟩)
  obtain ⟨l,hl,_,e⟩ := (eq hk hb).mp he
  have key := Cardinal.ord_injective hl
  subst l
  exact (card_ord _).symm.trans_lt
    ((congrArg Ordinal.card e).trans_lt ((holds_iff hg.le).mp hb))

theorem rule_local : LocalTest RuleGraph rule.{u} :=
  local_test fun _ h hw _ _ ha hb => h.ruleGraph hw ha hb

theorem double_local : LocalTest DoubleGraph double.{u} :=
  local_test fun _ h _ _ _ ha hb => h.doubleGraph ha hb

end Propagation.Local
