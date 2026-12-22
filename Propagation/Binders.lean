module
public import Propagation.Terms

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

namespace Pure

open Formula Language

inductive Bound where
  | ord
  | lt (t : Term)
  | le (t : Term)

def Bound.test (H : Set ZFSet.{u}) (o : ℕ → Ordinal.{u}) : Bound → Ordinal.{u} → Prop
  | .ord, x => Holds H x
  | .lt t, x => x < val o t
  | .le t, x => x ≤ val o t

variable {V : Type} {e : V → ZFSet.{u}} {s : ℕ → V} {o : ℕ → Ordinal.{u}}
  {i : V} {bnd : Bound} {p : Formula (Option V)} {P : Ordinal.{u} → Prop}

def guardF (s : ℕ → V) (i : V) : Bound → Formula V
  | .ord => ordinalF i
  | .lt t => withTerm s t (mem (some i) none)
  | .le t => withTerm s t (disj (mem (some i) none) (eq (some i) none))

lemma Bound.holds (hc : Context H) (ho : ∀ i, Holds H (o i)) (h : Bound.test H o bnd a) :
    Holds H a := by
  cases bnd with
  | ord => exact h
  | lt t => exact hc.down (hc.term ho t) (le_of_lt h)
  | le t => exact hc.down (hc.term ho t) h

lemma eval_guardF (hc : Context H) (ho : ∀ i, Holds H (o i)) (hs : Matches e s o)
    (hi : e i ∈ H) (bnd : Bound) :
    eval H e (guardF s i bnd) ↔ ∃ a, Bound.test H o bnd a ∧ a.toZFSet = e i := by
  cases bnd with
  | ord =>
    rw [guardF,eval_ordinalF hc.trans hi]
    constructor
    · intro h
      exact ⟨_,show Holds H (e i).rank from by unfold Holds; rw [h.toZFSet_rank_eq]; exact hi,h.toZFSet_rank_eq⟩
    rintro ⟨a,_,he⟩
    rw [← he]
    exact ZFSet.isOrdinal_toZFSet _
  | lt t =>
    rw [guardF,eval_withTerm hc.trans hs (hc.term ho t)]
    exact mem_toZFSet_iff
  | le t =>
    rw [guardF,eval_withTerm hc.trans hs (hc.term ho t)]
    change (e i ∈ (val o t).toZFSet ∨ e i = (val o t).toZFSet) ↔
      ∃ a ≤ val o t, a.toZFSet = e i
    rw [mem_toZFSet_iff]
    constructor
    · rintro (⟨a,h,e⟩|e)
      · exact ⟨_,h.le,e⟩
      exact ⟨_,le_rfl,e.symm⟩
    rintro ⟨a,h,ha⟩
    rcases h.eq_or_lt with e|h
    · exact .inr (ha.symm.trans (congrArg _ e))
    exact .inl ⟨_,h,ha⟩

def valid (H : Set ZFSet.{u}) (e : V → ZFSet.{u}) (p : Formula (Option V))
    (P : Ordinal.{u} → Prop) :=
  ∀ x, Holds H x → (eval H (more e x.toZFSet) p ↔ P x)

variable (hc : Context H) (ho : ∀ i, Holds H (o i)) (hs : Matches e s o)

include hc ho hs in
lemma eval_guarded (bnd : Bound) (h : valid H e p P) (x : ZFSet.{u}) :
    (x ∈ H ∧ eval H (more e x) (conj (guardF (liftVars s) none bnd) p)) ↔
       ∃ a, (Bound.test H o bnd a ∧ P a) ∧ a.toZFSet = x := by
  constructor
  · rintro ⟨hx,he,hp⟩
    obtain ⟨a,hb,ha⟩ :=
      (eval_guardF hc ho (hs.lift x) (i := none) hx bnd).mp he
    change a.toZFSet = x at ha
    subst x
    exact ⟨a,⟨hb,(h a hx).mp hp⟩,rfl⟩
  rintro ⟨a,⟨hb,hp⟩,rfl⟩
  have hx := Bound.holds hc ho hb
  exact ⟨hx,(eval_guardF hc ho (hs.lift _) (i := none) hx bnd).mpr ⟨_,hb,rfl⟩,
    (h a hx).mpr hp⟩

include hc ho hs in
lemma eval_ex (bnd : Bound) (h : valid H e p P) :
    eval H e (ex (conj (guardF (liftVars s) none bnd) p)) ↔
    ∃ a, Bound.test H o bnd a ∧ P a := by
  rw [eval,exists_congr (eval_guarded hc ho hs bnd h)]
  exact ⟨fun ⟨_,a,hp,_⟩ => ⟨a,hp⟩,fun ⟨a,hp⟩ => ⟨_,a,hp,rfl⟩⟩

include hc ho hs in
lemma eval_all (bnd : Bound) (h : valid H e p P) :
    eval H e (all (imp (guardF (liftVars s) none bnd) p)) ↔
    ∀ a, Bound.test H o bnd a → P a := by
  constructor
  · intro h' a ha
    have hx := Bound.holds hc ho ha
    exact (h a hx).mp (h' _ hx
      ((eval_guardF hc ho (hs.lift _) (i := none) hx bnd).mpr ⟨_,ha,rfl⟩))
  intro h' x hx he
  obtain ⟨a,hb,ha⟩ :=
    (eval_guardF hc ho (hs.lift x) (i := none) hx bnd).mp he
  change a.toZFSet = x at ha
  subst x
  exact (h a hx).mpr (h' a hb)

include hc ho hs in
lemma eval_unique (bnd : Bound) (h : valid H e p P) :
    eval H e (unique (conj (guardF (liftVars s) none bnd) p)) ↔
    ∃! a, Bound.test H o bnd a ∧ P a := by
  rw [eval,existsUnique_congr (eval_guarded hc ho hs bnd h)]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hu⟩
    exact ⟨a,ha,fun b hb => toZFSet_injective (hu _ ⟨b,hb,rfl⟩)⟩
  rintro ⟨a,ha,hu⟩
  refine ⟨_,⟨a,ha,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact congrArg Ordinal.toZFSet (hu _ hb)

end Pure

end Propagation.Local
