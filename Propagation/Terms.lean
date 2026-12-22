module
public import Propagation.Membership

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

namespace Pure

open Formula Language

variable {V : Type} {e : V → ZFSet.{u}} {i j k : V}

def emptyF (i : V) := neg (exIn i (eq none none))

lemma eval_emptyF (ht : Trans H) (hi : e i ∈ H) :
    eval H e (emptyF i) ↔ e i = ∅ := by
  rw [emptyF,eval,eval_exIn ht hi]
  simp only [eval,eq_self,and_true,not_exists]
  exact ⟨fun h => ZFSet.ext fun z => iff_of_false (h z) (ZFSet.notMem_empty _),
    fun h z => h.symm ▸ ZFSet.notMem_empty z⟩

def oneF (i : V) := exIn i (conj (emptyF none) (twoF none none (some i)))

lemma eval_oneF (ht : Trans H) (hi : e i ∈ H) :
    eval H e (oneF i) ↔ e i = (1 : Ordinal).toZFSet := by
  have h : (1 : Ordinal.{u}).toZFSet = ({∅} : ZFSet) := by
    simpa using (toZFSet_add_one (0 : Ordinal.{u}))
  rw [oneF,eval_exIn ht hi,h]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [eval,eval_emptyF ht (i := none) (e := more e x) (ht hi hx),
      eval_twoF ht (k := some i) (e := more e x) hi] at he
    change x = ∅ ∧ e i = ({x,x} : ZFSet) at he
    rw [he.2,he.1,ZFSet.pair_eq_singleton]
  intro he
  have hx : (∅ : ZFSet) ∈ e i := by rw [he]; simp
  refine ⟨_,hx,?_⟩
  rw [eval,eval_emptyF ht (i := none) (e := more e ∅) (ht hi hx),
    eval_twoF ht (k := some i) (e := more e ∅) hi,ZFSet.pair_eq_singleton]
  exact ⟨rfl,he⟩

def liftVars (s : ℕ → V) : ℕ → Option V := some ∘ s

def termF {V : Type} (s : ℕ → V) (i : V) : Term → Formula V
  | .v n => eq i (s n)
  | .om => omegaF i
  | .one => oneF i
  | .next t => exIn i (conj (termF (liftVars s) none t) (succF none (some i)))

variable {s : ℕ → V} {o : ℕ → Ordinal.{u}}

def Matches (e : V → ZFSet.{u}) (s : ℕ → V) (o : ℕ → Ordinal.{u}) :=
  ∀ n, e (s n) = (o n).toZFSet

lemma Matches.lift (h : Matches e s o) (x) : Matches (more e x) (liftVars s) o :=
  fun n => h n

theorem eval_termF (ht : Trans H) (hi : e i ∈ H) (hs : Matches e s o) (t : Term) :
    eval H e (termF s i t) ↔ e i = (val o t).toZFSet := by
  induction t generalizing V with
  | v n => rw [termF,eval,hs n,val]
  | om => exact eval_omegaF ht hi
  | one => exact eval_oneF ht hi
  | next t ih =>
    rw [termF,eval_exIn ht hi,val,toZFSet_add_one]
    constructor
    · rintro ⟨x,hx,he⟩
      rw [eval,ih (i := none) (ht hi hx) (hs.lift x),
        eval_succF ht (i := none) (j := some i) (e := more e x) (ht hi hx) hi] at he
      change x = _ ∧ e i = insert x x at he
      rw [he.2,he.1]
    intro he
    have hx : (val o t).toZFSet ∈ e i := by rw [he]; simp
    refine ⟨_,hx,?_⟩
    rw [eval,ih (i := none) (ht hi hx) (hs.lift (val o t).toZFSet),
      eval_succF ht (i := none) (j := some i) (e := more e (val o t).toZFSet) (ht hi hx) hi]
    exact ⟨rfl,he⟩

structure Context (H : Set ZFSet.{u})  : Prop extends Closed H where
  trans : Trans H
  omega : Holds H ω

lemma Context.term (hc : Context H) (ho : ∀ i, Holds H (o i)) (t : Term) :
    Holds H (val o t) := by
  induction t with
  | v n => exact ho n
  | one => exact hc.down hc.omega one_lt_omega0.le
  | om => exact hc.omega
  | next _ ih => exact hc.next ih

def withTerm (s : ℕ → V) (t : Term) (p : Formula (Option V)) :=
  ex (conj (termF (liftVars s) none t) p)

lemma eval_withTerm (ht : Trans H) (hs : Matches e s o) {t : Term} (hv : Holds H (val o t))
    (p : Formula (Option V)) :
    eval H e (withTerm s t p) ↔ eval H (more e (val o t).toZFSet) p := by
  rw [withTerm,eval]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [eval,eval_termF ht (i := none) hx (hs.lift x)] at he
    have h : x = (val o t).toZFSet := he.1
    exact h ▸ he.2
  intro h
  exact ⟨_,hv,(eval_termF ht (i := none) hv (hs.lift _) t).mpr rfl,h⟩

end Pure

end Propagation.Local
