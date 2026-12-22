module
public import Propagation.Formulas

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

namespace Pure

/-- First-order syntax with only membership and equality as atoms.
A quantifier adds a fresh variable named by none. -/
inductive Formula : Type → Type 1 where
  | eq {V} (x y : V) : Formula V
  | mem {V} (x y : V) : Formula V
  | neg {V} (p : Formula V) : Formula V
  | conj {V} (p q : Formula V) : Formula V
  | disj {V} (p q : Formula V) : Formula V
  | imp {V} (p q : Formula V) : Formula V
  | iff {V} (p q : Formula V) : Formula V
  | ex {V} (p : Formula (Option V)) : Formula V
  | all {V} (p : Formula (Option V)) : Formula V
  | unique {V} (p : Formula (Option V)) : Formula V

variable {V : Type} {x y z : ZFSet.{u}}

def more (e : V → ZFSet.{u}) (x : ZFSet.{u}) : Option V → ZFSet.{u}
  | none => x
  | some v => e v

def eval (H : Set ZFSet.{u}) : {V : Type} → (V → ZFSet.{u}) → Formula V → Prop
  | _, e, .eq i j => e i = e j
  | _, e, .mem i j => e i ∈ e j
  | _, e, .neg p => ¬ eval H e p
  | _, e, .conj p q => eval H e p ∧ eval H e q
  | _, e, .disj p q => eval H e p ∨ eval H e q
  | _, e, .imp p q => eval H e p → eval H e q
  | _, e, .iff p q => eval H e p ↔ eval H e q
  | _, e, .ex p => ∃ x ∈ H, eval H (more e x) p
  | _, e, .all p => ∀ x ∈ H, eval H (more e x) p
  | _, e, .unique p => ∃! x, x ∈ H ∧ eval H (more e x) p

def Trans (H : Set ZFSet.{u}) := ∀ ⦃x y⦄, x ∈ H → y ∈ x → y ∈ H

lemma window_trans (γ : Cardinal.{u}) : Trans (window γ) := by
  rintro x y ⟨t,ht,hs,hx⟩ hy
  exact ⟨t,ht,hs,ht.subset_of_mem hx hy⟩

lemma universe_trans : Trans (Set.univ : Set ZFSet.{u}) := by
  intro x y _ _
  trivial

open Formula

def allIn (i : V) (p : Formula (Option V)) := all (imp (mem none (some i)) p)
def exIn (i : V) (p : Formula (Option V)) := ex (conj (mem none (some i)) p)

variable {e : V → ZFSet.{u}} {i j k : V}

lemma eval_allIn (ht : Trans H) (hi : e i ∈ H) (p : Formula (Option V)) :
    eval H e (allIn i p) ↔ ∀ x ∈ e i, eval H (more e x) p :=
  ⟨fun h x hx => h x (ht hi hx) hx,fun h x _ hx => h x hx⟩

lemma eval_exIn (ht : Trans H) (hi : e i ∈ H) (p : Formula (Option V)) :
    eval H e (exIn i p) ↔ ∃ x ∈ e i, eval H (more e x) p := by
  constructor
  · rintro ⟨x,_,hx,h⟩
    exact ⟨x,hx,h⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x,ht hi hx,hx,h⟩

def transF (i : V) :=
  allIn i (allIn none (mem none (some (some i))))

theorem eval_transF (ht : Trans H) (hi : e i ∈ H) :
    eval H e (transF i) ↔ (e i).IsTransitive := by
  rw [transF,eval_allIn ht hi]
  exact forall_congr' fun x => imp_congr_right fun hx =>
    eval_allIn ht (e := more e x) (i := none) (ht hi hx) _

def ordinalF (i : V) := conj (transF i) (allIn i (transF none))

theorem eval_ordinalF (ht : Trans H) (hi : e i ∈ H) :
    eval H e (ordinalF i) ↔ (e i).IsOrdinal := by
  rw [ordinalF,eval,eval_transF ht hi,eval_allIn ht hi,ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun hx =>
    eval_transF ht (e := more e x) (i := none) (ht hi hx)

def limitF (i : V) :=
  conj (exIn i (eq none none)) (allIn i (exIn (some i) (mem (some none) none)))

def NoLast (x : ZFSet.{u}) := (∃ y, y ∈ x) ∧ ∀ y ∈ x, ∃ z ∈ x, y ∈ z

lemma eval_limitF (ht : Trans H) (hi : e i ∈ H) :
    eval H e (limitF i) ↔ NoLast (e i) := by
  rw [limitF,eval,eval_exIn ht hi,eval_allIn ht hi]
  refine and_congr ?_ (forall_congr' fun x => imp_congr_right fun _ =>
    eval_exIn ht (e := more e x) (i := some i) hi _)
  simp [eval]

lemma omega_noLast : NoLast (ω : Ordinal.{u}).toZFSet := by
  refine ⟨⟨_,toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 0)⟩,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp hy
  obtain ⟨n,rfl⟩ := lt_omega0.mp ha
  refine ⟨_,toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 (n+1)),?_⟩
  exact toZFSet_mem_toZFSet_iff.mpr (by rw [Nat.cast_add_one]; exact lt_add_one _)

lemma noLast_le (h : NoLast a.toZFSet) : ω ≤ a := by
  by_contra! ha
  obtain ⟨n,rfl⟩ := lt_omega0.mp ha
  cases n with
  | zero =>
    obtain ⟨y,hy⟩ := h.1
    simp at hy
  | succ n =>
    rw [Nat.cast_add_one] at h
    obtain ⟨z,hz,hy⟩ := h.2 _ (toZFSet_mem_toZFSet_iff.mpr (lt_add_one (n : Ordinal)))
    obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp hz
    exact (toZFSet_mem_toZFSet_iff.mp hy).not_ge (lt_add_one_iff.mp ha)

def omegaF (i : V) :=
  conj (ordinalF i) (conj (limitF i) (allIn i (neg (limitF none))))

theorem eval_omegaF (ht : Trans H) (hi : e i ∈ H) :
    eval H e (omegaF i) ↔ e i = (ω : Ordinal).toZFSet := by
  rw [omegaF,eval,eval,eval_ordinalF ht hi,eval_limitF ht hi,eval_allIn ht hi]
  have h (x) (hx : x ∈ e i) :
      eval H (more e x) (neg (limitF none)) ↔ ¬NoLast x :=
    not_congr (eval_limitF ht (e := more e x) (i := none) (ht hi hx))
  rw [forall_congr' (fun x => imp_congr_right (h x))]
  constructor
  · rintro ⟨ho,hl,hm⟩
    rw [← ho.toZFSet_rank_eq] at hl hm ⊢
    exact congrArg Ordinal.toZFSet ((noLast_le hl).eq_of_not_lt
      (fun h' => hm _ (toZFSet_mem_toZFSet_iff.mpr h') omega_noLast)).symm
  rintro h'
  rw [h']
  refine ⟨ZFSet.isOrdinal_toZFSet _,omega_noLast,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp hx
  exact fun he => ha.not_ge (noLast_le he)

def twoF (i j k : V) :=
  conj (mem i k) (conj (mem j k) (allIn k (disj (eq none (some i)) (eq none (some j)))))

lemma eval_twoF (ht : Trans H) (hk : e k ∈ H) :
    eval H e (twoF i j k) ↔ e k = ({e i,e j} : ZFSet) := by
  rw [twoF,eval,eval,eval,eval_allIn ht hk]
  change (e i ∈ e k ∧ e j ∈ e k ∧ ∀ z ∈ e k, z = e i ∨ z = e j) ↔ _
  constructor
  · rintro ⟨hi,hj,h⟩
    ext z
    rw [ZFSet.mem_pair]
    exact ⟨h z,fun hz => hz.elim (fun a => a ▸ hi) (fun a => a ▸ hj)⟩
  intro h
  rw [h]
  simp

def pairF (i j k : V) :=
  exIn k (conj (twoF (some i) (some i) none) (exIn (some k)
    (conj (twoF (some (some i)) (some (some j)) none)
      (twoF (some none) none (some (some k))))))

lemma eval_pairF (ht : Trans H) (hk : e k ∈ H) :
    eval H e (pairF i j k) ↔ e k = ZFSet.pair (e i) (e j) := by
  rw [pairF,eval_exIn ht hk]
  constructor
  · rintro ⟨x,hx,h⟩
    rw [eval,eval_twoF ht (e := more e x) (k := none) (ht hk hx),
      eval_exIn ht (i := some k) (e := more e x) hk] at h
    obtain ⟨h₁,y,hy,h₂⟩ := h
    let d := more (more e x) y
    rw [eval,eval_twoF ht (e := d) (k := none) (ht hk hy),
      eval_twoF ht (e := d) (k := some (some k)) hk] at h₂
    change x = ({e i,e i} : ZFSet) at h₁
    change y = ({e i,e j} : ZFSet) ∧ e k = ({x,y} : ZFSet) at h₂
    rw [h₂.2,h₁,h₂.1,ZFSet.pair_eq_singleton]
    rfl
  intro h
  let x : ZFSet := {e i}
  let y : ZFSet := {e i,e j}
  have hx : x ∈ e k := by rw [h]; exact ZFSet.mem_pair.mpr (.inl rfl)
  have hy : y ∈ e k := by rw [h]; exact ZFSet.mem_pair.mpr (.inr rfl)
  refine ⟨x,hx,?_⟩
  rw [eval,eval_twoF ht (e := more e x) (k := none) (ht hk hx),
    eval_exIn ht (i := some k) (e := more e x) hk]
  refine ⟨(ZFSet.pair_eq_singleton _).symm,y,hy,?_⟩
  let d := more (more e x) y
  rw [eval,eval_twoF ht (e := d) (k := none) (ht hk hy),
    eval_twoF ht (e := d) (k := some (some k)) hk]
  exact ⟨rfl,h⟩

def hasPairF (g i j : V) := exIn g (pairF (some i) (some j) none)

lemma eval_hasPairF (ht : Trans H) (hg : e k ∈ H) :
    eval H e (hasPairF k i j) ↔ ZFSet.pair (e i) (e j) ∈ e k := by
  rw [hasPairF,eval_exIn ht hg]
  constructor
  · rintro ⟨x,hx,h⟩
    have he : x = ZFSet.pair (e i) (e j) :=
      (eval_pairF ht (e := more e x) (k := none) (ht hg hx)).mp h
    exact he ▸ hx
  intro h
  exact ⟨_,h,(eval_pairF ht (e := more e _) (k := none) (ht hg h)).mpr rfl⟩

def succF (i j : V) :=
  conj (mem i j) (conj (allIn i (mem none (some j)))
    (allIn j (disj (eq none (some i)) (mem none (some i)))))

lemma eval_succF (ht : Trans H) (hi : e i ∈ H) (hj : e j ∈ H) :
    eval H e (succF i j) ↔ e j = insert (e i) (e i) := by
  rw [succF,eval,eval,eval,eval_allIn ht hi,eval_allIn ht hj]
  change (e i ∈ e j ∧ (∀ z ∈ e i, z ∈ e j) ∧ ∀ z ∈ e j, z = e i ∨ z ∈ e i) ↔ _
  constructor
  · rintro ⟨h,h₁,h₂⟩
    ext z
    rw [ZFSet.mem_insert_iff]
    exact ⟨h₂ z,fun h' => h'.elim (fun a => a ▸ h) (h₁ z)⟩
  intro h
  rw [h]
  exact ⟨ZFSet.mem_insert_iff.mpr (.inl rfl),fun z h' => ZFSet.mem_insert_iff.mpr (.inr h'),
    fun _ h' => ZFSet.mem_insert_iff.mp h'⟩

end Pure
end Propagation.Local
