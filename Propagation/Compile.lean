module
public import Propagation.Binders

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

namespace Pure

open Formula Language

variable {V : Type} {e : V → ZFSet.{u}} {s g : ℕ → V} {o : ℕ → Ordinal.{u}}
  {r : ℕ → ZFSet.{u}}

def bind (s : ℕ → V) (i : ℕ) := put (liftVars s) i none

/-- Eliminate the two sorts, all constants, all function symbols and
the graph predicate. Only equality and membership atoms remain. -/
def encode {V : Type} (s g : ℕ → V) : Form → Formula V
  | .eq a b => withTerm s a (withTerm (liftVars s) b (eq (some none) none))
  | .lt a b => withTerm s a (withTerm (liftVars s) b (mem (some none) none))
  | .le a b => withTerm s a (withTerm (liftVars s) b
      (disj (mem (some none) none) (eq (some none) none)))
  | .pair i a b => withTerm s a (withTerm (liftVars s) b
      (hasPairF (some (some (g i))) (some none) none))
  | .neg p => neg (encode s g p)
  | .conj p q => conj (encode s g p) (encode s g q)
  | .disj p q => disj (encode s g p) (encode s g q)
  | .imp p q => imp (encode s g p) (encode s g q)
  | .iff p q => iff (encode s g p) (encode s g q)
  | .exSet i p => ex (encode (liftVars s) (bind g i) p)
  | .allOrd i p => all (imp (guardF (liftVars s) none .ord) (encode (bind s i) (liftVars g) p))
  | .exOrd i p => ex (conj (guardF (liftVars s) none .ord) (encode (bind s i) (liftVars g) p))
  | .allLt i t p => all (imp (guardF (liftVars s) none (.lt t)) (encode (bind s i) (liftVars g) p))
  | .allLe i t p => all (imp (guardF (liftVars s) none (.le t)) (encode (bind s i) (liftVars g) p))
  | .exLt i t p => ex (conj (guardF (liftVars s) none (.lt t)) (encode (bind s i) (liftVars g) p))
  | .exLe i t p => ex (conj (guardF (liftVars s) none (.le t)) (encode (bind s i) (liftVars g) p))
  | .oneLt i t p => unique (conj (guardF (liftVars s) none (.lt t))
      (encode (bind s i) (liftVars g) p))

lemma match_bind (hs : Matches e s o) (i : ℕ) (x : Ordinal) :
    Matches (more e x.toZFSet) (bind s i) (put o i x) := by
  intro j
  unfold bind put
  split
  · rfl
  exact hs j

lemma put_all {α : Type*} {P : α → Prop} {f : ℕ → α} (h : ∀ j, P (f j))
    (i : ℕ) {x : α} (hx : P x) : ∀ j, P (put f i x j) := by
  intro j
  unfold put
  split
  · exact hx
  exact h j

theorem eval_encode (hc : Context H) (ho : ∀ i, Holds H (o i)) (hr : ∀ i, r i ∈ H)
    (hs : Matches e s o) (hg : ∀ i, e (g i) = r i) (p : Form) :
    eval H e (encode s g p) ↔ sat H o r p := by
  induction p generalizing V o r with
  | eq a b =>
    rw [encode,eval_withTerm hc.trans hs (hc.term ho a),
      eval_withTerm hc.trans (hs.lift _) (hc.term ho b)]
    exact toZFSet_injective.eq_iff
  | lt a b =>
    rw [encode,eval_withTerm hc.trans hs (hc.term ho a),
      eval_withTerm hc.trans (hs.lift _) (hc.term ho b)]
    exact toZFSet_mem_toZFSet_iff
  | le a b =>
    rw [encode,eval_withTerm hc.trans hs (hc.term ho a),
      eval_withTerm hc.trans (hs.lift _) (hc.term ho b)]
    change ((val o a).toZFSet ∈ (val o b).toZFSet ∨
      (val o a).toZFSet = (val o b).toZFSet) ↔ val o a ≤ val o b
    rw [toZFSet_mem_toZFSet_iff,toZFSet_injective.eq_iff,le_iff_lt_or_eq]
  | pair i a b =>
    rw [encode,eval_withTerm hc.trans hs (hc.term ho a),
      eval_withTerm hc.trans (hs.lift _) (hc.term ho b)]
    have hx : e (g i) ∈ H := (hg i).symm ▸ hr i
    rw [eval_hasPairF hc.trans (k := some (some (g i)))
      (e := more (more e (val o a).toZFSet) (val o b).toZFSet) hx]
    change ZFSet.pair _ _ ∈ e (g i) ↔ _
    rw [hg]
    rfl
  | neg p ih => exact not_congr (ih ho hr hs hg)
  | conj p q ih jh => exact and_congr (ih ho hr hs hg) (jh ho hr hs hg)
  | disj p q ih jh => exact or_congr (ih ho hr hs hg) (jh ho hr hs hg)
  | imp p q ih jh => exact imp_congr (ih ho hr hs hg) (jh ho hr hs hg)
  | iff p q ih jh => exact iff_congr (ih ho hr hs hg) (jh ho hr hs hg)
  | exSet i p ih =>
    rw [encode,eval,sat]
    refine exists_congr fun x => and_congr_right fun hx =>
      ih ho (put_all (P := (· ∈ H)) hr i hx) (hs.lift x) ?_
    intro j
    unfold bind put
    split
    · rfl
    exact hg j
  | allOrd i p ih =>
    exact eval_all hc ho hs .ord (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)
  | exOrd i p ih =>
    exact eval_ex hc ho hs .ord (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)
  | allLt i t p ih =>
    exact eval_all hc ho hs (.lt t) (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)
  | allLe i t p ih =>
    exact eval_all hc ho hs (.le t) (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)
  | exLt i t p ih =>
    exact eval_ex hc ho hs (.lt t) (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)
  | exLe i t p ih =>
    exact eval_ex hc ho hs (.le t) (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)
  | oneLt i t p ih =>
    exact eval_unique hc ho hs (.lt t) (p := encode (bind s i) (liftVars g) p)
      (P := fun x => sat H (put o i x) r p) fun x hx =>
      ih (put_all (P := Holds H) ho i hx) hr (match_bind hs i x) (fun j => hg j)

end Pure

end Propagation.Local
