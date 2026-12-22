module
public import Propagation.LocalRule

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

/-! Finite syntax for ordinal calculations with set witnesses. Bounded
quantifiers and unique existence are abbreviations. Numbers name variables,
independently in the ordinal and set sorts. -/
namespace Language

inductive Term where
  | v (i : ℕ)
  | one
  | om
  | next (a : Term)

inductive Form where
  | eq (x y : Term)
  | lt (x y : Term)
  | le (x y : Term)
  | pair (r : ℕ) (x y : Term)
  | neg (p : Form)
  | conj (p q : Form)
  | disj (p q : Form)
  | imp (p q : Form)
  | iff (p q : Form)
  | exSet (i : ℕ) (p : Form)
  | allOrd (i : ℕ) (p : Form)
  | exOrd (i : ℕ) (p : Form)
  | allLt (i : ℕ) (b : Term) (p : Form)
  | allLe (i : ℕ) (b : Term) (p : Form)
  | exLt (i : ℕ) (b : Term) (p : Form)
  | exLe (i : ℕ) (b : Term) (p : Form)
  | oneLt (i : ℕ) (b : Term) (p : Form)

def put {α : Type*} (s : ℕ → α) (i : ℕ) (x : α) (j : ℕ) := if i == j then x else s j

def val (s : ℕ → Ordinal.{u}) : Term → Ordinal.{u}
  | .v i => s i
  | .one => 1
  | .om => ω
  | .next a => val s a + 1

def sat (H : Set ZFSet.{u}) (s : ℕ → Ordinal.{u}) (r : ℕ → ZFSet.{u}) : Form → Prop
  | .eq a b => val s a = val s b
  | .lt a b => val s a < val s b
  | .le a b => val s a ≤ val s b
  | .pair i a b => pairIn (r i) (val s a) (val s b)
  | .neg p => ¬sat H s r p
  | .conj p q => sat H s r p ∧ sat H s r q
  | .disj p q => sat H s r p ∨ sat H s r q
  | .imp p q => sat H s r p → sat H s r q
  | .iff p q => sat H s r p ↔ sat H s r q
  | .exSet i p => ∃ x ∈ H, sat H s (put r i x) p
  | .allOrd i p => ∀ x, Holds H x → sat H (put s i x) r p
  | .exOrd i p => ∃ x, Holds H x ∧ sat H (put s i x) r p
  | .allLt i b p => ∀ x < val s b, sat H (put s i x) r p
  | .allLe i b p => ∀ x ≤ val s b, sat H (put s i x) r p
  | .exLt i b p => ∃ x < val s b, sat H (put s i x) r p
  | .exLe i b p => ∃ x ≤ val s b, sat H (put s i x) r p
  | .oneLt i b p => ∃! x, x < val s b ∧ sat H (put s i x) r p

open Term Form

def initialF (a : Term) :=
  neg (exLt 40 a (exSet 4 (conj
    (allLt 41 a (exLt 42 (v 40) (pair 4 (v 41) (v 42))))
    (allLt 41 a (allLt 43 a (allLt 42 (v 40)
      (imp (pair 4 (v 41) (v 42)) (imp (pair 4 (v 43) (v 42)) (eq (v 41) (v 43))))))))))

def inputF (a : Term) :=
  conj (le om a) (conj (initialF a) (neg (exLt 40 a (exSet 4 (conj
    (allLt 41 (v 40) (oneLt 42 a (pair 4 (v 41) (v 42))))
    (allLt 43 a (exLt 41 (v 40) (exLt 42 a
      (conj (pair 4 (v 41) (v 42)) (le (v 43) (v 42)))))))))))

def recF (i j g : ℕ) (b c : Term) (step : Form) :=
  exSet g (conj (pair g b c) (conj
    (allLe i b (exLe j c (pair g (v i) (v j))))
    (allLe i b (allLe j c (imp (pair g (v i) (v j)) step)))))

def sumF (a b c : Term) := recF 30 31 3 b c
  (allLe 32 c (iff (lt (v 32) (v 31))
    (disj (lt (v 32) a) (exLt 33 (v 30) (pair 3 (v 33) (v 32))))))

def mulF (a b c : Term) := recF 20 21 2 b c
  (allLe 22 c (iff (lt (v 22) (v 21))
    (exLt 23 (v 20) (exLe 24 c (conj (pair 2 (v 23) (v 24))
      (exLt 25 a (sumF (v 24) (v 25) (v 22))))))))

def alephF (b c : Term) := recF 20 21 2 b c
  (conj (le om (v 21)) (conj (initialF (v 21))
    (allLe 22 c (imp (le om (v 22)) (imp (initialF (v 22))
      (iff (lt (v 22) (v 21)) (exLt 23 (v 20) (pair 2 (v 23) (v 22)))))))))

def rowF (w q m n x : Term) :=
  exLe 10 x (conj (mulF w q (v 10)) (exLe 11 x (conj (mulF om m (v 11))
    (exLe 12 x (conj (sumF (v 10) (v 11) (v 12)) (sumF (v 12) n x))))))

def ruleF :=
  conj (inputF (v 0)) (exOrd 2 (conj (mulF om om (v 2))
    (exLe 3 (v 0) (conj (alephF (v 3) (v 0))
    (exLe 4 (v 1) (conj (alephF (v 4) (v 1))
    (exLe 5 (v 3) (exLt 6 om (exLt 7 om (exLt 8 om
      (conj (sumF (v 6) (v 6) (v 8))
        (conj (rowF (v 2) (v 5) (v 6) (v 7) (v 3))
          (rowF (v 2) (v 5) (next (v 8)) one (v 4))))))))))))))

def doubleF :=
  conj (inputF (v 0)) (exLe 3 (v 0) (conj (alephF (v 3) (v 0))
    (conj (le (next (next (v 3))) (v 1)) (alephF (next (next (v 3))) (v 1)))))

def totalF (graph : Form) :=
  conj (exOrd 0 (eq (v 0) om)) (allOrd 0 (imp (inputF (v 0)) (exOrd 1 graph)))

variable (s : ℕ → Ordinal.{u}) (r : ℕ → ZFSet.{u})

set_option maxRecDepth 8192 in
theorem doubleF_correct : sat H s r doubleF ↔ DoubleGraph H (s 0) (s 1) := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ruleF_correct : sat H s r ruleF ↔ RuleGraph H (s 0) (s 1) := by rfl

theorem totalF_correct {g : Form} {G : Graph.{u}}
    (h : ∀ s r, sat H s r g ↔ G H (s 0) (s 1)) :
    sat H s r (totalF g) ↔ Total G H := by
  have e : sat H s r (exOrd 0 (eq (v 0) om)) ↔ Holds H ω := by
    change (∃ x, Holds H x ∧ x = ω) ↔ _
    simp
  refine and_congr e (forall_congr' fun a => imp_congr_right fun _ =>
    imp_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl ?_))
  exact h (put (put s 0 a) 1 b) r

end Language

end Propagation.Local
