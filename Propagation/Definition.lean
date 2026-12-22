module
public import Propagation.Compile

@[expose] public section
noncomputable section
open Cardinal Order Set Function Ordinal
universe u

namespace Propagation.Local

variable {a b c d : Ordinal.{u}} {γ : Cardinal.{u}} {I : Type u}
  {H : Set ZFSet.{u}}

namespace Pure

open Formula Language Schedule

/-- A sentence has no free variables. Its initial existential also
ensures that a domain lacking ω never passes the test. -/
def sentence (p : Form) : Formula Empty :=
  ex (conj (omegaF none) (encode (fun _ => none) (fun _ => none) (totalF p)))

def graph (p : Form) : Formula Bool :=
  conj (ordinalF false) (conj (ordinalF true) (encode (fun n => n == 1) (fun _ => false) p))

def arguments (x y : ZFSet.{u}) : Bool → ZFSet.{u}
  | false => x
  | true => y

def Describes (H : Set ZFSet.{u}) (φ : Formula Bool) (F : Cardinal.{u} → Cardinal.{u}) :=
  ∀ ⦃x y⦄, x ∈ H → y ∈ H → (eval H (arguments x y) φ ↔
    ∃ k, k.ord.toZFSet = x ∧ k.IsRegular ∧ (F k).ord.toZFSet = y)

/-- Witnesses in pure set theory, with zero and two free variables.
The same formulas work for the full universe and every hereditary window. -/
def LocalDefinition (ψ : Formula Empty) (φ : Formula Bool) (F : Cardinal.{u} → Cardinal.{u}) :=
  eval.{u} Set.univ Empty.elim ψ ∧ Describes Set.univ φ F ∧
    ∀ γ, eval (window γ) Empty.elim ψ → Describes (window γ) φ F ∧
      ∀ k, k.IsRegular → k < γ → F k < γ

variable {p : Form} {G : Graph.{u}} {F : Cardinal.{u} → Cardinal.{u}}

def Translates (p : Form) (G : Graph.{u}) :=
  ∀ {H} s r, sat H s r p ↔ G H (s 0) (s 1)

theorem sentence_omega (ht : Trans H) (h : eval H Empty.elim (sentence p)) : Holds H ω := by
  obtain ⟨x,hx,he,_⟩ := h
  have e : x = (ω : Ordinal).toZFSet :=
    (eval_omegaF ht (e := more Empty.elim x) (i := none) hx).mp he
  unfold Holds
  exact e ▸ hx

theorem eval_sentence (hc : Context H) (hp : Translates p G) :
    eval H Empty.elim (sentence p) ↔ Total G H := by
  have h : eval H (more Empty.elim (ω : Ordinal).toZFSet)
      (encode (fun _ => none) (fun _ => none) (totalF p)) ↔ Total G H :=
    (eval_encode hc (o := fun _ => ω) (r := fun _ => (ω : Ordinal).toZFSet)
      (fun _ => hc.omega) (fun _ => hc.omega) (fun _ => rfl)
      (fun _ => rfl) _).trans (totalF_correct _ _ hp)
  constructor
  · rintro ⟨x,hx,he,hg⟩
    have e : x = (ω : Ordinal).toZFSet :=
      (eval_omegaF hc.trans (e := more Empty.elim x) (i := none) hx).mp he
    subst x
    exact h.mp hg
  exact fun he => ⟨_,hc.omega,(eval_omegaF hc.trans (e := more Empty.elim _)
    (i := none) hc.omega).mpr rfl,h.mpr he⟩

lemma graph_ordinals (hc : Context H) (hp : Translates p G) (ha : Holds H a) (hb : Holds H b) :
    eval H (arguments a.toZFSet b.toZFSet) (graph p) ↔ G H a b := by
  let o (i : ℕ) := if i == 1 then b else a
  let e := arguments a.toZFSet b.toZFSet
  have h : ∀ i, Holds H (o i) := by
    intro i
    unfold o
    split <;> assumption
  have hs : Matches e (fun n => n == 1) o := by
    intro i
    change e (i == 1) = _
    unfold o
    cases hi : (i == 1) <;> rfl
  rw [graph,eval,eval_ordinalF hc.trans (e := e) (i := false) ha,eval,
    eval_ordinalF hc.trans (e := e) (i := true) hb,
    eval_encode hc h (r := fun _ => a.toZFSet) (fun _ => ha) hs (fun _ => rfl),
    hp]
  exact ⟨fun h' => h'.2.2,fun h' =>
    ⟨ZFSet.isOrdinal_toZFSet _,ZFSet.isOrdinal_toZFSet _,h'⟩⟩

theorem eval_graph (hc : Context H) (hp : Translates p G) (hg : Correct G F H) :
    Describes H (graph p) F := by
  intro x y hx hy
  constructor
  · intro h
    have h₁ := (eval_ordinalF hc.trans (e := arguments x y) (i := false) hx).mp h.1
    have h₂ := (eval_ordinalF hc.trans (e := arguments x y) (i := true) hy).mp h.2.1
    change x.IsOrdinal at h₁
    change y.IsOrdinal at h₂
    rw [← h₁.toZFSet_rank_eq,← h₂.toZFSet_rank_eq] at h
    have ha : Holds H x.rank := by unfold Holds; rwa [h₁.toZFSet_rank_eq]
    have hb : Holds H y.rank := by unfold Holds; rwa [h₂.toZFSet_rank_eq]
    obtain ⟨k,he,hr,hf⟩ := (hg ha hb).mp ((graph_ordinals hc hp ha hb).mp h)
    exact ⟨k,(congrArg _ he).trans h₁.toZFSet_rank_eq,hr,
      (congrArg _ hf).trans h₂.toZFSet_rank_eq⟩
  rintro ⟨k,rfl,hr,rfl⟩
  exact (graph_ordinals hc hp (a := k.ord) (b := (F k).ord) hx hy).mpr
    ((hg hx hy).mpr ⟨_,rfl,hr,rfl⟩)

theorem definition_of_local (hp : Translates p G) (h : LocalTest G F) :
    LocalDefinition (sentence p) (graph p) F := by
  have hv : Context (Set.univ : Set ZFSet.{u}) :=
    ⟨universe_closed,universe_trans,Set.mem_univ _⟩
  refine ⟨(eval_sentence hv hp).mpr h.1,eval_graph hv hp h.2.1,?_⟩
  intro γ hγ
  have hw := sentence_omega (window_trans _) hγ
  have hg : ℵ₀ ≤ γ := by
    obtain ⟨t,ht,hs,hh⟩ := hw
    rw [← Ordinal.card_omega0, ← card_toZFSet]
    exact (ZFSet.card_mono (ht.subset_of_mem hh)).trans hs.le
  have hc : Context (window γ) := ⟨window_closed hg,window_trans _,hw⟩
  obtain ⟨hg,hf⟩ := h.2.2 γ ((eval_sentence hc hp).mp hγ)
  exact ⟨eval_graph hc hp hg,hf⟩

theorem rule_definition : LocalDefinition (sentence ruleF) (graph ruleF) rule.{u} :=
  definition_of_local (fun s r => ruleF_correct s r) rule_local

theorem double_definition : LocalDefinition (sentence doubleF) (graph doubleF) double.{u} :=
  definition_of_local (fun s r => doubleF_correct s r) double_local

end Pure

end Propagation.Local
