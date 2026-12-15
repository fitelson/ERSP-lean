import ERSP.Cells
import ERSP.Quotient
import ERSP.Soundness

/-! The finite reduction in Corollary 1(ii). We prove the stronger statement
that one and the same finite assignment preserves the whole table of term
probabilities. No syntactic restriction on the predicate of that table is needed. -/
noncomputable section
open TriOps Derivation Cells Classical

inductive Sentence (I : Type) where
  | var (i : I)
  | bot | top
  | not (x : Sentence I)
  | and (x y : Sentence I)
  | or (x y : Sentence I)
  | imp (x y : Sentence I)

namespace Sentence
variable {I S : Type} [ERSP S]

def eval (v : I → S) : Sentence I → S
  | .var i => v i
  | .bot => zero
  | .top => one
  | .not x => neg (eval v x)
  | .and x y => conj (eval v x) (eval v y)
  | .or x y => disj (eval v x) (eval v y)
  | .imp x y => cond (eval v x) (eval v y)

theorem subst {v u : I → S} (h : ∀ i, Both (v i) (u i)) (s : Sentence I) :
    Both (eval v s) (eval u s) := by
  induction s with
  | var i => exact h i
  | bot | top => exact fun _ => ⟨rfl,rfl⟩
  | not _ ih => exact L097 ih
  | and _ _ ih jh => exact L098 ih jh
  | or _ _ ih jh => exact L099 ih jh
  | imp _ _ ih jh => exact L100 ih jh

def table (v : I → S) (s u : Sentence I) := Q (eval v s) (eval v u)

theorem table_subst {v u : I → S} (h : ∀ i, Both (v i) (u i)) : table v = table u :=
  funext fun s => funext fun t => substQ (subst h s) (subst h t)

variable [Fintype I] (v : I → S)
def gen (k : I × Bool) : B S := if k.2 then (beta (v k.1)).t else (beta (v k.1)).f

theorem components (s : Sentence I) :
    Decided (gen v) (beta (eval v s)).t ∧ Decided (gen v) (beta (eval v s)).f := by
  induction s with
  | var i => exact ⟨generator (gen v) (i,true), generator (gen v) (i,false)⟩
  | bot => rw [eval, beta_zero]; exact ⟨bottom _,Cells.top _⟩
  | top => rw [eval, beta_one]; exact ⟨Cells.top _,bottom _⟩
  | not x h => rw [eval, beta_neg]; exact ⟨h.2,h.1⟩
  | and x y h k =>
    rw [eval, beta_conj]
    exact ⟨(h.1.join k.1).meet (h.2.join k.2).neg, h.2.join k.2⟩
  | or x y h k =>
    rw [eval, beta_disj]
    exact ⟨h.1.join k.1, (h.2.join k.2).meet (h.1.join k.1).neg⟩
  | imp x y h k =>
    rw [eval, beta_cond]
    exact ⟨h.2.neg.meet k.1, h.2.neg.meet k.2⟩

abbrev small := weights (gen v) (muM S)
def realize (p : Pair (B S)) : Model (small v) :=
  ⟨event (gen v) p.t, event (gen v) p.f, by rw [← event_meet, p.disjoint, event_bot]⟩
def assignment (i : I) := realize v (beta (v i))

theorem eval_finite (s : Sentence I) :
    eval (assignment v) s = realize v (beta (eval v s)) := by
  induction s with
  | var i => rfl
  | bot =>
    rw [eval, eval, beta_zero]
    exact Model.ext' (event_bot _).symm (event_top _).symm
  | top =>
    rw [eval, eval, beta_one]
    exact Model.ext' (event_top _).symm (event_bot _).symm
  | not x h =>
    rw [eval, eval, h, beta_neg]
    rfl
  | and x y h k =>
    rw [eval, eval, h, k, beta_conj]
    obtain ⟨a,b⟩ := components v x
    obtain ⟨c,d⟩ := components v y
    apply Model.ext'
    · simp only [Model.conj_t, Model.tt, Model.ff, realize, Pair.conj, event_meet,
        a.sup c, (b.join d).compl, b.sup d]
    · exact (b.sup d).symm
  | or x y h k =>
    rw [eval, eval, h, k, beta_disj]
    obtain ⟨a,b⟩ := components v x
    obtain ⟨c,d⟩ := components v y
    apply Model.ext'
    · exact (a.sup c).symm
    · simp only [Model.disj_f, Model.tt, Model.ff, realize, Pair.disj, event_meet,
        b.sup d, (a.join c).compl, a.sup c]
  | imp x y h k =>
    rw [eval, eval, h, k, beta_cond]
    have hc := (components v x).2.compl
    apply Model.ext' <;>
      simp only [Model.cond_t, Model.cond_f, Model.tt, Model.ff, realize, Pair.cond, event_meet, hc]

theorem same_table : table (assignment v) = table v := by
  funext s u
  obtain ⟨a,b⟩ := components v s
  have c := (components v u).2
  have hd := c.neg.meet (a.join b)
  have hn := c.neg.meet a
  unfold table
  rw [eval_finite, eval_finite, Model.Q_eq, Derivation.Q_eq]
  unfold Model.tt Model.ff realize PosMeasure.rho
  simp only [← c.compl, ← a.sup b, ← event_meet, hd.empty, small, hn.mass, hd.mass]
  split <;> simp_all only

/-- Every polynomial comparison, and every Boolean combination of such
comparisons, is a predicate of the indicated table. -/
theorem finite_reduction (Φ : (Sentence I → Sentence I → ℝ) → Prop)
    (h : ∀ {A : Type} [BooleanAlgebra A] [Finite A] (m : PosMeasure A)
      (u : I → Model m), Φ (table u)) : Φ (table v) := by
  rw [← same_table v]
  exact h (small v) (assignment v)

#print axioms finite_reduction
end Sentence
