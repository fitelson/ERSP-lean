import ERSP.Finite
import ERSP.Equations

/-! Atom-classical assignments on finite sets of distinct valuations. -/
noncomputable section
namespace Expressibility
open Equations Sentence Classical
variable {W I : Type} (m : PosMeasure (Set W)) (v : W → I → Bool)

def named (i : I) : Set W := {w | v w i = true}
def atoms (i : I) : Model m := classicalPair (named v i)

def Expresses (E : Set W) :=
  ∃ s : Sentence I, eval (atoms m v) s = (classicalPair E : Model m)

theorem literal (i : I) (w : W) : Expresses m v {u | v u i = v w i} := by
  cases h : v w i
  · refine ⟨.not (.var i), ?_⟩
    have he : {u | v u i = false} = (named v i)ᶜ := by ext u; simp [named]
    rw [he]
    exact neg_classical _
  exact ⟨.var i,rfl⟩

theorem description (w : W) (s : Finset I) :
    Expresses m v {u | ∀ i ∈ s, v u i = v w i} := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Set.setOf_true]
    exact ⟨.top, Pair.ext rfl compl_top.symm⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := literal m v i w
    obtain ⟨y,hy⟩ := ih
    refine ⟨.and x y, ?_⟩
    have h : {u | ∀ j ∈ insert i s, v u j = v w j} =
        {u | v u i = v w i} ⊓ {u | ∀ j ∈ s, v u j = v w j} := by ext; simp
    rw [h, eval, hx, hy]
    exact conj_classical _ _

variable [Fintype I] (sep : Function.Injective v)
include sep
theorem state (w : W) : Expresses m v {w} := by
  have h : {u | ∀ i ∈ Finset.univ, v u i = v w i} = {w} := by
    ext u
    simp only [Set.mem_setOf, Finset.mem_univ, true_implies, Set.mem_singleton_iff]
    exact ⟨fun h => sep (funext h), by rintro rfl i; rfl⟩
  rw [← h]
  exact description m v w _

theorem union_states (s : Finset W) : Expresses m v (s : Set W) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    exact ⟨.bot, Pair.ext rfl compl_bot.symm⟩
  | @insert w s _ ih =>
    obtain ⟨x,hx⟩ := state m v sep w
    obtain ⟨y,hy⟩ := ih
    refine ⟨.or x y, ?_⟩
    rw [eval, hx, hy, Finset.coe_insert, ← Set.singleton_union]
    exact disj_classical _ _

variable [Fintype W]
theorem every_event (a : Set W) : Expresses m v a := by
  simpa using union_states m v sep a.toFinset

theorem every_pair (p : Model m) : ∃ s : Sentence I, eval (atoms m v) s = p := by
  obtain ⟨a,b,h⟩ := p
  obtain ⟨x,hx⟩ := every_event m v sep a
  obtain ⟨y,hy⟩ := every_event m v sep b
  refine ⟨.imp (.or x y) x, ?_⟩
  rw [eval, eval, hx, hy]
  change ((classicalPair a).disj (classicalPair b)).cond (classicalPair a) = _
  rw [disj_classical]
  apply Pair.ext
  · change (a ⊔ b)ᶜᶜ ⊓ a = a
    rw [compl_compl, inf_eq_right.mpr le_sup_left]
  · change (a ⊔ b)ᶜᶜ ⊓ aᶜ = b
    rw [compl_compl, inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
    exact inf_eq_left.mpr (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr h))

theorem bound : Fintype.card W ≤ 2 ^ Fintype.card I := by
  simpa using Fintype.card_le_of_injective v sep

omit sep in
theorem enough_atoms (p : Model m) :
    ∃ s : Sentence W, eval (atoms m (fun w i => decide (w = i))) s = p := by
  apply every_pair
  intro x y h
  simpa using (congrFun h y)

#print axioms every_pair
end Expressibility
