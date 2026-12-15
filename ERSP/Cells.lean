import ERSP.Measure
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! Nonzero meets of signed generators, including the empty meet. -/
noncomputable section
open Classical Finset
namespace Cells
variable {B I : Type} [BooleanAlgebra B] [Fintype I] (g : I → B)

def literal (b : Bool) (a : B) := if b then a else aᶜ
def cell (s : I → Bool) := univ.inf fun i => literal (s i) (g i)
abbrev World := {s : I → Bool // cell g s ≠ ⊥}
def part (w : World g) := cell g w.val

theorem below (s : I → Bool) (i : I) : cell g s ≤ literal (s i) (g i) :=
  Finset.inf_le (mem_univ i)

theorem disjoint {v w : World g} (hne : v ≠ w) : Disjoint (part g v) (part g w) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Subtype.ext hne)
  apply Disjoint.mono (below g v.val i) (below g w.val i)
  cases hv : v.val i <;> cases hw : w.val i <;> simp_all [literal, disjoint_iff]

omit [Fintype I] in
/-- Refine a nonzero element by one literal at a time. -/
theorem hits (a : B) (ha : a ≠ ⊥) (t : Finset I) :
    ∃ s : I → Bool, a ⊓ (t.inf fun i => literal (s i) (g i)) ≠ ⊥ := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simpa using ha⟩
  | @insert i t hi ih =>
    obtain ⟨s,hs⟩ := ih
    let b := a ⊓ t.inf fun j => literal (s j) (g j)
    have h : ∃ u : Bool, b ⊓ literal u (g i) ≠ ⊥ := by
      by_cases hp : b ⊓ g i = ⊥
      · refine ⟨false, fun hn => hs ?_⟩
        change b ⊓ (g i)ᶜ = ⊥ at hn
        change b = ⊥
        rw [← (show b ⊓ g i ⊔ b ⊓ (g i)ᶜ = b from sup_inf_inf_compl), hp, hn, sup_idem]
      exact ⟨true, hp⟩
    obtain ⟨u,hu⟩ := h
    refine ⟨Function.update s i u, ?_⟩
    have ht : (t.inf fun j => literal (Function.update s i u j) (g j)) =
        t.inf fun j => literal (s j) (g j) := by
      apply Finset.inf_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [inf_insert, Function.update_self, ht, inf_comm (literal u _), ← inf_assoc]
    exact hu

theorem partition : univ.sup (part g) = ⊤ := by
  by_contra h
  obtain ⟨s,hs⟩ := hits g _ (mt compl_eq_bot.mp h) univ
  have hc : cell g s ≠ ⊥ := fun e => hs (by change _ ⊓ cell g s = ⊥; rw [e, inf_bot_eq])
  have hl : cell g s ≤ univ.sup (part g) := Finset.le_sup (f := part g) (mem_univ (⟨s,hc⟩ : World g))
  exact hs (disjoint_iff.mp (disjoint_compl_right_iff.mpr hl).symm)

def Decided (a : B) := ∀ w : World g, part g w ≤ a ∨ part g w ≤ aᶜ
def event (a : B) : Set (World g) := {w | part g w ≤ a}

theorem generator (i : I) : Decided g (g i) := by
  intro w
  have h := below g w.val i
  cases e : w.val i
  · right; rwa [e] at h
  · left; rwa [e] at h

theorem bottom : Decided g ⊥ := fun _ => Or.inr (by rw [compl_bot]; exact le_top)
theorem top : Decided g ⊤ := fun _ => Or.inl le_top

variable {g} {a b : B}
theorem Decided.neg (h : Decided g a) : Decided g aᶜ := fun w => by
  rw [compl_compl]; exact (h w).symm
theorem Decided.meet (h : Decided g a) (k : Decided g b) : Decided g (a ⊓ b) := by
  intro w
  rw [compl_inf]
  rcases h w with h1|h1
  · rcases k w with k1|k1
    · exact Or.inl (le_inf h1 k1)
    · exact Or.inr (k1.trans le_sup_right)
  exact Or.inr (h1.trans le_sup_left)
theorem Decided.join (h : Decided g a) (k : Decided g b) : Decided g (a ⊔ b) := by
  simpa only [compl_inf, compl_compl] using (h.neg.meet k.neg).neg

theorem event_bot (g : I → B) : event g ⊥ = ⊥ := by
  ext w
  exact iff_of_false (fun h => w.property (le_bot_iff.mp h)) (fun h => h)
theorem event_top (g : I → B) : event g ⊤ = ⊤ := Set.eq_univ_of_forall fun _ => le_top
theorem event_meet (g : I → B) (a b : B) : event g (a ⊓ b) = event g a ⊓ event g b :=
  Set.ext fun _ => le_inf_iff
theorem Decided.compl (h : Decided g a) : event g aᶜ = (event g a)ᶜ := by
  ext w
  change part g w ≤ aᶜ ↔ ¬part g w ≤ a
  refine ⟨fun h1 h2 => w.property (le_bot_iff.mp ?_), (h w).resolve_left⟩
  exact (le_inf h2 h1).trans_eq inf_compl_eq_bot
theorem Decided.sup (h : Decided g a) (k : Decided g b) :
    event g (a ⊔ b) = event g a ⊔ event g b := by
  apply compl_injective
  rw [← (h.join k).compl, compl_sup, event_meet, h.compl, k.compl, compl_sup]

theorem mass_sum (m : PosMeasure B) (t : Finset (World g)) :
    m.μ (t.sup (part g)) = ∑ w ∈ t, m.μ (part g w) := by
  induction t using Finset.induction_on with
  | empty => simp [m.bot]
  | @insert w t hw ih =>
    have h : Disjoint (part g w) (t.sup (part g)) :=
      Finset.disjoint_sup_right.mpr fun v hv => disjoint g (by rintro rfl; contradiction)
    rw [sup_insert, m.add _ _ (disjoint_iff.mp h), ih, sum_insert hw]

theorem Decided.expand (h : Decided g a) :
    (univ.filter fun w => w ∈ event g a).sup (part g) = a := by
  apply le_antisymm
  · exact Finset.sup_le fun _ hw => (mem_filter.mp hw).2
  conv_lhs => rw [← inf_top_eq a, ← partition g, Finset.sup_inf_distrib_left]
  apply Finset.sup_le
  intro w _
  rcases h w with h1|h1
  · exact inf_le_right.trans (Finset.le_sup (mem_filter.mpr ⟨mem_univ w,h1⟩))
  exact (le_inf inf_le_left (inf_le_right.trans h1)).trans (inf_compl_eq_bot.le.trans bot_le)

def weights (g : I → B) (m : PosMeasure B) : PosMeasure (Set (World g)) where
  μ E := ∑ w : World g, if w ∈ E then m.μ (part g w) else 0
  nonneg E := sum_nonneg fun w _ => by split <;> simp [m.nonneg]
  top := by simp only [Set.top_eq_univ, Set.mem_univ, if_true, ← mass_sum, partition, m.top]
  add E F h := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    have hn : ¬ (w ∈ E ∧ w ∈ F) := fun hw => (show w ∈ (⊥ : Set (World g)) from
      h ▸ (show w ∈ E ⊓ F from hw))
    by_cases he : w ∈ E <;> by_cases hf : w ∈ F <;> simp_all [Set.mem_union]
  pos E h := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hp := sum_pos' (s := univ) (f := fun v => if v ∈ E then m.μ (part g v) else 0)
      (fun v _ => by dsimp only; split <;> simp [m.nonneg])
      ⟨w,mem_univ w, by dsimp only; rw [if_pos hw]; exact m.pos_of_ne w.property⟩
    exact hp.ne' h

theorem Decided.mass (h : Decided g a) (m : PosMeasure B) :
    (weights g m).μ (event g a) = m.μ a := by
  change (∑ w : World g, if w ∈ event g a then m.μ (part g w) else 0) = _
  rw [← sum_filter, ← mass_sum, h.expand]

theorem Decided.empty (h : Decided g a) : event g a = ⊥ ↔ a = ⊥ := by
  refine ⟨fun he => ?_, fun e => e ▸ event_bot _⟩
  rw [← h.expand, he]
  simp

end Cells
