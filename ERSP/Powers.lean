import ERSP.Equations
import Mathlib.Order.Atoms
import Mathlib.Data.Fintype.Order

/-! The finite case of Theorem 2. One three-element factor per Boolean atom. -/
noncomputable section
namespace Powers
open Classical Finset
variable {B : Type} [BooleanAlgebra B] [Finite B]
abbrev Atom (B : Type) [BooleanAlgebra B] := {a : B // IsAtom a}
def bit (a : Atom B) (b : B) : Bool := decide (a.val ≤ b)

omit [Finite B] in
theorem compl_bit (a : Atom B) (b : B) : bit a bᶜ = (bit a b)ᶜ := by
  apply Bool.eq_iff_iff.mpr
  simp only [bit, decide_eq_true_eq, Bool.compl_eq_bnot, Bool.not_eq_true',
    decide_eq_false_iff_not, le_compl_iff_disjoint_right, a.property.not_le_iff_disjoint]

omit [Finite B] in
theorem meet_bit (a : Atom B) (b c : B) : bit a (b ⊓ c) = bit a b ⊓ bit a c := by
  apply Bool.eq_iff_iff.mpr
  simp [bit, le_inf_iff]

omit [Finite B] in
theorem join_bit (a : Atom B) (b c : B) : bit a (b ⊔ c) = bit a b ⊔ bit a c := by
  apply compl_injective
  rw [← compl_bit, compl_sup, meet_bit, compl_bit, compl_bit, compl_sup]

omit [Finite B] in
theorem bot_bit (a : Atom B) : bit a ⊥ = ⊥ := by simp [bit, a.property.ne_bot]
omit [Finite B] in
theorem top_bit (a : Atom B) : bit a ⊤ = ⊤ := by simp [bit]

theorem bit_inj {b c : B} (h : ∀ a, bit a b = bit a c) : b = c := by
  apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
  intro a ha
  simpa [bit] using (Bool.eq_iff_iff.mp (h ⟨a,ha⟩))

theorem bit_onto (v : Atom B → Bool) : ∃ b : B, ∀ a, bit a b = v a := by
  letI : Fintype (Atom B) := Fintype.ofFinite _
  let t := univ.filter fun a => v a = true
  refine ⟨t.sup Subtype.val, fun a => ?_⟩
  by_cases hv : v a = true
  · rw [hv, bit, decide_eq_true_eq]
    exact Finset.le_sup (mem_filter.mpr ⟨mem_univ a,hv⟩)
  have hd : Disjoint a.val (t.sup Subtype.val) := by
    apply Finset.disjoint_sup_right.mpr
    intro b hb
    exact a.property.disjoint_of_ne b.property fun e =>
      hv ((Subtype.ext e : a = b).symm ▸ (mem_filter.mp hb).2)
  have hn := a.property.not_le_iff_disjoint.mpr hd
  simp [bit, hn, Bool.eq_false_iff.mpr hv]

def atAtom (p : Pair B) (a : Atom B) : Pair Bool :=
  ⟨bit a p.t, bit a p.f, by rw [← meet_bit, p.disjoint, bot_bit]⟩

def power (B : Type) [BooleanAlgebra B] [Finite B] : Pair B ≃ (Atom B → Pair Bool) :=
  Equiv.ofBijective atAtom (by
    constructor
    · intro p q h
      exact Pair.ext (bit_inj fun a => congrArg Pair.t (congrFun h a))
        (bit_inj fun a => congrArg Pair.f (congrFun h a))
    · intro v
      obtain ⟨b,hb⟩ := bit_onto fun a => (v a).t
      obtain ⟨c,hc⟩ := bit_onto fun a => (v a).f
      have h : b ⊓ c = ⊥ := bit_inj fun a => by rw [meet_bit,hb,hc,(v a).disjoint,bot_bit]
      exact ⟨⟨b,c,h⟩,funext fun a => Pair.ext (hb a) (hc a)⟩)

omit [Finite B] in
theorem operations (p q : Pair B) (a : Atom B) :
    atAtom Pair.zero a = Pair.zero ∧ atAtom Pair.one a = Pair.one ∧
    atAtom p.neg a = (atAtom p a).neg ∧
    atAtom (p.conj q) a = (atAtom p a).conj (atAtom q a) ∧
    atAtom (p.disj q) a = (atAtom p a).disj (atAtom q a) ∧
    atAtom (p.cond q) a = (atAtom p a).cond (atAtom q a) := by
  refine ⟨Pair.ext (bot_bit _) (top_bit _),Pair.ext (top_bit _) (bot_bit _),rfl,?_,?_,?_⟩
  all_goals apply Pair.ext <;>
    simp only [atAtom,Pair.conj,Pair.disj,Pair.cond,meet_bit,join_bit,compl_bit]

def three : Pair Bool ≃ Fin 3 where
  toFun p := if p.t then 2 else if p.f then 0 else 1
  invFun k := ⟨decide (k = 2), decide (k = 0), by revert k; decide⟩
  left_inv := by
    rintro ⟨t,f,h⟩
    cases t <;> cases f <;> first | rfl | contradiction
  right_inv := by decide

#print axioms power
end Powers
