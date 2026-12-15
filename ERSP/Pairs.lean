import ERSP.Measure

/-!
# The trivalent algebra `E(B)` over a Boolean algebra `B`

Its elements are the disjoint pairs `(t, f)`: a truth region and a falsity
region.  The operations are the ERS truth tables in coordinates: Strong
Kleene negation, Cooper's quasi-conjunction and quasi-disjunction, and
Cooper's conditional.
-/

/-- A disjoint truth/falsity pair over `B`. -/
@[ext] structure Pair (B : Type) [BooleanAlgebra B] where
  t : B
  f : B
  disjoint : t ⊓ f = ⊥

namespace Pair

variable {B : Type} [BooleanAlgebra B]

/-- Always true. -/
def one : Pair B := ⟨⊤, ⊥, inf_bot_eq _⟩

/-- Always false. -/
def zero : Pair B := ⟨⊥, ⊤, bot_inf_eq _⟩

/-- Strong Kleene negation. -/
def neg (x : Pair B) : Pair B := ⟨x.f, x.t, by rw [inf_comm]; exact x.disjoint⟩

/-- Cooper's conditional `y ⇒ x`: void where `y` is false, otherwise as `x`. -/
def cond (y x : Pair B) : Pair B :=
  ⟨y.fᶜ ⊓ x.t, y.fᶜ ⊓ x.f, by rw [← inf_inf_distrib_left, x.disjoint, inf_bot_eq]⟩

/-- Quasi-conjunction: false where either is false, true where neither is
false and at least one is true. -/
def conj (x y : Pair B) : Pair B :=
  ⟨(x.t ⊔ y.t) ⊓ (x.f ⊔ y.f)ᶜ, x.f ⊔ y.f, by rw [inf_assoc, compl_inf_eq_bot, inf_bot_eq]⟩

/-- Quasi-disjunction: true where either is true, false where neither is
true and at least one is false. -/
def disj (x y : Pair B) : Pair B :=
  ⟨x.t ⊔ y.t, (x.f ⊔ y.f) ⊓ (x.t ⊔ y.t)ᶜ,
    by rw [inf_comm, inf_assoc, compl_inf_eq_bot, inf_bot_eq]⟩

end Pair
