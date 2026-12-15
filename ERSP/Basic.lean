import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-- The primitive data: a two-place real function and uninterpreted operations. -/
class TriOps (S : Type) where
  Q : S → S → ℝ
  neg : S → S
  conj : S → S → S
  disj : S → S → S
  cond : S → S → S
  zero : S
  one : S

namespace TriOps

variable {S : Type} [TriOps S]

/-- The probability that `x` is not false, given `z`. -/
abbrev Nf (x z : S) : ℝ := Q (conj x one) z

/-- The term `x ∧ ¬x`, which is non-false exactly where `x` is void. -/
abbrev vd (x : S) : S := conj x (neg x)

/-- The probability that `x` is void, given `z`. -/
abbrev U (x z : S) : ℝ := Nf (vd x) z

/-- The probability that `x` is true, given `z`. -/
abbrev Tr (x z : S) : ℝ := 1 - Nf (neg x) z

/-- The Boolean complement term `x' = ¬(x ∧ 1)`. -/
abbrev prime (x : S) : S := neg (conj x one)

/-- `z` is a null condition. -/
abbrev Null (z : S) : Prop := Q zero z ≠ 0

end TriOps

open TriOps
/-- (P1)-(P6), (T1) and (T2), before imposing any connective laws. -/
class WeakNumerical (S : Type) extends TriOps S where
  P1 : Q zero one = 0
  P2 : ∀ x : S, Nf x x = 1
  P3 : ∀ x y z : S, Nf (conj x y) z ≤ Nf x z
  P4 : ∀ x y z : S, Nf (conj x y) z = Nf x (conj y z) * Nf y z
  P5 : ∀ x z : S, ¬ Null z → Nf x z + Nf (prime x) z = 1
  P6 : ∀ x z : S, Null z → Q x z = 1
  T1 : ∀ x z : S, ¬ Null z → Nf x z + Nf (neg x) z = 1 + U x z
  T2 : ∀ x z : S, ¬ Null z →
    Q x z * (1 - U x z) = Tr x z ∧ (U x z = 1 → Q x z = 1)

/-- The only connective postulate needed through (82). -/
class WithC2 (S : Type) extends WeakNumerical S where
  C2 : ∀ x y z : S, Q (cond y x) z = Q x (conj z y)

class WithC23 (S : Type) extends WithC2 S where
  C3 : ∀ x y z : S, Q (neg (cond y x)) z = Q (neg x) (conj z y)

/-- The independent fourteen-postulate system of Section 2. -/
class ERSP (S : Type) extends WithC23 S where
  C1 : ∀ x z : S, Nf (neg (neg x)) z = Nf x z
  C4 : ∀ x y z : S, U (conj x y) z = U x (conj (vd y) z) * U y z
  C5 : ∀ x y z : S, Nf (neg (disj x y)) z = Nf (neg x) (conj (neg y) z) * Nf (neg y) z
  C6 : ∀ x y z : S, U (disj x y) z = U x (conj (vd y) z) * U y z
