import ERSP.Quotient
import ERSP.Equations

/-! Theorem 1(d). Define the operations on classes by (97)-(100), not by
transport along the bijection. Then prove the bijection preserves them. -/
noncomputable section
namespace Derivation
open TriOps

abbrev Classes (S : Type) [ERSP S] := Quotient (bilateral S)
variable {S : Type} [ERSP S]
abbrev mk (x : S) : Classes S := Quotient.mk _ x

instance classOps : Equations.Ops (Classes S) where
  zero := mk zero
  one := mk one
  neg := Quotient.map neg fun {_ _} h => L097 h
  conj := Quotient.map₂ conj fun {_ _} h {_ _} k => L098 h k
  disj := Quotient.map₂ disj fun {_ _} h {_ _} k => L099 h k
  cond := Quotient.map₂ cond fun {_ _} h {_ _} k => L100 h k

def classQ : Classes S → Classes S → ℝ :=
  Quotient.lift₂ Q fun _ _ _ _ h k => substQ h k

def quotientIso (S : Type) [ERSP S] : Equations.PairIso (Classes S) (B S) where
  e := quotientEquiv S
  zero_eq := beta_zero
  one_eq := beta_one
  neg_eq := by
    intro a
    induction a using Quotient.inductionOn with | _ x => exact beta_neg x
  conj_eq := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with | _ x y => exact beta_conj x y
  disj_eq := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with | _ x y => exact beta_disj x y
  cond_eq := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with | _ x y => exact beta_cond x y

theorem quotient_probability (a b : Classes S) :
    classQ a b = (muM S).rho ((quotientIso S).e a).t ((quotientIso S).e a).f
      ((quotientIso S).e b).fᶜ := by
  induction a,b using Quotient.inductionOn₂ with | _ x y => exact Q_eq x y

theorem quotient_equations (S : Type) [ERSP S] : Equations.Basis (Classes S) :=
  Equations.converse (quotientIso S)

#print axioms quotientIso
#print axioms quotient_probability
#print axioms quotient_equations
end Derivation
