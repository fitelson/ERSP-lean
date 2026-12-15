import ERSP.Quotient

/-! Section 7. The two cases of complementation, identities modulo the
kernel, the two-copy example, and the replacement for (C1). -/
noncomputable section
namespace Derivation
open TriOps WeakNumerical WithC2 WithC23 ERSP
variable {S : Type} [ERSP S]

theorem complement_cases (x z : S) :
    let d := (beta z).fᶜ ⊓ ((beta x).t ⊔ (beta x).f)
    (0 < (muM S).μ d → Q x z + Q (neg x) z = 1) ∧
    ((muM S).μ d = 0 → Q x z = 1 ∧ Q (neg x) z = 1) := by
  rw [Q_eq, Q_eq (neg x), beta_neg]
  let c := (beta z).fᶜ
  let a := (beta x).t
  let b := (beta x).f
  change (0 < (muM S).μ (c ⊓ (a ⊔ b)) →
          (muM S).rho a b c + (muM S).rho b a c = 1) ∧
         ((muM S).μ (c ⊓ (a ⊔ b)) = 0 →
          (muM S).rho a b c = 1 ∧ (muM S).rho b a c = 1)
  constructor
  · intro hp
    have hn : c ⊓ (a ⊔ b) ≠ ⊥ := fun e => hp.ne' (by rw [e, (muM S).bot])
    rw [(muM S).rho_of_ne hn, (muM S).rho_of_ne (by rwa [sup_comm b a]),
      sup_comm b a, ← add_div, (muM S).add_inf _ _ _ (beta x).disjoint, div_self hp.ne']
  · intro he
    have h := (muM S).pos _ he
    exact ⟨(muM S).rho_of_eq h, (muM S).rho_of_eq (by rwa [sup_comm b a])⟩

theorem double_neg (x z : S) : Q (neg (neg x)) z = Q x z :=
  ((kernel _ _).mp (by rw [beta_neg, beta_neg]; rfl) z).1

theorem de_morgan_conj (x y z : S) :
    Q (neg (conj x y)) z = Q (disj (neg x) (neg y)) z :=
  ((kernel _ _).mp (by rw [beta_neg, beta_conj, beta_disj, beta_neg, beta_neg]; rfl) z).1

theorem de_morgan_disj (x y z : S) :
    Q (neg (disj x y)) z = Q (conj (neg x) (neg y)) z :=
  ((kernel _ _).mp (by rw [beta_neg, beta_disj, beta_conj, beta_neg, beta_neg]; rfl) z).1

theorem replacement {A : Type} [WithC2 A] (h : ∀ x z : A, Q (neg (neg x)) z = Q x z) :
    ∀ x z : A, Nf (neg (neg x)) z = Nf x z := fun x => L068 (h x)

def Copies (S : Type) := S × Bool
namespace Copies
def fst (x : Copies S) : S := Prod.fst x
def first (x : S) : Copies S := (x,false)
instance : TriOps (Copies S) where
  zero := first zero
  one := first one
  neg x := first (neg x.fst)
  conj x y := first (conj x.fst y.fst)
  disj x y := first (disj x.fst y.fst)
  cond x y := first (cond x.fst y.fst)
  Q x z := Q x.fst z.fst

instance : ERSP (Copies S) where
  P1 := P1 (S := S)
  P2 x := P2 x.fst
  P3 x y z := P3 x.fst y.fst z.fst
  P4 x y z := P4 x.fst y.fst z.fst
  P5 x z := P5 x.fst z.fst
  P6 x z := P6 x.fst z.fst
  T1 x z := T1 x.fst z.fst
  T2 x z := T2 x.fst z.fst
  C1 x z := C1 x.fst z.fst
  C2 x y z := C2 x.fst y.fst z.fst
  C3 x y z := C3 x.fst y.fst z.fst
  C4 x y z := C4 x.fst y.fst z.fst
  C5 x y z := C5 x.fst y.fst z.fst
  C6 x y z := C6 x.fst y.fst z.fst

theorem different (x : S) :
    let second : Copies S := (x,true)
    neg (neg second) ≠ second ∧ Both (neg (neg second)) second := by
  refine ⟨fun h => Bool.false_ne_true (congrArg Prod.snd h), ?_⟩
  exact fun z => ⟨double_neg _ z, double_neg _ z⟩
end Copies

#print axioms complement_cases
#print axioms Copies.different
end Derivation
