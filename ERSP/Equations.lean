import ERSP.Pairs

/-! An equational basis for the ERS pair algebras. There is no probability
function or nontriviality assumption in the signature. -/

namespace Equations

class Ops (S : Type) where
  zero : S
  one : S
  neg : S → S
  conj : S → S → S
  disj : S → S → S
  cond : S → S → S

open Ops
variable {S : Type} [Ops S]

def T (x : S) := disj x zero
def F (x : S) := T (neg x)
def D (x : S) := disj (T x) (F x)

/-- Each Boolean equation is applied to projected arguments. -/
class Basis (S : Type) [Ops S] : Prop where
  T_zero : T (zero : S) = zero
  T_one : T (one : S) = one
  T_idem (x : S) : T (T x) = T x
  T_neg (x : S) : T (neg (T x)) = neg (T x)
  T_conj (x y : S) : T (conj (T x) (T y)) = conj (T x) (T y)
  T_disj (x y : S) : T (disj (T x) (T y)) = disj (T x) (T y)
  conj_comm (x y : S) : conj (T x) (T y) = conj (T y) (T x)
  disj_comm (x y : S) : disj (T x) (T y) = disj (T y) (T x)
  conj_assoc (x y z : S) : conj (conj (T x) (T y)) (T z) = conj (T x) (conj (T y) (T z))
  disj_assoc (x y z : S) : disj (disj (T x) (T y)) (T z) = disj (T x) (disj (T y) (T z))
  conj_absorb (x y : S) : conj (T x) (disj (T x) (T y)) = T x
  disj_absorb (x y : S) : disj (T x) (conj (T x) (T y)) = T x
  conj_distrib (x y z : S) :
    conj (T x) (disj (T y) (T z)) = disj (conj (T x) (T y)) (conj (T x) (T z))
  disj_distrib (x y z : S) :
    disj (T x) (conj (T y) (T z)) = conj (disj (T x) (T y)) (disj (T x) (T z))
  conj_one (x : S) : conj (T x) one = T x
  disj_zero (x : S) : disj (T x) zero = T x
  conj_compl (x : S) : conj (T x) (neg (T x)) = zero
  disj_compl (x : S) : disj (T x) (neg (T x)) = one
  apart (x : S) : conj (T x) (F x) = zero
  F_neg (x : S) : F (neg x) = T x
  F_conj (x y : S) : F (conj x y) = disj (F x) (F y)
  T_sum (x y : S) : T (disj x y) = disj (T x) (T y)
  T_product (x y : S) : T (conj x y) = conj (disj (T x) (T y)) (neg (disj (F x) (F y)))
  F_sum (x y : S) : F (disj x y) = conj (disj (F x) (F y)) (neg (disj (T x) (T y)))
  T_cond (x y : S) : T (cond x y) = conj (neg (F x)) (T y)
  F_cond (x y : S) : F (cond x y) = conj (neg (F x)) (F y)
  reconstruct (x : S) : x = cond (D x) (T x)

structure PairIso (S B : Type) [Ops S] [BooleanAlgebra B] where
  e : S ≃ Pair B
  zero_eq : e zero = Pair.zero
  one_eq : e one = Pair.one
  neg_eq (x : S) : e (neg x) = (e x).neg
  conj_eq (x y : S) : e (conj x y) = (e x).conj (e y)
  disj_eq (x y : S) : e (disj x y) = (e x).disj (e y)
  cond_eq (x y : S) : e (cond x y) = (e x).cond (e y)

section Forward
open Basis

/-- The fixed points of the idempotent term T are exactly its range. -/
def Core (S : Type) [Ops S] := {x : S // T x = x}

def val (a : Core S) : S := a.val
theorem fixed (a : Core S) : T (val a) = val a := a.property
theorem liftEq {a b : Core S} (h : val a = val b) : a = b := Subtype.ext h

variable [Basis S]

instance : Bot (Core S) := ⟨⟨zero, T_zero⟩⟩
instance : Top (Core S) := ⟨⟨one, T_one⟩⟩
instance : Compl (Core S) := ⟨fun a => ⟨neg (val a), by simpa only [fixed] using T_neg (val a)⟩⟩
instance : Min (Core S) := ⟨fun a b => ⟨conj (val a) (val b),
  by simpa only [fixed] using T_conj (val a) (val b)⟩⟩
instance : Max (Core S) := ⟨fun a b => ⟨disj (val a) (val b),
  by simpa only [fixed] using T_disj (val a) (val b)⟩⟩

noncomputable instance : Lattice (Core S) :=
  Lattice.mk'
    (fun a b => liftEq (by simpa only [fixed] using disj_comm (val a) (val b)))
    (fun a b c => liftEq (by simpa only [fixed] using disj_assoc (val a) (val b) (val c)))
    (fun a b => liftEq (by simpa only [fixed] using conj_comm (val a) (val b)))
    (fun a b c => liftEq (by simpa only [fixed] using conj_assoc (val a) (val b) (val c)))
    (fun a b => liftEq (by simpa only [fixed] using disj_absorb (val a) (val b)))
    (fun a b => liftEq (by simpa only [fixed] using conj_absorb (val a) (val b)))

noncomputable instance : DistribLattice (Core S) :=
  DistribLattice.ofInfSupLe fun a b c => le_of_eq (liftEq
    (by simpa only [fixed] using conj_distrib (val a) (val b) (val c)))

noncomputable instance : BooleanAlgebra (Core S) where
  compl := (·ᶜ)
  sdiff := fun x y => x ⊓ yᶜ
  himp := fun x y => y ⊔ xᶜ
  inf_compl_le_bot a := le_of_eq (liftEq (by simpa only [fixed] using conj_compl (val a)))
  top_le_sup_compl a := ge_of_eq (liftEq (by simpa only [fixed] using disj_compl (val a)))
  le_top a := inf_eq_left.mp (liftEq (by simpa only [fixed] using conj_one (val a)))
  bot_le a := sup_eq_left.mp (liftEq (by simpa only [fixed] using disj_zero (val a)))
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

def coords (x : S) : Pair (Core S) :=
  ⟨⟨T x, T_idem x⟩, ⟨F x, T_idem (neg x)⟩, liftEq (apart x)⟩

/-- The final equation makes the truth/falsity map injective. -/
theorem coords_inj : Function.Injective (coords : S → Pair (Core S)) := by
  intro x y h
  have ht : T x = T y := congrArg (fun z : Pair (Core S) => val z.t) h
  have hf : F x = F y := congrArg (fun z : Pair (Core S) => val z.f) h
  exact (reconstruct x).trans (by unfold D; rw [ht, hf]; exact (reconstruct y).symm)

theorem coords_classical (a : Core S) :
    coords (val a) = ⟨a, aᶜ, inf_compl_eq_bot⟩ := by
  apply Pair.ext
  · exact liftEq (fixed a)
  · exact liftEq (by simpa only [fixed] using T_neg (val a))

theorem coords_disj (x y : S) : coords (disj x y) = (coords x).disj (coords y) :=
  Pair.ext (liftEq (T_sum x y)) (liftEq (F_sum x y))

theorem coords_cond (x y : S) : coords (cond x y) = (coords x).cond (coords y) :=
  Pair.ext (liftEq (T_cond x y)) (liftEq (F_cond x y))

/-- A conditional of classical elements realizes any two disjoint components. -/
theorem coords_surj : Function.Surjective (coords : S → Pair (Core S)) := by
  rintro ⟨a, b, hab⟩
  refine ⟨cond (disj (val a) (val b)) (val a), ?_⟩
  have hd : disj (val a) (val b) = val (a ⊔ b) := rfl
  rw [coords_cond, hd, coords_classical, coords_classical]
  apply Pair.ext
  · change (a ⊔ b)ᶜᶜ ⊓ a = a
    rw [compl_compl, inf_eq_right.mpr le_sup_left]
  · change (a ⊔ b)ᶜᶜ ⊓ aᶜ = b
    rw [compl_compl, inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
    exact inf_eq_left.mpr (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hab))

noncomputable def representation (S : Type) [Ops S] [Basis S] : PairIso S (Core S) where
  e := Equiv.ofBijective coords ⟨coords_inj, coords_surj⟩
  zero_eq := by
    have h := coords_classical (⊥ : Core S)
    exact h.trans (Pair.ext rfl compl_bot)
  one_eq := by
    have h := coords_classical (⊤ : Core S)
    exact h.trans (Pair.ext rfl compl_top)
  neg_eq x := Pair.ext rfl (liftEq (F_neg x))
  conj_eq x y := Pair.ext (liftEq (T_product x y)) (liftEq (F_conj x y))
  disj_eq := coords_disj
  cond_eq := coords_cond

end Forward

section Reverse
variable {B : Type} [BooleanAlgebra B]

def classicalPair (a : B) : Pair B := ⟨a, aᶜ, inf_compl_eq_bot⟩

theorem neg_classical (a : B) : (classicalPair a).neg = classicalPair aᶜ :=
  Pair.ext rfl (compl_compl _).symm

theorem conj_classical (a b : B) :
    (classicalPair a).conj (classicalPair b) = classicalPair (a ⊓ b) := by
  apply Pair.ext
  · change (a ⊔ b) ⊓ (aᶜ ⊔ bᶜ)ᶜ = a ⊓ b
    rw [compl_sup, compl_compl, compl_compl]
    exact inf_eq_right.mpr (inf_le_left.trans le_sup_left)
  · exact compl_inf.symm

theorem disj_classical (a b : B) :
    (classicalPair a).disj (classicalPair b) = classicalPair (a ⊔ b) := by
  refine Pair.ext rfl ?_
  change (aᶜ ⊔ bᶜ) ⊓ (a ⊔ b)ᶜ = (a ⊔ b)ᶜ
  rw [compl_sup]
  exact inf_eq_right.mpr (inf_le_left.trans le_sup_left)

variable (p : PairIso S B)
theorem project (x : S) : p.e (T x) = classicalPair (p.e x).t := by
  rw [T, p.disj_eq, p.zero_eq]
  apply Pair.ext
  · change (p.e x).t ⊔ ⊥ = (p.e x).t
    rw [sup_bot_eq]
  · change ((p.e x).f ⊔ ⊤) ⊓ ((p.e x).t ⊔ ⊥)ᶜ = (p.e x).tᶜ
    rw [sup_top_eq, top_inf_eq, sup_bot_eq]

theorem projectF (x : S) : p.e (F x) = classicalPair (p.e x).f := by
  rw [F, project, p.neg_eq]
  rfl

include p in
theorem rebuild (x : S) : x = cond (D x) (T x) := by
  apply p.e.injective
  rw [D, p.cond_eq, p.disj_eq, project, projectF, disj_classical]
  apply Pair.ext
  · change (p.e x).t = ((p.e x).t ⊔ (p.e x).f)ᶜᶜ ⊓ (p.e x).t
    rw [compl_compl, inf_eq_right.mpr le_sup_left]
  · change (p.e x).f = ((p.e x).t ⊔ (p.e x).f)ᶜᶜ ⊓ (p.e x).tᶜ
    rw [compl_compl, inf_sup_right, inf_compl_eq_bot, bot_sup_eq]
    exact (inf_eq_left.mpr (le_compl_iff_disjoint_left.mpr
      (disjoint_iff.mpr (p.e x).disjoint))).symm

include p in
theorem converse : Basis S := by
  have zeroClass : (Pair.zero : Pair B) = classicalPair ⊥ :=
    Pair.ext rfl compl_bot.symm
  have oneClass : (Pair.one : Pair B) = classicalPair ⊤ :=
    Pair.ext rfl compl_top.symm
  -- Transport every equation to pairs and reduce it to either a coordinate
  -- identity or a Boolean law. Reconstruction was checked separately above.
  constructor
  case reconstruct => exact rebuild p
  all_goals
    intros
    apply p.e.injective
    simp only [project, projectF, p.neg_eq, p.conj_eq, p.disj_eq, p.cond_eq, p.zero_eq,
      p.one_eq, zeroClass, oneClass, neg_classical, conj_classical, disj_classical]
  all_goals first | rfl | apply congrArg classicalPair
  all_goals first
    | apply inf_comm
    | apply sup_comm
    | apply inf_assoc
    | apply sup_assoc
    | apply inf_sup_left
    | apply sup_inf_left
    | apply inf_sup_self
    | apply sup_inf_self
    | apply inf_top_eq
    | apply sup_bot_eq
    | apply inf_compl_eq_bot
    | apply sup_compl_eq_top
    | apply Pair.disjoint

end Reverse

/-- Theorem 2, including the possible one-element algebra. -/
theorem characterization (S : Type) [Ops S] :
    Basis S ↔ ∃ (B : Type) (_ : BooleanAlgebra B), Nonempty (PairIso S B) := by
  constructor
  · intro h
    exact ⟨Core S, inferInstance, ⟨representation S⟩⟩
  · rintro ⟨B, inst, ⟨p⟩⟩
    exact converse p

#print axioms characterization

end Equations
