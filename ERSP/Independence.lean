import ERSP.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation

/-! Section 8. Check the countermodels in the kernel, by exact rational
arithmetic, and transfer each of the postulates to the real-valued structure. -/
namespace Independence

inductive Law where
  | P1 | Subst | P2 | P3 | P4 | P5 | P6 | T1 | T2a | T2b | C1 | C2 | C3 | C4 | C5 | C6
  deriving DecidableEq, Fintype

open TriOps
variable {S : Type}
def Holds (S : Type) [TriOps S] : Law → Prop
  | .P1 => Q (zero : S) one = 0
  | .Subst => ∀ x y : S, (∀ z, Nf x z = Nf y z) → ∀ w, Q w x = Q w y
  | .P2 => ∀ x : S, Nf x x = 1
  | .P3 => ∀ x y z : S, Nf (conj x y) z ≤ Nf x z
  | .P4 => ∀ x y z : S, Nf (conj x y) z = Nf x (conj y z) * Nf y z
  | .P5 => ∀ x z : S, ¬ Null z → Nf x z + Nf (prime x) z = 1
  | .P6 => ∀ x z : S, Null z → Q x z = 1
  | .T1 => ∀ x z : S, ¬ Null z → Nf x z + Nf (neg x) z = 1 + U x z
  | .T2a => ∀ x z : S, ¬ Null z → Q x z * (1 - U x z) = Tr x z
  | .T2b => ∀ x z : S, ¬ Null z → U x z = 1 → Q x z = 1
  | .C1 => ∀ x z : S, Nf (neg (neg x)) z = Nf x z
  | .C2 => ∀ x y z : S, Q (cond y x) z = Q x (conj z y)
  | .C3 => ∀ x y z : S, Q (neg (cond y x)) z = Q (neg x) (conj z y)
  | .C4 => ∀ x y z : S, U (conj x y) z = U x (conj (vd y) z) * U y z
  | .C5 => ∀ x y z : S, Nf (neg (disj x y)) z = Nf (neg x) (conj (neg y) z) * Nf (neg y) z
  | .C6 => ∀ x y z : S, U (disj x y) z = U x (conj (vd y) z) * U y z

structure Table (S : Type) where
  zero : S
  one : S
  neg : S → S
  conj : S → S → S
  disj : S → S → S
  cond : S → S → S
  Q : S → S → ℚ

namespace Table
variable (r : Table S)
abbrev Nf (x z : S) := r.Q (r.conj x r.one) z
abbrev vd (x : S) := r.conj x (r.neg x)
abbrev U (x z : S) := r.Nf (r.vd x) z
abbrev Tr (x z : S) := 1 - r.Nf (r.neg x) z
abbrev prime (x : S) := r.neg (r.conj x r.one)
abbrev Null (z : S) := r.Q r.zero z ≠ 0

def test [Fintype S] : Law → Bool
  | .P1 => decide (r.Q (r.zero : S) r.one = 0)
  | .Subst => decide (∀ x y : S, (∀ z, r.Nf x z = r.Nf y z) → ∀ w, r.Q w x = r.Q w y)
  | .P2 => decide (∀ x : S, r.Nf x x = 1)
  | .P3 => decide (∀ x y z : S, r.Nf (r.conj x y) z ≤ r.Nf x z)
  | .P4 => decide (∀ x y z : S, r.Nf (r.conj x y) z = r.Nf x (r.conj y z) * r.Nf y z)
  | .P5 => decide (∀ x z : S, ¬ r.Null z → r.Nf x z + r.Nf (r.prime x) z = 1)
  | .P6 => decide (∀ x z : S, r.Null z → r.Q x z = 1)
  | .T1 => decide (∀ x z : S, ¬ r.Null z → r.Nf x z + r.Nf (r.neg x) z = 1 + r.U x z)
  | .T2a => decide (∀ x z : S, ¬ r.Null z → r.Q x z * (1 - r.U x z) = r.Tr x z)
  | .T2b => decide (∀ x z : S, ¬ r.Null z → r.U x z = 1 → r.Q x z = 1)
  | .C1 => decide (∀ x z : S, r.Nf (r.neg (r.neg x)) z = r.Nf x z)
  | .C2 => decide (∀ x y z : S, r.Q (r.cond y x) z = r.Q x (r.conj z y))
  | .C3 => decide (∀ x y z : S, r.Q (r.neg (r.cond y x)) z = r.Q (r.neg x) (r.conj z y))
  | .C4 => decide (∀ x y z : S, r.U (r.conj x y) z = r.U x (r.conj (r.vd y) z) * r.U y z)
  | .C5 => decide (∀ x y z : S, r.Nf (r.neg (r.disj x y)) z = r.Nf (r.neg x) (r.conj (r.neg y) z) * r.Nf (r.neg y) z)
  | .C6 => decide (∀ x y z : S, r.U (r.disj x y) z = r.U x (r.conj (r.vd y) z) * r.U y z)

noncomputable def realOps : TriOps S where
  zero := r.zero
  one := r.one
  neg := r.neg
  conj := r.conj
  disj := r.disj
  cond := r.cond
  Q x z := r.Q x z

theorem transfer [Fintype S] (i : Law) :
    @Holds S r.realOps i ↔ r.test i = true := by
  cases i <;> simp only [Holds, test, decide_eq_true_eq,
    TriOps.Null, TriOps.Tr, TriOps.U, TriOps.vd, TriOps.Nf, TriOps.prime, realOps,
    Null, Tr, U, vd, Nf, prime] <;> norm_cast

def FailsOnly (i : Law) := ∀ j, @Holds S r.realOps j ↔ j ≠ i

theorem verify [Fintype S] (i : Law)
    (h : ∀ j, r.test j = decide (j ≠ i)) : r.FailsOnly i :=
  fun j => by rw [transfer, h, decide_eq_true_eq]

end Table

-- The values 0, 1, 2 denote F, V, T respectively. In the quasi-tables V
-- acts as an identity; elsewhere use the classical meet and join.
def meet (x y : Fin 3) := if x = 1 then y else if y = 1 then x else min x y
def join (x y : Fin 3) := if x = 1 then y else if y = 1 then x else max x y

def modified (i : Law) : Table (Fin 3) where
  zero := 0
  one := 2
  neg x := if i = .C1 ∧ x = 1 then 2 else 2 - x
  cond y x := if i = .C2 ∧ y = 2 ∧ x = 1 then 0 else
    if i = .C3 ∧ y = 2 ∧ x = 2 then 1 else if y = 0 then 1 else x
  conj x y := if i = .C4 ∧ x = 2 ∧ y = 1 then 1 else meet x y
  disj x y := if i = .C5 ∧ x = 2 ∧ y = 2 then 0 else
    if i = .C6 ∧ x = 0 ∧ y = 1 then 1 else join x y
  Q x z := if z ≠ 0 ∧ x = 0 then 0 else 1

def singleton : Table (Fin 1) where
  zero := 0
  one := 0
  neg _ := 0
  conj _ _ := 0
  disj _ _ := 0
  cond _ _ := 0
  Q _ _ := 1

-- Only the conditional can return the extra void copy 3.
def collapse (x : Fin 4) : Fin 3 := if x = 3 then 1 else ⟨x.val % 3, by omega⟩
def doubled : Table (Fin 4) where
  zero := 0
  one := 2
  neg x := (2 - collapse x).castSucc
  conj x y := (meet (collapse x) (collapse y)).castSucc
  disj x y := (join (collapse x) (collapse y)).castSucc
  cond y x := if y = 0 then 1 else x
  Q x z := if z = 0 then 1 else if x = 0 then 0 else if x = 3 then 1 / 2 else 1

set_option maxHeartbeats 1500000 in
theorem P1_only : singleton.FailsOnly .P1 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem C1_only : (modified .C1).FailsOnly .C1 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem C2_only : (modified .C2).FailsOnly .C2 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem C3_only : (modified .C3).FailsOnly .C3 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem C4_only : (modified .C4).FailsOnly .C4 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem C5_only : (modified .C5).FailsOnly .C5 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem C6_only : (modified .C6).FailsOnly .C6 := Table.verify _ _ (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem T2b_only : doubled.FailsOnly .T2b := Table.verify _ _ (by decide +kernel)

def omitP2 : Table (Fin 2) where
  zero := 0
  one := 1
  neg := ![1,0]
  conj := ![![0,0],![0,1]]
  disj := ![![0,1],![1,1]]
  cond := ![![0,1],![0,1]]
  Q := ![![0,0],![1,1]]

set_option maxHeartbeats 4000000 in
theorem P2_only : omitP2.FailsOnly .P2 := Table.verify _ _ (by decide +kernel)

def omitP4 : Table (Fin 4) where
  zero := 0
  one := 1
  neg := ![1,0,2,3]
  conj := ![![0,0,0,0],![0,1,0,1],![2,2,0,0],![0,1,0,3]]
  disj := ![![0,1,2,0],![1,1,2,1],![2,1,2,2],![0,1,2,3]]
  cond := ![![3,3,3,3],![0,1,2,3],![3,3,3,3],![0,1,2,3]]
  Q := ![![1,0,1,0],![1,1,1,1],![1,1/2,1,1/2],![1,1,1,1]]

set_option maxHeartbeats 4000000 in
theorem P4_only : omitP4.FailsOnly .P4 := Table.verify _ _ (by decide +kernel)

def omitP5 : Table (Fin 3) where
  zero := 0
  one := 1
  neg := ![2,1,0]
  conj := ![![0,0,0],![0,1,2],![0,2,2]]
  disj := ![![0,0,2],![0,1,2],![2,2,2]]
  cond := ![![1,1,1],![0,1,2],![0,1,2]]
  Q := ![![1,0,0],![1,1,1],![1,1,1]]

set_option maxHeartbeats 4000000 in
theorem P5_only : omitP5.FailsOnly .P5 := Table.verify _ _ (by decide +kernel)

def omitP6 : Table (Fin 4) where
  zero := 0
  one := 1
  neg := ![1,0,1,3]
  conj := ![![0,0,2,0],![0,1,0,1],![0,0,0,0],![0,1,0,3]]
  disj := ![![0,1,0,0],![1,1,1,1],![0,1,0,0],![0,1,0,3]]
  cond := ![![3,3,2,3],![0,1,2,3],![3,3,2,3],![0,1,2,3]]
  Q := ![![1,0,1,0],![1,1,1,1],![0,0,0,0],![1,1,1,1]]

set_option maxHeartbeats 4000000 in
theorem P6_only : omitP6.FailsOnly .P6 := Table.verify _ _ (by decide +kernel)

def omitT1 : Table (Fin 3) where
  zero := 0
  one := 1
  neg := ![1,0,2]
  conj := ![![0,0,0],![0,1,0],![0,0,0]]
  disj := ![![0,1,1],![1,1,1],![1,1,2]]
  cond := ![![2,2,2],![0,1,2],![2,2,2]]
  Q := ![![1,0,1],![1,1,1],![1,1,1]]

set_option maxHeartbeats 4000000 in
theorem T1_only : omitT1.FailsOnly .T1 := Table.verify _ _ (by decide +kernel)

def omitT2a : Table (Fin 3) where
  zero := 0
  one := 1
  neg := ![1,2,1]
  conj := ![![2,0,2],![2,1,2],![2,0,2]]
  disj := ![![2,1,2],![1,1,1],![2,1,2]]
  cond := ![![2,2,2],![0,2,1],![2,2,2]]
  Q := ![![1,0,1],![1,1,1],![1,1,1]]

set_option maxHeartbeats 4000000 in
theorem T2a_only : omitT2a.FailsOnly .T2a := Table.verify _ _ (by decide +kernel)

-- A signed two-world measure: no nonempty event has zero mass.
abbrev Rows := Fin 3 × Fin 3

def signed : Table Rows where
  zero := (0,0)
  one := (2,2)
  neg x := (2 - x.1, 2 - x.2)
  conj x y := (meet x.1 y.1, meet x.2 y.2)
  disj x y := (join x.1 y.1, join x.2 y.2)
  cond y x := (if y.1 = 0 then 1 else x.1, if y.2 = 0 then 1 else x.2)
  Q x z :=
    let t : ℚ := (if z.1 ≠ 0 ∧ x.1 = 2 then 2 else 0) - (if z.2 ≠ 0 ∧ x.2 = 2 then 1 else 0)
    let d : ℚ := (if z.1 ≠ 0 ∧ x.1 ≠ 1 then 2 else 0) - (if z.2 ≠ 0 ∧ x.2 ≠ 1 then 1 else 0)
    if d = 0 then 1 else t / d

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem P3_only : signed.FailsOnly .P3 := Table.verify _ _ (by decide +kernel)

#print axioms P3_only
#print axioms C1_only
#print axioms T2b_only
end Independence
