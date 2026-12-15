import ERSP.Independence
import ERSP.Derivation

/-! The inclusion-minimal subset of the original axioms. T2a and T2b
are counted separately. Independence permits arbitrary real-valued Q. -/
namespace Independence
open TriOps

/-- The reduced postulates, on exactly the operations in question. -/
theorem reduced_specification {S : Type} [ops : TriOps S] :
    (∀ j, j ≠ Law.Subst → Holds S j) ↔ ∃ a : ERSP S, a.toTriOps = ops := by
  constructor
  · intro h
    exact ⟨{ toTriOps := ops
             P1 := h .P1 (by decide), P2 := h .P2 (by decide)
             P3 := h .P3 (by decide), P4 := h .P4 (by decide)
             P5 := h .P5 (by decide), P6 := h .P6 (by decide), T1 := h .T1 (by decide)
             T2 := fun x z k => ⟨h .T2a (by decide) x z k, h .T2b (by decide) x z k⟩
             C1 := h .C1 (by decide), C2 := h .C2 (by decide), C3 := h .C3 (by decide)
             C4 := h .C4 (by decide), C5 := h .C5 (by decide), C6 := h .C6 (by decide) }, rfl⟩
  · rintro ⟨a,rfl⟩ j hj
    cases j
    · exact a.P1
    · contradiction
    · exact a.P2
    · exact a.P3
    · exact a.P4
    · exact a.P5
    · exact a.P6
    · exact a.T1
    · exact fun x z k => (a.T2 x z k).1
    · exact fun x z k => (a.T2 x z k).2
    · exact a.C1
    · exact a.C2
    · exact a.C3
    · exact a.C4
    · exact a.C5
    · exact a.C6

theorem equivalent {S : Type} [TriOps S] :
    (∀ j, j ≠ Law.Subst → Holds S j) ↔ ∀ j, Holds S j := by
  refine ⟨fun h => ?_, fun h j _ => h j⟩
  intro i
  by_cases e : i = .Subst
  · subst i
    obtain ⟨a,rfl⟩ := reduced_specification.mp h
    exact Derivation.L086 (S := S)
  exact h i e

/-- For every retained clause a finite witness satisfies *every other*
clause, including Subst, and falsifies the indicated one. -/
theorem witnesses (i : Law) (h : i ≠ .Subst) :
    ∃ (S : Type) (r : Table S), r.FailsOnly i ∧ Finite S := by
  cases i with
  | Subst => contradiction
  | P1 => exact ⟨_, _, P1_only, by infer_instance⟩
  | P2 => exact ⟨_, _, P2_only, by infer_instance⟩
  | P3 => exact ⟨_, _, P3_only, by infer_instance⟩
  | P4 => exact ⟨_, _, P4_only, by infer_instance⟩
  | P5 => exact ⟨_, _, P5_only, by infer_instance⟩
  | P6 => exact ⟨_, _, P6_only, by infer_instance⟩
  | T1 => exact ⟨_, _, T1_only, by infer_instance⟩
  | T2a => exact ⟨_, _, T2a_only, by infer_instance⟩
  | T2b => exact ⟨_, _, T2b_only, by infer_instance⟩
  | C1 => exact ⟨_, _, C1_only, by infer_instance⟩
  | C2 => exact ⟨_, _, C2_only, by infer_instance⟩
  | C3 => exact ⟨_, _, C3_only, by infer_instance⟩
  | C4 => exact ⟨_, _, C4_only, by infer_instance⟩
  | C5 => exact ⟨_, _, C5_only, by infer_instance⟩
  | C6 => exact ⟨_, _, C6_only, by infer_instance⟩

/-- A selection of the original clauses entails the whole system
if and only if it includes every clause except possibly Subst. -/
theorem minimal (K : Set Law) :
    (∀ (S : Type) [TriOps S], (∀ j ∈ K, Holds S j) → ∀ i, Holds S i) ↔
      ∀ j, j ≠ Law.Subst → j ∈ K := by
  constructor
  · intro h j hj
    by_contra hmiss
    obtain ⟨S,r,hr,_⟩ := witnesses j hj
    letI := r.realOps
    have hk : ∀ k ∈ K, Holds S k := fun k hmem =>
      (hr k).mpr (fun e => hmiss (e ▸ hmem))
    exact (hr j).mp (h S hk j) rfl
  · intro h S _ hk
    exact equivalent.mp fun j hj => hk j (h j hj)

/-- (S) is (86), not (87). The T1 and T2a witnesses separate the
two principles once one of those clauses is removed. -/
def QSubst (S : Type) [TriOps S] :=
  ∀ a b : S, (∀ z, Q a z = Q b z) → ∀ w, Q w a = Q w b

theorem not_QSubst (r : Table (Fin 3))
    (h : ∀ z, r.Q 1 z = r.Q 2 z) (k : r.Q 0 1 ≠ r.Q 0 2) :
    ¬ @QSubst _ r.realOps := by
  intro hs
  have e := hs 1 2 (fun z => congrArg (fun q : ℚ => (q : ℝ)) (h z)) 0
  exact k (Rat.cast_injective (α := ℝ) e)

theorem T1_not_QSubst : ¬ @QSubst _ omitT1.realOps :=
  not_QSubst _ (by decide +kernel) (by decide +kernel)
theorem T2a_not_QSubst : ¬ @QSubst _ omitT2a.realOps :=
  not_QSubst _ (by decide +kernel) (by decide +kernel)

#print axioms equivalent
#print axioms witnesses
#print axioms minimal
end Independence
